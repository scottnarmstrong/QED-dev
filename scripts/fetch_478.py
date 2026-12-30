#!/usr/bin/env python3
"""Fetch and verify the generated source for the 478 diagrams (Python 3.10+, zstd)."""

import argparse
from contextlib import contextmanager
from dataclasses import dataclass
import fcntl
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tarfile
from urllib.parse import urlsplit
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "certificates/group-v-478/manifest.json"
CACHE = ".qed-478"
ASSET_LIMIT = 1_900_000_000  # Decimal bytes, strict.
BLOCK = 1 << 20
TOKEN = re.compile(r"[a-z0-9][a-z0-9-]*")
COMPONENT = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.-]*")
DIGEST = re.compile(r"[0-9a-f]{64}")
ROOTS = ("QED/Build478/", "QED/FourLoop/GroupV/", "QED/FourLoop/LineTrace/")
SUFFIXES = (".lean", ".bin", ".bin.s", ".bin.w", ".txt", ".hdr")


class FetchError(Exception):
    pass


@dataclass(frozen=True)
class File:
    path: str
    size: int
    digest: str
    aliases: tuple[str, ...] = ()


@dataclass(frozen=True)
class Asset:
    name: str
    size: int
    digest: str
    files: tuple[File, ...]


def safe_path(path):
    if (not isinstance(path, str) or not path.startswith(ROOTS)
            or not path.endswith(SUFFIXES)
            or any(not COMPONENT.fullmatch(item) for item in path.split("/"))):
        raise FetchError(f"invalid generated-source path {path!r}")
    return path


def size_and_digest(row, *, limit=None):
    size, digest = row["bytes"], row["sha256"]
    if (type(size) is not int or size < 0 or (limit is not None and not 0 < size < limit)
            or not isinstance(digest, str) or not DIGEST.fullmatch(digest)):
        raise FetchError("invalid byte count or SHA-256 in the checksum list")
    return size, digest


def listed_file(row):
    aliases = row.get("aliases", [])
    if not isinstance(aliases, list):
        raise FetchError("invalid source aliases")
    return File(safe_path(row["path"]), *size_and_digest(row),
                tuple(safe_path(path) for path in aliases))


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise FetchError(f"duplicate key in the checksum list: {key}")
        result[key] = value
    return result


def load_manifest(data):
    if data["schema"] != 1:
        raise FetchError("unsupported checksum list version")
    base = data["base_url"].rstrip("/")
    url = urlsplit(base)
    if (url.scheme not in {"http", "https"} or not url.hostname or url.username
            or url.password or url.query or url.fragment):
        raise FetchError("invalid download URL")
    parts, asset_names, paths = {}, set(), set()
    for part, records in data["parts"].items():
        if not TOKEN.fullmatch(part) or not records:
            raise FetchError(f"invalid or empty part {part!r}")
        assets = []
        for record in records:
            name = record["name"]
            if (not name.endswith(".tar.zst") or not TOKEN.fullmatch(name[:-8])
                    or name in asset_names):
                raise FetchError(f"invalid or repeated archive name {name!r}")
            asset_names.add(name)
            files = tuple(listed_file(row) for row in record["files"])
            if not files:
                raise FetchError(f"{name} has no files")
            for item in files:
                for path in (item.path, *item.aliases):
                    key = path.lower()
                    if key in paths:
                        raise FetchError(f"repeated generated-source path {path}")
                    paths.add(key)
            assets.append(Asset(name, *size_and_digest(record, limit=ASSET_LIMIT), files))
        parts[part] = assets
    if not parts:
        raise FetchError("checksum list has no release parts")
    for path in paths:
        parent = path.rpartition("/")[0]
        while parent:
            if parent in paths:
                raise FetchError(f"source path is also a parent directory: {parent}")
            parent = parent.rpartition("/")[0]
    return base, parts


@contextmanager
def directory(root, path, *, create=False):
    """Walk from an open directory without following symlinks."""
    fd = os.dup(root)
    try:
        for name in path.split("/") if path else ():
            if create:
                try:
                    os.mkdir(name, dir_fd=fd)
                except FileExistsError:
                    pass
            child = os.open(name, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=fd)
            os.close(fd)
            fd = child
        yield fd
    finally:
        os.close(fd)


@contextmanager
def regular_file(parent, name, mode="rb", *, append=False):
    flags = os.O_NOFOLLOW | os.O_NONBLOCK
    if mode == "r+b":
        flags |= os.O_RDWR | (os.O_CREAT if append else 0)
    elif mode == "wb":
        flags |= os.O_WRONLY | os.O_CREAT | os.O_EXCL
    else:
        flags |= os.O_RDONLY
    fd = os.open(name, flags, 0o666, dir_fd=parent)
    with os.fdopen(fd, mode) as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or (mode != "rb" and info.st_nlink != 1):
            raise FetchError(f"expected a regular file at {name}")
        yield stream


def observed(stream):
    stream.seek(0)
    digest = hashlib.sha256()
    size = 0
    for block in iter(lambda: stream.read(BLOCK), b""):
        digest.update(block)
        size += len(block)
    return size, digest.hexdigest()


def content_at(root, path):
    parent, _, name = path.rpartition("/")
    try:
        with directory(root, parent) as folder, regular_file(folder, name) as stream:
            return observed(stream)
    except FileNotFoundError:
        return None


def fetch_response(url, asset, stream, offset):
    headers = {"Accept-Encoding": "identity", "User-Agent": "QED-478-source-fetch"}
    if offset:
        headers["Range"] = f"bytes={offset}-"
    with urlopen(Request(url, headers=headers), timeout=60) as response:
        if response.headers.get("Content-Encoding", "identity").lower() != "identity":
            raise FetchError(f"{asset.name}: unexpected HTTP content encoding")
        if response.status == 206 and offset:
            expected = f"bytes {offset}-{asset.size - 1}/{asset.size}"
            if response.headers.get("Content-Range") != expected:
                raise FetchError(f"{asset.name}: unexpected HTTP Content-Range")
        elif response.status == 200:
            stream.seek(0)
            stream.truncate()
            offset = 0
        else:
            raise FetchError(f"{asset.name}: unexpected HTTP status {response.status}")
        print(f"{asset.name}: receiving from byte {offset}", flush=True)
        stream.seek(offset)
        remaining = asset.size - offset
        while block := response.read(min(BLOCK, remaining + 1)):
            if len(block) > remaining:
                raise FetchError(f"{asset.name}: response exceeds its listed size")
            stream.write(block)
            remaining -= len(block)
        if remaining:
            raise FetchError(f"{asset.name}: incomplete download, rerun to resume")


def download(archives, base, asset):
    expected = asset.size, asset.digest
    try:
        with regular_file(archives, asset.name) as stream:
            if observed(stream) == expected:
                return
        os.unlink(asset.name, dir_fd=archives)
    except FileNotFoundError:
        pass
    partial = asset.name + ".partial"
    valid = False
    with regular_file(archives, partial, "r+b", append=True) as stream:
        offset = stream.seek(0, os.SEEK_END)
        if offset >= asset.size:
            if offset == asset.size and observed(stream) == expected:
                valid = True
            offset = 0
            if not valid:
                stream.seek(0)
                stream.truncate()
        if not valid:
            for start in (offset, 0) if offset else (0,):
                fetch_response(f"{base}/{asset.name}", asset, stream, start)
                if observed(stream) == expected:
                    valid = True
                    break
                stream.seek(0)
                stream.truncate()
        if valid:
            os.fsync(stream.fileno())
    if not valid:
        raise FetchError(f"{asset.name}: SHA-256 mismatch")
    os.replace(partial, asset.name, src_dir_fd=archives, dst_dir_fd=archives)


def read_exact(stream, count):
    data = stream.read(count)
    if len(data) != count:
        raise FetchError("truncated tar archive")
    return data


def extract_tar(stream, staging, asset):
    # A restricted ustar stream avoids path-changing extensions and unbounded metadata.
    for item in asset.files:
        header = read_exact(stream, tarfile.BLOCKSIZE)
        info = tarfile.TarInfo.frombuf(header, "ascii", "strict")
        safe_path(info.name)
        if (header[257:265] != b"ustar\00000" or info.type != tarfile.REGTYPE
                or info.linkname or info.name != item.path or info.size != item.size):
            raise FetchError(f"{asset.name}: unexpected tar member {info.name!r}")
        digest = hashlib.sha256()
        parent, _, name = item.path.rpartition("/")
        def read_member(output):
            remaining = item.size
            while remaining:
                block = read_exact(stream, min(BLOCK, remaining))
                if output is not None:
                    output.write(block)
                digest.update(block)
                remaining -= len(block)

        if staging is None:
            read_member(None)
        else:
            with directory(staging, parent, create=True) as folder:
                with regular_file(folder, name, "wb") as output:
                    read_member(output)
        if digest.hexdigest() != item.digest:
            raise FetchError(f"{asset.name}: wrong contents for {item.path}")
        if staging is not None:
            for alias in item.aliases:
                alias_parent, _, alias_name = alias.rpartition("/")
                with directory(staging, parent) as folder, regular_file(folder, name) as source:
                    with directory(staging, alias_parent, create=True) as dest:
                        with regular_file(dest, alias_name, "wb") as output:
                            shutil.copyfileobj(source, output, BLOCK)
        padding = (-item.size) % tarfile.BLOCKSIZE
        if any(read_exact(stream, padding)):
            raise FetchError(f"{asset.name}: nonzero tar padding")
    if any(read_exact(stream, 2 * tarfile.BLOCKSIZE)):
        raise FetchError(f"{asset.name}: extra tar member or missing end of archive")
    tail = stream.read(tarfile.RECORDSIZE + 1)
    if len(tail) > tarfile.RECORDSIZE or any(tail):
        raise FetchError(f"{asset.name}: unexpected data after end of tar")


def unpack(archives, staging, asset, zstd):
    with regular_file(archives, asset.name) as compressed:
        # Verify the exact opened file that will be passed to zstd.
        if observed(compressed) != (asset.size, asset.digest):
            raise FetchError(f"{asset.name}: cached archive failed verification")
        compressed.seek(0)
        with subprocess.Popen(
                [zstd, "-q", "-d", "-c", "-M128MB"], stdin=compressed,
                stdout=subprocess.PIPE) as process:
            try:
                extract_tar(process.stdout, staging, asset)
            except BaseException:
                process.kill()
                raise
            if process.wait():
                raise FetchError(f"{asset.name}: zstd decompression failed")


def receipt(state, part):
    try:
        with regular_file(state, part + ".json") as stream:
            files = [listed_file(row) for row in json.load(stream)]
    except FileNotFoundError:
        return {}
    return {item.path: (item.size, item.digest) for item in files}


def part_contents(assets):
    return {path: (item.size, item.digest) for asset in assets for item in asset.files
            for path in (item.path, *item.aliases)}


def clear_staging(parent):
    """Remove only the contents of our staging directory, opening no symlinks."""
    for name in os.listdir(parent):
        if stat.S_ISDIR(os.stat(name, dir_fd=parent, follow_symlinks=False).st_mode):
            with directory(parent, name) as child:
                clear_staging(child)
            os.rmdir(name, dir_fd=parent)
        else:
            os.unlink(name, dir_fd=parent)


def install(root, state, staging, part, assets):
    previous = receipt(state, part)
    wanted = part_contents(assets)
    replace, obsolete = [], []
    for path in wanted.keys() | previous.keys():
        seen = content_at(root, path)
        if seen == wanted.get(path):
            continue
        if seen is not None and seen != previous.get(path):
            raise FetchError(f"local file differs from the release and its receipt: {path}")
        (replace if path in wanted else obsolete).append(path)
    for path in sorted(replace):
        parent, _, name = path.rpartition("/")
        with directory(root, parent, create=True) as target, directory(staging, parent) as source:
            os.replace(name, name, src_dir_fd=source, dst_dir_fd=target)
    for path in sorted(obsolete):
        parent, _, name = path.rpartition("/")
        with directory(root, parent) as target:
            os.unlink(name, dir_fd=target)
    pending = part + ".json.pending"
    try:
        os.unlink(pending, dir_fd=state)
    except FileNotFoundError:
        pass
    with regular_file(state, pending, "wb") as output:
        rows = [{"path": path, "bytes": size, "sha256": digest}
                for path, (size, digest) in wanted.items()]
        output.write(json.dumps(rows).encode("ascii") + b"\n")
    os.replace(pending, part + ".json", src_dir_fd=state, dst_dir_fd=state)


def local_size(root, path):
    parent, _, name = path.rpartition("/")
    try:
        with directory(root, parent) as folder:
            info = os.stat(name, dir_fd=folder, follow_symlinks=False)
            if not stat.S_ISREG(info.st_mode):
                raise FetchError(f"expected a regular file at {path}")
            return info.st_size
    except FileNotFoundError:
        return None


def free_space(root, state, parts, keep_archives, *, force=False):
    # Model a part staged in full, then moved into its final locations. Retain
    # the compressed archive until that part has been installed successfully.
    extra, peak = 0, 0
    for part, assets in parts.items():
        wanted = part_contents(assets)
        prior = receipt(state, part)
        current = {path: local_size(root, path) for path in wanted}
        if not force and prior == wanted and all(current[path] == value[0] for path, value in wanted.items()):
            continue
        raw = sum(size for size, _ in wanted.values())
        compressed = 0
        cached = 0
        for asset in assets:
            complete = local_size(root, f"{CACHE}/archives/{asset.name}") or 0
            partial = local_size(root, f"{CACHE}/archives/{asset.name}.partial") or 0
            cached += complete + partial
            compressed += max(0, asset.size - max(complete, partial))
        peak = max(peak, extra + raw + compressed)
        extra += sum(size - (current[path] or 0) for path, (size, _) in wanted.items())
        extra += compressed if keep_archives else -cached
    fs = os.fstatvfs(root)
    available = fs.f_bavail * fs.f_frsize
    # Reserve a small allowance for directory entries and filesystem metadata.
    reserve = 2 * 2**20 + sum(len(part_contents(a)) for a in parts.values()) * 4096
    if peak + reserve > available:
        raise FetchError(f"insufficient disk space: need about {peak + reserve:,} free bytes, "
                         f"have {available:,}")


def ensure_untracked(checkout, parts):
    if not (checkout / ".git").exists():
        return set()
    # Git is already required for a checkout. The index check protects tracked
    # sources even if a later checksum list or local receipt names one by accident.
    tracked = subprocess.check_output(["git", "--no-optional-locks", "-C", str(checkout),
                                      "ls-files", "-z"])
    paths = {os.fsdecode(path).lower() for path in tracked.split(b"\0") if path}
    for assets in parts.values():
        for path in part_contents(assets):
            if path.lower() in paths:
                raise FetchError(f"generated-source path is tracked in Git: {path}")
    return paths


def remove_cached(archives, assets):
    for asset in assets:
        for name in (asset.name, asset.name + ".partial"):
            try:
                os.unlink(name, dir_fd=archives)
            except FileNotFoundError:
                pass


def install_parts(root, base, parts, zstd, keep_archives, tracked):
    with directory(root, CACHE, create=True) as state, regular_file(
            state, "lock", "r+b", append=True) as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        with directory(state, "archives", create=True) as archives, directory(
                state, "staging", create=True) as staging:
            clear_staging(staging)
            free_space(root, state, parts, keep_archives)
            for part, assets in parts.items():
                wanted = part_contents(assets)
                previous = receipt(state, part)
                if any(path.lower() in tracked for path in previous):
                    raise FetchError(f"{part}: an old receipt names a tracked Git source")
                if previous == wanted and all(
                        content_at(root, path) == expected for path, expected in wanted.items()):
                    if keep_archives:
                        for asset in assets:
                            cached = content_at(archives, asset.name)
                            if cached is not None and cached != (asset.size, asset.digest):
                                download(archives, base, asset)
                    else:
                        remove_cached(archives, assets)
                    print(f"{part}: already installed and verified {len(wanted)} files")
                    continue
                free_space(root, state, {part: assets}, keep_archives, force=True)
                for asset in assets:
                    download(archives, base, asset)
                try:
                    for asset in assets:
                        unpack(archives, staging, asset, zstd)
                    install(root, state, staging, part, assets)
                finally:
                    clear_staging(staging)
                if not keep_archives:
                    remove_cached(archives, assets)
                print(f"{part}: installed and verified {len(wanted)} files")


def check_parts(root, parts):
    good = True
    for part, assets in parts.items():
        errors = 0
        wanted = set(part_contents(assets))
        for asset in assets:
            cached = content_at(root, f"{CACHE}/archives/{asset.name}")
            if cached is not None and cached != (asset.size, asset.digest):
                print(f"{part}: cached archive checksum differs: {asset.name}", file=sys.stderr)
                errors += 1
            for path, expected in part_contents([asset]).items():
                if content_at(root, path) != expected:
                    if errors < 12:
                        print(f"{part}: missing or changed: {path}", file=sys.stderr)
                    errors += 1
        try:
            with directory(root, CACHE) as state:
                for path in receipt(state, part).keys() - wanted:
                    if content_at(root, path) is not None:
                        print(f"{part}: superseded file still installed: {path}", file=sys.stderr)
                        errors += 1
        except FileNotFoundError:
            pass
        if errors:
            print(f"{part}: {errors} verification failures", file=sys.stderr)
            good = False
        else:
            print(f"{part}: verified all {len(wanted)} installed files")
    return good


def main(argv=None, *, root=ROOT):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify installed files offline")
    parser.add_argument("--part", action="append", help="select a part (can be repeated)")
    parser.add_argument("--statement", action="store_true", help="fetch just the final statement source part")
    parser.add_argument("--list-parts", action="store_true", help="list available parts without download")
    parser.add_argument("--keep-archives", action="store_true", help="keep verified archives after install")
    args = parser.parse_args(argv)
    try:
        # The default is the checkout containing this script. Resolve that chosen root once.
        fd = os.open(Path(root).resolve(strict=True), os.O_RDONLY | os.O_DIRECTORY)
        try:
            parent, _, name = MANIFEST.rpartition("/")
            try:
                with directory(fd, parent) as where, regular_file(where, name) as stream:
                    manifest = json.load(stream, object_pairs_hook=unique_keys)
                    base, parts = load_manifest(manifest)
            except FileNotFoundError as error:
                raise FetchError(f"missing {MANIFEST}; use a checkout with the release checksum list") from error
            if args.list_parts:
                for part, assets in parts.items():
                    print(f"{part}  {len(assets)} archives  {sum(a.size for a in assets):,} bytes")
                return 0
            selected = args.part or []
            if args.statement:
                selected.extend(manifest.get("statement_parts", ["statement"]))
            if selected:
                unknown = set(selected) - parts.keys()
                if unknown:
                    raise FetchError(f"unknown part {', '.join(sorted(unknown))}; "
                                     f"available: {', '.join(sorted(parts))}")
                parts = {part: parts[part] for part in dict.fromkeys(selected)}
            elif args.statement:
                print("The statement is included in the Git sources.")
                return 0
            if args.check:
                return 0 if check_parts(fd, parts) else 1
            zstd = shutil.which("zstd")
            if zstd is None:
                raise FetchError("install the zstd command to unpack the release")
            tracked = ensure_untracked(Path(root).resolve(), parts)
            install_parts(fd, base, parts, zstd, args.keep_archives, tracked)
        finally:
            os.close(fd)
    except (OSError, TypeError, KeyError, ValueError, AttributeError, FetchError, subprocess.SubprocessError,
            http.client.HTTPException, tarfile.TarError) as error:
        print(f"fetch_478: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
