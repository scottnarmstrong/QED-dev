#!/usr/bin/env python3
"""Check the separate seal of the three archived four-loop theorems.

The default check reads only repository sources and needs no archives. With
--proof, also run the Lean comparison and axiom check against a completed build.
The script has no command for changing or accepting the baseline.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from check_frozen_anchors import Guard, DECL, NAMESPACE, SECTION, END, LEXEME, COMMENT_MARK

ROOT = Path(__file__).resolve().parents[1]
CERT = "certificates/group-v-478"
MANIFEST = f"{CERT}/sealed-theorems.json"
MANIFEST_SHA256 = "ae3b19e3ac6daaf09771f21f226b9d040780bbcba751c94932ffd26bdddc3c3e"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NAMES = {
    "OtherFive": ("other-five-478", "FinalOtherFive",
                  "QED.FourLoop.GroupV.OtherFive.Assembly.FinalTheorem.otherFive_coefficient_near_478"),
    "GroupV": ("group-v-518", "FinalGroupV",
               "QED.FourLoop.GroupV.OtherFive.Assembly.FinalTheorem.groupV_coefficient_near_518"),
    "WholeSum": ("whole-sum-891", "WholeSumFinal",
                 "QED.GradedProof.Lande.electron_pauli_through_four_loops"),
}
HEX = re.compile(r"[0-9a-f]{64}")
# Lean headers allow nested comments, arbitrary whitespace, qualified names,
# and public/meta/all imports. Module documentation starts a command.
LETTERLIKE = r"\u2100-\u214f\U0001d49c-\U0001d59f"
PART = rf"(?:«[^»]*»|(?:[^\W\d]|[{LETTERLIKE}])[\w'!?{LETTERLIKE}\u2080-\u209c\u1d62-\u1d6a\u2c7c]*)"
MODULE_NAME = re.compile(rf"{PART}(?:\.{PART})*")
TOKEN = re.compile(rf"\s+|--[^\n]*|/-(?![!\-])|/[-][!\-]|[-]/|{MODULE_NAME.pattern}|.", re.S)
COMMENT = re.compile(r"/-|-/")


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def tokens(raw: bytes):
    source = raw.decode("utf-8-sig")
    offset = 0
    while match := TOKEN.match(source, offset):
        word = match[0]
        offset = match.end()
        if word == "/-":
            depth = 1
            while depth:
                mark = COMMENT.search(source, offset)
                require(mark is not None, "unterminated import-header comment")
                depth += 1 if mark[0] == "/-" else -1
                offset = mark.end()
        elif word.strip() and not word.startswith("--"):
            yield word


def project_imports(raw: bytes, *, closure: bool = True) -> set[str]:
    """Follow public, private and meta project imports in a module header."""
    words = iter(tokens(raw))
    word = next(words, None)
    if closure:
        require(word == "module", "statement closure contains a non-module source")
    if word == "module":
        word = next(words, None)
    if word == "prelude":
        word = next(words, None)
    paths = set()
    while word in ("public", "meta", "import"):
        if word == "public":
            word = next(words, None)
        if word == "meta":
            word = next(words, None)
        if word != "import":
            break
        name = next(words, "")
        if name == "all":
            name = next(words, "")
        require(MODULE_NAME.fullmatch(name) is not None, f"unsupported import name {name!r}")
        parts = [part.strip("«»") for part in re.findall(PART, name)]
        prefix = parts[0]
        if closure:
            require(prefix in {"QED", "Mathlib", "Lean", "Std"},
                    f"unrecognized statement dependency {name!r}")
        if prefix == "QED":
            # The repository's project module paths use simple ASCII components.
            require(all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", part) for part in parts),
                    f"unsupported project module name {name!r}")
            paths.add("/".join(parts) + ".lean")
        word = next(words, None)
        require(word != ".", f"unsupported import name beginning {name!r}")
    return paths


def hashed(read, path: str, sha: str) -> bytes:
    require(isinstance(sha, str) and HEX.fullmatch(sha) is not None,
            f"invalid SHA-256: {path}")
    data = read(path)
    require(hashlib.sha256(data).hexdigest() == sha, f"SHA-256 drift: {path}")
    return data


def without_comments(text: str) -> str:
    """Blank comments, preserving the other text (including quoted literals)."""
    out = []
    offset = 0
    while token := LEXEME.search(text, offset):
        start, end = token.span()
        out.append(text[offset:start])
        if token.lastgroup == "block":
            depth = 1
            while depth:
                mark = COMMENT_MARK.search(text, end)
                require(mark is not None, "unterminated comment")
                depth += 1 if mark[0] == "/-" else -1
                end = mark.end()
        if token.lastgroup in {"line", "block"}:
            out.append(" " + "\n" * text[start:end].count("\n"))
        else:
            out.append(text[start:end])
        offset = end
    out.append(text[offset:])
    return "".join(out)


def command_text(raw: str) -> str:
    """Keep code lines and their indentation; omit comment-only lines."""
    lines = []
    for line in without_comments(raw).splitlines():
        if not line.strip():
            continue
        indent = len(line) - len(line.lstrip(" \t"))
        body = line[indent:].rstrip()
        # An inline comment is whitespace. Preserve token adjacency, indentation
        # and literals while normalizing repeated spaces between tokens.
        pieces = []
        offset = 0
        for token in LEXEME.finditer(body):
            if token.lastgroup not in {"raw", "string", "char"} and not token[0].startswith("«"):
                continue
            pieces.append(re.sub(r"[ \t]+", " ", body[offset:token.start()]))
            pieces.append(token[0])
            offset = token.end()
        pieces.append(re.sub(r"[ \t]+", " ", body[offset:]))
        lines.append(line[:indent] + "".join(pieces))
    return "\n".join(lines)


def proof_local_prefixes(mask: str, starts: list[int]) -> set[int]:
    """An `open ... in` or `set_option ... in` belonging solely to a theorem."""
    prefixes = set()
    pending = []
    for i, (start, end) in enumerate(zip(starts, starts[1:])):
        newline = mask.find("\n", start, end)
        first = mask[start:end if newline < 0 else newline].rstrip()
        if re.match(r"^(?:open|set_option)\b", first) and first.endswith(" in"):
            pending.append(starts[i])
        elif re.fullmatch(r"@\[[^\n]*\]", first):
            continue
        else:
            match = DECL.match(first)
            if match and match[2] in {"theorem", "lemma", "example"}:
                prefixes.update(pending)
            pending = []
    return prefixes


def definition_commands(raw: bytes, wanted: set[str]) -> dict[str, dict]:
    """Locate explicit, column-zero Lean declarations in their lexical scopes.

    The listed declarations all use this layout. Other commands use Lean's
    ordinary indentation convention. This is a source check, not elaboration.
    """
    source = raw.decode("utf-8")
    mask = Guard.code_mask(source)
    starts = [m.start() for m in re.finditer(r"(?m)^\S", mask)]
    starts.append(len(source))
    proof_prefixes = proof_local_prefixes(mask, starts)
    scopes = [([], [])]  # namespace components, active context commands
    ambient = []
    result = {}
    pending_attributes = []
    for start, end in zip(starts, starts[1:]):
        if start in proof_prefixes:
            continue
        code = mask[start:end].rstrip()
        if not code:
            continue
        first = code.splitlines()[0]
        full = command_text(source[start:end])
        if re.fullmatch(r"@\[[^\n]*\]", first):
            pending_attributes.append(full)
            continue
        if pending_attributes:
            full = "\n".join(pending_attributes + [full])
            pending_attributes = []
        if match := NAMESPACE.match(first):
            scopes.append((match[1].split("."), [full]))
            continue
        if SECTION.match(first):
            scopes.append(([], [full]))
            continue
        if END.fullmatch(first):
            require(len(scopes) > 1, "unmatched Lean end in declaration source")
            scopes.pop()
            continue
        # These commands may change name resolution, parsing or instance
        # synthesis, including when they precede the selected declaration.
        if re.match(r"^(?:module|prelude|open|variable|universe|include|omit)\b", first):
            scopes[-1][1].append(full)
            continue
        if re.match(r"^(?:attribute|set_option|export|local|scoped|notation|infix[lr]?|prefix|postfix|syntax|macro|elab)\b", first):
            ambient.append(full)
        match = DECL.match(first)
        if match is None:
            continue
        _, kind, name = match.groups()
        if kind in {"axiom", "constant"}:
            raise ValueError("axiom or constant in a sealed declaration source")
        if kind == "instance":
            ambient.append(full)
        if not name:
            continue
        namespace = ".".join(part for components, _ in scopes for part in components)
        name = name.removeprefix("_root_.") if name.startswith("_root_.") else ".".join(
            part for part in (namespace, name) if part)
        if name not in wanted:
            continue
        require(name not in result, f"duplicate declaration: {name}")
        require(kind in {"def", "abbrev", "structure", "class", "inductive", "instance", "opaque"},
                f"wrong declaration kind: {name}")
        context = [line for _, commands in scopes for line in commands]
        result[name] = {"text": full, "context": context, "ambient": list(ambient)}
    require(set(result) == wanted, f"missing declarations: {sorted(wanted - set(result))}")
    # Count explicit names even when an attacker uses a different indentation.
    # The full compiled check independently tests module origins.
    declarations = Guard(ROOT).declarations(source)
    for name in wanted:
        require(sum(row[3] == name for row in declarations) == 1,
                f"declaration missing or repeated: {name}")
    return result


def declaration_digest(record: dict) -> str:
    encoded = json.dumps(record, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(encoded.encode()).hexdigest()


def definition_list(read, manifest: dict) -> dict:
    closure = manifest["definition_closure"]
    require(closure["kind"] == "transitive-project-elaborated-definitions" and
            closure["path"] == f"{CERT}/definitions.json", "bad closure descriptor")
    data = json.loads(hashed(read, closure["path"], closure["sha256"]))
    rows = data["declarations"]
    require(len(rows) == closure["declarations"] == len({r["name"] for r in rows}),
            "bad declaration count")
    expected = {r["name"] for r in data["reached"]}
    reference = data["standalone_normalized_hash_baseline"]
    require(set(reference) == expected and all(
        HEX.fullmatch(pair["type"]) and (pair["value"] == "-" or HEX.fullmatch(pair["value"]))
        for pair in reference.values()), "invalid independent expression baseline")
    return data


def check_definitions(read, manifest: dict) -> int:
    data = definition_list(read, manifest)
    frozen = json.loads(read("QED/Frozen/manifest.json"))
    anchors = {a["id"]: a for a in frozen["anchors"]}
    by_path = defaultdict(dict)
    checked_frozen = set()
    for row in data["declarations"]:
        path = row["path"]
        require(path.startswith("QED/") and path.endswith(".lean") and
                ".." not in Path(path).parts, f"bad declaration path: {path}")
        if "frozen_id" in row:
            anchor = anchors[row["frozen_id"]]
            require(anchor["path"] == path and anchor["export"] == row["name"] and
                    anchor["state"] == "SEALED" and anchor["kind"] == "definition",
                    f"wrong frozen anchor reference: {row['name']}")
            require(declaration_digest(anchor) == row["anchor_sha256"],
                    f"frozen anchor drift: {row['name']}")
            hashed(read, path, anchor["full_file_sha256"])
            checked_frozen.add(row["frozen_id"])
        else:
            require(not path.startswith("QED/Frozen/"), f"missing frozen reference: {path}")
            by_path[path][row["name"]] = row["sha256"]
    require(len(checked_frozen) == manifest["definition_closure"]["frozen"],
            "bad frozen declaration count")
    for path, expected in by_path.items():
        found = definition_commands(read(path), set(expected))
        for name, sha in expected.items():
            require(declaration_digest(found[name]) == sha, f"declaration text or context drift: {name}")
    return len(data["declarations"])


def check_sources(read, installed, expected_manifest_sha256: str = MANIFEST_SHA256) -> int:
    """Validate bytes and scoped declaration text using independent file readers."""
    manifest = json.loads(hashed(read, MANIFEST, expected_manifest_sha256))
    require(manifest["schema_version"] == 2, "unknown seal schema")
    pins = manifest["pinned_files"]
    require(set(pins) == {"lean-toolchain", "lake-manifest.json", "lakefile.lean",
                         f"{CERT}/manifest.json", f"{CERT}/theorems/SHA256SUMS",
                         f"{CERT}/CheckSealed.lean", f"{CERT}/CheckDefinitions.lean",
                         "scripts/check_frozen_anchors.py"},
            "missing or unexpected seal pins")
    for path, value in pins.items():
        hashed(read, path, value)
    count = check_definitions(read, manifest)

    anchors = manifest["anchors"]
    require(len(anchors) == len(NAMES), "expected three sealed theorems")
    by_id = {anchor["id"]: anchor for anchor in anchors}
    require(set(by_id) == {spec[0] for spec in NAMES.values()}, "wrong sealed theorem IDs")
    for name, (identifier, proof, export) in NAMES.items():
        anchor = by_id[identifier]
        statement = f"{CERT}/statements/{name}.lean"
        transcript = f"{CERT}/theorems/{proof}.lean"
        archived = f"QED/Build478/{proof}.lean"
        require(anchor["export"] == export and anchor["statement_export"] == f"QED.Certificate478.{name}"
                and anchor["statement_path"] == statement and anchor["theorem_path"] == transcript
                and anchor["archive_path"] == archived, f"wrong declaration or path: {identifier}")
        require(len(anchor["axioms"]) == len(AXIOMS) and set(anchor["axioms"]) == AXIOMS,
                f"wrong axiom baseline: {identifier}")
        approval = anchor["author_approval"]
        require(approval["approved_by"] == "the author" and
                approval["approved_at"] == "2026-12-29" and
                approval["approval_time"] == ("15:32" if name == "WholeSum" else "15:08"),
                f"wrong approval metadata: {identifier}")
        hashed(read, statement, anchor["statement_sha256"])
        hashed(read, transcript, anchor["theorem_sha256"])
        if installed(archived):
            hashed(read, archived, anchor["theorem_sha256"])

    return count


def check_installed_file(path: str, size: int, expected: str, *, required: bool) -> bool:
    """Stream even the very large released data files; reject linked paths."""
    file = ROOT / path
    try:
        file.lstat()
    except FileNotFoundError:
        require(not required, f"missing archived file: {path}")
        return False
    require(file.resolve() == file and file.is_file(), f"nonregular or linked archived file: {path}")
    require(file.stat().st_size == size, f"archived size drift: {path}")
    with file.open("rb") as stream:
        digest = hashlib.sha256()
        for block in iter(lambda: stream.read(1 << 20), b""):
            digest.update(block)
    require(digest.hexdigest() == expected, f"archived SHA-256 drift: {path}")
    return True


# Inspect changes to the import context without freezing the files in that
# context. The approved Git tree is used only to identify what changed. Ordinary
# comments, unrelated definitions and independent theorems do not affect these
# records. This is a lexical check; only elaboration can settle all cases.
CONTEXT_COMMAND = re.compile(
    r"^(?:@\[[^\n]*\]\s*)?(?:(?:public|private|protected|noncomputable|unsafe|local|scoped|meta)\s+)*"
    r"(?:instance|notation|infix[lr]?|prefix|postfix|syntax|macro(?:_rules)?|elab(?:_rules)?|"
    r"attribute|export|initialize|builtin_initialize|run_meta|set_option)\b"
)


def git_object_ids(revision: str) -> dict[str, str]:
    require(re.fullmatch(r"[0-9a-f]{40}", revision) is not None, "invalid approved source revision")
    listing = subprocess.check_output(["git", "--no-replace-objects", "ls-tree", "-r", "-z", revision, "--", "QED"], cwd=ROOT)
    objects = {}
    for row in listing.split(b"\0"):
        if row:
            metadata, name = row.split(b"\t", 1)
            _, kind, oid = metadata.split()
            if kind == b"blob" and name.endswith(b".lean"):
                objects[name.decode()] = oid.decode()
    require(objects, "approved source revision missing its QED tree")
    return objects


def blob_id(raw: bytes) -> str:
    digest = hashlib.sha1()
    digest.update(f"blob {len(raw)}\0".encode())
    digest.update(raw)
    return digest.hexdigest()


def import_closure(roots: set[str], imports) -> set[str]:
    reached = set()
    todo = list(roots)
    while todo:
        path = todo.pop()
        if path not in reached:
            reached.add(path)
            todo.extend(imports(path) - reached)
    return reached


def possible_shadow_names(read, definitions: dict) -> tuple[set[str], set[str]]:
    # The written identifiers and known reached names can be resolved relative to
    # any enclosing namespace. Check such newly added/changed declarations even
    # when their full names differ from the sealed export.
    namespaces = set()
    names = set()
    ordinary = defaultdict(set)
    for row in definitions["declarations"]:
        parts = row["name"].split(".")
        namespaces.update(".".join(parts[:i]) for i in range(1, len(parts)))
        if "frozen_id" in row:
            text = Guard.code_mask(read(row["path"]).decode())
            names.update(m[0] for m in MODULE_NAME.finditer(text))
        else:
            ordinary[row["path"]].add(row["name"])
    for path, wanted in ordinary.items():
        for record in definition_commands(read(path), wanted).values():
            names.update(m[0] for m in MODULE_NAME.finditer(Guard.code_mask(record["text"])))
    for name in NAMES:
        text = Guard.code_mask(read(f"{CERT}/statements/{name}.lean").decode())
        names.update(m[0] for m in MODULE_NAME.finditer(text))
    namespaces.add("QED.Certificate478")
    for row in definitions["reached"]:
        parts = row["name"].split(".")
        names.update(".".join(parts[i:]) for i in range(len(parts)))
    return namespaces, names


def context_records(raw: bytes, namespaces: set[str], names: set[str]) -> list:
    source = raw.decode("utf-8")
    mask = Guard.code_mask(source)
    starts = [m.start() for m in re.finditer(r"(?m)^\S", mask)] + [len(source)]
    proof_prefixes = proof_local_prefixes(mask, starts)
    scopes = [([], [])]
    records = []
    attributes = []
    for start, stop in zip(starts, starts[1:]):
        if start in proof_prefixes:
            continue
        code = mask[start:stop].rstrip()
        if not code:
            continue
        first = code.splitlines()[0]
        full = command_text(source[start:stop])
        if match := NAMESPACE.match(first):
            scopes.append((match[1].split("."), [full]))
        elif SECTION.match(first):
            scopes.append(([], [full]))
        elif END.fullmatch(first):
            if len(scopes) > 1:
                scopes.pop()
        elif re.match(r"^(?:open|variable|universe|include|omit)\b", first):
            scopes[-1][1].append(full)
        elif re.fullmatch(r"@\[[^\n]*\]", first):
            attributes.append(full)
            continue
        else:
            namespace = ".".join(part for components, _ in scopes for part in components)
            context = [line for _, commands in scopes for line in commands]
            match = DECL.match(first)
            # A proof declaration is free to change. A definition marked as an
            # instance, a macro, syntax or attribute command can alter elaboration.
            instance_attribute = any(re.search(r"\binstance\b", a) for a in attributes + [first])
            if CONTEXT_COMMAND.match(first) or (match and match[2] not in {"theorem", "lemma", "example"} and instance_attribute):
                records.append((namespace, context, attributes + [full]))
            elif match and match[2] in {"def", "abbrev", "structure", "class", "inductive", "opaque", "axiom", "constant"} and match[3]:
                name = match[3]
                qualified = name.removeprefix("_root_.") if name.startswith("_root_.") else ".".join(filter(None, (namespace, name)))
                parts = qualified.split(".")
                if any(".".join(parts[:i]) in namespaces and ".".join(parts[i:]) in names
                       for i in range(1, len(parts))):
                    records.append((qualified, context, attributes + [full]))
        attributes = []
    return records


def check_import_context(read, manifest: dict, definitions: dict, graph: dict[str, set[str]],
                         original: dict[str, str], changed: set[str], *, complete: bool) -> None:
    roots = set().union(*(project_imports(read(f"{CERT}/statements/{name}.lean")) for name in NAMES))
    current = import_closure(roots, lambda path: graph.get(path, set()))

    def old_read(path):
        oid = original.get(path)
        return subprocess.check_output(["git", "--no-replace-objects", "cat-file", "blob", oid], cwd=ROOT) if oid else b""

    def old_imports(path):
        if path in graph and path not in changed:
            return graph[path]
        return project_imports(old_read(path), closure=False)

    previous = import_closure(roots, old_imports)
    suspects = (current & changed) | (current - previous)
    if not suspects:
        return
    namespaces, names = possible_shadow_names(read, definitions)
    drift = []
    for path in sorted(suspects):
        before = context_records(old_read(path), namespaces, names) if path in previous else []
        after = context_records(read(path), namespaces, names)
        if before != after:
            drift.append(path)
    if drift:
        message = "potential elaboration-context drift: " + ", ".join(drift)
        # A verified semantic comparison may establish that a changed context
        # is harmless, without adding a new source pin or blocking such edits.
        require(complete, message + "; run --proof with a verified build")
        print(message + "; checking compiled expressions")


def check_release_and_border(read, *, complete: bool) -> None:
    """Verify every installed release member, and keep the Git sources archive-free."""
    release = json.loads(read(f"{CERT}/manifest.json"))
    tracked = subprocess.check_output(["git", "ls-files", "-z", "QED.lean", "QED"], cwd=ROOT)
    tracked_paths = set(tracked.decode().split("\0"))
    git = {name for name in tracked_paths if name.endswith(".lean")}
    installed = 0
    archive_paths = {}
    for part, assets in release["parts"].items():
        receipt = ROOT / ".qed-478" / f"{part}.json"
        required = complete or receipt.exists() or receipt.is_symlink()
        for asset in assets:
            check_installed_file(f".qed-478/archives/{asset['name']}", asset["bytes"],
                                 asset["sha256"], required=False)
            for item in asset["files"]:
                for path in (item["path"], *item.get("aliases", [])):
                    require(path not in tracked_paths, f"path is both tracked and archived: {path}")
                    archive_paths[path] = item["sha256"]
                    installed += check_installed_file(path, item["bytes"], item["sha256"], required=required)
    # Each pinned final transcript must also be an entry of this release.
    for row in json.loads(read(MANIFEST))["anchors"]:
        require(archive_paths.get(row["archive_path"]) == row["theorem_sha256"],
                f"archived theorem checksum differs: {row['archive_path']}")
    # Reuse the lexical frozen-name rule for the exports and the selected
    # non-frozen declaration names. Their owning files are checked separately.
    seal = json.loads(read(MANIFEST))
    defs = definition_list(read, seal)
    original = git_object_ids(seal["source_revision"])
    changed = set()
    graph = {}
    owners = {r["name"]: r["path"] for r in defs["declarations"] if "frozen_id" not in r}
    owners.update({spec[2]: "" for spec in NAMES.values()})
    owners.update({f"QED.Certificate478.{name}": "" for name in NAMES})
    groups = defaultdict(list)
    for name, owner in owners.items():
        parts = [p.encode() for p in name.split(".")]
        groups[parts[1]].append((name, owner, parts[2:]))
    for path in sorted(git):
        raw = read(path)
        graph[path] = project_imports(raw, closure=False)
        if path != "QED.lean" and blob_id(raw) != original.get(path):
            changed.add(path)
        for dependency in graph[path]:
            require(dependency in git, f"{path} imports {dependency}, which is not in Git")
        candidates = {name for prefix, group in groups.items() if prefix in raw
                      for name, owner, parts in group if owner != path and all(part in raw for part in parts)}
        if candidates:
            declared = Guard.names_declared(Guard.code_mask(raw.decode("utf-8")))
            require(not candidates & declared, f"sealed name redeclared in {path}: {sorted(candidates & declared)}")
    check_import_context(read, seal, defs, graph, original, changed, complete=complete)
    print(f"RELEASE CHECK OK: {installed} of {len(archive_paths)} listed source/data files installed and verified")


def check_package_sources(read, *, complete: bool) -> None:
    """The lock file pins revisions; verify available package worktrees too."""
    manifest = json.loads(read("lake-manifest.json"))
    for package in manifest["packages"]:
        folder = ROOT / manifest["packagesDir"] / package["name"]
        if not folder.exists() and not folder.is_symlink():
            require(not complete, f"missing package: {package['name']}")
            continue
        git = ["git", "--no-optional-locks", "-C", str(folder)]
        top = subprocess.check_output([*git, "rev-parse", "--show-toplevel"], text=True).strip()
        require(Path(top).resolve() == folder.resolve(), f"not a package checkout: {folder}")
        revision = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
        require(revision == package["rev"], f"installed package revision drift: {package['name']}")
        status = subprocess.check_output([*git, "status", "--porcelain=v1", "--untracked-files=normal"])
        require(not status, f"dirty package checkout: {package['name']}")


def check_proofs() -> None:
    """Use Lake's existing build; compile only the four certificate files."""
    # Lake adds the workspace paths to inherited paths. Start with the pinned
    # workspace alone instead of allowing an external Lean module overlay.
    env = os.environ.copy()
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN", "LAKE_HOME"):
        env.pop(name, None)
    version = subprocess.check_output(["lake", "env", "lean", "--version"],
                                      cwd=ROOT, env=env, text=True)
    expected_version = (ROOT / "lean-toolchain").read_text().strip().rsplit(":", 1)[-1].removeprefix("v")
    require(re.search(rf"\bversion {re.escape(expected_version)}(?:,|\s|\))", version) is not None,
            f"unexpected Lean executable: {version.strip()}")
    with tempfile.TemporaryDirectory(prefix="sealed478-") as temp:
        output = Path(temp)
        for name in NAMES:
            relative = Path(CERT) / "statements" / f"{name}.lean"
            target = output / relative.with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["lake", "env", "lean", "-DautoImplicit=false",
                            "-DrelaxedAutoImplicit=false", f"--root={ROOT}", "-o", str(target),
                            str(ROOT / relative)], cwd=ROOT, env=env, check=True)
        # Compile the definition walk and original theorem comparison against
        # the same isolated statement modules and the existing full build.
        runner = ["lake", "env", "bash", "-c",
                  'export LEAN_PATH="$1:${LEAN_PATH:-}"; shift; exec lean "$@"',
                  "sealed478", str(output), "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                  f"--root={ROOT}"]
        reached = subprocess.check_output(
            [*runner, str(ROOT / CERT / "CheckDefinitions.lean")],
            cwd=ROOT, env=env, text=True)
        data = json.loads((ROOT / CERT / "definitions.json").read_bytes())
        check_reached(reached, data)
        subprocess.run([*runner, str(ROOT / CERT / "CheckSealed.lean")],
                       cwd=ROOT, env=env, check=True)


def check_reached(output: str, baseline: dict, *, standalone: bool = False) -> None:
    actual = {}
    for line in output.splitlines():
        if not line.startswith("REACHED "):
            continue
        row = json.loads(line.removeprefix("REACHED "))
        if row["kind"] == "proof":
            continue
        name = row["name"]
        require(name not in actual, f"duplicate reached constant: {name}")
        require(row["kind"] != "AXIOM", f"unexpected reached axiom: {name}")
        actual[name] = row
    expected = {r["name"]: r for r in baseline["reached"]}
    reference = baseline["standalone_normalized_hash_baseline"]
    require(set(reference) == set(expected), "incomplete independent expression baseline")
    require(set(actual) == set(expected),
            f"definition reach differs: missing {sorted(set(expected)-set(actual))}, "
            f"extra {sorted(set(actual)-set(expected))}")
    for name, row in sorted(actual.items()):
        spec = expected[name]
        require(row["kind"] == spec["kind"], f"constant kind drift: {name}")
        origin = "Definitions" if standalone else spec["module"]
        require(row["module"] == origin, f"constant origin drift: {name}: {row['module']}")
        type_hash = hashlib.sha256(row["type"].encode()).hexdigest()
        value_hash = ("-" if row["value"] is None else
                      hashlib.sha256(row["value"].encode()).hexdigest())
        print(f"REACHED {name} {type_hash} {value_hash}")
        if baseline["hash_baseline"] is not None and not standalone:
            pinned = baseline["hash_baseline"][name]
            require(pinned == {"type": type_hash, "value": value_hash},
                    f"elaborated declaration drift: {name}")
        else:
            normalized_type = hashlib.sha256(row["normalized_type"].encode()).hexdigest()
            normalized_value = ("-" if row["normalized_value"] is None else
                                hashlib.sha256(row["normalized_value"].encode()).hexdigest())
            require(reference[name] == {"type": normalized_type, "value": normalized_value},
                    f"expression differs from independent reference: {name}")
    print(f"DEFINITION REACH OK: {len(actual)} constants (names, kinds, modules and expressions)")
    if baseline["hash_baseline"] is None:
        print("Normalized expressions match the independent reference. Full-build expression hashes have not been recorded.")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expected-manifest-sha256", default=MANIFEST_SHA256,
                        help="manifest SHA-256 retained independently at approval")
    parser.add_argument("--proof", action="store_true", help="also check compiled archived proofs")
    args = parser.parse_args()
    try:
        def read(path: str) -> bytes:
            file = ROOT / path
            require(file.resolve() == file and file.is_file(), f"missing or linked file: {path}")
            return file.read_bytes()

        count = check_sources(read, lambda path: (ROOT / path).exists() or (ROOT / path).is_symlink(),
                              args.expected_manifest_sha256)
        check_release_and_border(read, complete=args.proof)
        check_package_sources(read, complete=args.proof)
        print(f"SEALED 478 SOURCE CHECK OK: 3 statements, {count} project declarations; proof check separate")
        if args.proof:
            check_proofs()
            print("SEALED 478 PROOF CHECK OK")
        return 0
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as exc:
        print(f"SEALED 478 CHECK FAILED: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
