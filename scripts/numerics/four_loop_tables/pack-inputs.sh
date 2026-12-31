#!/usr/bin/env bash
# Pack the four original inputs; usage: pack-inputs.sh ROWS ORDER Q TARGET OUTPUT_DIR
set -euo pipefail
if [ "$#" -ne 5 ]; then
    echo "usage: $0 ROWS ORDER Q TARGET OUTPUT_DIR" >&2
    exit 2
fi
mkdir -p "$5"
out=$(cd "$5" && pwd)
stage=$(mktemp -d "$out/stage.XXXXXX")
trap 'rm -rf "$stage"' EXIT
cp --reflink=auto "$1" "$stage/rows.bin"
cp --reflink=auto "$2" "$stage/sh.txt"
cp --reflink=auto "$3" "$stage/q.txt"
cp --reflink=auto "$4" "$stage/target.txt"
(cd "$stage" && sha256sum rows.bin sh.txt q.txt target.txt > SHA256SUMS)
tar -C "$stage" --owner=0 --group=0 --numeric-owner --mtime=@0 --mode=0644 -cf - rows.bin sh.txt q.txt target.txt SHA256SUMS | zstd -T1 -3 -o "$out/four-loop-table-inputs-1.tar.zst"
(cd "$out" && sha256sum four-loop-table-inputs-1.tar.zst > four-loop-table-inputs-1.tar.zst.sha256)
wc -c "$stage"/{rows.bin,sh.txt,q.txt,target.txt,SHA256SUMS} "$out"/four-loop-table-inputs-1.tar.zst*
