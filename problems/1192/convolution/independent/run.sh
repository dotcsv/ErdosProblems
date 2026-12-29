#!/bin/sh
# From this article directory, sh independent/run.sh
set -eu
d="$PWD/.cache/order-check"
src="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$d"
export TMPDIR="$d" HOME="$d" CLANG_MODULE_CACHE_PATH="$d/clang" XDG_CACHE_HOME="$d"
cc -std=c99 -O3 -fsanitize=undefined -fno-sanitize-recover=all "$src/direct.c" -o "$d/direct"
"$d/direct" > "$d/direct.txt"
cmp "$src/direct.txt" "$d/direct.txt"
tail -1 "$d/direct.txt"
python3 -B "$src/planes.py" > "$d/planes.txt"
cmp "$src/planes.txt" "$d/planes.txt"
cat "$d/planes.txt"
