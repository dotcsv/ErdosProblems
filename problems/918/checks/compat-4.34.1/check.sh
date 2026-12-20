#!/bin/sh
# Run from the pinned Formal Conjectures checkout under lake env.
set -eu
verify_sha256() {
  python3 - "$1" "$2" <<'PY'
import hashlib,sys
from pathlib import Path
path=Path(sys.argv[1])
digest=hashlib.sha256(path.read_bytes()).hexdigest()
if digest!=sys.argv[2]:
    raise SystemExit(f"Unexpected SHA-256 for {path} ({digest})")
print(digest,path)
PY
}
base=FormalConjecturesForMathlib/Combinatorics/SimpleGraph
verify_sha256 lean-toolchain d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b
verify_sha256 lake-manifest.json 10d39659a7f19aa47b943cea514371bbd5722c87777579f01bd8a05e331ea626
verify_sha256 FormalConjectures/ErdosProblems/918.lean bb0eb2a9e1ebd6b84a961384d4d4169c5f5412a7bd747d268b416e3c68e53748
verify_sha256 "$base/Clique.lean" fb8ad946714cd35fc818cbec09acca93eb3592147c5857c284985f6220e9902c
verify_sha256 "$base/Coloring/Vertex.lean" 8359fad57eb96580a08bb35bf4fe83526b5d49bda8db727a067be5ee18055e28
verify_sha256 Erdos918.lean d52b23f354dd373a00b441e5c1e933424c7dd690b03eb993f2ab0afae8272437
verify_sha256 CheckVertex918.lean df1bfa1820850f15b77bdc94327daf50d342894d32d0c7e6b250661a35caa740
lean --version
lean --version | grep -q 'version 4\.34\.1,'
mkdir -p .lake/build
out=$(mktemp -d "$PWD/.lake/build/check918.XXXXXX")
mkdir -p "$out/$base/Coloring"
export LEAN_PATH="$out:$LEAN_PATH"
for mod in "$base/Clique" "$base/Coloring/Vertex" Erdos918 CheckVertex918; do
  echo "Compiling $mod.lean"
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.unicode.fun=true -o "$out/$mod.olean" "$mod.lean"
done
echo 'leanchecker --fresh -v CheckVertex918'
leanchecker --fresh -v CheckVertex918
echo 'DONE clean Vertex and proof replay'
