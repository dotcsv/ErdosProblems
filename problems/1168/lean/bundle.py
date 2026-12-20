"""Reconstruct the single-file proof from the module sources.

Usage: python3 bundle.py > Erdos1168.lean
No external packages or network access required.
"""
from pathlib import Path

base = Path(__file__).resolve().parent
seen = set()
imports = set()
parts = []


def visit(name):
    if name in seen:
        return
    seen.add(name)
    lines = (base / (name + ".lean")).read_text(encoding="utf-8").splitlines()
    body, depth = [], 0
    for line in lines:
        if line == "module":
            continue
        if line.startswith("public import "):
            dependency = line.split()[2]
            if dependency.startswith("Mathlib."):
                imports.add(dependency)
            else:
                visit(dependency)
            continue
        if line in {"public section", "@[expose] public section", "noncomputable section"}:
            depth += 1
        body.append(line)
    parts.append("-- " + name + ".lean\n" + "\n".join(body).strip() + "\n" + "\n".join(["end"] * depth))


visit("Audit1168")
print("""/-
Erdős problem 1168, conditional theorem. DotCSV project.
Developed with OpenAI Codex. Lean 4.37.1 and Mathlib v4.37.1.
Run 'lake env lean --trust=0 -DwarningAsError=true Erdos1168.lean'.
The predicate CardinalCountableColorRamsey is from Formal Conjectures,
Copyright 2026 The Formal Conjectures Authors. Apache License 2.0.
https://github.com/google-deepmind/formal-conjectures/tree/e93ae72c224b7bcab07254724846a14fb5a1ee9e
https://www.apache.org/licenses/LICENSE-2.0
Generated from the companion modules by lean/bundle.py.
-/
module
""")
print("\n".join("public import " + dep for dep in sorted(imports)))
print()
print("\n\n".join(parts))
