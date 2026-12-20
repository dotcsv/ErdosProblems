"""Emit a Lean equality test from the two upstream sources, without importing proofs.

Usage: python3 compare_fc.py PartitionRelation.lean 1168.lean > Compare1168.lean
Both files must come from the pinned Formal Conjectures revision.
"""
import hashlib
from pathlib import Path
import sys

def checked_source(path, expected):
    data = Path(path).read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise SystemExit("Unexpected revision of " + str(path))
    return data.decode("utf-8").splitlines()

spec = checked_source(sys.argv[1], "5ae530d41bfc2cd753d94b2be58e0914992e0b909884422bcfb8cd5793c5dc06")
problem = checked_source(sys.argv[2], "fcd36954597edd8acf1e46980dc4e38a24e31b2ae7f999677e49c874301cbc40")
formula = problem[45].split(" : ", 1)[1].split(" := by", 1)[0]
print("\n".join(spec[:15]))
print("""-- Extracted from Formal Conjectures revision e93ae72c224b7bcab07254724846a14fb5a1ee9e.
-- Only the predicate and conclusion are used, under the additional hypothesis.
import Criterion1168
open Cardinal Ordinal
open scoped Cardinal Ordinal
namespace External
universe u
""")
print("\n".join(spec[102:112]))
print("""
example (k : Cardinal.{u}) :
    CardinalCountableColorRamsey k = _root_.CardinalCountableColorRamsey k := rfl
""")
print("theorem comparison (h : Erdos1168.LowCharacter) : " + formula + " :=")
print("  Erdos1168.conditional_1168 h")
print("#print axioms comparison\nend External")
