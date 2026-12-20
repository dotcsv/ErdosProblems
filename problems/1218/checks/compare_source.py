"""Match the three declarations and the conditional targets to upstream text.

Pass a local formal-conjectures checkout at 1888ddd409b7063999cf825847611f92f786f481.
"""
import sys
from pathlib import Path

upstream = Path(sys.argv[1])
test = Path(__file__).with_name("Compare1218.lean").read_text(encoding="utf-8")
problem = "FormalConjectures/ErdosProblems/1218.lean"
pairs = [
    ("FormalConjecturesForMathlib/Combinatorics/SetTheory/PartitionRelation.lean",
     "def cardinalPartitionRel "),
    ("FormalConjecturesForMathlib/SetTheory/Cardinal/ContinuumHypothesis.lean",
     "def GCH : Prop "),
    (problem, "noncomputable def targets "),
    (problem, "    GCH → ¬ cardinalPartitionRel "),
]
for filename, start in pairs:
    source = (upstream / filename).read_text(encoding="utf-8")
    offset = source.index("\n" + start) + 1
    piece = source[offset:].split("\n\n", 1)[0]
    if start.startswith("    GCH"):
        piece = piece.split(" := by", 1)[0]
        expected = 2
    else:
        expected = 1
    if test.count(piece) != expected:
        raise SystemExit("Mismatch for " + start)
    print("Matched", start.strip(), "in", filename)
