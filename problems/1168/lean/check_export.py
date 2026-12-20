"""Check which named theorems and axioms occur in the local Lean 4.37.1 export.

This is a bookkeeping check. A kernel must check the proof terms themselves.
Run python3 check_export.py following CHECK_KERNELS=1 ./verify.sh.
"""
import hashlib
import json
from pathlib import Path

base = Path(__file__).resolve().parent
path = base / ".lake/build/1168.ndjson"
expected = {
    "Erdos1168.erdos_1168_of_low_character",
    "Erdos1168.symmetric_witness",
    "Erdos1168.conditional_1168",
    "Erdos1168.cover_of_lowCharacter",
    "Erdos1168.dom_of_regular",
    "Erdos1168.covers_of_power",
    "Erdos1168.covers_of_irregular",
    "Erdos1168.power_of_smallDom",
    "Erdos1168.negative_of_cover",
    "Erdos1168.ground_power_of_smallDom",
    "Erdos1168.countable_patterns",
}
names = {0: ""}
theorems = set()
axioms = set()
digest = hashlib.sha256()
with path.open("rb") as src:
    for line in src:
        digest.update(line)
        data = json.loads(line)
        if 'in' in data:
            value = data.get('str', data.get('num'))
            parent = names[value['pre']]
            suffix = str(value.get('str', value.get('i')))
            names[data['in']] = (parent + '.' if parent else '') + suffix
        if 'axiom' in data:
            axioms.add(names[data['axiom']['name']])
        if 'thm' in data:
            theorems.add(names[data['thm']['name']])
        if b'"isUnsafe":true' in line:
            raise SystemExit('Unexpected unsafe declaration')
if axioms != {'propext', 'Quot.sound', 'Classical.choice'}:
    raise SystemExit('Unexpected axiom list ' + repr(axioms))
if expected - theorems:
    raise SystemExit('Missing theorems ' + repr(expected - theorems))
print('SHA256', digest.hexdigest())
print('Axioms', *sorted(axioms))
print('All requested theorems found')
print(*sorted(expected), sep='\n')
