"""Check which named theorems and axioms occur in the local Lean 4.37.1 export.

This is a bookkeeping check. A kernel must check the proof terms themselves.
Run python3 check_export.py following CHECK_KERNELS=1 ./verify.sh.
"""
import hashlib
import json
from pathlib import Path

base = Path(__file__).resolve().parent
path = base / ".lake/build/918.ndjson"
expected = {
    "Erdos918.erdos_918.parts.ii",
    "Erdos918.erdos_918.variants.all_subgraphs.parts.ii",
    "Erdos918.result",
    "Erdos918.direct",
    "Erdos918.small_case",
    "Erdos918.large_case",
    "Erdos918.erdos_918.variants.eq_aleph_0.parts.ii",
    "Erdos918.erdos_918.variants.eq_aleph_0_all_subgraphs.parts.ii",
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
