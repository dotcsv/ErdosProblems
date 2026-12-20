"""Textual comparison against the four statements in the pinned Formal Conjectures checkout."""
from pathlib import Path
import re
source=Path('FormalConjectures/ErdosProblems/918.lean').read_text()
proof=Path('Erdos918.lean').read_text()
checker=Path('CheckVertex918.lean').read_text()
if not re.search(r'^public import FormalConjecturesForMathlib\.Combinatorics\.SimpleGraph\.Coloring\.Vertex$',proof,re.M):
    raise SystemExit('Missing import of the original Vertex module')
if re.search(r'\bdef (?:SimpleGraph\.)?chromaticCardinal\b',proof+checker):
    raise SystemExit('A local definition of chromaticCardinal was found')
if re.search(r'\b(?:sorry|admit|axiom)\b',proof+checker):
    raise SystemExit('Found an unproved statement in the solution or comparison file')
theorems=re.findall(r'^theorem (erdos_918(?:\.variants\.[a-z_0-9]+)?\.parts\.ii) :(.*?) := by\n  sorry',source,re.M|re.S)
if len(theorems)!=4:
    raise SystemExit(f'Expected four original statements, found {len(theorems)}')
for name,prop in theorems:
    signature='theorem '+name+' :'+prop
    if proof.count(signature+' := by')!=1 or checker.count(signature+' := Erdos918.'+name+'.{u}')!=1:
        raise SystemExit(f'Statement or proof binding differs for {name}')
    print('Exact signature',name,'at original line',source[:source.index(signature)].count(chr(10))+1)
print('No local chromaticCardinal definition. All four statements match.')
