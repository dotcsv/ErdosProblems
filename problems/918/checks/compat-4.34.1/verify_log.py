"""Check the axiom inventory and completion markers printed by check.sh."""
from pathlib import Path
import re
import sys


def verify(path):
    log = path.read_text(encoding='utf-8')
    for marker in ['DONE clean Vertex and proof replay', 'replaying CheckVertex918 with --fresh']:
        if marker not in log:
            raise SystemExit(f'Missing {marker!r} in {path}')
    if log.count('Compiling ') != 4 or re.search(r'\b(error|warning|sorryAx|admit)\b', log):
        raise SystemExit(f'Unexpected compiler output in {path}')
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", log)
    suffixes = [
        'parts.ii', 'variants.all_subgraphs.parts.ii',
        'variants.eq_aleph_0.parts.ii', 'variants.eq_aleph_0_all_subgraphs.parts.ii'
    ]
    expected = {ns + '.erdos_918.' + s for ns in ['Erdos918', 'FC918'] for s in suffixes}
    expected.update('Erdos918.' + name for name in ['result', 'direct', 'small_case', 'large_case'])
    expected.add('FC918.chromaticCardinal_unfold')
    if len(reports) != len(expected) or {name for name, _ in reports} != expected:
        raise SystemExit(f'Unexpected theorem inventory in {path}')
    for name, axioms in reports:
        if set(map(str.strip, axioms.split(','))) != {'propext', 'Classical.choice', 'Quot.sound'}:
            raise SystemExit(f'Unexpected axiom list for {name} in {path}')
    print(f'{path} matches all {len(expected)} axiom lists and the replay markers.')


if __name__ == '__main__':
    if len(sys.argv) < 2:
        raise SystemExit('Usage: python3 verify_log.py path-to-log ...')
    for arg in sys.argv[1:]:
        verify(Path(arg))
