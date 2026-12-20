"""Compare the four statements of Erdős 918(ii) with a fixed Formal Conjectures revision.

Use "lake build Solution", then "lake env python3 compare_fc.py" from the Lean project.
This comparison elaborates both sides under the project's version of Lean and Mathlib.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import urllib.request

REV = 'eba4bb653e77d345ced35adab1a25d20ca460701'
FILES = {
    'FormalConjectures/ErdosProblems/918.lean':
        'bb0eb2a9e1ebd6b84a961384d4d4169c5f5412a7bd747d268b416e3c68e53748',
    'FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean':
        '8359fad57eb96580a08bb35bf4fe83526b5d49bda8db727a067be5ee18055e28',
}
THEOREMS = [
    'erdos_918.parts.ii',
    'erdos_918.variants.all_subgraphs.parts.ii',
    'erdos_918.variants.eq_aleph_0.parts.ii',
    'erdos_918.variants.eq_aleph_0_all_subgraphs.parts.ii',
]
NAMES = ['Erdos918.' + n for n in THEOREMS]
AXIOMS = ['propext', 'Quot.sound', 'Classical.choice']
# The primitives requested by Lean 4.37.1's Lake/CLI/Check.lean.
TARGETS = ('Quot Quot.mk Quot.lift Quot.ind'.split() + NAMES + AXIOMS +
    ('Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble '
     'Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList '
     'Char.ofNat List eagerReduce Nat String String.mk Char optParam '
     'autoParam semiOutParam outParam').split())
KERNELS = {'Lean default', 'Lean paranoid', 'lean4lean', 'nanoda', 'con-ron', 'con-leche'}

def fetch(name):
    checkout = os.getenv('FC_SRC')
    if checkout:
        data = (Path(checkout) / name).read_bytes()
    else:
        url = 'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/' + REV + '/' + name
        with urllib.request.urlopen(url, timeout=60) as response:
            data = response.read()
    if hashlib.sha256(data).hexdigest() != FILES[name]:
        raise SystemExit('Unexpected upstream file: ' + name)
    return data.decode('utf-8')

def challenge():
    fc, vertex = [fetch(name) for name in FILES]
    start = 'noncomputable def chromaticCardinal.'
    definition = start + vertex.split(start, 1)[1].split('\n\n', 1)[0]
    source = '''module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.SetTheory.Cardinal.Aleph

@[expose] public section
namespace SimpleGraph
''' + definition + '''

end SimpleGraph

universe u
open scoped Cardinal Ordinal
namespace Erdos918

'''
    for name in THEOREMS:
        start = 'theorem ' + name + ' :'
        end = ' := by\n  sorry'
        source += start + fc.split(start, 1)[1].split(end, 1)[0] + end + '\n\n'
    return source + 'end Erdos918\n'

def main():
    version = subprocess.check_output(['lean', '--version'], text=True)
    if 'version 4.37.1,' not in version:
        raise SystemExit('Expected Lean 4.37.1')
    src = challenge()
    build = Path('.lake/build')
    build.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix='compare-fc-', dir=build.resolve()))
    print('Reports in', work.relative_to(Path.cwd()), flush=True)
    env = dict(os.environ)
    paths = [str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    env['LEAN_PATH'] = os.pathsep.join([str(work)] + paths)
    def run(args, **kwargs):
        return subprocess.run(args, cwd=work, env=env, **kwargs)
    cases = [
        ('Challenge', src, None),
        ('ChallengeNegative', src.replace('#W = ℵ_ ω', '#W = ℵ₁', 1), NAMES[0]),
        ('ChallengeDef', src.replace('Nonempty (G.Coloring C)',
            'Nonempty (G.Coloring C) ∨ True', 1), 'SimpleGraph.chromaticCardinal'),
    ]
    for mod, source, control in cases:
        (work/(mod+'.lean')).write_text(source, encoding='utf-8')
        with (work/(mod+'.compile.log')).open('wb') as log:
            run(['lean','-t0','-j2','-o',mod+'.olean',mod+'.lean'], check=True,
                stdout=log, stderr=subprocess.STDOUT)
    for mod in [case[0] for case in cases] + ['Solution']:
        export = work/(mod+'.ndjson')
        with export.open('wb') as output:
            run(['leanexport', mod, '--'] + TARGETS, check=True, stdout=output)
        print(mod, hashlib.sha256(export.read_bytes()).hexdigest(), flush=True)
    for mod, source, control in cases:
        config = dict(challenge_module=mod, solution_module='Solution', theorem_names=NAMES,
                      definition_names=[], permitted_axioms=AXIOMS)
        (work/(mod+'.json')).write_text(json.dumps(config), encoding='utf-8')
        args = ['lake','comparator','--json','--config='+mod+'.json',
                '--challenge-from-export='+mod+'.ndjson','--solution-from-export=Solution.ndjson']
        if not control:
            args.append('--paranoid')
        if os.getenv('TRUST_LOCAL_EXPORT') == '1':
            args.append('--inadvisably-no-sandbox')
        result = run(args, stdout=subprocess.PIPE)
        (work/(mod+'.report.json')).write_bytes(result.stdout)
        if not result.stdout:
            raise SystemExit('No comparator report received for ' + mod)
        report = json.loads(result.stdout)
        steps = report['report']
        check = steps['compare_statements']
        if control:
            ok = (result.returncode == 1 and report['judgement'] == 'failure' and
                  check['judgement'] == 'failure' and control in check['output']['str']['string'])
        else:
            kernels = steps['kernel_reports']
            ok = (result.returncode == 0 and report['judgement'] == 'accepted' and
                  check['judgement'] == 'success' and steps['check_axioms']['judgement'] == 'success'
                  and KERNELS <= set(kernels) and all(v['judgement']=='success' for v in kernels.values()))
        if not ok:
            raise SystemExit('Unexpected comparator result for ' + mod)
        print(mod, 'expected rejection of ' + control if control else 'accepted by six checkers')

if __name__ == '__main__':
    main()
