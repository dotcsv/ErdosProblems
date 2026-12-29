#!/usr/bin/env python3
"""Replay one or more #25 submissions in isolated module trees. Python 3.9+."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parent
REV = 'b19a33db3379b26e9dd8e640ee93c4f0548fca0a'
IDS = ('9sdnbe', '4g4rzh', '9kdyj4', 'agxd3y')
TOOLCHAIN = 'leanprover/lean4:v4.37.0'
REPORT = "'Sequence25.restricted' depends on axioms: [propext, Classical.choice, Quot.sound]"
IMPORTS = re.compile(r'^(?:(?:public|private|meta) )*import ([\w.]+)$', re.M)

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

def output(args, cwd, env):
    return sp.check_output(args, cwd=cwd, env=env, text=True).strip()

def replay(slug, base, env):
    work = Path(tempfile.mkdtemp(prefix=slug+'-', dir=base))
    for file in (ROOT/slug).rglob('*.lean'):
        rel = file.relative_to(ROOT/slug)
        if rel.parts[0].startswith('.'):
            continue
        target = work/rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(file, target)
    env = dict(env, LEAN_PATH=str(work)+os.pathsep+env['LEAN_PATH'])
    built = set()
    def compile_module(name):
        if name in built:
            return
        src = Path(name.replace('.', '/')+'.lean')
        for dep in IMPORTS.findall((work/src).read_text()):
            if dep.startswith('Erdos25') or dep == 'Solution':
                compile_module(dep)
        cmd = ['lean', '--trust=0', '-DrelaxedAutoImplicit=false', '-Dpp.unicode.fun=true']
        if name == 'Sequence':
            cmd.append('-DwarningAsError=true')
        if name != 'CheckAxioms':
            cmd.extend(['-o', str(src.with_suffix('.olean'))])
        print(slug, name, flush=True)
        with (work/(name+'.out')).open('w') as log:
            sp.run(cmd+[str(src)], env=env, cwd=work, stdout=log, stderr=sp.STDOUT, check=True)
        built.add(name)
    print('Output directory',work,flush=True)
    compile_module('CheckAxioms')
    compile_module('Sequence')
    actual = (work/'CheckAxioms.out').read_text()
    require(actual.split()==(ROOT/slug/'expected.txt').read_text().split(), 'Axiom report differs')
    require((work/'Sequence.out').read_text().split()==REPORT.split(), 'Unexpected bridge dependencies')
    names = [p.name for p in work.glob('Erdos25*') if p.is_dir()]
    sp.run(['leanchecker','-v','Solution','Sequence',*names],env=env,cwd=work,check=True)
    orig = (work/'Sequence.lean').read_text()
    require(orig.count('(x : ℤ) < seq_n i')==1, 'Target not located')
    (work/'BadSequence.lean').write_text(orig.replace('(x : ℤ) < seq_n i','(x : ℤ) ≤ seq_n i'))
    bad = sp.run(['lean','--trust=0','BadSequence.lean'],env=env,cwd=work,capture_output=True,text=True)
    require(bad.returncode!=0 and 'rewrite' in bad.stdout+bad.stderr and 'error:' in bad.stdout+bad.stderr,
            'Negative control did not fail as expected')
    print(slug,actual.count('depends on axioms:'),'reports, bridge checked, altered delay rejected',flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ids',nargs='*',help='Any subset of '+', '.join(IDS))
    parser.add_argument('--mathlib',type=Path,help='Existing prepared Mathlib Git checkout')
    args=parser.parse_args()
    ids=args.ids or IDS
    require(all(i in IDS for i in ids),'Unknown submission')
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        expected,name=line.split('  ',1)
        require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==expected,'Digest mismatch for '+name)
    cache=ROOT/'.cache'
    cache.mkdir(exist_ok=True)
    env=dict(os.environ,ELAN_TOOLCHAIN=TOOLCHAIN)
    env.pop('LEAN_PATH',None)
    version=output(['lean','--version'],ROOT,env)
    require('version 4.37.0,' in version,version)
    print(version,flush=True)
    lib=args.mathlib.resolve() if args.mathlib else cache/'mathlib'
    if not lib.exists() and not args.mathlib:
        sp.run(['git','clone','--depth','1','-b','v4.37.0',
                'https://github.com/leanprover-community/mathlib4.git',str(lib)],env=env,check=True)
    require(output(['git','rev-parse','HEAD'],lib,env)==REV,'Unexpected Mathlib revision')
    if not args.mathlib:
        imports={dep for slug in ids for file in (ROOT/slug).rglob('*.lean')
                 if not file.relative_to(ROOT/slug).parts[0].startswith('.')
                 for dep in IMPORTS.findall(file.read_text()) if dep.startswith('Mathlib')}
        sp.run(['lake','exe','cache','get',*sorted(imports)],cwd=lib,env=env,check=True)
    paths=output(['lake','env','printenv','LEAN_PATH'],lib,env).split(os.pathsep)
    env['LEAN_PATH']=os.pathsep.join(str((lib/x).resolve()) for x in paths)
    for slug in ids:
        replay(slug,cache,env)

if __name__=='__main__':
    main()
