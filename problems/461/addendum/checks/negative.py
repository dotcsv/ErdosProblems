"""Negative controls for Hyperbola.lean. Run with lake env python3 -B checks/negative.py."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

folder = Path(__file__).resolve().parents[1]
src = (folder / 'Hyperbola.lean').read_text(encoding='utf-8')
cases = [
    ('Strict', '(products q d).card ≤ q * q.divisors.card',
               '(products q d).card < q * q.divisors.card'),
    ('MissingUnit', '(ha : (q : ℤ).gcd a = 1) :\n    zeroCount',
                    '(ha : (q : ℤ).gcd a ≥ 1) :\n    zeroCount'),
    ('WrongDiscriminant', ':= (j-l)*(j+l+2*b)', ':= (j-l)*(j+l+b)'),
]

# The first false claim fails modulo 1. In the second one take
# q=101 and a=b=j=l=0, so that every pair of units qualifies.
assert sum(x*y % 1 == 0 for x in range(1) for y in range(1)) == 1
assert 100**2 > 2*101*sum(404 % i == 0 for i in range(1,405))
a,b,j,l,u,v = 1,1,1,0,0,0
X,Y = 2*a*(u-v)+j-l, 2*a*(u+v)+2*b+j+l
E = a*(u*u-v*v)+(b+j)*u-(b+l)*v
assert X*Y-(j-l)*(j+l+b) != 4*a*E

def check(name):
    return subprocess.run(['lean','--trust=0','-DwarningAsError=true',str(name)],
                          cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          encoding='utf-8')

base = check('Hyperbola.lean')
if base.returncode:
    raise RuntimeError(base.stdout)
print('Original accepted')
with TemporaryDirectory(dir=folder, prefix='controls_') as work:
    for label,old,new in cases:
        assert src.count(old) == 1
        file = Path(work) / (label+'.lean')
        file.write_text(src.replace(old,new), encoding='utf-8')
        trial = check(file.relative_to(folder))
        if trial.returncode == 0 or f'{file.name}:' not in trial.stdout or ': error' not in trial.stdout:
            raise RuntimeError((label, trial.stdout))
        print('Rejected',label)
