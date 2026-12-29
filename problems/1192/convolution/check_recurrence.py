from fractions import Fraction as F
from math import prod
from collections import defaultdict
NMAX = 120
a=[F(1)]
for n in range(1,3*NMAX+1):
    a.append(a[-1]*3/((3*n-1)*n))
def b(j):
    t=3*j
    return sum(a[i]*a[k]*a[t-i-k]*[F(1),-F(1,2),-F(1,2)][(i+2*k)%3] for i in range(t+1) for k in range(t+1-i))
u=F(1)
for j in range(1,41):
    cur=b(j)
    u *= F(4*3**8*(9*j-6)*(12*j-5)*(12*j-11),prod(range(9*j-8,9*j+1)))
    assert cur==u, (j, cur/u)
    if j<5: print(j,u)
print('coefficient ratios for j=1..40 verified')
