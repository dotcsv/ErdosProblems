"""Check odd-modulus roots and both signs in the fixed-band example."""
from math import gcd,isqrt,prod
def fact_odd(s):
    out=[]
    for p in range(3,s+1,2):
        if p > s: break
        k=0
        while s%p==0:
            s//=p
            k+=1
        if k:out.append((p,k))
    return out
N=z=0
for s in range(1,4096,2):
    rows=[0]*s
    for v in range(s):rows[v*v%s]+=1
    f=fact_odd(s)
    assert rows[0]==prod(p**(k//2) for p,k in f)
    assert max(rows)**2<=4**len(f)*s
    N+=len(rows)
    z+=1
print('odd moduli',z,'residue classes',N)
def prime(p):
    return p>=2 and all(p%d!=0 for d in range(2,isqrt(p)+1))
signs=set()
nk=set()
count=equal=0
for t in (64,128,257,1000,1009,2048,8192):
    Q=1
    while Q**3<t:Q*=2
    for p in range(2,t):
        if not prime(p) or p**200<t**199:continue
        x=(p*p-1)%Q+1
        for q in set((p,t,t-1,t-2,t-3,t-4,t-5,t-6,t-7,t-8,t-9,15,27,45)):
            s=q
            while s%2==0:s//=2
            if (2*s)**3<t or q>t: continue
            for sign in (-1,1):
                for k in range(-4,5):
                    y=sign*(x+k*p)
                    if not 1<=y<=q: continue
                    a=q-1
                    b=3*t+5
                    c=y-a*p*p-b*p
                    assert gcd(a,q)==1 and (x-sign*((a*p*p+b*p+c-1)%q+1))%p==0
                    assert abs(k)**200<=(2**200)*t
                    assert (a*p*p+(b-sign*k)*p+c-sign*x)%s==0
                    assert ((2*a*p+b-sign*k)**2-(b-sign*k)**2+4*a*(c-sign*x))%s==0
                    count+=1
                    equal+=int(q==p)
                    signs.add(sign)
                    nk.add(k)
print('targeted hits',count,'q=p',equal,'signs',sorted(signs),'k',sorted(nk))
