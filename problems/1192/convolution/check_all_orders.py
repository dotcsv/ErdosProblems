# Pure Python. Count weighted cubic coefficients in the group basis first.
# Binomial transform per coordinate; no local expansion or power-sum shortcut.
from math import comb,isqrt
from itertools import product
for p in (7,13,19,31,37,43,61,73,79):
    assert all(p%d for d in range(2,1+isqrt(p)))
    roots = [a for a in range(p) if pow(a,3,p)==1]
    h = (p-1)//3
    assert len(roots)==3
    curves = [[(a*t%p,a*t*t%p,a*t*t*t%p) for t in range(p)] for a in roots]
    coeff = [0]*p**3
    for (a,b,c),(d,e,f),(g,i,j) in product(*curves):
        coeff[(((a+d+g)%p)*p+((b+e+i)%p))*p+((c+f+j)%p)] += 1
    trans = [[comb(i,j)%p for i in range(j,p)] for j in range(p)]
    for axis in (1,p,p*p):
        for start in range(0,len(coeff),p*axis):
            for offs in range(axis):
                sl = slice(start+offs,start+offs+p*axis,axis)
                v = coeff[sl]
                coeff[sl] = [sum(t*u for t,u in zip(x,v[j:]))%p for j,x in enumerate(trans)]
    mins = [min((x+y+z for x in range(p) for y in range(p) if coeff[(x*p+y)*p+z]),default=10**8) for z in range(p)]
    N=p-1
    zero=0
    for M in range(3*N+1):
        # The combined differences in the third binomial variable multiply
        # by T_3^M. Work directly in the group basis before that transform.
        val=min(mins[:max(0,p-M)],default=10**8)
        if M>3*(N//4) or (M and p==7):
            assert val==10**8,(p,M,val)
            zero+=1
        else:
            assert val==max(N+6*((M+11)//12),6*((M+2)//3)),(p,M,val)
            if M and p>7:
                m=(M+2)//3
                b=val//6
                i,j,l=12*b-2*N-3*m,N-6*(b-m),N-3*m
                assert 0<=i<=N and 0<=j<=N and 0<=l<=N-M
                assert coeff[(i*p+j)*p+l]
    print(f'p={p:2}, checked {3*N+1:3} total orders, {zero:3} zero products',flush=True)
