"""Independent validation on all examples by projective derivatives."""
from itertools import product
from collections import Counter

def determinant_nonzero(rows,p):
    A=[list(v) for v in rows]
    for j in range(4):
        t=next((i for i in range(j,4) if A[i][j]%p),None)
        if t==None:
            return False
        A[j],A[t]=A[t],A[j]
        inv=pow(A[j][j],-1,p)
        for i in range(j+1,4):
            k=A[i][j]*inv%p
            for l in range(j+1,4):A[i][l]=(A[i][l]-k*A[j][l])%p
    return True

for line in open('check_conics.txt').read().splitlines()[2:]:
    p,mode,delta,pts,order,size1,size2,hole,s1,s2,c1,c2=line.split()
    p=int(p); D=0 if delta=='-' else int(delta)
    ident=(1,0,1,0) if D else (1,1,1,1)
    def mul(x,y):
        if not D:return tuple(x[i]*y[i]%p for i in range(4))
        v=[]
        for base in (0,2):
            t0=x[base]*y[base]
            t1=x[base+1]*y[base+1]
            u=(x[base]+x[base+1])*(y[base]+y[base+1])
            v.extend([(t0+D*t1)%p,(u-t0-t1)%p])
        return tuple(v)
    def power(x,n):
        if n==0:return ident
        if n%2==1:return mul(x,power(x,n-1))
        return power(mul(x,x),n//2)
    def neg(x):return tuple(-i%p for i in x)
    def normalize(x):
        k=pow(next(v for v in reversed(x) if v),p-2,p)
        return tuple(i*k%p for i in x)
    def curve(v,s):
        # Linear factor product, with parameter differentiated before multiplication.
        P=(0,2,1,3,4,6,5,7) if v else tuple(range(8))
        val=[]
        for t in range(p+1):
            t0,t1=(t,1) if t<p else (1,0)
            def factor(index):
                roots=(P[index],1,P[2+index],1) if D else P[index::2]
                vals=tuple((a*t0-b*t1)%p for a,b in zip(ident,roots))
                deriv=ident if t<p else neg(roots)
                return vals,deriv
            f,df=factor(0);g,dg=factor(1)
            w=mul(f,g)
            der=tuple((a+b)%p for a,b in zip(mul(f,dg),mul(df,g)))
            inv=power(w,p*p-2 if D else p-2)
            if mul(w,inv)!=ident:continue
            val.append((w,der) if s==1 else (inv,neg(mul(der,mul(inv,inv)))))
        assert len(val)==int(pts)
        return val
    def proj(spec,g,expected):
        counts=Counter();crit=set();total=set()
        for (x,dx),(y,dy),(z,dz) in product(*(curve(*v) for v in spec)):
            xy=mul(x,y);gz=mul(z,g)
            a=mul(xy,gz);h=normalize(a)
            total.add(h)
            if determinant_nonzero([a,mul(mul(dx,y),gz),mul(mul(x,dy),gz),mul(xy,mul(g,dz))],p):
                counts[h]+=1
            else:crit.add(h)
        assert tuple(map(int,expected))==(len(total),max(counts.values()),len(crit))
        return total
    T1=proj(((0,1),(0,-1),(1,1)),ident,(size1,s1,c1))
    T2=proj(((0,1),(1,-1),(1,-1)),(1,2,3,4),(size2,s2,c2))
    assert int(order)-len(T1|T2)==int(hole)
    print(p,mode,'validated through independent product derivative')
