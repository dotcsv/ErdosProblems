from itertools import combinations, permutations, product, groupby
from collections import Counter
from random import Random
from functools import lru_cache
from math import comb

def first(x,y):
    return next(i for i,(p,q) in enumerate(zip(x,y)) if p!=q)

def runs(x,y,a):
    assert tuple(x[:a])==tuple(y[:a]) and x[a]<y[a]
    assert not set(x[a:]).intersection(y[a:])
    X,Y = set(x[a:]),set(y[a:])
    letters=tuple(0 if c in X else 1 for c in sorted(X|Y))
    cuts=[[],[]]
    done=[a,a]
    for kind,group in groupby(letters):
        done[kind]+=len(tuple(group))
        if done[kind]<len(x): cuts[kind].append(done[kind])
    return letters,cuts

def pattern(x,y):
    a=first(x,y)
    return a,runs(x,y,a)[0]

def scheme(x,y):
    a=first(x,y)
    letters,(X,Y)=runs(x,y,a)
    word=tuple(c for c,_ in groupby(letters))
    ranks=sorted(set(X+Y))
    return len(word),tuple(ranks.index(c) for c in X),tuple(ranks.index(c) for c in Y)

def allschemes():
    for l in range(2,7):
        s,t=(l+1)//2-1,l//2-1
        for n in range(max(s,t),s+t+1):
            for x in combinations(range(n),s):
                for y in combinations(range(n),t):
                    if len(set(x+y))==n: yield l,x,y

def elevate(A): # increasing normalisation after rational insertions
    nt=sorted(set().union(*map(set,A)))
    ranks={p:i for i,p in enumerate(nt)}
    return [tuple(ranks[p] for p in x) for x in A]

def decreasing():
    rng=Random(2126)
    out=Counter()
    from fractions import Fraction
    for l,X,Y in allschemes():
        out['schemes']+=1
        for n in range(3,10):
            for rep in range(7):
                step=1 if rep==0 else 3
                S=sorted(rng.sample(range(1,5*(n-1)*step+1),5*(n-1)))
                r=max(S)+1+rep
                A=[tuple(range(r))]
                divs=[r]+[S[-5*j] for j in range(1,n)]
                for j in range(1,n):
                    pos=divs[j]; u=divs[j-1]
                    slots=sorted(rng.sample([i for i in S if pos<i<u],len(set(X+Y))))
                    new=list(A[0][:pos])
                    xx=[slots[i] for i in X]+[r]
                    yy=[pos]+[slots[i] for i in Y]+[r]
                    for g in range(len(yy)-1):
                        c=xx[g]
                        m=yy[g+1]-yy[g]
                        if c==r:
                            top=max(z[-1] for z in A)
                            new.extend(range(top+1,top+m+1))
                        else:
                            assert pos<c<u
                            left,right=A[0][c-1:c+1]
                            assert all(z[c-1:c+1]==(left,right) for z in A)
                            new.extend(left+(right-left)*Fraction(i,m+1) for i in range(1,m+1))
                    assert len(new)==r and all(p<q for p,q in zip(new,new[1:]))
                    for old in A:
                        assert first(old,new)==pos and old<tuple(new)
                        assert scheme(old,new)==(l,X,Y)
                        assert runs(old,new,pos)[1]==[xx[:-1],yy[1:-1]]
                    A=elevate(A+[tuple(new)])
                for (i,x),(j,y),(k,z) in combinations(enumerate(A),3):
                    a,b=first(x,y),first(y,z)
                    assert a==divs[j] and b==divs[k] and b<a
                    assert scheme(x,y)==(l,X,Y)
                    out['triple']+=1
                out['families']+=1
    print('decreasing',dict(out),flush=True)

def tuples_for(kinds):
    j=l=m=0
    labels=[(j,l,m)]
    for d in kinds:
        if d=='B': j+=1;l=m=0
        if d=='R': l+=1;m=0
        if d=='T': m+=1
        labels.append((j,l,m))
    return tuple(labels)

def orders(labels):
    pieces=set(labels)|{x[:2] for x in labels}
    for order in permutations(sorted(pieces)):
        idx={v:i for i,v in enumerate(order)}
        if any(idx[t[:2]]>idx[t] for t in labels): continue
        if any(len(p)==len(q) and p[:-1]==q[:-1] and p>q for p,q in combinations(order,2)): continue
        yield order

@lru_cache(None)
def tests(case,b,bi,t,r,n):
    A=[list(range(b)) for _ in range(n)]
    cur=b
    data=([(t-b,1),(r-t,1)] if case==1 else [(bi-b,1),(t-bi,-1),(r-t,1 if case==2 else -1)])
    for length,sign in data:
        assert length>0
        for j in list(range(n))[::sign]:
            A[j].extend(range(cur,cur+length));cur+=length
    assert A==sorted(A)
    pairs={pattern(x,y) for x,y in combinations(A,2)}
    assert len(pairs)==1
    assert all(first(y,z)==b for y,z in combinations(A,2))
    return pairs.pop()

def blocks():
    C=Counter()
    for kinds in product('BRT',repeat=2):
        labels=tuples_for(kinds)
        k=labels[-1][0]+1
        for order in orders(labels):
            C['total orders']+=1
            for r in range(3,13):
                for cuts in combinations(range(1,r),k+1):
                    C['triples']+=1
                    bs=cuts[-2::-1];t=cuts[-1]
                    T=list(range(bs[0]))
                    cur=bs[0]
                    d={}
                    for u in order:
                        length=t-bs[u[0]] if len(u)==2 else r-t
                        d[u]=list(range(cur,cur+length));cur+=length
                    x,y,z=[T[:bs[w[0]]]+d[w[:2]]+d[w] for w in labels]
                    assert x<y<z and all(len(v)==r and v==sorted(v) for v in (x,y,z))
                    for firstp,secondp in combinations((x,y,z),2):
                        p=first(firstp,secondp)
                        _,(xx,yy)=runs(firstp,secondp,p)
                        assert {p,*xx,*yy} <= set(cuts) and 2+len(xx)+len(yy)<=6
                    a,b=first(x,y),first(y,z)
                    if a>b: C['dec']+=1;continue
                    if not any(y[b]<=p<=max(y) for p in x):
                        C['R']+=1;continue
                    i,j=labels[0][0],labels[1][0]
                    assert a==b==bs[j] and kinds[1]=='R'
                    u,v=order.index(labels[0][:2]),order.index(labels[0])
                    g,h=order.index(labels[1][:2]),order.index(labels[1])
                    if u<g<v<h: case=1
                    elif g<u<v<h: case=2
                    elif g<u<h<v: case=3
                    else: raise AssertionError((order,kinds))
                    if case>1: assert i<j
                    C[case]+=1
                    for n in (3,5,8): assert tests(case,b,bs[i],t,r,n)==pattern(x,y)
    print('blocks',dict(C),flush=True)

def descent():
    C=Counter()
    for r in range(1,9):
        supports=list(combinations(range(10),r))
        for x,y,z in combinations(supports,3):
            a=first(x,y)
            if set(x[a:]).intersection(y[a:]): continue
            b=first(y,z); C['valid']+=1
            if set(z[b:]).intersection(x[a:]+y[a:]): C['z overlap']+=1
            zstar=y[:b]+tuple(range(10,10+r-b))
            assert y<zstar and first(y,zstar)==b
            if a>b: C['same first rows']+=1;continue
            assert x[:a]==y[:a]==z[:a]
            s=x[a:]; old=x[:a]
            for j in range(a,b+1):
                m=y[j]
                assert m not in s
                pre=tuple(c for c in s if c<m)
                suf=tuple(c for c in s if c>m)
                assert pre+suf==s and (pre or j!=a)
                assert j==0 or all(c>y[j-1] for c in s)
                old=old+pre;s=suf
                if not s:
                    C['fixed']+=1;break
            if not s: continue
            assert set(s).isdisjoint(y[b+1:]) and min(s)>y[b]
            assert y[:b]==z[:b] and y[b]<z[b]
            if not any(y[b]<=p<=max(y) for p in x):
                assert min(s)>max(y)
                xp=old+tuple(range(10,10+len(s)))
                assert xp<y and pattern(xp,y)==pattern(x,y)
                C['replacement']+=1
            else: C['remaining']+=1
    print('descent',dict(C),flush=True)

decreasing()
blocks()
descent()
