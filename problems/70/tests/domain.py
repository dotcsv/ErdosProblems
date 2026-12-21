from itertools import combinations
from collections import Counter
def firstdiff(x,y):
    return next(i for i in range(len(x)) if x[i]!=y[i])
def pattern(*words):
    sortorder={v:k for k,v in enumerate(sorted(set().union(*words)))}
    return tuple(tuple(sortorder[v] for v in w) for w in words)
def external(s,y,z):
    b=firstdiff(y,z)
    while True:
        m=y[0]
        assert not (set(s)&set(y))
        assert m not in s
        rest=tuple(j for j in s if j>m)
        if not rest: return 'fixed'
        assert all(v>m for v in rest)
        if b==0:
            assert max(s)>=y[b]
            return 'interleaved'
        s=rest
        y,z=y[1:],z[1:]
        b-=1
        assert firstdiff(y,z)==b
def check(r,u):
    counts=Counter()
    seen={}
    for x,y,z in combinations(combinations(range(u),r),3):
        a,b=firstdiff(x,y),firstdiff(y,z)
        if set(x[a:])&set(y[a:]):continue
        counts['covered']+=1
        if set(x[a:])&set(z[b:]): counts['xz']+=1
        if b<a: counts['tail']+=1
        else:
            s=x[a:]
            status=external(s,y[a:],z[a:])
            counts[status]+=1
            if max(x)<y[b]: assert status=='fixed'
            if not any(y[b]<=k<=y[-1] for k in x):
                xx=tuple(k for k in x if k<y[b])
                xx+=tuple(range(u,u+r-len(xx)))
                assert pattern(x,y)==pattern(xx,y) and firstdiff(xx,y)==a
                counts['R']+=1
        zz=y[:b]+tuple(range(u,u+r-b))
        key=pattern(x,y),b
        triple=pattern(x,y,zz)
        assert seen.setdefault(key,triple)==triple
    print(r,u,dict(counts),'endpoint types',len(seen))
for r,u in [(1,7),(2,9),(3,9),(4,9),(5,9)]:
    check(r,u)
