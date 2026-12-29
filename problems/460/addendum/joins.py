"""Finite check of the minimal ordinary join combinatorics in I and the addendum."""
from collections import Counter
from itertools import product,combinations_with_replacement
from functools import lru_cache
n=5
def check_system(vertex_masks,counter):
    labels=(1,2,4)
    @lru_cache(None)
    def paths(a,b):
        if a==b:return [()]
        if a>b:return []
        out=[]
        for c in range(a+1,b+1):
            for q in labels:
                if vertex_masks[a]&vertex_masks[c]&q:
                    out.extend(((a,c,q),)+rest for rest in paths(c,b))
        if not out:return []
        length=min(map(len,out))
        return [r for r in out if len(r)==length]
    d=n-1
    for a,b in combinations_with_replacement(range(n),2):
        joins=[]
        for f in range(b,n):
            x,y,z=paths(a,f),paths(b,f),paths(f,d)
            if x and y and z:joins.append((len(x[0])+len(y[0])+len(z[0]),-f))
        if not joins:continue
        cost,negative_f=min(joins);f=-negative_f
        for x,y,z in product(paths(a,f),paths(b,f),paths(f,d)):
            counter['triples']+=1
            X,Y,Z=[set(e[2] for e in p) for p in (x,y,z)]
            assert all(len(s)==len(p) for s,p in zip([X,Y,Z],[x,y,z]))
            assert not (X|Y)&Z
            assert not set(e[0] for e in x)&set(e[0] for e in y)
            if a==b:
                assert a==f and not x and not y
                counter['common_seed']+=1
                continue
            if X&Y:
                q=x[-1][2]
                assert X&Y=={q} and y[-1][2]==q
                u,v=x[-1][0],y[-1][0];cut=x[:-1]+y[:-1]
                counter['same_incoming']+=1
            else:
                if not x:x,y=y,x
                u,v,q=x[-1];cut=x[:-1]+y
                counter['different_or_empty']+=1
            assert u!=v and vertex_masks[u]&vertex_masks[v]&q
            active=[e[2] for e in cut+z]
            assert q not in active and len(active)==len(set(active))
    paths.cache_clear()
counter=Counter()
for masks in product(range(8),repeat=n):
    check_system(masks,counter)
    counter['systems']+=1
print(counter)
