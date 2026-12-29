"""Finite stress tests of the support calculations in omega.tex. Pure Python."""
from itertools import combinations as choose, groupby
from bisect import bisect_left
from collections import Counter
import hashlib, pathlib
assert __debug__
print(hashlib.sha256(pathlib.Path(__file__).with_name("omega.tex").read_bytes()).hexdigest())
cnt=Counter()
def shape(i,y,t):
    r = u = 0
    count = {}
    for z in i:
        c = bisect_left(y,z)
        if c<=t:r+=1
        elif c==len(y):u+=1
        else:count[c]=count.get(c,0)+1
    return r,tuple(count.items()),u
def gamma(i,y,t):
    return tuple(c for c,n in shape(i,y,t)[1])
def pairs(a,j,s=None):
    f=s if s is not None else 0
    shared=tuple(range(f))
    rem=tuple(range(f,a+j-f))
    for pick in choose(rem,a-f):
        x=shared+pick
        y=shared+tuple(q for q in rem if q not in pick)
        if s is None or x<y:yield tuple(20*(q+1) for q in x),tuple(20*(q+1) for q in y)
def witnesses(x,y,w,t,s):
    cnt['pairs_with_cut']+=1
    A=gamma(w,y,t)
    active=[next(v for v in w if bisect_left(y,v)==c) for c in A]
    for n in range(1,len(A)+1):
      for l in range(n,7):
        for ends in choose(range(1,l+1),n):
            q=tuple(b-a for a,b in zip((0,)+ends,ends))
            u=l-ends[-1]
            i=tuple(v-count+j for v,count in zip(active,q) for j in range(count))+tuple(max(x+y)+j+1 for j in range(u))
            assert len(i)==l and sorted(set(i))==list(i)
            assert not set(i).intersection(x+y)
            assert shape(i,y,t)==(0,tuple(zip(A[:n],q)),u)
            rx,cx,ux=shape(i,x,s)
            assert (rx,tuple(b for a,b in cx),ux)==(0,q,u)
            assert gamma(sorted(w+i),y,t)==A
            cnt['witness_indices']+=1
for j in range(1,6):
 for s in range(j):
    for x,y in pairs(j,j,s):
        for t in range(s,j):
            witnesses(x,y,x,t,s)
 for a in range(1,j):
    for x,y in pairs(a,j):
        for f in range(min(a,bisect_left(x,y[0])+1)):
            for t in range(-1,j):witnesses(x,y,x[f:],t,-1)
def expand(y,positions,h):
    return tuple(range(positions[0]))+tuple(base+m for base,k,c in zip(y,positions,positions[1:]+(h,)) for m in range(c-k))
def triggers(x,y,s):
    stream=sorted([(q,'x') for q in x[s:]]+[(q,'y') for q in y[s:]])
    accum={'x':s,'y':s}
    seen=[]
    for ch,g in groupby(stream,lambda e:e[1]):
        accum[ch]+=len(list(g))
        if accum[ch]<len(x):seen.append(accum[ch])
    return seen
for h in range(1,8):
 for j in range(1,h+1):
  for pos in choose(range(h),j):
    for s in range(j):
      for x,y in pairs(j,j,s):
        ex,ey=expand(x,pos,h),expand(y,pos,h)
        assert not set(ex[pos[s]:]).intersection(ey[pos[s]:])
        assert all(c in pos for c in triggers(ex,ey,pos[s]))
        for t in range(s,j):
            assert tuple(pos[c] for c in gamma(x,y,t))==gamma(ex,ey,pos[t])
            cnt['expanded_red_cases']+=1
    for l in range(1,5):
     for i,y in pairs(l,j):
        ey=expand(y,pos,h)
        for t in range(-1,j):
            cuts=range(pos[0]) if t==-1 else [pos[t]]
            for et in cuts:
                r,a,u=shape(i,y,t)
                assert shape(i,ey,et)==(r,tuple((pos[c],q) for c,q in a),u)
                cnt['expanded_pair_cases']+=1
for j in range(1,7):
    for l in range(1,7):
     for i,y in pairs(l,j):
        ey=(y[0]+1,)+y[1:]
        a=bisect_left(i,y[0])
        for t in range(j):
            r,sigma,u=shape(i,y,t)
            assert a<=r and (t or a==r)
            assert shape(i[a:],ey,t)==(r-a,sigma,u)
            cnt['artificial_root_cases']+=1
print(cnt)
