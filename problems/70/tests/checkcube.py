"""Small independent checks for finite patterns; not a proof of infinite statements."""
import itertools as it
from collections import Counter
from fractions import Fraction
from math import inf
N = 6

def delta(x,y):
    assert x<y and len(x)==len(y)
    return next(i for i in range(len(x)) if x[i]!=y[i])

def data(x,y):
    a=delta(x,y)
    assert set(x)&set(y)==set(x[:a])
    suffixes=x[a:]+y[a:]
    word=''.join('X' if i in x else 'Y' for i in sorted(suffixes))
    assert word[0]=='X'
    return a,word

def cuts(a,word):
    runs=[(i,len(list(g))) for i,g in it.groupby(word)]
    lengths={i:[] for i in 'XY'}
    for i,n in runs: lengths[i].append(n)
    return tuple(tuple(it.accumulate(ls[:-1],initial=a))[1:] for ls in lengths.values())

def compressed(x,y):
    a,w=data(x,y)
    xs,ys=cuts(a,w)
    levels=sorted(set(xs+ys))
    return len(xs)+len(ys)+2,tuple(levels.index(i) for i in xs),tuple(levels.index(i) for i in ys)

def decreasing():
    num=Counter()
    for nr in range(2,7):
        cx=(nr-1)//2
        cy=(nr-2)//2
        for d in range(max(cx,cy),cx+cy+1):
            for xs,ys in it.product(it.combinations(range(d),cx), it.combinations(range(d),cy)):
                if set(xs+ys)!=set(range(d)): continue
                num['templates']+=1
                r=(N-1)*(d+1)
                supports=[tuple(Fraction(i) for i in range(r))]
                for j in range(1,N):
                    a=(N-1-j)*(d+1)
                    xends=[a+1+v for v in xs]+[r]
                    yends=[a+1+v for v in ys]+[r]
                    y=list(supports[0][:a])
                    for idx,ye in enumerate(yends):
                        xe=xends[idx]
                        if xe==r:
                            lo=max(max(x) for x in supports)
                            y.extend(lo+i for i in range(1,1+ye-len(y)))
                        else:
                            lo,hi=supports[0][xe-1:xe+1]
                            assert all(x[xe-1:xe+1]==(lo,hi) for x in supports)
                            l=ye-len(y)
                            y.extend(lo+(hi-lo)*Fraction(t,l+1) for t in range(1,l+1))
                    assert len(y)==r and sorted(set(y))==y
                    for x in supports:
                        assert delta(x,tuple(y))==a
                        assert compressed(x,tuple(y))==(nr,xs,ys)
                    supports.append(tuple(y))
                for x,y,z in it.combinations(supports,3):
                    assert delta(x,y)>delta(y,z)
                    num['triples']+=1
    return num

def test_patterns(a,b_i,t,r):
    possible={}
    for typ in range(1,4 if b_i>a else 2):
        h=b_i if typ>1 else t
        test=[]
        for i in range(N):
            entries=list(range(a))
            entries+=list(range(a+i*(h-a),a+(i+1)*(h-a)))
            if typ>1:
                base=a+N*(h-a)
                entries+=list(range(base+(N-1-i)*(t-h),base+(N-i)*(t-h)))
            base=a+N*(t-a)
            rank=i if typ<3 else N-1-i
            entries+=list(range(base+rank*(r-t),base+(rank+1)*(r-t)))
            assert sorted(set(entries))==entries and len(entries)==r
            test.append(tuple(entries))
        key=None
        for x,y,z in it.combinations(test,3):
            assert delta(x,y)==a==delta(y,z)
            current=(data(x,y),a)
            if key is None: key=current
            assert key==current
        possible[key]=typ
    return possible

def projection(B,t,r):
    stats=Counter()
    for blocks in it.combinations_with_replacement(range(len(B)),3):
        for eq in it.product([False,True],repeat=2):
            if any(eq[i] and blocks[i]!=blocks[i+1] for i in range(2)):continue
            row=[0]
            for e in eq: row.append(row[-1]+int(not e))
            chunks={('U',row[i]):t-B[blocks[i]] for i in range(3)}
            chunks.update({('V',i):r-t for i in range(3)})
            constraints=[(('U',row[i]),('V',i)) for i in range(3)]
            for i in range(2):
                if eq[i]: constraints.append((('V',i),('V',i+1)))
                elif blocks[i]==blocks[i+1]: constraints.append((('U',row[i]),('U',row[i+1])))
            for order in it.permutations(chunks):
                if not all(order.index(p)<order.index(q) for p,q in constraints):continue
                vals={}
                base=B[0]
                for c in order:
                    vals[c]=tuple(range(base,base+chunks[c]))
                    base+=chunks[c]
                x,y,z=tuple(tuple(range(B[blocks[i]]))+vals['U',row[i]]+vals['V',i] for i in range(3))
                assert x<y<z
                for p,q in ((x,y),(y,z),(x,z)):
                    u,w=data(p,q)
                    xs,ys=cuts(u,w)
                    assert len(xs)+len(ys)+2<=6
                    assert set((u,)+xs+ys)<=set(B+[t])
                    assert u>0
                a,w=data(x,y)
                b=delta(y,z)
                if a>b: stats['decreasing']+=1
                elif all(v<y[b] or v>y[-1] for v in x):stats['R']+=1
                else:
                    assert a==b==B[blocks[1]]
                    possible=test_patterns(a,B[blocks[0]],t,r)
                    assert ((a,w),b) in possible
                    stats['test'+str(possible[((a,w),b)])]+=1
    return stats
print('decreasing',decreasing())
for args in [([3,2,1],4,5),([8,5,2],12,16),([6,4,3,1],7,13)]:
    stats=projection(*args)
    print('projection',args,dict(stats),'total',sum(stats.values()))
