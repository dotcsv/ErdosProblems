from itertools import product
from math import comb
from collections import Counter
for p in (7,13,19,31):
    reps=[(1,u,v) for u in range(p) for v in range(p)] + [(0,1,u) for u in range(p)] +[(0,0,1)]
    maximum = pairs = 0
    for a in range(p):
        if pow(a,3,p)!=1:
            continue
        base={(a*t%p,a*t*t%p,a*t*t*t%p):1 for t in range(p)}
        actual=base.copy()
        for m in range(p):
            expected={(x,y,(z+k)%p):(-1)**(m-k)*comb(m,k)%p for x,y,z in base for k in range(m+1)}
            assert actual==expected and all(actual.values()) and len(actual)==p*(m+1)
            for u,v,w in reps:
                freqs=Counter((x*u+y*v+z*w)%p for x,y,z in actual)
                maximum=max(maximum,max(freqs.values()))
                assert max(freqs.values())<=3*(m+1)
                pairs+=p
            orig=actual
            plus={(x,y,(z+1)%p):c for (x,y,z),c in orig.items()}
            actual={q:(plus.get(q,0)-orig.get(q,0))%p for q in plus.keys()|orig.keys() if (plus.get(q,0)-orig.get(q,0))%p}
        assert not actual
    print(p, 'supports',3*p, 'affine planes times supports',pairs,'maximum',maximum,flush=True)
