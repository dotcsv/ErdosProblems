from itertools import product
from collections import Counter
T=14
P=[2,3,5,7,11,13]
stats=Counter()
def scan(h,zero):
 A={0} if zero else set()
 for d in range(1,T+1):
  if not any(d%q==h[q] and any(b%q==h[q] for b in A) for q in P if q<=d):
   A.add(d)
 return A
def disag(A,B):
 return [int(i in A)-int(i in B) for i in range(T+1)]
def proper(h):
 return {i for i in range(1,T+1) if any(q<=i and i%q==h[q] for q in P)}
def trace(h,C,D,stop,avoid):
 paths={}
 for d in sorted(C^D):
  if stop(d): paths[d]=[([], [d])];continue
  block=D if d in C else C
  l=[]
  for b in block:
   if b>=d:continue
   for q in P:
    if q!=avoid and b%q==d%q==h[q]:
     assert b in paths
     for r,v in paths[b]:
      assert q not in r
      l.append((r+[q],v+[d]))
  assert l
  stats['paths']+=len(l)
  paths[d]=l
 return paths
def checkcut(h,p,L,V,K,W):
 if set(L).isdisjoint(K) and set(V).isdisjoint(W):return
 possible=[]
 for i in range(len(V)):
  for j in range(len(W)):
   if V[i]==W[j]:possible.append((i+j,i,j,0))
   if i<len(L) and j<len(K) and L[i]==K[j]:possible.append((i+j+2,i,j,1))
 _,i,j,shared=min(possible)
 if shared:q=L[i]
 else:
  assert i>0
  i-=1;q=L[i]
  if q in K[:j]:j=K.index(q)
 a,b=V[i],W[j]
 assert a!=b and max(a,b)>=p and a%q==b%q==h[q] and q!=p and q not in L[:i]+K[:j] and set(L[:i]).isdisjoint(K[:j])
 stats['cuts']+=1
cache={}
for y in product(*(range(q) for q in P)):
 h=dict(zip(P,y))
 A,B=scan(h,False),scan(h,True)
 G=proper(h);delta=disag(A,B)
 assert (A^B)-{0}<=G
 F=trace(h,A,B,lambda d:d==0,None)
 cache[y]=h,A,B,G,delta,F
for y,(h,A,B,G,delta,F) in cache.items():
 for i,p in enumerate(P):
  a=h[p]
  for b in range(p):
   if b==a:continue
   z=y[:i]+(b,)+y[i+1:]
   hh,C,D,J,dd,FF=cache[z]
   stats['changes']+=1
   def seed(d):return d>=p and d%p in (a,b)
   assert all(map(seed,G^J))
   for S,U in [(A,C),(B,D)]:
    assert all(d>=p for d in S^U)
    tr=trace(h,S,U,seed,p)
    for d,paths in tr.items():
     for original in [F,FF]:
      for L,V in original.get(d,[]):
       if p in L:continue
       for K,W in paths:checkcut(h,p,L,V,K,W)
   d0=a+p
   if a>=3 and d0<=T and all(d0%q!=h[q] for q in P if q!=p and q<=2*p):
    assert a not in A|B and d0 in A&B&C&D&G and d0 not in J
    stats['diagonal']+=1
   if delta[b]:
    for k in range(2,(T-b)//p+1,2):
     f=b+k*p
     if all(f%q!=h[q] for q in P if q!=p) and all(b+i*p not in C|D for i in range(1,k)):
      assert dd[f]==-delta[b] and {x for x in C|D if x%p==b}=={b,f}
      stats['isolation']+=1
print(T,len(cache),stats)
