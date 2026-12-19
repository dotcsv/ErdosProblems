# Harmonic and finite upper bounds for sets avoiding consecutive sums

DotCSV, 18 December 2026. Partial result on Erdős problem 839.

## 1. Statements

Let $A$ be a finite or infinite set of positive integers, enumerated in increasing order. Say that length $k$ is forbidden if no sum of $k$ consecutive entries belongs to $A$. In [1, 2] every length from two onwards is forbidden. Positivity makes all summands earlier than the represented term.

**Theorem 1.** If 2 and 3 are forbidden, uniformly for $1\le X<Y$,
$$
 \sum_{a\in A\cap[X,Y)}1/a\le (9/14)\log(Y/X)+O(1).
$$
Thus the upper logarithmic density and the lower natural density are at most $9/14$. The latter follows by partial summation. Both vanishing questions of [2] remain open.

**Theorem 2.** If 2, 3, 4, 6 and 8 are forbidden, for every integer $N\ge1$, with $R=1+\lfloor\log_{16}N\rfloor$,
$$
 |A\cap[1,N]|\le\frac{22783}{34560}N+\frac{597}{16}R+\frac{257}{34560},
 \qquad |A\cap[1,N]|\le\frac{33}{50}N+46.
$$
This bounds the upper natural density by $0.65924$ rounded upwards. It also improves the upper coefficient for the finite extremal function in [3], whose original half-density conjecture was already disproved by Freud.

**Theorem 3.** If 2, 3 and 4 are forbidden, then for every integer $N\ge1$, with $R$ as above,
$$
 |A\cap[1,N]|\le\frac{25739}{38880}N+\frac{242}{9}R+\frac{181}{38880}.
$$

For context, the pair estimate gives $2/3$ [3, 4]. Coppersmith and Phillips [5] saved $1/512$ from this coefficient in the finite problem. Building on the window argument formalized in [6], jakehdchoi [7, 8] obtained a saving of $13/3840$. Iterating their local cost 13 at scales differing by 64 gives $13/3780$ by the comparison in Section 5. The savings here are $257/34560$ and $181/38880$. We use both generating pairs of nearby sums, a different window and fractional counting where the windows overlap. Theorem 1 is independent of computation. Theorems 2 and 3 use the four finite certificates checked by the code below.

## 2. Weighted gaps

For Theorem 1 we may extend a finite example to an infinite one by appending terms larger than the sum of all previous terms. Write $A=\{a_1<a_2<\cdots\}$, $d_i=a_{i+1}-a_i$, and $B=\mathbf N_{>0}\setminus A$. The pair sums make $B$ infinite. Let $h(n)$ be the distance from $n\in B$ to the next member of $B$. Use the weight $f(n)=1_{[X,Y)}(n)/n$ and write $\sum_A^*,\sum_B^*$ for sums weighted at $a_i,n$ respectively.

The total variation of $f$ on positive integers is at most 2. Thus moving bounded charges between endpoints of intervals of bounded overlap costs $O(1)$ in these weighted sums. This includes shifting by a bounded number of indices in an increasing list, regardless of the gaps. Throughout, constants are absolute.

For distances $1,2,3,4,\ge5$, respectively, take
$$
 w_2=(4,8,12,10,8),\qquad w_3=(3,3,3,6,6).
$$
Both are nonnegative and subadditive by inspection. For $k=2,3$ put $s_i=a_i+\cdots+a_{i+k-1}$. These sums increase in $B$, with $s_{i+1}-s_i=a_{i+k}-a_i$. Therefore
$$
 \sum_B^* w_k(h(n))\ \ge\ k^{-1}\sum_A^*w_k(a_{i+k}-a_i)-O(1). \tag{1}
$$
Indeed the successive $B$-gaps from $s_i$ to $s_{i+1}$ have total charge at least $w_k(s_{i+1}-s_i)$. For $s_i\in[X,Y)$ other than the possible last one with $s_{i+1}\ge Y$, weight them at $1/s_{i+1}$, a lower bound. The one omitted charge is bounded. Replacing $1/s_{i+1}$ by $1/s_i$ costs $O(1)$ by telescoping. Replacing $f(s_i)$ by $f(ka_i)$ costs $O(1)$ since $ka_i\le s_i\le ka_{i+k-1}$. Finally the cutoffs $[X/k,Y/k)$ and $[X,Y)$ differ only in intervals of bounded endpoint ratio.

## 3. Runs

Set
$$
 D_i=\tfrac12 w_2(d_i+d_{i+1})+\tfrac13 w_3(d_i+d_{i+1}+d_{i+2})-5,
 \quad E(n)=w_2(h(n))+w_3(h(n))-9.
$$
Let $V,I,T$ be weighted counts of runs of consecutive occupied integers, singleton runs, and runs of length at least three, respectively. Weight a run at its end. Let $H$ count adjacent pairs of holes weighted at the first hole. The values of $E$ are $-2,2,6,7,5$ in the same five distance classes. Each gap of length at least two precedes one run. Transferring its charge to the run end (with a possible initial exception) gives
$$
 \sum_B^*E(n)\le 6V-4I+T-2H+O(1).
$$
Write $u_i=1_{\{d_i\ge2\}}$ and $v_i=\min(2,\max(0,d_i-2))$. Pointwise
$$
 D_i\ge 3u_i+3u_{i+1}-4u_i u_{i+1}-v_i-v_{i+1}
       +1_{\{d_i=d_{i+1}=1,\ d_{i+2}\ge2\}} .
$$
When the first two gaps are one there is equality. Otherwise $D_i$ is $3,2,1$ as their sum is $3,4,\ge5$. With one gap above one the right side is 3 minus its $v$ value, and with both above one it is $2-v_i-v_{i+1}$, proving the inequality.

Now $u_i$ records a run end, $u_i u_{i+1}$ a singleton at $a_{i+1}$, and the last indicator a long run ending at $a_{i+2}$. Each $v_i$ counts at most the first two adjacent pairs of holes strictly between $a_i$ and $a_{i+1}$. Moving the two charges separately along these disjoint gaps and shifting indices costs $O(1)$. Hence
$$
 \sum_A^*D_i\ge 6V-4I+T-2H-O(1)\ge\sum_B^*E(n)-O(1).
$$
With $U=\sum_A^*1$ and $W=\sum_B^*1$, summing (1) now gives $5U\le9W+O(1)$. Since $U+W\le1+\log(Y/X)$, this proves Theorem 1.

## 4. A local test at four scales

Call sums of two consecutive entries forced, and positive integers neither in $A$ nor forced unforced holes. Forced positions are outside $A$. If two forced positions differ by $h>0$, both their generating pairs have gap strictly below $h$. Indeed write the pairs as $a<b\le c<d$. Then $h=d-a+c-b$ exceeds both gaps.

Let $t=2u$ with $u\ge8$ even. For $i=1,3,4,12$ and $0\le j<32$, mark
$$
 [i(t+j),i(t+j+1))
$$
if it contains an unforced hole. Write $m_i$ for the number marked at scale $i$. The following two inequalities count intervals with their labels, even in the event of overlaps.
$$
 m_1+m_3+m_4+m_{12}\ge13,\qquad
 2m_1+m_3+2m_4+m_{12}\ge22. \tag{2}
$$

Here are the details of the computer-assisted proof. Row $r$ at offset $s$ represents $ru+s$. Use $r=1,2,3,4,6,8,12,24$ and $-4\le s\le16r+4$. In a cell, the variables $A,F$ for membership and forcing cannot both be true. In rows $2,6,8,24$ we also use $H$ for an unforced hole and require at least one of $A,F,H$ to hold. Only necessary conditions are needed. The same integer may receive several labels.

For any forbidden length $k$ for which $kr$ is a row, take offsets $s,s+d_1,\ldots,s+d_{k-1}$ with $1\le d_1<\cdots<d_{k-1}\le10$. If these positions are in $A$ and intervening positions absent, the terms are consecutive. Their sum is at row $kr$ with offset $ks+\sum d_j$. When this lies in the target row, require forcing there for $k=2$, nonmembership otherwise. In the clause the chosen membership literals are negated and the intervening ones positive.

For two forced cells on an even row at distance $1\le h\le6$, the first has a generating pair of gap $1\le g<h$ with $g\equiv s\bmod2$. A witness variable requires both endpoints at offsets $(s\pm g)/2$ on row $r/2$ and absence in between. Impose this rule in both directions. Some auxiliary membership variables may be outside the row bounds. Every position is positive since the smallest cell is at least four and the smallest even-row cell at least twelve.

Each $H$ in a counted interval implies its mark. In the weighted case each mark at scale 1 or 4 is listed twice. A sequential counter has a variable for at least $k$ hits through list index $j$, for $1\le k\le\min(j+1,\text{bound})$. Impose the implications for a hit giving a first count, propagation of counts, and increment at a hit. Forbid reaching the bound. Were either inequality false, actual membership, forcing, unforced holes, witnesses, marks and actual prefix counts would satisfy the corresponding clauses. Section 7 verifies the contradictions.

## 5. Packing the intervals

Put $M(y)=|A\cap[1,y)|$ and let $U(y)$ count unforced holes in $[y/2,y)$. The entries in $[y/4,y/2)$ give at least their number minus one distinct forced positions in $[y/2,y)$. This last band has at most $y/2+1/2$ integers, by subtracting ceilings. Hence
$$
 M(y)-M(y/4)\le y/2+3/2-U(y).
$$
Take $N<X<N+1$ and sum for $y=X/4^j$, $0\le j<2R$. Since $X/16^R<1$, the cost before deducting the unforced holes is at most $2X/3+3R$.

For each $y=X/16^l$, $0\le l<R$, take base intervals $[t,t+32)$ within the following three regions, with the indicated respective weights for their marked intervals in order $1,3,4,12$.
$$
\begin{array}{c|c|c}
\text{region}&\text{weights}&\text{guaranteed charge}\\
(y/576)[24,27)&(1/2,1/2,1/2,1/2)&13/2\\
(y/576)[27,32)&(1,1,1,1)&13\\
(y/576)[32,36)&(1,1/2,1,1/2)&11
\end{array}
$$
These lower bounds follow from (2). In each region start at the first multiple of four at least 16 in the region, then take successive disjoint complete blocks. A region of length $L$ supplies at least $L/32-9/8$ blocks since the initial loss is less than four, followed by rounding down. If its left endpoint is less than 16 the lower bound is negative anyway.

Each mark can be charged to any one unforced hole inside. To check that no hole is overcharged, use units of $y/576$. The four supports lie in
$$
 [24,36),\quad[72,108),\quad[96,144),\quad[288,432).
$$
They fall in the bands for $U(y/16),U(y/4),U(y/4),U(y)$ respectively. The final band indexed below one is empty. At one scale the only overlap is $[96,108)$ between the third and second supports, from the first and last regions respectively. Across scales only the first support and the fourth at $y/16$ overlap, in $[24,27)$, again from the first and last regions. Both weights in each overlap are $1/2$. Within a support the intervals are disjoint. This proves the required charging bound.

At this $y$ the total charge is at least
$$
 \frac{3(13/2)+5(13)+4(11)}{576\cdot32}y
 -\frac98(13/2+13+11)=\frac{257}{36864}y-\frac{549}{16}.
$$
Summing in $l$ gives a deduction of at least $257(X-X/16^R)/34560-549R/16$. As $M(X)=|A\cap[1,N]|$, letting $X$ decrease to $N$ proves the first finite bound. Using only the charge for $l=0$ instead gives the coefficient $2/3-257/36864$, with error $3R+549/16$. To replace the coefficient by $33/50$ the remaining error is at most
$$
 3(j+1)+549/16-281\cdot16^j/921600,\qquad j=\lfloor\log_{16}N\rfloor.
$$
By successive differences this is maximal at $j=3$, where it is less than 46.

For comparison, we detail our iteration of the previous lemma [8] for the full forbidden set. For each $t\ge3$ it gives at least 13 weighted unforced holes in the windows centered at $it$ of radii $i+1$, for $i=1,3,4,12,16,48$, with weight 3 for $i=1$ and 5 otherwise. Use all integral $3y/256+2<t<y/64-2$ for $y=X/64^l$, $l\ge0$, $y\ge1$. There are at least $y/256-5$ choices. In units of $y/256$ the six supports lie respectively in
$$
 (3,4),\ (9,12),\ (12,16),\ (36,48),\ (48,64),\ (144,192).
$$
These lie in the pair bands for $U(y/64),U(y/16),U(y/4),U(y)$. The last upper endpoint divided by 64 is the first lower endpoint, so scales are disjoint. A hole is counted at most five times for $i=1$ and at most three times otherwise, hence with weight at most 15. Extending the initial sum of pair inequalities by empty bands below one if needed, the saving in the coefficient is at least $13\cdot64/(256\cdot15\cdot63)=13/3780$, with logarithmic error.

## 6. Three lengths suffice for a related bound

Repeat Sections 4 and 5 with 36 columns, requiring only the lengths $2,3,4$. The row offsets now run from $-4$ through $18r+4$. The two lower bounds in (2) become 9 and 16, respectively, certified by the short-length runs below. The supports and overlaps are unchanged. Complete blocks of length 36 give minimum charges $9/2,9,8$, and the count in each region is at least $L/36-10/9$. Hence the total deduction at scale $y$ is at least
$$
 \frac{3(9/2)+5(9)+4(8)}{576\cdot36}y-\frac{10}{9}(9/2+9+8)
 =\frac{181}{41472}y-\frac{215}{9}.
$$
Summing gives a saving in the coefficient of $181/38880$, with error at most $(3+215/9)R+181/38880$. This proves Theorem 3.

## 7. Reproducible certificate verification

Save the code as verify.py and run **python3 -I -B -O verify.py cadical** with Python 3.9 or later and CaDiCaL 2.1.2 [9], replacing the last argument with its path if needed. Our run used the executable bundled with Lean 4.32.0. We obtained 6847 variables and 102136 clauses for the first bound, and 9254 and 106941 for the second. For the two shorter-length tests, the counts were 7137 and 9213 variables and 72590 and 76735 clauses. The four runs checked 132837, 404655, 26957 and 58280 additions respectively, each reaching the empty clause.

The solver supplies untrusted hints. The verifier falsifies each proposed clause and uses only initial clauses and previously checked additions. A sole remaining literal must be true. A conflict proves the proposed clause by contradiction. Deletion instructions are ignored. Acceptance requires a verified empty clause. Counts of intermediate additions can vary by build. This is a Python check, without Lean formalization.

```python
"""A finite local test about four windows of unforced holes."""
from itertools import combinations
from subprocess import run
from sys import argv
def check(ok,detail):
    if not ok:
        raise ValueError(detail)
def model(weighted,short):
    gap, sep, margin = 10, 6, 4
    if short:
        w, bound, lengths = 36, (16 if weighted else 9), (2,3,4)
    else:
        w, bound, lengths = 32, (22 if weighted else 13), (2,3,4,6,8)
    layers = (2,6,8,24)
    # (r,s) = r times u plus s, for even u >= 8.
    rows=(1,2,3,4,6,8,12,24)
    J={r:range(-margin, w*r//2+margin+1) for r in rows}
    names={}
    clauses=[]
    def var(*key):
        return names.setdefault(key,len(names)+1)
    def add(*lits):
        clauses.append(lits)
    def A(r,s):return var("A",r,s)
    def F(r,s):return var("F",r,s)
    def H(r,s):return var("H",r,s)
    for r in rows:
        for s in J[r]:
            add(-A(r,s),-F(r,s))
            if r in layers:
                add(A(r,s),F(r,s),H(r,s))
            for k in lengths:
                if r*k not in rows:continue
                for more in combinations(range(1,gap+1),k-1):
                    y=k*s+sum(more)
                    if y not in J[r*k]:continue
                    add(*[-A(r,s+j) if not j or j in more else A(r,s+j)
                          for j in range(more[-1]+1)],F(r*k,y) if k==2 else -A(r*k,y))
            if r%2:continue
            pairs={}
            for g in range(1,sep):
                if (s+g)%2:continue
                p=var("pair",r,s,g);pairs[g]=p
                left=(s-g)//2
                add(-p,A(r//2,left))
                add(-p,A(r//2,left+g))
                for j in range(1,g):add(-p,-A(r//2,left+j))
            for d in range(1,sep+1):
                for y in (s+d,s-d):
                    if y in J[r]:
                        add(-F(r,s),-F(r,y),*(p for g,p in pairs.items() if g<d))
    hits=[]
    for j in range(w):
        for r in layers:
            m=r//2
            mark=var("mark",j,r)
            hits.extend([mark]*(2 if weighted and r in (2,8) else 1))
            for s in range(m*j,m*(j+1)):
                add(-H(r,s),mark)
    prev={}
    for j,h in enumerate(hits):
        now={k:var("prefix",j,k) for k in range(1,min(j+1,bound)+1)}
        add(-h,now[1])
        for k,p in prev.items():
            add(-p,now[k])
            if k<bound:add(-h,-p,now[k+1])
        prev=now
    add(-prev[bound])
    return len(names),clauses
def lrat(variables, clauses, lines):
    # We retain all verified clauses, even if the solver suggests deletion.
    known = {i: c for i, c in enumerate(clauses, 1)}
    steps = 0
    for line in lines:
        parts = line.split()
        if len(parts) < 2 or parts[1] == 'd' or parts[0] in ('s', 'c'):
            continue
        index, *values = map(int, parts)
        check(index > 0 and index not in known, 'duplicate clause id')
        split = values.index(0)
        candidate = tuple(values[:split])
        check(all(0 < abs(x) <= variables for x in candidate), 'improper literal')
        check(values[-1] == 0 and split < len(values)-1, 'missing LRAT terminator')
        # Falsify the candidate, then propagate using only available clauses.
        false = set(candidate)
        conflict = any(-x in false for x in candidate)
        for hint in values[split+1:-1]:
            if conflict:
                break
            check(hint in known, ('unknown antecedent', hint))
            remaining = {x for x in known[hint] if x not in false}
            if not remaining:
                conflict = True
                break
            check(len(remaining) == 1, ('non-unit antecedent', index, hint))
            false.add(-remaining.pop())
        check(conflict, ('missing conflict', index))
        known[index] = candidate
        steps += 1
        if not candidate:
            return steps
    raise ValueError('no verified empty clause')


def verify(executable,weighted,short):
    variables, clauses = model(weighted,short)
    dimacs = 'p cnf %d %d\n' % (variables, len(clauses))
    dimacs += ''.join(' '.join(map(str, c))+' 0\n' for c in clauses)
    result = run([executable, '-q', '--plain', '--lrat', '--no-binary', '-', '-'],
                 input=dimacs, text=True, capture_output=True)
    check(result.returncode == 20, result.returncode)
    steps = lrat(variables, clauses, result.stdout.splitlines())
    print('%d variables, %d clauses, %d verified steps through contradiction.'
          % (variables, len(clauses), steps), flush=True)



if __name__ == "__main__":
    for short in (False,True):
        for weighted in (False,True):
            verify(argv[1],weighted,short)
```

## References

[1] P. Erdős, Some of my forgotten problems in number theory, Hardy–Ramanujan J. 15 (1992), pp. 42–43, (19).

[2] T. F. Bloom, Erdős problem 839.

[3] T. F. Bloom, Erdős problem 867.

[4] Erdős Problems, discussion of problem 839.

[5] D. Coppersmith and S. Phillips, On a Question of Erdös on Subsequence Sums, SIAM J. Discrete Math. 9 (1996), 173–177.

[6] Left to Solve, open-math-agents, pull request 5302, finite upper bound of Coppersmith and Phillips.

[7] jakehdchoi, Formal Conjectures, pull request 9696, 8 December 2026.

[8] jakehdchoi, erdos867-upper, Lean proof with local cost 13.

[9] A. Biere and contributors, CaDiCaL SAT solver.
