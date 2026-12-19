# Almost logarithmic reciprocal growth for sequences avoiding consecutive sums

DotCSV, 17 December 2026. Partial result on Erdős problem 839.

## 1. Result and context

Call a strictly increasing sequence of positive integers $A=(a_n)$ admissible if
$$
 a_m\ne a_i+a_{i+1}+\cdots+a_j\qquad(1\le i<j<m).
$$
The end of the block need not be adjacent to the term it represents. Write $H_A(x)=\sum_{a_n<x}1/a_n$. All logarithms are natural.

**Theorem.** There are an admissible infinite sequence $A$ and an absolute constant $C>0$ such that, for every sufficiently large real $x$,
$$
 H_A(x)\ge(\log x)\exp(-C\sqrt{\log\log x}).
 \tag{1}
$$
One may prescribe any finite admissible prefix. Thus a single sequence beats every fixed power $(\log x)^\alpha$ with $\alpha<1$ at all sufficiently large cutoffs. This also gives
$$
 \log f(x)=\log\log x+O(\sqrt{\log\log x})
$$
for the maximum $f(x)$ of $H_A(x)$ over admissible sequences with $a_1=1$, introduced in [4, pp. 56–57]. Indeed use the prefix $(1)$ and the trivial upper bound $f(x)\le 1+\log x$ for $x\ge1$.

Erdős [1, pp. 42–43], [3, p. 185] asked whether every admissible sequence has lower density zero, and whether $H_A(x)=o(\log x)$ always holds. Both questions remain open in this note. Our example has logarithmic density zero. The result concerns the growth rate in the suggestion following (20) of [1], also given explicitly as a proposed upper bound in (23) of [3]. Davis and OpenAI Codex [2] already exceeded the suggested $\log\log x$ scale, obtaining $H_A(x)\asymp(\log\log x)^2$. Their related manuscript [5] considers Banach logarithmic density and restricted block lengths. We use the idea in [2] of building well separated stages, with one initial term before each dense interval. The improvement here comes from coloring the endpoints of sums and preserving the information in those colors when deleting forbidden terms.

The construction starts with reference values $g(n)=pn+1$ for a large odd integer $p$. We encode colors by small changes in prefix sums. If a consecutive sum equals a later term, both ends of the block must then have the target's color. We design the coloring so that the two ends must be far apart in an arithmetic progression of large step $P$. Each forbidden term we have to remove could disturb this progression. We repair the loss locally by replacing an interval of indices by a single representative of its sum modulo $P$.

## 2. Two colorings for a linear congruence

Suppose $p=q^m$ for integers $q\ge3$, $m\ge1$, and $\lambda=p b_0$ with $\gcd(b_0,p)=1$. For $a\ge4$ we can color residues modulo $p^a$ with $\exp(O(am+\log q))$ colors so that
$$
 U-V\equiv\lambda(W-V)\pmod{p^a}
 \tag{2}
$$
for three possibly coincident residues of the same color implies $U\equiv V\equiv W\pmod{p^{\lfloor a/4\rfloor}}$. We also need a full precision version. For any $a\ge1$ we can force equality modulo $p^a$ using $\exp(O(a+\log p))$ colors.

For $0\le j\le a$ and $0\le s\le m$ put
$$
 \rho_{j,s}(u)=\{q^s\lambda^j u/p^a\},\qquad
 v_{j,s}(u)=\lfloor q\rho_{j,s}(u)\rfloor\quad(s<m),
$$
where braces denote fractional part. Record which of eight equal half-open subintervals of $[0,1)$ contains each $\rho_{j,s}$. For a monochromatic solution of (2),
$$
 \rho_{j,s}(U)-\rho_{j,s}(V)-\rho_{j+1,s}(W)+\rho_{j+1,s}(V)
$$
is integral and has absolute value below $1/4$, hence is zero for $j<a$. Subtract the identity at $s+1$ from $q$ times the identity at $s$. We obtain
$$
 v_{j,s}(U)-v_{j,s}(V)=v_{j+1,s}(W)-v_{j+1,s}(V).
$$
The digits at $j=a$ vanish. For $f_{u,s}(z)=\sum_{j=0}^{a-1}v_{j,s}(u)z^{a-1-j}$ this gives
$$
 f_{U,s}=(1-z)f_{V,s}+z f_{W,s}-z^a(v_{0,s}(W)-v_{0,s}(V)).
 \tag{3}
$$
If $p^b$ divides $W-V$ but $p^{b+1}$ does not, with $b<a$, then for $j=a-1-b$ the two fractions at $s=0$ differ by a nonzero integral multiple of $1/p$. Thus some digit at that $j$ differs, since the $m$ digits give $\lfloor p\rho_{j,0}\rfloor$ in base $q$. This uses only that $b_0$ is a unit, even for composite $p$.

Choose a positive integer $D_0$ and put $\delta=1/D_0$. Record also the two rational numbers
$$
 \int_0^\delta z^i\sum_{s=0}^{m-1}f_{u,s}(z)^2\,dz
 \qquad(i=0,1).
$$
They lie in $[0,ma^2q^2]$ and their denominators divide $D_0^{2a}\operatorname{lcm}(1,\ldots,2a)$. The least common multiple is $\exp(O(a))$, since the quotient of the least common multiples up to $2n$ and $n$ divides $\binom{2n}{n}$ by counting prime powers, and we can iterate at powers of two. With $F_s=(1-z)f_{V,s}+zf_{W,s}$, equality of both recorded moments gives
$$
 I=\int_0^\delta z(1-z)\sum_s(f_{W,s}-f_{V,s})^2\,dz
   =\int_0^\delta\sum_s(f_{U,s}^2-F_s^2)\,dz.
 \tag{4}
$$
For full precision use $m=1$, $q=p$, $D_0=1$ and additionally record $v_{0,0}$. Then (3) gives $I=0$, hence equality of the polynomials for $W,V$ and equality of their residues. Now use (2) for $U$. The interval records, moments and one digit together have the claimed cost.

For partial precision take
$$
 D_0=\left\lceil 2^{40}(16m q^2)^{2/a}\right\rceil .
$$
Since $a\log D_0=O(a+\log m+\log q)$ the number of colors is $\exp(O(am+\log q))$, including at most $8^{(a+1)(m+1)}$ interval records. On $[0,\delta]$ the polynomials have absolute value at most $2q$. Equations (3) and (4) give $I\le4m q^2\delta^{a+1}$.

We use the following elementary estimate for any polynomial $g$ of degree below $a$, with $a\ge2$ and $0\le b<a$,
$$
 |[z^b]g|\delta^b\le256^a\left(\int_{1/2}^1 |g(\delta t)|^2\,dt\right)^{1/2}.
 \tag{5}
$$
Write $J$ for the integral. For $i=1,\ldots,a$, choose $t_i$ in the first half of the $i$th of $a$ equal intervals partitioning $[1/2,1]$, with $|g(\delta t_i)|\le2\sqrt{aJ}$ by averaging. Then $|t_i-t_j|\ge |i-j|/(4a)$. Lagrange interpolation bounds each coefficient of $g(\delta t)$ by
$$
 2\sqrt{aJ}\sum_{i=1}^a\frac{(8a)^{a-1}}{(i-1)!(a-i)!}
 =2\sqrt{aJ}\frac{(16a)^{a-1}}{(a-1)!}\le256^a\sqrt J.
$$
Here each numerator before division by the spacings has coefficient sum in absolute value at most $2^{a-1}$, and $(a-1)!\ge((a-1)/e)^{a-1}$.

If $W,V$ disagree at the required partial precision, take $b<\lfloor a/4\rfloor$ as in the digit argument. Some $g=f_{W,s}-f_{V,s}$ has $|[z^b]g|\ge1$. By (5), just this summand in (4) on $[\delta/2,\delta]$ gives
$$
 I\ge \tfrac14\delta^2\,2^{-16a}\delta^{2b}.
$$
We would have $1\le16m q^2 2^{16a}\delta^{a-1-2b}$, impossible since $a-1-2b\ge a/2$ and $D_0^{a/2}\ge2^{20a}16m q^2$. This proves the partial precision assertion by (2).

## 3. Colors for interval centers

Let $p=3^R$ with $R$ a power of two, let $d\ge8$ be a power of two and put $P=p^d$. All divisions by two in congruences use its modular inverse. For every integer $l$ coprime to $p$ we can color the integers periodically modulo $P$ with $\exp(O(d+\log p))$ colors so that
$$
 lp(t-y)\equiv(y-x)(1+p(x+y-l)/2)\pmod P
 \tag{6}
$$
for three centers $x,y,t$ of one color implies $x\equiv y\equiv t\pmod P$.

Start by recording the residue modulo $p^4$. Suppose the precision already forced is $h$, and write $x=s_0+p^h U$, $y=s_0+p^h V$, $t=s_0+p^h W$ with $0\le s_0<p^h$ common. For $a\le\min(h,d-h)$ reduce (6) modulo $p^{h+a}$ and cancel $p^h$. This gives (2) with
$$
 \lambda\equiv -lp(1+p(2s_0-l)/2)^{-1}\pmod{p^a}.
$$
Choose a representative $p$ times a unit. The next coloring of each integer uses its own lower residue $s_0$ to select the rule for the digits above it. The same palette can be used for every $s_0$ since the previously recorded colors already force coincidence of these lower residues on a solution.

While $h<d/2$ apply partial precision with $a=h$. For $a\ge R$ take $m=1$. Otherwise take the least power of two $m\ge\sqrt{R/a}$. In either case $m\mid R$ and $q=3^{R/m}$ works. The logarithm of the color count at this step is $O(a+\sqrt{a\log p})$. Replace $h$ by $h+\lfloor h/4\rfloor$. These precisions grow at least geometrically with ratio $8/7$, so the total logarithmic cost is $O(d+\sqrt{d\log p})$. At $h\ge d/2$ finish with full precision on $a=d-h$ further digits. Including the initial record, the total logarithmic cost is $O(d+\log p)$.

## 4. Deleting forbidden indices

Put
$$
 g(n)=pn+1,\qquad L=1+2p^{3d/4},\qquad V=p^{d/4-1}.
$$
Given a finite integer interval $J$ and forbidden set $B\subseteq J$, we can retain all but at most
$$
 2P+O(L|B|)
 \tag{7}
$$
indices of $J$ while avoiding $B$ as follows. The retained indices are representatives of ordered disjoint intervals in $J$, called packets, of lengths $1$ or $L$. In a packet of length $l$ and center $x$ the representative $r$ satisfies $g(r)\equiv l g(x)\pmod P$. The total of $g$ over intervening unused indices between packets is zero modulo $P$. Thus the sum of $g$ on any consecutive list of representatives is congruent to its sum over the entire span of their packets.

Indeed a packet $[a,a+L)$ can have representative $a+c$ if $0\le c<L$ and
$$
 c\equiv(L-1)a+\binom{L}{2}+(L-1)/p\pmod{P/p},
$$
by summing $g$. The gcd of $L-1$ and $P/p$ is $p^{3d/4}$. Choose $c$ in $[0,p^{3d/4})$ congruent to $\binom{L}{2}+(L-1)/p$ modulo that gcd. Then the admissible starts form one residue class $a_0\bmod V$.

Divide the integer line into blocks of length $P$ with uniform random origin modulo $P$. Discard the partial end blocks, costing at most $2P$. Any whole block may be discarded because its sum is zero modulo $P$. Discard full blocks with a forbidden site within $L$ places of either end. Their expected cost is $O(L|B|)$ by the union bound.

In each other full block choose uniformly one of the layouts whose long packet starts on the integer line are
$$
 a_0+rV+(L+V-1)\mathbb Z,\qquad
 0\le r<M,\qquad M=(L+V-1)/V.
$$
All starts are permissible since $V\mid L-1$. The gap between packets has length $V-1$. For each site at most one layout leaves it in a gap and at most one makes it a representative. Discard the block if either happens to a forbidden site. This costs in expectation at most $2P|B|/M=O(L|B|)$, since $M=1+2p^{d/2+1}$.

In surviving blocks use exactly the long packets containing forbidden sites, wholly inside their block by the boundary precaution. Use singleton packets everywhere else. Keeping just the representatives costs at most $L|B|$ further indices. Some realization costs at most the expected total. This proves (7) and the congruences.

## 5. Encoding the colors in prefix sums

In one stage the reference list consists of $g(n_i)$ for increasing selected indices. Each entry has a label $\eta_i$ consisting of its packet length $l$ and the color from Section 3 of its center for that length. An isolated initial entry is a singleton. Record at each prefix $i$, including the empty prefix,
$$
 (i\bmod 2,\eta_i,\eta_{i+1}),
$$
using a special symbol for a missing neighbor. The possible records can be numbered in $[0,M_0)$ for some $M_0=\exp(O(d+\log p))$ fixed before selecting indices. Encode record number $r$ by $e(r)=2M_0^2r+r^2$. Each nonzero ordered code difference determines the two records. The linear part determines the difference of their numbers, as two differences of squares vary by less than $2M_0^2$. The nonzero difference and the difference of squares then determine their sum.

Put $D=32M_0^3$, and let $E_i$ be the code at prefix $i$. Replace the reference value at position $i$ by
$$
 Dg(n_i)+E_i-E_{i-1}.
 \tag{8}
$$
Since $0\le E_i<D/8$, strict increase is preserved. By telescoping, each consecutive sum differs from $D$ times its reference sum by less than $D/8$. Equality of a term and a block in the stage forces equality of reference sums and equality of the two ordered code differences. The target code difference is nonzero by parity. Thus the first and last entries of the block both have the label of the target.

In particular, if the source is in a single interval constructed in Section 4, its first and last packet centers $x,y$ and the target center $t$ have the same color and packet length $l$. The span of the source packets has length $y-x+l$ and midpoint $(x+y)/2$. Reducing the reference equality modulo $P$ gives
$$
 (y-x+l)(1+p(x+y)/2)\equiv l(1+pt)\pmod P.
$$
This is (6), so $x\equiv y\equiv t\pmod P$. In particular distinct source endpoints have centers separated by a positive multiple of $P$.

## 6. Appending a stage

Suppose an old finite admissible sequence has sum below a sufficiently large power of two $X$. Its length $b$ is less than $\sqrt{2X}$. Write $Z=\log X$, $S=\log Z$. Take $p$ the least number of the form $3^{2^j}$, $j\ge0$, at least $\exp(\sqrt S)$, and $d$ the least power of two at least $8\sqrt S$. Then
$$
 Z^8\le P\le Z^{32},\qquad L\ll P^{3/4},\qquad Dp\le\exp(O(\sqrt S)).
 \tag{9}
$$
Use $K=\lfloor Z/(10\log 8)\rfloor$ layers, with $N_i=X8^{i-1}$ for $1\le i\le K$, so $N_K\le X^{1.1}$. In each layer take one initial index in $[N_i,5N_i/4]$ followed by a core in $[3N_i/2,2N_i)$. We choose all indices and packets before applying (8).

Independently of the eventual codes, actual terms in layer $i$ lie strictly between $DpN_i$ and $2DpN_i$. Thus a block summing to a stage term has at most $H=2N_K/X\le2X^{1/10}$ stage entries. If the block is in layer $j<i$ and its target in layer $i$, its length is at most $2R_{ij}$ where $R_{ij}=N_i/N_j$.

Before choosing layer $i$, forbid indices $n\in[N_i,2N_i)$ by two rules.

First, for each earlier core $j<i$, take all consecutive blocks of its retained list of lengths from $2$ to $2R_{ij}$ with first and last packet centers congruent modulo $P$. Forbid $n$ if $g(n)$ equals such a reference sum. By Section 5 this suffices for sources in a single earlier core. If the ordered centers there are $x_1<\cdots<x_w$, for fixed first position $r$ at most
$$
 (x_{\min(w,r+2R_{ij})}-x_r)/P
$$
later endpoints are possible. In summing over $r$, each gap between successive centers is counted at most $2R_{ij}$ times. Thus this core costs at most $2R_{ij}N_j/P=2N_i/P$, regardless of its deleted indices.

Second, consider source blocks among earlier terms crossing from the old sequence into the stage or crossing a boundary between the pieces of the stage built so far. The pieces are the individual initial entries and cores. Only use blocks with at most $H$ stage entries. If $s$ is the actual sum of the old part, zero when absent, and $G$ the stage reference sum, forbid every $n$ with
$$
 |Dg(n)-s-DG|\le D/2.
 \tag{10}
$$
At most one index is forbidden per block. The bound on code differences makes this sufficient, even before the codes are fixed. There are at most $bH$ blocks using an old suffix. For a block wholly in the stage and crossing a given boundary, specify its two positive lengths on either side. This costs at most $H^2$ choices per boundary.

The total forbidden count is at most $2KN_i/P+bH+2KH^2=o(N_i)$ uniformly. Choose the initial index outside this set. For the core, also apply (10) to every source consisting of a nonempty suffix of the preceding sequence followed by that initial entry, subject to the same bound on stage length. This adds at most $b+H$ indices, since a suffix beginning before the stage contains all earlier stage entries.

Apply Section 4 to the core with these exclusions. The discarded fraction is at most
$$
 O\left(\frac P{N_i}+L\left(\frac K P+
 \frac{bH+2KH^2+b+H}{N_i}\right)\right)=o(1).
$$
Indeed $LK/P\ll Z/P^{1/4}\le1/Z$ and all other errors vanish by (9), $N_i\ge X$ and the bounds on $b,H$. At least $N_i/3$ core terms survive for large $X$.

Now apply (8) to the stage. The new sequence is strictly increasing. An old block has sum below $X$. The two main exclusions handle all sources before the target layer, since an isolated initial term alone cannot be a source of length at least two. A source using exactly one term in the target layer and at least one earlier term must end at the initial entry and is covered by the suffix exclusion. Two terms in that layer already exceed every possible target in it. This proves admissibility. There are $O(N_K)$ stage terms below $2DpN_K$, so the new total sum, including the old sequence, is below $X^3$ for large $X$.

## 7. Infinite sequence

Start with any prescribed finite admissible prefix, possibly empty, and append stages with $X_t=2^{3^t}$ for all sufficiently large integers $t$ in order. Choose the first stage large enough that its parameter exceeds the sum of the prescribed prefix. The total sum bound passes to the next stage. Every possible violation would occur at a finite stage. The reciprocal sum in stage $t$ is at least
$$
 \frac{K}{6Dp}\ge(\log X_t)\exp(-O(\sqrt{\log\log X_t})).
$$
For $X_t\le x<X_{t+1}$ the entire preceding stage lies below $x$ and $\log X_{t-1}\ge(\log x)/9$. This gives (1). Conversely stage $t$ contributes at most $O((\log X_t)/(Dp))=o(\log X_t)$ since $p\to\infty$. Summing these upper bounds using the geometric growth of $\log X_t$ proves logarithmic density zero.

The proof requires no computational assumptions. This is a written argument generated with OpenAI Codex (GPT-6) and checked by separate Codex agents. It has no Lean formalization or external peer review.

## References

[1] P. Erdős, *Some of my forgotten problems in number theory*, Hardy–Ramanujan Journal 15 (1992), pp. 42–43, (19)–(20) and the following suggestion.

[2] C. Davis and OpenAI Codex, *Consecutive sums and a question of Erdős on reciprocal growth*, online proof, December 2026.

[3] P. Erdős, *Some old and new problems on additive and combinatorial number theory*, Annals of the New York Academy of Sciences 555 (1989), pp. 181–186, (20)–(23).

[4] P. Erdős, *Some new problems and results in number theory*, Lecture Notes in Mathematics 938 (1982), Section 5, pp. 56–57.

[5] C. Davis and OpenAI Codex, *Long dense intervals and the lengths needed in Erdős's consecutive-sum problem*, research note, December 2026.
