# A planar density for the two proper sums in Erdős problem 460

DotCSV, 18 December 2026. Partial result on Erdős problem 460.

## 1. Theorem and notation

This is a companion to our note *Probability densities for the proper sums in Erdős problem 460*, referred to as I. We use the uniform sieve properties, path estimates and diagonal smoothing of I, Sections 2, 3 and 6.

For $n\ge2$ scan $0<d<n$ upwards. Accept $d$ if $n-d$ is coprime to every $n-e$ with $e$ previously accepted. Start empty in A, with zero in B. Sum $1/d$ over accepted distances with some prime $p\le d$ dividing $n-d$ to obtain $S_A(n),S_B(n)$. Use A from [2] and B from [1], the truncation of [3] and the proper subsum of [4, part (ii)].

**Theorem.** The limiting law of $(S_A(n),S_B(n))$ on any fixed arithmetic progression is absolutely continuous with respect to planar Lebesgue measure.

Benson [5] gives marginal limits and excludes atoms at zero. Our note vpub2k describes the joint support. I gives densities for linear combinations with coefficients of nonzero sum. The difference could still have a singular law given those results alone. We use disagreements between the scans to vary this coordinate separately. In particular any fixed closed set of area zero contains the finite pair with relative natural density zero in each progression. Closedness matters here since every finite pair is rational. Divergence of the total or complementary sum remains open in these notes.

Take independent uniform residues $h_l$ indexed by primes. Each scan accepts distances unless they conflict with an earlier accepted one, a conflict meaning both match $h_l$ at some $l$. Proper distances match some $l$ at most the distance. By I, Section 1, the limiting pair consists of the two random proper sums $S_A,S_B$, conditioning on the fixed prime residues for progressions. This conditioning preserves absolute continuity. Put
$$
          D=S_A-S_B,\qquad Y=S_A+S_B.
$$
Let $\Delta(a)$ be the membership indicator of A minus that of B at $a$, including $\Delta(0)=-1$. Call $\Delta(a)\ne0$ a disagreement. All positive disagreements are proper since otherwise both scans would accept. Thus $D=\sum_{a>0}\Delta(a)/a$, absolutely convergent almost surely.

Let $\mu$ be the law of $(D,Y)$, $G_s$ a centred normal density with standard deviation $s$, and $\mu_{s,t}=\mu*(G_s\otimes G_t)$. Translation by $(u,v)$ of the product kernel costs $O(\min(1,|u|/s+|v|/t))$ in $L^1$ by its first derivatives. With $R\to\infty$, $H=\log R$ and $\lambda=.999$ take
$$
      s=R^{-1},\qquad s'=R^{-\lambda},\qquad
      t=R^{-.4},\qquad t'=R^{-.4\lambda}.
$$
It suffices to prove
$$
            \|\mu_{s,t}-\mu_{s',t'}\|_1\ll H^{-.005}.            \tag{1}
$$
Indeed along $R=\exp(\lambda^{-j})$ this is summable and each primed scale is the previous unprimed one. The convolutions converge in $L^1$ and weakly to $\mu$.

## 2. Old disagreements multiply

Write
$$
 Z=H^{10},\quad V_0=\exp(H^{1/4}),\quad V=\exp(H^{1/2}),\quad
 M=\lfloor H^{.03}\rfloor,\quad K=\lfloor H^{.98}\rfloor,
$$
$$
        P_0=R^{.98},\qquad P_1=R^{.99},\qquad T=R^{1.2}.
$$
Select the first $M$ disagreements $a\in(V_0,V]$ avoiding all prescribed classes through $Z$, taking the empty set if insufficient. The set $\mathcal A$ is determined by residues through $V$.

Recall from I that, except with probability $O(B^{-8})$ at dyadic scale $B$, in both scans each prime through $w_B=B/(\log B)^{2+10^{-5}}$ has been used before $B$, so accepted vertices in $[B,2B)$ avoid these classes. We also use the rank property I(ii) of Section 2. Put $w(b)=w_B$ for $B\le b<2B$.

We claim $\Pr(\mathcal A=\varnothing)\ll H^{-.02}$. Begin with a pool containing zero. Run stages $x\to x^2$ starting at $V_0$ while the upper endpoint is at most $V$. There are at least $.3\log H$ stages. With $n$ old vertices through $x$ chosen using coordinates through $x$, stop if $n\ge M+1$. Among $x^{1.1}<q\le x^{1.8}$ test whether $h_q$ belongs to the pool. Given the past the count $J$ is a sum of independent Bernoulli variables with mean $m=n\sum 1/q\ge .4n$ by Mertens.

Each hit forces a new disagreement in $(x,x^2]$ on the uniform good event. One scan used $q$ at the old vertex. The other must use it by the greatest dyadic integer at most $x^2$, and cannot do so elsewhere through $x$. The resulting disagreement avoids the classes through $Z$. For each new position $b$ and old $a$, at most one eligible $q$ divides $b-a$. Thus two hitting primes give the same position only with conditional probability at most $n^2 x^2 x^{-2.2}$ per stage, by summing over ordered old pairs and positions before imposing goodness. These errors and the probability of failure of uniformity at scales starting with the dyadic block of $V_0$ beat every negative power of $H$.

Abort on missing, coincident or ineligible new vertices, using only data through $x^2$, otherwise append the $J$ new vertices. Give the pool weight $1/n$ while live and zero when stopped or aborted. Its expected next weight is at most
$$
   \mathbb E\frac1{n+J}\le\frac1n
       \left(1-\frac{m^2}{nm+m^2+m}\right)\le\frac5{6n}
$$
by Cauchy–Schwarz on $\mathbb E[J/(n+J)]$ and the bound $\mathbb E J^2\le m^2+m$. Thus the probability of still being live at the end is at most $(M+1)(5/6)^{.3\log H}\ll H^{-.02}$, proving the claim.

## 3. Marks in short intervals

Here $P_0<p\le P_1$ ranges over primes and $k$ over even integers $2\le k\le K$. For integers $0\le a\le V$ write $f=a+kp$ and
$$
 I_{p,a,k}=\mathbf1_{\{ f\not\equiv h_l\bmod l\ \forall\text{ primes } l\le T,\ l\ne p\}},
 \qquad
 c_k=\prod_{Z<l\le T}(1-1/l)\prod_{2<l\le Z,\ l\nmid k}(1-1/(l-1)).
$$
By Mertens, $c_k\asymp B(k)/H$ with the bounded-average product $B(k)$ of I, Section 3. Hence $\sum_k c_k\asymp K/H$.

Partition $(P_0,P_1]$ successively into $(X,X+W]$ with $W=X^{.95}$. A possible shorter final interval is negligible in sums weighted by $1/p$, costing $O(R^{-.04})$ even times fixed powers of $H$. Except with probability $\ll\exp(-H^2)$, simultaneously in all full intervals, all $0\le a\le V$ avoiding the classes through $Z$, all $k$ and every integer $1\le i<k$,
$$
   \sum_{X<p\le X+W} I_{p,a,k}=c_k W/\log X+O(W/H^3),          \tag{2}
$$
$$
   \sum_{X<p\le X+W} I_{p,a,k}\mathbf1_{\{a+ip\ \text{avoids } Z<l\le R^{.97}\}}
                \ll\frac{W}{\log X}(\log H/H)^2.                \tag{3}
$$

Condition only on residues through $Z$. For such $a$, each $l\le Z$ dividing $k$ imposes no restriction, including 2. At every other small prime the variable $p$ must avoid one nonzero class. The count after these tests is
$$
   \frac{W}{\log X}\prod_{2<l\le Z,\ l\nmid k}(1-1/(l-1))+O(W/H^6).
$$
Indeed apply Perelli, Pintz and Salerno [6, (2) and Theorem] with $\theta=.95,\ \psi=.1,\ A=12$. For moduli through $X^{.05}$ the sum of maximal reduced-class errors for the von Mangoldt count is $O(W/\log^{12}X)$. Removing higher prime powers costs $O(X^{.55}\log^2 X)$ in total. Use the two Bonferroni truncations at successive orders near $\log H$. Each squarefree modulus occurs once per truncation with a single reduced class, and is at most $Z^{\log H+3}=X^{o(1)}$. The main term tail divided by $W$ is $O(H^{-12})$ since the degree $j$ elementary symmetric sum is bounded by $(C\log\log H)^j/j!$. Use $\log p=\log X+O(X^{-.05})$.

For (2) multiply the small-prime count by the remaining survival probability $\prod_{Z<l\le T}(1-1/l)/(1-1/p)$ termwise. For (3) the two positions differ by $(k-i)p$, free of prime factors in $(Z,R^{.97}]$. Survival there costs $\prod(1-2/l)\ll(\log H/H)^2$, and the prime count is $O(W/\log X)$ by [6]. These bounds on conditional means suffice. Changing one larger $h_l$ affects at most $4(W/l+1)$ entries since $i,k<l$. The sum of squares is $O(W^2/Z+T)=O(W^2/H^{10})$. Bounded differences at threshold $W/H^3$ cost $2\exp(-cH^4)$ per test. Union bound over all intervals and parameters. This uniform argument precedes selection of $\mathcal A$.

## 4. Weighting by the number of marks

A mark requires $a\in\mathcal A$, $h_p=a$ and $I_{p,a,k}=1$. Write
$$
   L=\int_{P_0}^{P_1}\frac{db}{b\log b}=\log(.99/.98),
   \qquad \Lambda=ML\sum_k c_k\asymp H^{.01},
$$
$$
 N_m=\sum_{p,a,k}\mathbf1_{\{h_p=a\}} I_{p,a,k},
       \qquad A_m=\sum_{p,a,k} I_{p,a,k}/p
$$
where $a\in\mathcal A$. By (2), $A_m=\Lambda+O(MK/H^2)$ on success of selection and the uniform estimates. Indeed freeze $1/p$ at $1/X$ with relative error $O(X^{-.05})$, use $\sum_X W/X=O(H)$ and compare with the integral. Always $A_m\ll MK$, and it vanishes on failed selection. Thus $\mathbb E|A_m/\Lambda-1|\ll H^{-.02}$.

Call a mark defective if for some $1\le i<k$ the position $a+ip$ avoids all primes in $(Z,R^{.97}]$. Its expected count even with multiplicity in $i$ is
$$
                  \ll M K^2(\log H/H)^2.                      \tag{4}
$$
Indeed the tests other than $h_p=a$ and the selection are independent of $h_p$, as is the selection. Integrate out that residue first and sum (3) with weight $1/p$, using the trivial bound on the exceptional event.

We claim
$$
                \mathbb E|N_m/\Lambda-1|\ll H^{-.005}.           \tag{5}
$$
Write $N_m-A_m=\sum_p Z_p$. Conditional on all other residues the $p$ summand is centred with variance at most $p^{-1}\sum_{a\in\mathcal A}(\sum_k I_{p,a,k})^2$. Summed and averaged, the diagonal terms in $k$ cost $\mathbb E A_m$ and the others at most twice (4), since the smaller index is an earlier survivor. This totals $O(\Lambda)$.

For distinct $p,q$ condition on everything else. In a term of $Z_p Z_q$ with indices $(a,k),(b,j)$ the indicator for $p$ depends on $h_q$ only by excluding $a+kp$ at $q$, and conversely. The absolute conditional expectation including centred factors is therefore at most
$$
   \frac{(\mathbf1_{\{q\mid a+kp-b\}}+1/q)
         (\mathbf1_{\{p\mid b+jq-a\}}+1/p)}{pq}.
$$
For fixed $p,a,b,k$ the first divisibility can hold for at most one $q$ since $0<a+kp-b<P_0^2$. Bound the second parenthesis by two. The same selected set can be used in summing since it is fixed through $V$. Thus the total is $O(M^2 K^2/P_0)$ by Mertens. This proves $\mathbb E(N_m-A_m)^2\ll\Lambda$, implying (5).

## 5. When can the difference change?

Write $D',Y'$ after replacing only the residue at $p$. We need two estimates.

For a fresh uniform replacement at $R^{.406}\le p\le2R^{.406}$,
$$
                  \mathbb E\min(1,R|D'-D|)\ll R^{-.05}.         \tag{6}
$$
For each fixed integer $0\le a\le V$, $P_0<p\le P_1$ and even $2\le k\le K$, put $f=a+kp$. Let $J$ denote the event that $a\in\mathcal A$, $I_{p,a,k}=1$ and every $a+ip$, $1\le i<k$, matches some class at $Z<l\le R^{.97}$. For the fixed replacement $h'_p=a$,
$$
 \mathbb E\left[\mathbf1_J\min\left(1,
    R\left|D'-D+\frac{\Delta(a)}f\right|+ R^{.4}|Y'-Y|\right)\right]
                         \ll R^{-.05}.                          \tag{7}
$$

Take $N$ dyadic with $N\le R^{.02}<2N$. Use both uniform properties of I, Section 2, from $N$ on for both systems. Failure costs $O(N^{-8}+p^{-7})$. Below $p/2$ the dyadic tests do not involve $p$, above that range fixing its residue costs at most a factor $p$.

For enumeration alone fix both residues at $p$. Use the relaxed paths of I, Section 3, with labels other than $p$. An increasing edge to $b$ requires an unused prime $q>w(b)$ matching both vertices, with $b$ passing the rank test in one system. Require ordinary avoidance through $w(u)$ at each vertex $u\ge N$. One kind of path starts anywhere in $[0,N)$, with first child at least $N$. The other starts at a seed $g\ge p$ in either $p$-class. Include length zero.

For $B\ge p/2$ the expected number of pairs of these types with disjoint labels ending at vertices $\le2B$ is
$$
      \ll N(2B)^{2\theta}\sum_{\substack{p\le g\le2B\\g\ {\rm seed}}}g^{-\theta}
      \ll N B^{1+\theta}/p,\qquad \theta=1/10 .
$$
This uses the interleaving estimate of I and the two progressions starting at $p$ or later. We never condition the path enumeration on goodness.

A common vertex or common label through $T$ forces two disjoint-label prefixes with distinct endpoints linked by a fresh matching prime. Indeed minimize combined length up to contact. For a common label cut before both occurrences. For a common vertex remove the last edge reaching it from below $N$. If its label occurs in the other path use the common-label truncation. For maximum endpoint $b$ the linking prime exceeds $w(b)$, divides the nonzero endpoint difference and has not been inspected. Here $b\ge p$ since the seed path retains at least its first vertex. At most one prime is possible since $w(b)^2>b$. For $B\le b<2B$ its match costs $O(\log^3 B/B)$. Sum over dyadic $B$ to bound contact probability by
$$
               O(N T^\theta\log^3 T/p)=O(R^{-.2}).
$$

A disagreement at $d\ge N$ traces back along disagreements to below $N$, since a common blocker would exclude $d$ from both scans. Acceptance alternates, so edge labels are distinct. This path may use $p$. A decision changed between systems within one convention can occur only at $d\ge p$ and traces back to a seed without using $p$, by I, Section 3. Thus on goodness without contact a change in $\Delta(d)$ through $T$ requires a disagreement path using $p$. Otherwise a nonzero disagreement and a changed decision there would yield two ordinary paths meeting at $d$.

In a system with uniform $p$-residue an edge at $p$ in such a disagreement path has a matching parent. If the parent is $\ge p$ it is itself a seed reached from below $N$ without $p$, a contact. Below $p$ the disagreement set is independent of that residue. On goodness it lies among the vertices below $N$ and the endpoints below $p$ of relaxed paths from them. Their tests and labels all use primes below $p$. By the weight bound of I the expected size of this superset is $O(Np^\theta)$. Thus a matching parent below $p$ costs $O(Np^{\theta-1})$ outside failure of goodness. Apply this in both systems in (6) and in the original system in (7).

In (7), $a<p$ remains a disagreement after the replacement. On $J$ and goodness no $a+ip$ with $1\le i<k$ is accepted after replacement, since $w(a+ip)\ge R^{.97}$. At $f$ no ordinary prime through $T$ matches and $f<T$. Thus the convention missing $a$ must select $f$, and the other rejects it. Only the edge $a\to f$ can use $p$ in the resulting disagreement paths. It has no descendants through $T$. In the original system $\Delta(f)=0$ outside the exceptions, since an ordinary disagreement path there would meet the length-zero seed path to $f$.

On goodness every accepted match at $p$ occurs before $T$ by reservation at the largest dyadic scale below $T$. So in the uniform systems no disagreement path beyond $T$ can use $p$ either outside the counted exceptions. In the prescribed system on $J$, paths using $p$ continue from $f$ by ordinary edges. For ordinary paths from below $N$, the expected reciprocal weight of endpoints beyond $T$ is $O(NT^{-(1-\theta)})$ by I, Section 3. From fixed $f$ it is $O(f^{-\theta}T^{-(1-\theta)})$, retaining only necessary ordinary avoidance through $w(f)$ at the start and dropping all other conditions of $J$ before enumerating the suffix. Each required endpoint has at least one such path. The exceptional probabilities and $RNT^{-(1-\theta)}\le R^{-.06}$ give (6) and the difference term of (7).

For the sum term, uniformly in the two fixed residues at $p$, the expected absolute change on goodness is $O(1/p)$. At a seed $g$ require ordinary avoidance through $w(g)$ costing $O(1/\log g)$. Descendants cost a further $O((\log\log g)/(g\log g))$ by the last actual edge estimate of I. The same bound applies to a proper seed using an ordinary witness by a match in $(w(g),g]$. Sum over the two progressions. Contributions at seeds using $p$ itself cost at most $1/p$ each, at most one per scan. This proves (7).

## 6. Smoothing both coordinates

First compare $\mu_{s,t}$ and $\mu_{s,t'}$. Follow I, Section 6, for $Y$ with $P=R^{.406}$ and $m=\lceil R^{.015}\rceil$ independent pairs of fresh choices at distinct primes in $[P,2P]$, one choice from each by a fair coin. Before linearizing $Y$, keep $D$ at its original value instead of its simultaneously resampled value. This costs $O(mR^{-.05})$ after either smoothing, by telescoping one prime at a time, (6) and subadditivity of the truncated error. Each intermediate system has the product law.

The comparison in I works with this extra coordinate since after fixing the original sample the first normal kernel is common to both sides with integral one. In detail, the expected linearization error after smoothing is $O(m^2 P^{-1.1}/t)$. Except with probability $O((\log H)/H+(\log P)/m)$ there are $\gg m/\log P$ good pairs giving differences comparable to $1/P$ in $Y$. Freeze the other coins. Replacing the good sign terms by normals costs $O(m/(Pt)^3)$, and changing the smoothing variance costs $O((t'P)^2\log P/m)$. Thus
$$
                 \|\mu_{s,t}-\mu_{s,t'}\|_1\ll(\log H)/H .
$$

Next fix $u=s$ or $s'$ and write
$$
        F_u(d,y)(x,z)=G_u(x-d)G_{t'}(z-y).
$$
Multiply by $N_m/\Lambda$ before convolution. By (5) the $L^1$ error is $O(H^{-.005})$. The new function equals
$$
     \frac1\Lambda\mathbb E\sum_{p,a,k}
         \frac{I_{p,a,k}(h)}p F_u(D(h_{p=a}),Y(h_{p=a})),       \tag{8}
$$
since all mark tests except $h_p=a$ are independent of $h_p$ and we integrate that coordinate first. In particular $a\in\mathcal A$ as before.

In (8) replace the arguments of $F_u$ by
$$
                   D(h)-\Delta(a)/(a+kp),\qquad Y(h).
$$
Defective marks cost at most twice their normalized expected count, $O(H^{-.02}(\log H)^2)$ by (4). For all others apply (7) for each fixed $a$, including the event of selection. The total error is
$$
       \ll \Lambda^{-1}(V+1)K\sum_{P_0<p\le P_1} R^{-.05}/p
                       =R^{-.05+o(1)} .
$$

Now $D(h),Y(h)$ are common to all the terms at each fixed $h$. For each $a,k$ replace the sum over primes with the new arguments by
$$
        c_k\int_{P_0}^{P_1}
           F_u\left(D(h)-\frac{\Delta(a)}{a+kb},Y(h)\right)
                                \frac{db}{b\log b}.             \tag{9}
$$
On success in (2), freeze the shift in each full interval at $b=X$. The $L^1$ error per unit mass is $O(RW/(kX^2))=O(R^{-.029})$. Freezing the weights costs relative error $O(X^{-.05})$. The count error by (2) is $O(W/(XH^3))$, summing to $O(H^{-2})$ per $a,k$. Since $MK/\Lambda\ll H$, total normalized error is $O(1/H)$, including the final partial interval. The exceptional event in (2) is harmless by the deterministic mass bound $O(MK/\Lambda)$.

The shift in (9) under $db/(b\log b)$ has density on its support given parametrically by $(a+kb)^2/(kb\log b)$ since $\Delta(a)=\pm1$. This increases with $b$ for large $R$ since $a\le V=o(P_0)$. Including both endpoint jumps its total variation is $O(kP_1/H)$. For a function $g$ of bounded variation, $\|g*G_u-g\|_1\ll u\operatorname{Var}(g)$ by the integral translation estimate. Thus changing from $s$ to $s'$ in (9) costs $O(c_k s' kP_1/H)$ in $L^1$. The second coordinate kernel stays the same. With $M\sum c_k/\Lambda=1/L$ the total normalized cost is $O(s'KP_1/H)=O(R^{-.009})$.

Averaging and adding the errors gives $\|\mu_{s,t'}-\mu_{s',t'}\|_1\ll H^{-.005}$. This proves (1) and the theorem by the invertible linear change of coordinates.

## References

I. DotCSV, Probability densities for the proper sums in Erdős problem 460, companion note, 18 December 2026.

[1] P. Erdős, 1977, p. 64.

[2] P. Erdős and R. L. Graham, 1980, p. 91.

[3] T. Bloom, Erdős problem 460.

[4] Google DeepMind, Formal Conjectures, 460.

[5] S. H. Benson, erdos-460, 01ee4f8, ProperLimitingLaw, NoAtomAtZero.

[6] A. Perelli, J. Pintz and S. Salerno, Bombieri's theorem in short intervals, Ann. Sc. Norm. Super. Pisa IV 11 (1984), 529–539.
