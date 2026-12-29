# Densities for Erdős #460

DotCSV · Addendum to [I, c596rq](https://erdosproblemaday.com/submission/c596rq) and [II, amctnc](https://erdosproblemaday.com/submission/amctnc)

Use the notation of I and II. On each fixed progression the proper sums (prime $p\le d$ dividing $n-d$, $0<d<n$) in A and B have a planar limiting density. II uses the scalar argument of I with one coordinate fixed. Neither requires the support theorem.

## 1. Sieve inputs and uniformity (I §§1–2)

I §1 gives the CRT limit with independent uniform prime residues $h_l$. The tail mean is $O(L(H))$, $L(H)=\log\log H/\log H$. In particular the 1 in the cofactor count costs $\ll X^{-1}\sum_{d\le X}\pi(d)/d\ll1/\log X$. On $(H,H^2]$ the deterministic $O(1)$ gives $L^2$ norm $O(\sqrt{L(H)})$, summable at $H=2^{2^j}$.

Use [Iwaniec, Theorem 1 and Table 2](https://doi.org/10.4064/aa-36-2-171-202). Translating one excluded class per prime through $z$ by CRT in $r$ consecutive integers gives remainders $\le1$, product $\asymp1/\log z$ and (1.3) by Mertens. For $z=r^a$, $0<a<1/2$ fixed, level $z^s$ with $2<s<1/a$ gives $f_1(s)>0$ in (1.5) and summed error $O(r^{as})=o(r/\log r)$. For (1.4) use $\min(z,r^{1/4})$ and its square as level.

Use I's $w_B,K_B,\eta$ at dyadic scale $B$. Fix $l\le w_B$ prime and its class. The first $r=\lfloor\log^{2+\eta}B/3\rfloor$ positive representatives are $\le rl<B$. Other primes delete independent uniform index classes by invertibility. One survivor through $B$ suffices for (i) since it is accepted unless $l$ was used already.

Take $1/(2+\eta)<a<1/2$. Through $z=r^a$ at least $c r/\log r$ remain even with a dummy exclusion at $l$ if needed. Through $r$ the conditional mean is still $\gg r/\log r$ by Mertens. Squared oscillations sum to $\ll\sum_{z<j\le r}(r/j+1)^2\ll r^2/z$. Thus the lower tail below half the mean costs $\exp(-c z/\log^2 r)$ by bounded differences. For primes in $(r,B]$ other than $l$, each draw hits at most one remaining index. If $U$ is the event that one index survives and $A$ that a specified set of others is deleted, redrawing hits until they miss that index realizes conditioning on $U$ and preserves $A$. Hence $\Pr(A\cap U^c)\le\Pr(A)\Pr(U^c)$. Iterate. Each survival probability is $\gg\log r/\log B$, giving failure $\le\exp(-c r/\log B)$. Both exponents dominate $\log B$.

For (ii), freeze I's list and $h_q$. The required rejections use distinct $l'\ne q$ since $ql'>2B$, costing $\le(\sum_{w_B<l'\le2B}1/l')^{K_B}=B^{-20+o(1)}$. The union of failures from dyadic $N$ onward costs $O(N^{-8})$ for boundedly many uniform systems. Prescribing one $p$-residue gives $O(N^{-8}+p^{-7})$ since only $B\ge p/2$ can see it.

## 2. Conditional path counts (I §3)

Fix two choices at each of one or two distinguished primes. Other primes are ordinary. On goodness trace changed acceptances back to blockers missing on the accepting side until a seed $g\ge p$ matching either value of the changed prime $p$. Below $p$ decisions agree. A proper-status change alone is a seed. Labels differ from $p$ and are distinct since two scans cannot accept three matched vertices. Within one system trace disagreements similarly to below $N$, allowing $p$.

**Exposure rule.** Count specified increasing paths. Drop decisions and goodness. Require a fresh matching label $q>w(b)$ for each ordinary edge $u\to b$, and rank $\le K_B$ for $b$ in that class on some list at its scale $B$. Require ordinary avoidance through $w(u)$ for $u\ge N$, delaying root tests until first extension. For pairs require disjoint labels and interleave by child, breaking ties by path index.

A history uses only distinguished values, used labels and ordinary primes through the last child's cutoff. For each permitted next block separately expose through $w_B$, including any due parent test. Lists in class $u\bmod q$ are determined. Unused ordinary $q>w_B$ still matches with probability $1/q$. Never test failed alternatives. Drop ordering only in the numerical bound.

For weight $u^{-\theta}$, $\theta=.1$ or $1$, the child-to-parent ratio at $B$ is bounded in expectation by
$$
 (u/B)^\theta\sum_{w_B<q\le2B}\#\{\text{candidates at }q\}/q .
$$
The sum is $O(1)$ by $4K_B$ and Mertens. Thus $B>u^2$ costs $o(1)$ in total. Otherwise $w(u)\ge B^{.1}$ for large $u$. Up to $Q_0=B/\log^{2-\eta}B$ the sum is $\le160\eta+o(1)$ since the reciprocal mass is $(2\eta+o(1))\log\log B/\log B$.

For $Q<q\le2Q$ doubling from $Q_0$ write $b=u+kq$, $1\le k\le2B/Q$. At ordinary odd primes $l\le B^{.1}$ exclude $q=0$ modulo $l$ and also $q=(h_l-u)/k$ if $l\nmid k$. These are distinct by parent avoidance. Apply (1.4) to $x(kx+u-h)$ for $Q<x\le2Q$, with $h$ representing the small classes by CRT. Mertens gives (1.3) in dimension two uniformly. The product is $\ll B_*(k)/\log^2 B$, where
$$
 B_*(k)=\prod_{l\mid k,\ l>2}(1+1/(l-2)),\qquad
 \sum_{k\le y} B_*(k)\le y\prod_{l>2}(1+1/(l(l-2))).
$$
Omitting two primes costs a constant. At level $\sqrt Q$ the sieve parameter tends to 5 and the summed CRT errors are $\ll\sum_{d\le\sqrt Q}2^{\omega(d)}\ll\sqrt Q\log Q$. Summing the resulting bounds with weight $1/Q$ costs $\ll\sum_Q B/(Q\log^2 B)=O((\log B)^{-\eta})$.

Thus $160\eta\,2^\theta/(1-2^{-\theta})<1/5$. Below $N$ give roots weight 1 and require first child $\ge N$, costing $O(N^{-\theta})$. Each step contracts expected weight by $1/5$, or products by $2/5$ by choice of branch. All lengths cost at most twice the initial weight, also after specified prefixes with labels unavailable and exposed cutoff at most the next child's.

For reciprocal weights keep actual acceptance on the last edge only. At most eight accepted children per matching label cost $\le8/\max(u,q)$. Dropping decisions now gives expected ratio
$$
 \ll\sum_{w(u)<q\le u}1/q+u\sum_{q>u}q^{-2}\ll L(u).
$$
Summing relaxed prefixes gives $O(L(g)/g)$ for positive-length actual descendants of $g\ge N$, multiplied by the probability of any retained initial test through $w(g)$ or at distinguished primes.

## 3. Resampling (I §§4–5)

Resample $h_p=a$ to $b$ independently. On I's $E$, $a\ge3$ matches 2, used by distance 0, 1 or 2. Thus $d_0=p+a$ is accepted in both scans, since only $a$ could block it. For $b\ne a$ it ceases to be proper.

Use goodness from the block of $p$. At seeds $g$ retain ordinary avoidance through $w(g)$ there and through $w(p)$ at $d_0$. Given $a,b$ the cost is $\ll1/\log p$ at $d_0$, otherwise $\ll B_*(|g-d_0|)/(\log p\log g)$ since classes merge only at divisors. Descendants cost another $O(L(g)/g)$ by §2. For proper seeds with ordinary witness use the same bound by independent ordinary matches in $(w(g),g]$. In $[U,2U)$, $U=2^jp$, $B_*$ off $d_0$ sums to $O(U/p)$ on the first progression by submultiplicativity, and in expectation on the second by averaging $b$. These errors on $E$ and goodness total in expectation
$$
 \ll\frac{L(p)+\sum_{j\ge0} L(2^jp)/\log(2^jp)}{p\log p}\ll\frac{L(p)}{p\log p}.
$$
New $p$ terms cost $\le1/(Mp)$ per scan beyond $Mp$. In $[p,Mp]$ only $O_M(p/\log p)$ candidates avoid ordinary classes through $w(p)$. Given $E$ and these classes, before imposing goodness, $b$ is uniform. This costs $O_M(1/\log^2 p)$ jointly with $E$. Choose $M$ large for $\epsilon$, discard $a=b$ and failed goodness, and apply Markov for I(1).

Outside probability $O(p^{-2})$ over other coordinates the fraction of $a$ satisfying $E$ is $\gg1/\log p$. Sieve $[p+3,2p)$ through $p^{1/4}$, then the remaining primes through $2p$ except $p$ give mean $\gg p/\log p$ and squared oscillations $\ll p^{7/4}$ as in §1. Conditional Markov on I(1) thus gives success $\gg1/\log p$ outside probability $O_\epsilon(L(p))$.

**Mixed change.** For $p\ne r$ in $[P,2P]$ failed goodness from the block of $P$ costs $O(P^{-4})$ by Cauchy–Schwarz. Above $U=\exp(P^{1/8})$ bound two single $p$-changes averaging $r$ as ordinary. No accepted match at $p$ occurs there by (i). For $g>\sqrt U$ sum $(2/p)O(L(g)/(g\log g))$ as above to get $O(L(U)/P)$. Earlier seeds contribute $\ll P^{-1}U^{-.9}\sum_{g\le\sqrt U}g^{-.1}$ by §2.

Through $U$, nonzero mixed terms require both seed paths, possibly empty. Ordinary prefixes ending through $2M$ have expected count $\ll M/P$ by summing $(2M/g)^{.1}2/p$ or its $r$ analogue. Disjoint-label pairs cost $\ll M^2/P^2$ by §2 and independent seed tests. If the $p$ path uses $r$, its child $b$ satisfies $r\le b\le r\log^3 r$ by $w(b)<r$. Even the prefix list cutoffs are below $r$. Charge $O(\log^3 P)$ expected prefixes, $2/r$ for parent match, $O(\log^3 P)$ children and $O(1/P)$ expected weight per child with ordinary suffixes. Likewise with primes reversed.

Otherwise allow all increasing ordinary matching edges among vertices accepted at any corner. Minimize total length of two branches to a join $f$ followed by one suffix to the target, breaking ties by latest join. Earlier intersection saves a branch segment. Repeated labels on one path allow shortcuts. For a label on a branch and suffix, link its branch parent to its suffix child and join there, shortening or moving the join later. If repeated across branches with children $x<y$, link the parent of $x$ to $y$ and use the continuation from $y$, saving at least the segment from $x$ to $f$. Shortcuts retain the child tests by acceptance and matching. Only a shared label entering $f$ twice can remain.

A common seed costs $\le4/(pr)$ and $O(1/f)$ with suffix, totalling $O(P^{-2}\log U)$. Otherwise cut before both equal incoming labels, or remove one last incoming edge, keeping $f$ on the other branch. The disjoint-label prefixes end at distinct $a<b$. The unused linking prime $q>w(b)$ divides $b-a$ and must match $a$. At most one is possible since $w(b)^2>b$. It is fresh. On $M\le b<2M$ this costs $O(\log^3 M/M)$. If $b=f$ the suffix costs $O(1/M)$. Otherwise at scale $B\ge M$ there are $\le4K_B$ list children at $q>w_B$, with suffix cost $O(1/B)$ each. Expose through $w_B$ and exclude $q$ and all prefix labels in that suffix. Summing dyadically costs $O(\log M/M)$. With the pair count this totals $O(P^{-2}(\log U)^5)$. Mixed indicators have magnitude $\le2$. Thus
$$
 \mathbb E|\delta_p\delta_r S_i|\ll P^{-1.1},
$$
as $L(U)/P\ll P^{-9/8}\log P$ and $P^{-2}(\log U)^5=P^{-11/8}$.

## 4. Scalar smoothing (I §6)

Let $H=\log R$, $\lambda=.999$, $t=R^{-.4}$, $t'=R^{-.4\lambda}$. For $Z_*=\alpha S_A+\beta S_B$, $\alpha+\beta\ne0$, use $m=\lceil R^{.015}\rceil$ distinct primes in $[P,2P]$, $P=R^{.406}$. Choose between two independent replacements per prime by independent fair coins. Simultaneous replacement preserves the law. Linearize as in I. Telescoping increment $j$ across its predecessors costs one mixed change per pair on a product background. Thus either smoothing costs $O(m^2P^{-1.1}/t)$ by translation.

Given the sample, call a pair good for absolute $Z_*$ difference between $|\alpha+\beta|/(4p)$ and $5|\alpha+\beta|/(4p)$. Apply §3 with small $\epsilon$ per prime. Markov on exceptional backgrounds leaves half or more with success probability $\gg1/\log P$ except on probability $O(L(P))$. Conditional independence and variance at most the mean give $\gg m/\log P$ successes except for another $O(\log P/m)$.

Freeze the pairs and bad coins. The linearized value is a constant plus independent signs with coefficients equal to half the good differences. Replace signs by independent normals matching variance. Taylor expansion of the smoothed translate through degree two cancels the first two moments. The integrated error per term is $\ll P^{-3}\|G_t^{(3)}\|_1\ll(Pt)^{-3}$, also valid at $t'$. The common pre-smoothing variance is $\gg m/(P^2\log P)$. Since $\|\partial_v G_{\sqrt v}\|_1\ll1/v$, the two smoothed normals differ by $O((Pt')^2\log P/m)$. The three errors have powers of $R$ equal to $-.0166,-.003,-.0022$, the last with a logarithm. Exceptional cases cost at most twice their probability. This proves I(4), $O((\log H)/H)$. A common kernel in another coordinate may depend on the original sample.

## 5. Disagreements and marks (II §§2–4)

Use II's parameters and tests. Put $D=S_A-S_B$, $Y=S_A+S_B$, $s=R^{-1}$ and $s'=R^{-\lambda}$. Then $D=\sum_{d>0}\Delta(d)/d$ since both scans accept rough points.

Start at zero. At stages $x\to x^2$ the $n\le M$ old disagreements use data through $x$. Hits by $x^{1.1}<q\le x^{1.8}$ have conditional mean $m\ge .4n$ since $\log(1.8/1.1)>.4$. On goodness the missing scan uses $q$ before the dyadic floor of $x^2$, hence above $x$ by uniqueness below $q$. This disagreement avoids classes through $Z$. Two hits at one vertex require distinct primes determined by it and two old vertices since each difference is below $x^2$. Before imposing goodness this costs $\le n^2x^{-.2}$. Abort on actual failures using data through $x^2$ only. The next weight, zero if stopped or aborted, has conditional mean
$$
 \le E(1/(n+J))\le n^{-1}(1-m^2/(nm+m^2+m))\le5/(6n)
$$
by Cauchy–Schwarz and $\operatorname{Var}J\le m$. At least $.3\log H$ stages give failure $O(H^{-.02})$ since $.03+.3\log(5/6)<-.02$ and collision and sieve errors are smaller.

Condition only through $Z=H^{10}$, uniformly for eligible $a\le V$ before selecting $\mathcal A$. For even $k$, primes $l\le Z$ not dividing $k$ exclude one nonzero class of $p$. For $W=X^{.95}$ apply [Perelli–Pintz–Salerno (2) and Theorem](https://www.numdam.org/article/ASNSP_1984_4_11_4_529_0.pdf#page=2) with $x=z=X$, $\theta=.95>3/5$, $\psi=.1<\theta-1/2$, $A=12$. This covers moduli through $X^{.05}$. Each Bonferroni truncation near $\log H$ uses each modulus once with one reduced class and $d\le Z^{\log H+3}=X^{o(1)}$. Total Mangoldt error is $O(W/\log^{12} X)$. Prime powers cost $O(X^{.55}\log^2 X)$ and the symmetric tail is $\le\sum_{j\ge\lfloor\log H\rfloor}(C\log\log H)^j/j!\ll H^{-12}$. Use $\log p=\log X+O(X^{-.05})$.

For II(2) multiply each surviving term by $\prod_{Z<l\le T}(1-1/l)/(1-1/p)$ in expectation. For II(3), $(k-i)p$ has no prime divisor in $(Z,R^{.97}]$, so two exclusions there cost $\ll(\log H/H)^2$. Changing a larger residue affects $\le4(W/l+1)$ entries since $i,k<l$. Squared oscillations sum to $\ll W^2/Z+T\ll W^2/H^{10}$, so deviation $W/H^3$ costs $2e^{-cH^4}$ per test. There are $\exp(O(H))$ tests, allowing subsequent selection.

By Mertens $c_k\asymp B_*(k)/H$, $\Lambda\asymp MK/H\asymp H^{.01}$. Freeze $1/p$ with relative error $O(X^{-.05})$. Since $\sum_X W/X=O(H)$ the total count error is $O(MK/H^2)$ including the last partial interval. As $A_m\ll MK$ and vanishes on failure, $E|A_m/\Lambda-1|\ll H^{-.02}$. Integrate $h_p$ before II(3) to bound expected defects with multiplicity by $O(MK^2(\log H/H)^2)$.

For $Z_p$ in II(5) the conditional variance sum after averaging is $\le E A_m$ plus twice this defect bound, since two surviving $k$ give one earlier survivor. For $p\ne q$, condition off these two coordinates. Each centred factor integrates against just one exclusion from the other mark, using
$$
 E[(1_{h_p=a}-1/p)1_{h_p\ne c}]=(1/p-1_{a=c})/p .
$$
Thus the absolute covariance per pair of indices is $\le 2(1_{q\mid a+kp-b}+1/q)/(pq)$. Since $0<a+kp-b<P_0^2$, summing first over $q>P_0$ costs $O(1/(pP_0))$. Selection is fixed through $V$, so summing gives $O(M^2 K^2/P_0)$. Hence $E(N_m-A_m)^2\ll\Lambda$, giving II(5) by Cauchy–Schwarz.

## 6. Isolating one change (II §5)

Take $N$ the dyadic floor of $R^{.02}$. Fix both $p$ values for path counting. For $B\ge p/2$, pairs of disjoint-label ordinary paths from below $N$ and from a seed, ending through $2B$, have expected count
$$
 \ll N B^{2\theta}\sum_{p\le g\le2B,\ g\ {\rm seed}}g^{-\theta}
 \ll NB^{1+\theta}/p
$$
by §2 with $\theta=.1$ and the two progressions.

For arbitrary paths of these types meeting at a vertex or label minimize total prefix length witnessing contact. For a common label cut immediately before both occurrences. Their parents are distinct by minimality. For a common vertex remove the incoming edge on the path from below $N$. If its label also occurs on the other path use the common-label cut. Thus the retained prefixes end at distinct vertices matching the same unused prime. For larger endpoint $b\ge p$ the prime exceeds $w(b)$ by monotonicity and divides the endpoint difference. It is unique and uninspected, so contact through $T$ costs $\ll NT^\theta\log^3 T/p\ll R^{-.2}$ by dyadic summation.

A change of $\Delta(d)$ requires both a disagreement in some system and a changed acceptance there between systems. For $p\le d\le T$ this gives contact unless the disagreement path uses $p$. A parent $\ge p$ of its $p$-edge is itself a seed and gives contact. Below $p$ the relaxed disagreement prefixes use only primes below $p$. Their endpoints including roots have expected count $O(Np^\theta)$, so for a uniform coordinate the cost is $O(Np^{\theta-1})$. Apply this in both systems for II(6) and only the original for II(7).

On II's event $J$ and goodness, prescribing $h'_p=a$ keeps the disagreement at $a<p$ and excludes all intermediate $a+ip$ by $w(a+ip)\ge R^{.97}$. At $f=a+kp<T$ no ordinary prime through $T$ matches. Thus the two scans use $p$ at $a$ and $f$, giving $\Delta'(f)=-\Delta(a)$. Only $a\to f$ can use $p$, with no continuation through $T$. Originally $\Delta(f)=0$ outside the exceptions by contact with the empty seed path at $f$.

By reservation before $T$ every $p$-edge has child below $T$. For later endpoints use ordinary paths from below $N$ or, in the prescribed case, from $f$. Drop $J$ except for initial ordinary avoidance at $f$. Their expected reciprocal mass is $\ll(N+f^{-\theta})T^{\theta-1}$. Multiplication by $R$ costs $O(R^{-.06})$. The goodness error is $O(N^{-8}+p^{-7})$. For $Y$ the expected absolute change on goodness at fixed residues is $\ll1/p$ by §3 without the $d_0$ test, summing $L(g)/(g\log g)$ on the two progressions and charging at most one $p$ term per scan per system. Together these prove II(6)–(7) with $O(R^{-.05})$.

## 7. Both Gaussian scales (II §6)

First resample as in §4 for $Y$, holding $D$ at its original value. By II(6) the translation error after smoothing is $O(mR^{-.05})$ by telescoping in product-law backgrounds. Thus changing $t$ to $t'$ at fixed $s$ costs $O((\log H)/H)$.

At $u=s,s'$ weight by $N_m/\Lambda$ at cost $O(H^{-.005})$ in $L^1$. Integrate $h_p$ first to obtain II(8). The normalized defective mass is $O(H^{-.02}\log^2 H)$. For other marks use II(7) with each deterministic $a$ including selection in $J$. The translation cost is $\ll (V+1)K R^{-.05}\sum_p p^{-1}/\Lambda=R^{-.05+o(1)}$ on II's prime range. Now the original $D,Y$ are common in every summand.

Freeze the shift on each full interval. Its kernel error per unit mass is $\ll RW/(kX^2)\ll R^{-.029}$. Freezing the weights and applying II(2) as in §5 gives II(9) at total normalized cost $O(1/H)$ since $MK/\Lambda\ll H$. The exceptional event costs $\ll H e^{-H^2}$. In (9), the shift of magnitude $1/(a+kb)$ has density $(a+kb)^2/(kb\log b)$ in this parametrization. Its log derivative times $b$ is $2kb/(a+kb)-1-1/\log b>0$ uniformly. Including endpoint jumps its variation is $O(kP_1/H)$. Integrate the BV translation bound $\|g(\cdot-v)-g\|_1\le |v|\operatorname{Var}g$ against either Gaussian. Changing $s$ to $s'$ costs in total $O(s'KP_1/H)=O(R^{-.009})$ since $M\sum c_k/\Lambda=1/L$ in II.

Thus II(1) holds. At $R_j=\exp(\lambda^{-j})$ the primed scales are the previous scales. The planar errors are $O(\lambda^{.005j})$ and the scalar errors $O(j\lambda^j)$. The densities are Cauchy in $L^1$ and converge weakly to the unsmoothed law, which thus has a density. The inverse map is $((Y+D)/2,(Y-D)/2)$. In any fixed progression the residue restrictions have positive product probability, preserving absolute continuity. Fubini gives densities for all nonzero projections.
