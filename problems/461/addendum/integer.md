# The variance with an integer reference

DotCSV · 29 December 2026 · A separate proof guide for Case I of [de8cad](https://erdosproblemaday.com/submission/de8cad)

## Statement and scope

For a positive integer $m$ put $A_t(m)=\prod_{p<t}p^{v_p(m)}$ and $f(n,t)=|\{A_t(n+i):1\le i\le t\}|$, with primes $p$. Let $\rho,\beta>0$ and $\gamma\ge0$ be fixed, with $5\beta+\gamma<1$. Suppose $t,n,v$ are integers, $t$ sufficiently large, $n\ge0$, $0\le v\le t^{1+\gamma}$, and
$$
 \sum_{\substack{t^{1-\beta}\le p<t\\p\mid n-v}}\frac1p\ge\rho .
$$
Then $f(n,t)\gg t$, with constants uniform in $n,v$. Taking $\gamma=1/5$ gives the range through $t^{6/5}$ when $\beta<4/25$.

This is the first range of Case I, included to isolate its variance calculation. Both ranges of Case I are now covered by [Javi Lopez, Theorem 1](https://github.com/Javilop/erdos-461-smooth-components/blob/7433262f53defd5c20efc9ba946fdbc027ede699/paper.tex). Take $a=v$, $b=1$, exponent cutoff $\delta=(1-\beta)/2$, mass $\alpha=\rho$, and height exponent $K=2$ in the first range or the given $K$ in the second. The lower endpoint in his prime sum is then strictly below ours. There is also a [formal statement](https://github.com/Javilop/erdos-461-smooth-components/blob/7433262f53defd5c20efc9ba946fdbc027ede699/formal/UniformAudit.lean). We claim no new bound for integer references. The argument below does not use this later theorem. Nor does it need the exponential sums for the second range. The quadratic case is treated in a separate paper.

## The variance estimate

Put $\Delta=n-v$. Choose $0<\epsilon<\beta$ with $-\log(1-\epsilon)<\rho/4$. Retain the indicated primes through $t^{1-\epsilon}$, leaving reciprocal mass at least $\rho/2$ by Mertens' theorem. In a dyadic block $[P,2P)$ starting at or above $t^{1-\beta}$ with $P\le t^{1-\epsilon}$ set $J=t/P$. Thus $t^\epsilon\le J\le t^\beta$ and $p>J$. Successive doublings, including the last block meeting the cutoff, suffice. Use primes $q\le J$ and set
$$
 w_q=\frac{\log q}{\log J},\qquad
 \mathcal D=\{q\le J:q\ \text{prime},\ q\nmid\Delta\},\qquad
 W=\sum_{q\in\mathcal D}\frac{w_q^2}{q}.
$$
Choose $\nu>0$ with $5\beta+\gamma+\nu<1$. Split each block into $\lceil t^{\gamma+\nu}\rceil$ equal half-open pieces of length $R$. We have $R\asymp Pt^{-\gamma-\nu}\gg J^4$. On each piece take the common interval $I$ of integers $k$ lying in $(v/u,(v+t)/u]$ for every real $u$ in its closure. Both endpoints move by $O((v+t)R/P^2)=O(Jt^{-\nu})$, and each individual interval has length between $J/2$ and $J$. Hence $|I|\asymp J$. For each retained prime $p$ there, $i=kp-v$ is a site in $[1,t]$, and $p$ divides $n+i$.

Define $T_p(k)=\sum_{q\le J}w_q\mathbf1_{q\mid\Delta+kp}$. Write $\mathbb E_k$ for the uniform average over $I$. Each prime $q$ tests one residue of $k$, whence uniformly
$$
 \mathbb E_k T_p=\sum_{q\le J} w_q/q + O(\pi(J)/J)=1+o(1).
$$
**Variance lemma.** For each fixed $\kappa>0$, in any block with $W\ge\kappa$ we have $\mathbb E_k(T_p-1)^2\ge\kappa/2$ for all but $O_\kappa(P/\log^2t)$ retained primes.

To prove this, fix a piece. Introduce the integer variable $m$ and put, for $q\in\mathcal D$,
$$
 Y_q(k,m)=\mathbf1_{q\mid\Delta+km},\quad
 c_q(k)=q^{-1}\mathbf1_{q\nmid k},\quad Z_q=Y_q-c_q .
$$
With $m$ uniform modulo $q$, $Y_q$ has mean $c_q$ even when $q\mid k$, since then it is zero. Define
$$
 U(k)=\sum_{q\le J,\ q\mid\Delta}w_q\mathbf1_{q\mid k}
        +\sum_{q\in\mathcal D}w_q c_q(k)-1 .
$$
This is bounded since $1\le k\le 2t^2$ and the first sum is at most $\log k/\log J$. For $m=p$ the identity $T_p-1=U+\sum_{\mathcal D} w_q Z_q$ holds because $p>J$. Now $Z_q^2=c_q(1-c_q)+(1-2c_q)Z_q$. Thus
$$
 \begin{aligned}
 \mathbb E_k(T_p-1)^2&=B+F(p),\\
 B&=\mathbb E_k\left[U^2+\sum_{\mathcal D}w_q^2c_q(1-c_q)\right],\\
 F(m)&=\sum_{\mathcal D}F_q(m)+\sum_{\substack{q<r\\q,r\in\mathcal D}}F_{qr}(m),\\
 F_q&=w_q\mathbb E_k[(2U+w_q(1-2c_q))Z_q],\\
 F_{qr}&=2w_qw_r\mathbb E_k [Z_qZ_r].
 \end{aligned}
$$
In particular $B\ge W-o(1)$ since $\Pr_k(q\mid k)\le1/q+O(1/J)$, $\sum w_q^2/q=O(1)$ and $\sum w_q^2/q^2=O(1/\log^2 J)$.

First average over $m$ modulo the product of the primes in $\mathcal D$, denoting this average by $\mathbb E$. The summands of $F$ are orthogonal. Any two distinct supports differ at a prime where one has mean zero with all other coordinates fixed. At each fixed $m$, hits of $Y_q$ lie in at most one class of $k$ since $q\nmid\Delta$. Hence $|F_q|\ll w_q/q$. For $k,l\in I$,
$$
 |\mathbb E[Z_q(k,m) Z_q(l,m)]|
 \le q^{-1}\mathbf1_{q\mid k-l}+q^{-2}.
$$
Indeed when both times are units, the hit residues $-\Delta/k,-\Delta/l$ agree exactly for congruent times. Otherwise one centered factor is zero. With $k,l$ independent uniform on $I$, $\Pr(d\mid k-l)\le1/d+O(1/J)$ for every $d$. Multiplication of the bounds for $q,r$ by CRT and averaging therefore give
$$
 \mathbb E F_{qr}^2\ll w_q^2 w_r^2((qr)^{-2}+(Jqr)^{-1}).
$$
Adding all the squares gives $\mathbb E |F|^2\ll (\log J)^{-2}$.

Here is the transfer to the piece. Expand $F(m)=\sum_\theta a_\theta e^{2\pi i m\theta}$. A term on a support $q$ or $qr$ has reduced denominator exactly $q$ or $qr$ since its mean is zero in each separate coordinate. Distinct frequencies have circular spacing at least $J^{-4}$ by subtraction of fractions. Parseval gives $\sum|a_\theta|^2=\mathbb E|F|^2$.

For clarity, if $S(x)=\sum_{0\le j<N} b_j e^{2\pi i jx}$, integrate $|S|^2$ on the disjoint arcs of length $J^{-4}$ centered at these frequencies. The value at each center is bounded by the mean there plus the integral of $2|S'||S|$ over that arc, by the fundamental theorem of calculus. Consequently
$$
 \sum_\theta |S(\theta)|^2
 \le J^4\|S\|_2^2+2\|S'\|_2\|S\|_2
 \le (J^4+4\pi N)\sum_j |b_j|^2 .
$$
Taking the adjoint of the finite matrix, conjugating and absorbing the starting integer in the coefficients yields
$$
 \sum_{m\ \text{in the piece}} |F(m)|^2
 \ll (R+J^4)\mathbb E|F|^2\ll R/\log^2 t .
$$
Chebyshev with threshold $\kappa/4$ and summation over pieces prove the lemma.

## Why this suffices, including small $W$

For the complementary blocks use [Cinna Davis, Rational comparison using only the larger primes](https://github.com/1337isnot1337/solved-conjectures/blob/ff181f50448cbcc11759b76ee9cd362dce76d6a2/research/bounty-session-2026-11-21/erdos461/large-prime-rational-agreement.md), with denominator one and parameter $1/2$. This input states that for fixed $A\ge2$ there are $\delta,\tau,c>0$ such that, for large $M$, integers $u,w\ge0$ and $w\le M^A$,
$$
 \sum_{\substack{M^\delta<q<M\\q\nmid u-w}}1/q\le\tau
 \quad\Longrightarrow\quad f(u,M)\ge cM.
$$
This is the only nonclassical input to this proof guide. Take $A>4/\epsilon$ and then $0<\kappa<\tau\delta^2/4$. For each retained $p$ with $W<\kappa$ take $M=\lfloor t/p\rfloor,\ u=\lfloor n/p\rfloor,\ w=\lfloor v/p\rfloor$. We have $J/3\le M\le J$, $w\le M^A$ and $u-w=\Delta/p$. Every prime in the last sum belongs to $\mathcal D$ since $q<p$, and $w_q\ge\delta/2$ for large $t$. Hence the hypothesis follows from $4W/\delta^2<\tau$. One cannot just assert positive variance on these blocks.

If their mass is at least $\rho/4$, lift $u+h$ to $p(u+h)$ for $1\le h\le M$. These integers are in $(n,n+t]$ because $0\le n-pu<p$. At least $cM/2$ different $A_M(u+h)$ are at least $cM/2$. The new labels are multiples of $pA_M(u+h)$ and thus at least $ct/4$. A site counted for $p$ has $p\mid v+i$, so it occurs for at most $O(1)$ primes by $1\le v+i\le2t^2$ and $p\ge t^{1-\beta}$. There are $\gg\sum_p M\gg t$ sites. Equal labels of size at least $ct/4$ are spaced by at least $ct/4$, giving $f(n,t)\gg t$.

Otherwise the variance lemma leaves a positive mass, since the total exceptional mass over $O(\log t)$ dyadic blocks is $O_\kappa(1/\log t)$. These primes give $\asymp t$ pairs $(p,k)$ with bounded multiplicity at each site by the same divisibility. Put $D_p(k)=T_p(k)-1$ and $U_i=\sum_{q\le t^\beta,\ q\mid n+i}(\log q)/\log t$. We have $T_p(k)\le U_i/\epsilon$. Expanding $U_i^4$ and grouping the four primes by equality pattern gives $\sum_{i\le t} U_i^4\ll t$. Indeed the product $d$ of distinct primes in each term satisfies $d\le t^{4\beta}<t$, giving at most $2t/d$ hits, and the sum of prime weights divided by the prime is bounded. Hence, summing over the pairs, $\sum D_p(k)^4\ll t$, $\sum D_p(k)=o(t)$ and $\sum D_p(k)^2\gg t$. By Hölder,
$$
 (\sum D_p(k)^2)^3\le(\sum |D_p(k)|)^2\sum D_p(k)^4 .
$$
Thus the positive parts have sum $\gg t$ and by the fourth moment $\gg t$ pairs have $D_p(k)>0$. For each, $A_t(n+i)\ge p J^{T_p(k)}>t$ since $p>J$, $pJ\ge t$. These sites have distinct labels, completing the proof.

**Authorship.** OpenAI Codex (GPT-6) wrote the proof and this guide. DotCSV funded and allocated computation. No human review or complete Lean formalization is claimed.
