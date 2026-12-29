# Smooth parts and agreement at large primes

DotCSV, 18 December 2026. Partial result on Erdős problem 461.

## 1. Statement

For integers $n\ge0,t\ge1$ put
$$
 A_t(m)=\prod_{q<t}q^{v_q(m)},\qquad
 f(n,t)=|\{A_t(n+i):1\le i\le t\}|,
$$
where $p,q,r$ denote primes. Erdős and Graham [1,2] ask whether $f(n,t)\gg t$ uniformly. We give two sufficient conditions with no height bound on $n$.

**Theorem.** Fix $\rho,\beta>0$ and put $y=t^{1-\beta}$. Suppose
$$
 \sum_{\substack{y\le p<t\\p\mid n+x_p}}\frac1p\ge\rho. \tag{1}
$$
Then $f(n,t)\gg t$ in either case below. Constants depend only on fixed parameters.

**I.** $x_p=-v$ for a nonnegative integer $v$. Allow $v\le t^{1+\gamma}$ for fixed $\gamma\ge0$ with $5\beta+\gamma<1$, or $v\le t^K$ for fixed integer $K\ge2$ with $\beta\le2^{-2K-13}$.

**II.** $\beta<1/100$. For some odd squarefree $t^{1/3}\le Q\le y$ and integers $a,b,c$ with $(a,Q)=1$, take $1\le x_m\le Q$ representing $am^2+bm+c\bmod Q$ for every integer $m$.

The reference $v$ or the data $Q,a,b,c$ may depend on $n,t$. No condition is imposed at other primes. For instance, I allows $v\le t$ and any fixed $\beta<1/5$. Arbitrary residues remain open.

For $n$ of fixed polynomial height see the bound [3], the proposed reduction [4] and the linear bound [5]. Davis [6–9] treats unrestricted heights with small reciprocal mass of disagreement over a wide prime range. We use [9] on shorter blocks of multiples [10]. Davis [11] already combines comparison, variance of the log radical, fourth moments and Hölder in expectation for independently sampled starts. Here we control individual primes outside negligible reciprocal mass for each deterministic assignment. In [13] Davis applies Green and Ruzsa [12] to concentrate multiples by a quadratic rule in a band of vanishing mass with smaller modulus than in II.

## 2. Progressions and moments

Take $t$ large. Choose $0<\epsilon<\beta$ with $-\log(1-\epsilon)<\rho/4$. Retain primes in (1) through $t^{1-\epsilon}$, omitting divisors of $Q$ in II, leaving mass at least $\rho/2$ by Mertens. Use successive dyadic intervals $[P,2P)$ starting at $y$, estimating over the whole last interval. Put $J=t/P$, so $t^\epsilon\le J\le t^\beta$. Losing $O(P/\log^2t)$ primes per interval costs $o(1)$ mass in total.

For $p$ in each interval choose an interval $I_p$ of $\asymp J$ consecutive integers $k$ giving positions $i=x_p+kp$ in $[1,t]$. For pairs with $p$ retained let $R_i$ count incidences at $i$. In I, $R_i=O_K(1)$ since $p\mid v+i\le2t^K$ (take $K=2$ for the first range). In II we prove $\sum R_i^2\ll t$ in Section 6.

Use primes $q\le J$, omitting $q\mid Q$ in II. Put
$$
 w_q=\frac{\log q}{\log J},\qquad T_p(k)=\sum_q w_q\mathbf1_{q\mid n+i},\qquad \mu=\sum_q w_q/q.
$$
Mertens and partial summation give $\mu=1+o(1)$ and $\sum w_q^2/q=1/2+o(1)$. Omissions cost $o(1)$ by splitting at $\log t$ and using $\sum_{q\mid Q}\log q\le\log t$. Since $p>J$, counting one class per $q$ gives $\mathbb E_k T_p=\mu+O(\pi(J)/J)$ with uniform $k\in I_p$.

It suffices to have retained primes of mass $\gg1$ with
$$
 \mathbb E_k(T_p-1)^2\gg1. \tag{2}
$$
Indeed they give $\asymp t$ pairs. Put $D=T_p-1$ and $U_i=\sum_{q\le t^\beta,\ q\mid n+i}\log q/\log t$, so $T_p\le U_i/\epsilon$. Then $\sum_i U_i^h\ll t$ for $h=4$ in I and $8$ in II. Each product $d$ of distinct primes in an expanded term satisfies $d\le t^{h\beta}<t$, giving at most $2t/d$ positions. Group by equality pattern, using weights at most one and Mertens. Hence
$$
 \sum_{p,k}D^4\ll t+\sum_i R_i U_i^4\ll t
$$
by the multiplicity bounds and Cauchy–Schwarz in II. Since $\sum D=o(t)$, $\sum D^2\gg t$ and $(\sum D^2)^3\le(\sum |D|)^2\sum D^4$, we get $\sum D_+\gg t$. Hölder gives $\gg t$ pairs with $D>0$, occupying $\gg t$ positions by Cauchy–Schwarz. Each has $A_t(n+i)\ge pJ^{T_p}>t$, hence a unique label since it divides the integer there.

## 3. Variance on a common interval

First take I with $v\le t^{1+\gamma}$ and $5\beta+\gamma<1$. This covers the second range up to $v=t^{6/5}$. Choose $\nu>0$ with $5\beta+\gamma+\nu<1$. Divide each dyadic interval into equal pieces of length $R\asymp Pt^{-\gamma-\nu}\gg J^4$. On each piece take for $I_p$ the common integer interval $I$ in the intersection of $(v/p,(v+t)/p]$ over the piece. Each endpoint moves by $O(Jt^{-\nu})$, so $|I|\asymp J$.

In II take a common $I$ per dyadic interval as specified in Section 6. In both cases write $\mathbb E_k$ for averaging over $I$. We estimate (2) using uniform independent residues at the primes. In I these are residues of $m$ and in II of $(m,x)$.

In I put $\Delta=n-v$, $\mathcal D=\{q\le J:q\nmid\Delta\}$ and for $q\in\mathcal D$ use
$$
 \begin{gathered}
 Y_q=\mathbf1_{q\mid\Delta+km},\quad c_q=\mathbf1_{q\nmid k}/q,\quad Z_q=Y_q-c_q,\\
 U=\sum_{q\mid\Delta,\ q\le J}w_q\mathbf1_{q\mid k}+\sum_{q\in\mathcal D}w_q c_q-1 .
 \end{gathered}
$$
Thus $U=O(1)$ since the first sum is at most $\log k/\log J$ and $1\le k\le2t^K$. In II take $\mathcal D=\{q\le J:q\nmid Q\}$ and put
$$
 Z_q=\mathbf1_{q\nmid m}(\mathbf1_{q\mid n+x+km}-1/q),\qquad c_q=1/q,\qquad U=0 .
$$
At $m=p$ (and $x=x_p$ in II), $T_p-B=U+\sum_{\mathcal D}w_q Z_q$ with $B=1$ in I, $\mu$ in II. Hence at these arguments
$$
 \begin{aligned}
 \mathbb E_k(T_p-B)^2
 &=\mathbb E_k\left(U^2+\sum_{\mathcal D}w_q^2 c_q(1-c_q)\right)+F,\\
 F&=\sum_{\mathcal D}F_q+\sum_{q<r,\ q,r\in\mathcal D}F_{qr},\\
 F_q&=w_q\mathbb E_k[(2U+w_q(1-2c_q))Z_q],\quad
 F_{qr}=2w_qw_r\mathbb E_k[Z_q Z_r].
 \end{aligned}
$$
This uses $Z_q^2=c_q(1-c_q)+(1-2c_q)Z_q$ there. The constant part is at least $W-o(1)$ for $W=\sum_{\mathcal D}w_q^2/q$, since $\Pr(q\mid k)\le1/q+O(1/J)$ and $\sum w_q^2/q^2\ll1/\log^2J$. In II, $W=1/2+o(1)$ and changing the center to 1 costs $o(1)$ by the first moment.

In the independent model the summands of $F$ are orthogonal by separate zero means of $Z_q$ at fixed $k$ (in II average in $x$ alone). We have $|F_q|\ll w_q/q$ by counting at most one class of $k$ giving a hit for each fixed unit $m$, with zero hits for nonunits in I. Also
$$
 |\mathbb E[Z_q(k)Z_q(k')]|\le q^{-1}\mathbf1_{q\mid k-k'}+q^{-2}.
$$
Indeed in I the hit residues $-\Delta/k$ are distinct for distinct units, and in II the hit residues $-n-km$ are distinct for distinct $k\bmod q$ at unit $m$. Multiply the two bounds for $q,r$ and average over $k,k'$ using $\Pr(d\mid k-k')\le1/d+O(1/J)$. Thus
$$
 \mathbb E F_{qr}^2\ll w_q^2 w_r^2((qr)^{-2}+(Jqr)^{-1}),\qquad
 \mathbb E F^2\ll1/\log^2 J. \tag{3}
$$

In I the Fourier frequencies of each summand have reduced denominator exactly $q$ or $qr$ respectively by the separate zero means. The sets are disjoint, with combined circular spacing at least $J^{-4}$. Parseval and the dual large sieve [14, Theorem 1] give over each piece
$$
 \sum_m |F(m)|^2\ll(R+J^4)\mathbb E F^2\ll R/\log^2 t.
$$
Summing over the pieces and using Chebyshev, on dyadic blocks with $W\ge\kappa$ for fixed $\kappa>0$, (2) holds with lower bound $\kappa/2$ outside the permitted exceptions. In II we transfer (3) in Section 5.

**The remaining blocks in I.** We use Davis [9] (denominator 1, parameter $\varepsilon=1/2$, using the translate comparison [6] and progression estimates [8]). Given $A\ge2$, some $\delta,\tau,c_0>0$ give, for large $M$ and integers $u,w\ge0$, $w\le M^A$,
$$
 \sum_{\substack{M^\delta<q<M\\ q\nmid u-w}}1/q\le\tau
 \quad\Longrightarrow\quad f(u,M)\ge c_0 M .
$$
Take $A>2K/\epsilon$ and $\kappa<\tau\delta^2/4$. For retained $p$ with $W<\kappa$ take
$$
 M=\lfloor t/p\rfloor,\qquad u=\lfloor n/p\rfloor,\qquad w=\lfloor v/p\rfloor.
$$
Then $J/3\le M\le J$, $w\le M^A$ and $u-w=\Delta/p$ since $p\mid\Delta$. Each prime in the sum belongs to $\mathcal D$ with $w_q\ge\delta/2$, so the sum is at most $4W/\delta^2$. Among the distinct $A_M(u+h)$ for $1\le h\le M$ at least $c_0M/2$ are $\ge c_0M/2$. Each $p(u+h)$ lies in the original block and its label is divisible by $pA_M(u+h)$. This gives labels $\ge pc_0M/2\ge c_0t/4$. Each occurs at most $1+4/c_0$ times by divisibility. If these blocks retain mass $\ge\rho/4$, the lifted positions number $\gg t$ by the same multiplicity bound as before, since $p\mid v+i$. Otherwise Section 2 applies to the other blocks.

## 4. Larger shifts in I

Suppose $t^{6/5}<v\le t^K$, $\beta\le2^{-2K-13}$. Put $\Delta=n-v$ and use all integers in $(v/p,(v+t)/p]$ as $I_p$. In $\mathbb E_k T_p^2$ the diagonal contributes $1/2+o(1)$ by Section 2. For $d=qr$, $q<r\le J$, put $b_d=2w_qw_r$ and $a_d(m)=-\Delta m^{-1}\bmod d$ when defined. With $\psi(z)=\{z\}-1/2$ the count for $d\mid\Delta+pk$ equals
$$
 \frac t{pd}+\psi\left(\frac v{pd}-\frac{a_d(p)}d\right)
 -\psi\left(\frac{v+t}{pd}-\frac{a_d(p)}d\right).
$$
After weighting and dividing by $|I_p|$ the main term gives $1+o(1)$ since $\sum b_d/d=\mu^2-\sum w_q^2/q^2$. We bound each weighted sawtooth sum divided by $J$ within any fixed tolerance outside the permitted exceptions, proving (2).

Use Vaaler's pointwise upper and lower polynomials [15, Lemma 4.21], valid also at integers. Take degree $H=\lceil J^2\rceil$ and coefficients $c_h\ll1/|h|$ for $0<|h|\le H$. The constant $O(1/H)$ costs $O(J/H)$ after normalization. With $e(z)=\exp(2\pi i z)$, for $x=v,v+t$ and either polynomial set
$$
 G(m)=J^{-1}\sum_{d:(m,d)=1} b_d
 \sum_{0<|h|\le H}c_h e\left(\frac{hx}{md}-\frac{h a_d(m)}d\right).
$$
In $P^{-1}\sum_{P\le m<2P}|G(m)|^2$ the terms with $h/d=h'/d'$ cost
$$
 \ll J^{-2}\sum_{d,d'}\frac{(d,d')^2}{dd'}\ll1/\log^2 J.
$$
Indeed $(h,h')=j\left(\frac d{(d,d')},\frac{d'}{(d,d')}\right)$ for a nonzero integer $j$ and $\sum_{j\ne0}j^{-2}\ll1$. The double sum costs $O(\pi(J)^2)$ on the diagonal, $O(\pi(J)(\sum_{q\le J}1/q)^2)$ for distinct pairs sharing one prime, and $O((\sum_{q\le J}1/q)^4)$ otherwise.

For $\lambda=h/d-h'/d'\ne0$ we have $J^{-4}\le|\lambda|\le4J^2$. On each unit class $m=m_0+Rz$ modulo $R=[d,d']\le J^4$ the residues are constant. The phase $\lambda x/m$ has derivatives in $z$ of order $k$ of magnitude $\asymp_k F/N^k$, where
$$
 N=P/R\ge t^{1-5\beta},\qquad t^{1/10}\le F=|\lambda|x/P\le t^{K+1}.
$$
Here $F\ge t^{1/5-4\beta}$. Take $k=1+\lceil\log F/\log N\rceil\le2K+3$. The classical derivative test [16, (1)], translating and conjugating if necessary, bounds the sum divided by $N$ by $O_K(N^{-1/2}+F^{-1/2})$ if $k=2$. For $k\ge3$ we have $N^{-2}\le F/N^k\le N^{-1}$, giving with $\alpha=1/(2^k-2)$
$$
 \ll_K N^{-\alpha}+N^{-2^{2-k}+2\alpha}\ll_K N^{-\alpha}.
$$
Here $2^{2-k}\ge3\alpha$ for $k\ge3$. Since $N\ge t^{1/2}$ and $F\ge t^{1/10}$ both bounds are $O_K(t^{-\sigma})$, $\sigma=2^{-2K-10}\ge8\beta$. Rounding costs $O(1/N)$. As $RN=P$, summing over classes preserves this saving in the average over $m$. The total nonresonant cost is $\ll_K J^2\log^2(2H)t^{-\sigma}=o(1/\log^2 t)$. Chebyshev proves the required bounds at primes and finishes I.

## 5. Transfer in II

For any progression in an interval of length $\le2Q$ with step $d$ coprime to $Q$, let $W(h)$ be its sum of $e(hw/Q)$ over terms $w$. Then $|W(0)|\ll Q$ and
$$
 \sum_{0\ne h\bmod Q}\sqrt{(Q,h)}|W(h)|
 \ll Q\log(2Q)\sum_{g\mid Q}g^{-1/2}\le Qt^{o(1)}. \tag{4}
$$
Indeed geometric summation gives $|W(h)|\ll Q/\|hd\|_Q$ at nonzero frequencies, with distance to $Q\mathbb Z$. Group by $(Q,hd)$ and use the divisor bound.

For $(d,Q)=1$ and residues $u,w\bmod d$ we claim
$$
 P^{-1}\#\{P\le m<2P:m\equiv u,\ x_m\equiv w\bmod d\}
 =d^{-2}+O(Q^{-1/2}t^{o(1)}). \tag{5}
$$
Split into $O(P/Q)$ intervals of length at most $Q$, possible since $P\ge Q$. In each interval count the graph modulo $Q$ with $m$ in the first progression and $x\in[1,Q]$ in the second. The complete graph sum
$$
 \sum_{z\bmod Q}e((hz+l(az^2+bz+c))/Q)
$$
vanishes for $l=0,h\ne0\bmod Q$. For $l\ne0$ it is bounded by $\sqrt{Q(Q,l)}$ by CRT. At each $r\mid Q$ with $r\nmid l$ squaring and orthogonality give modulus $\sqrt r$ since $2a$ is a unit. Elsewhere use $r$. Fourier inversion with factor $Q^{-2}$ and (4) for each progression give error $\ll\sqrt Q\,t^{o(1)}$ per interval. The zero frequency gives the product of progression counts divided by $Q$, hence interval length divided by $d^2$ up to $O(1)$. This proves (5).

Each of $O(J^4)$ products in $F^2$ in Section 3 is bounded and depends on $(m,x)$ modulo some $d\le J^4$ coprime to $Q$. Summing (5) over $d^2$ classes per product costs $\ll J^{12}Q^{-1/2}t^{o(1)}\le t^{12\beta-1/6+o(1)}$. Thus (3) gives $P^{-1}\sum_{P\le m<2P}|F(m,x_m)|^2\ll1/\log^2 t$. Chebyshev gives (2) at primes outside the permitted exceptions.

## 6. Collisions in II

Let $L=\lfloor t^\beta\rfloor$, $J_*=\lceil t^{\epsilon/2}\rceil$. Call $2\le s\le2L$ exceptional if $D_s=(Q,s+2b)>\sqrt Q$. Three such divisors would have pairwise gcds at most $2L$ by subtraction, so their lcm would exceed $Q^{3/2}/(2L)^3>Q$. On each dyadic interval take $I$ of $\gg J$ consecutive integers in $[J/64,J/4]$ avoiding $[s/2,s]$ for each exceptional $s$. In logarithmic coordinates we remove at most two intervals of length $\log2$ from one of length $4\log2$, leaving a gap of length at least $(2/3)\log2$. Thus $J_*\le k\le L$, $x_p+kp\le Q+t/2\le t$ and any two used times $j,l$, even from different blocks, have $D_{j+l}\le\sqrt Q$ since the larger lies in $[(j+l)/2,j+l]$.

To estimate $\sum R_i^2$, identical pairs cost $O(t)$ by Mertens. At common time $j$, a collision with $h=p-q\ne0$ implies
$$
 |h|\le Q/j,\qquad Q\mid h(a(p+q)+b+j).
$$
Thus $p\le t/j$ lies in one class modulo $Q/(Q,h)$ for fixed $h$. Since $\sum_{1\le h\le H}(Q,h)\le H\tau(Q)$ by summing divisors, the cost summed over $j\ge J_*$ through $L$ is $O(t\tau(Q)/J_*+Q\log t)=o(t)$.

For $r\mid Q$ let $N_r$ count unit pairs $u,v\bmod r$ satisfying
$$
 au^2+(b+j)u=av^2+(b+l)v. \tag{6}
$$
Write $C_r=rN_r/(r-1)^2$ and $C(j,l)=\prod_{r\mid Q} C_r$. The mean of $C_r$ over uniform $j,l\bmod r$ is one by solving for $j$. Completing squares gives
$$
 (2au+b+j)^2-(2av+b+l)^2=(j-l)(j+l+2b)=D.
$$
Taking the difference and sum of the two linear forms has determinant $8a^2$, a unit. Before excluding at most four points with $uv=0$, this gives a hyperbola of $r-1$ points or two lines if $r\mid D$. Thus for an absolute $B$
$$
 |C_r-1|\le B(r^{-1}+\mathbf1_{r\mid D}). \tag{7}
$$

Take independent $j,l$ on the full interval $[J_*,L]$ with weights $1/(jH)$, $H=\sum_{J_*\le j\le L}1/j$. We claim $\mathbb E C=1+o(1)$. A residue modulo $d$ has probability $1/d+O(1/J_*)$ by partial summation. Expand $\prod(1+(C_r-1))$ over subsets $S$ with $Q_S=\prod_{r\in S}r$. For $1<Q_S\le\sqrt{J_*}$, comparison with uniform residues modulo $Q_S$ costs $O((2B)^{|S|}/\sqrt{J_*})$ by summing errors per class in each variable. The uniform term vanishes by CRT. For larger $Q_S$, expand (7). Exceptional restrictions for $r\in T\subseteq S$ allow at most $2^{|T|}$ classes of $l\bmod Q_T$ given $j$. Thus
$$
 \mathbb E\prod_{r\in S}|C_r-1|\ll(4B)^{|S|}(Q_S^{-1}+J_*^{-1}).
$$
The total error is $\ll t^{o(1)}/\sqrt{J_*}=o(1)$ since $\omega(Q)=o(\log t)$.

**Rectangles.** Fix distinct used times $j,l$. Split the common position $x_p+jp=x_q+lq$ into $O(t/Q)$ intervals of length $Q$. Each forces $(p,q)$ into a rectangle $I_1\times I_2$ of side lengths at most $2Q/j,2Q/l$ since $1\le x_p,x_q\le Q$. They satisfy (6) in units modulo $Q$. For $d,e'$ coprime to $Q$, the number of integer solutions in this rectangle in units with $d\mid u,e'\mid v$ is
$$
 \frac{|I_1||I_2|}{de'}\frac{\phi(Q)^2 C(j,l)}{Q^3}
 +O(Q^{3/4}t^{\beta/2+o(1)}). \tag{8}
$$
Indeed the complete sum of $e((hu+mv)/Q)$ on these unit solutions modulo $Q$ without the divisibility restrictions satisfies
$$
 |S(h,m)|\le t^{o(1)}\sqrt{Q(Q,D)(Q,h,m)}
 \le Q^{3/4}t^{\beta/2+o(1)}\sqrt{(Q,h,m)}.
$$
At $r\nmid D$ with $h,m$ not both zero modulo $r$, the phase on the hyperbola becomes $A z+B'/z$ plus a constant with at least one nonzero coefficient. Apply Weil [17, Theorem 1] if both are nonzero. Otherwise the sum over units is $-1$ up to phase. Exclusions cost at most four. Use $O(r)$ for remaining factors, CRT and $(Q,D)\le |j-l|D_{j+l}\le t^\beta\sqrt Q$. Fourier inversion with (4) in each coordinate gives the error in (8), bounding $(Q,h,m)$ by the gcd with a nonzero frequency. The zero frequency has $S(0,0)=C(j,l)\phi(Q)^2/Q$. Replacing progression sizes by lengths divided by the steps costs $O(t^{o(1)})$ since (7) gives $C\le t^{o(1)}$.

**Sieve.** On squarefree integers through $z=t^{1/200}$ coprime to $Q$ define Selberg weights by inversion of
$$
 \sum_{d:\ s\mid d}\lambda_d/d=\frac{\mu_{\rm M}(s)}{\phi(s)G},
 \qquad G=\sum_s1/\phi(s)
$$
with both indices so restricted and $\mu_{\rm M}$ the Möbius function. Then $\lambda_1=1$, $|\lambda_d|\le d$ and
$$
 \sum_{d,e'}\frac{\lambda_d\lambda_{e'}}{[d,e']}
 =\sum_s\phi(s)\left(\sum_{s\mid d}\lambda_d/d\right)^2=1/G.
$$
Also $G\ge\sum_{h\le z,(h,Q)=1}1/h\ge (\phi(Q)/Q)\sum_{h\le z}1/h$. Group by radical for the first bound, summing reciprocals of all integers of radical $s$ to $1/\phi(s)$. For the second remove all factors supported on primes of $Q$, whose reciprocal sum is $Q/\phi(Q)$.

Majorize primes $\ge y$ in each coordinate by $(\sum_{d\mid u}\lambda_d)^2$ and its analogue. Expanding and using (8) with lcms bounds the prime count per rectangle by
$$
 \ll \frac{Q C(j,l)}{jl\log^2 t}+z^8 Q^{3/4}t^{\beta/2+o(1)}
$$
since $(\sum|\lambda_d|)^4\ll z^8$. The total error over times and rectangles is $\ll t^{1+8/200+5\beta/2+o(1)}Q^{-1/4}=o(t)$. Extend the nonnegative main terms to all times. Their sum is $\ll tH^2\mathbb E C/\log^2 t\ll t$. This proves $\sum R_i^2\ll t$ and completes II.

## 7. Separating the conditions

For comparison with [6,7,9], impose by CRT $n\equiv-\lfloor\sqrt p\rfloor\bmod p$ below $y$. On each dyadic block in $[t^\delta,y)$ for fixed $0<\delta<1-\beta$, only $O_{\delta,A}(\sqrt P)$ primes satisfy $p\mid bn-a$ for any given $|a|,b\le t^A$, $b\ge1$. For each $h=\lfloor\sqrt p\rfloor$, $a+bh$ has boundedly many such prime divisors unless zero, possible for one $h$ covering $O(\sqrt P)$ integers. Thus agreement has mass $o(1)$ there even with two references, while the available mass tends to $\log((1-\beta)/\delta)$.

Above, impose (1) at every prime in the band using I or II, giving any $\rho<-\log(1-\beta)$ eventually. In II each prime there agreeing with $0\le v\le t^K$ divides one of the $Q$ positive integers $v+x$, $1\le x\le Q$. There are $O_K(Q)$ such primes. Those through $y\log t$ have mass $o(1)$ by Mertens and the rest contribute $O_K(Q/(y\log t))=o(1)$. Thus II need not satisfy I.

## References

[1] P. Erdős and R. L. Graham, *Old and New Problems and Results in Combinatorial Number Theory*, 1980, pp. 91–92.

[2] T. F. Bloom, *Erdős Problem 461*.

[3] $\mathrm{Pr\_Huang}$, forum post 8101 on problem 461.

[4] MikhailLevit1987, polynomial-height reduction, Left to Solve.

[5] C. Davis, *A uniform bound for all starting points of fixed polynomial height*.

[6] C. Davis, *A deterministic linear bound from alignment at the large primes*.

[7] C. Davis, *Two-center reflection for Erdős’s smooth-component problem*.

[8] C. Davis, *Exponentially large starting residues with a rational representative*.

[9] C. Davis, *Rational comparison using only the larger primes*.

[10] C. Davis, *Prime fibres in Erdős Problem 461*.

[11] C. Davis, *Combining independent polynomial-height starts by prime*.

[12] B. Green and I. Ruzsa, *On the arithmetic Kakeya conjecture of Katz and Tao*, Section 5.

[13] C. Davis, *Concentrating the prime fibres near the interval length*.

[14] H. L. Montgomery and R. C. Vaughan, *The large sieve*.

[15] L. Spiegelhofer, *Correlations for numeration systems*.

[16] D. R. Heath-Brown, *A new k-th derivative estimate for exponential sums via Vinogradov’s mean value*.

[17] G. Harcos, *Weil’s bound for Kloosterman sums*.
