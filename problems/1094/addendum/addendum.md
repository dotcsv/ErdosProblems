# Addendum on the three bounds for binomial exceptions

DotCSV · 29 December 2026 · [Erdős problem 1094](https://www.erdosproblems.com/1094)

This is a guide to rechecking three partial results of 18 December. The finiteness question remains open. Throughout, $n,k$ are integers with $k\ge2$, $n\ge 2k$, and **every** prime factor of $\binom nk$ exceeds $\max(k,n/k)$. All asymptotics are as $k\to\infty$ through such pairs. Put
$$
 I=(n-k,n]\cap\mathbb Z,\quad D=\{a\in I:a\text{ is }k\text{-smooth}\},
 \quad J=|D|,\quad H=\log n,\quad L=\log k,\quad \ell=\log L.
$$
A smooth part includes multiplicities. All three notes use natural logarithms.

* [fw9fpf](https://erdosproblemaday.com/submission/fw9fpf) uses A and B below. B gives the analytic details behind the carry argument, the estimate for each member of $D$ and the density conclusion.
* [hed84e](https://erdosproblemaday.com/submission/hed84e) uses A and C only. C includes the finite projection proof and the loss in passing to a common set of times.
* [jpysnv](https://erdosproblemaday.com/submission/jpysnv) uses A, B and D. Read B1–B4 for the height estimates and the first paragraph of B5 for the final product bound. D treats both localizations and the count of displaced multiples. No inference from C is needed.

## A. The classification input shared by the notes

### A1. From a block to an exterior integer

Write $a_i$ for the $h$-smooth part of $a+i-1$ for $1\le i\le h$, where $a\ge1$ and all $a_i\le h$. This is precisely the consecutive integer property with the size bound in Erdős, Lacampagne and Selfridge (ELS), *Acta Arithmetica* 49 (1988), 507–523. We invoke [Theorem 1](https://users.renyi.hu/~p_erdos/1988-26.pdf#page=1) for the permutation and [Theorem 2](https://users.renyi.hu/~p_erdos/1988-26.pdf#page=5) for completeness of the list. Only large $h$ is needed. Here is the full extraction from the [printed list on pp. 508–509](https://users.renyi.hu/~p_erdos/1988-26.pdf#page=2).

Keep every prime $p\le h$ except possibly those satisfying
$$
 h\le 2p+6\quad\text{and}\quad
 (p=h\ \text{or}\ p-2\text{ is prime}\ \text{or}\ p+2\text{ is prime}),
 \tag{A1}
$$
where the parenthesis means equality $p=h$ or membership in a twin pair. We need one index $b$ with $p\mid a_i$ exactly when $i\equiv b\bmod p$ for every kept $p$.

* For the identity use $b=0$. For the one-place shift use $b=-1$. The last label is $1$ in place of $h+1$, a prime greater than $h$.
* For $r(u,j)$ put $h=12u-3$, $P=6u-1=(h+1)/2$. The primes required are $P,P+2,h+2$. Start with $i+2$, hence $b=-2$. The four replacements are
$$
 a_{6u-3}=6u+1,\qquad a_{6u-1}=6u-1,\qquad
 a_{h-1}=2,\qquad a_h=1.
$$
The first two exchange $P,P+2$. The third removes $P$ from $2P$ and the fourth removes $h+2$. Each optional switch at $6r-3,6r-1$ exchanges the primes $6r-1,6r+1$ for $u<r<2u$. All changed primes at most $h$ satisfy (A1). For a second reading of the subscripts see [p. 516, case 1.p.p.p](https://users.renyi.hu/~p_erdos/1988-26.pdf#page=10).
* A swap of $q^v$ with $q^{v-1}$ preserves prime supports if $v>1$. For $v=1$ the condition $q\le h<q+1$ gives $q=h$. The double swap for $h=2q$ or $2q+1$ exchanges twin primes $q,q+2$ and exchanges $2,2q$. It leaves the support of $2$ fixed and can affect only the excepted twins.
* Reflection sends $b$ to $h+1-b$. The support checks for swaps apply in any of these positions. In particular the double swap can be made after a one-place shift by ELS Remark 4. For large $h$ the shift case has even $h$, so neither the $r$ family nor the swap with $q=h$ can intervene there.

Each $p\le h$ has a multiple in the block. Since $p\mid a_i$ if and only if $p\mid a+i-1$, every kept $p$ divides $a+b-1$. The possible exterior integers are therefore $a-3,a-2,a-1,a+h,a+h+1,a+h+2$.

### A2. Application to $I$

For $p\le k$ the valuation of the product of $I$ equals $v_p(k!)$. Every count of multiples of $p^v$ is at least $\lfloor k/p^v\rfloor$, so equality holds separately, including zero for $p^v>k$. In particular $n\bmod p\ge k\bmod p$. A prime $>k$ in a term of $I$ survives in the binomial and exceeds $n/k$. Thus outside $D$ the $k$-smooth part is strictly less than $k$. The multiple of $k$ belongs to $D$, and
$$
 1\le J,\qquad J(H-\log 2)\le\log(k!),\qquad
 J(H-\log 2)\le\psi(k)+\binom J2 L.                    \tag{A2}
$$
For the last bound charge the largest valuation for each prime to $\psi(k)=\sum_{p^v\le k}\log p$ and each other valuation to the difference with a maximizing term. Each pair pays at most $L$ in total. The same argument applies to any subset of $D$.

Call $2\le d<k$ clean if $d$ divides no member of $D$. There are at least $h=\lfloor(k-1)/d\rfloor$ multiples of $d$ in $I$. If there were $h+1$, one quotient would be divisible by $h+1$, giving smooth part at least $d(h+1)\ge k$. The consecutive quotients have $k$-smooth parts $\le h$, hence these equal their $h$-smooth parts. Multiplying the integer in A1 by $d$ gives an exterior multiple $W_d$ of $d$ in $[n-k-3d,n+3d]$ outside $I$.

## B. The gap, concentration and density in fw9fpf

### B1. Uniform upper sieve

We record the bound also for the shorter intervals used in D. Take the forms $v,x+t_1v,\ldots,x+t_{s-1}v$ with $s$ fixed, distinct fixed nonzero integer $t_i$, and $1\le |x|\le 2k$. In any interval of length $T\le k$ the number avoiding prime factors in $(3L^5,k^{1/20}]$ is
$$
 \ll_s T(\ell/L)^s+k^{1/2}.                                  \tag{B1}
$$
Here and below the constant may depend on the fixed coefficients. For large $k$, primes $r$ in this interval not dividing $x$ forbid $s$ distinct residues. On squarefree products of these primes let $g(r)=s/r$, $h(r)=g(r)/(1-g(r))$ multiplicatively. The Chinese remainder theorem gives $Tg(d)+O(s^{\omega(d)})$ hits for $d$. Put $z=k^{1/20}$, $G=\sum_{d\le z}h(d)$ on this support. Determine $\lambda_d$ by
$$
 \sum_{d\le z,\ a\mid d}\lambda_d g(d)=\mu(a)h(a)/G.
$$
Inversion gives $\lambda_1=1$ and $|\lambda_d|g(d)\le1$. Squaring the sum of the weights over divisors of the product of forms majorizes avoidance. Its main term is $T/G$, by expanding $1/g((d,e))=\sum_{a\mid d,e}1/h(a)$. The error is $O(z^6)$ since $|\lambda_d|\le d$ and $s^{\omega([d,e])}\le de$.

The product of $1+h(r)$ through $w=z^{1/(4s)}$ is $\gg_s(L/\ell)^s$ by Mertens' estimates. The omitted $r\mid x$ have reciprocal sum $O(L^{-4})$. Normalize the product expansion to a probability distribution. The mean of $\log d$ is at most $s\sum_{r\le w}(\log r)/r\le(\log z)/4+O_s(1)$, so at least half the mass has $d\le z$. This proves (B1). Taking $x=2,t_1=1$ and restoring $O(z)$ small primes bounds twin pairs by $O(k(\ell/L)^2)=o(k/L)$.

Fix $0<\eta<1$, $M=\lfloor k/((1+\eta)L)\rfloor$. For any two clean $d\le M$, denote the smaller quotient length by $h$. Discard all twin primes through $h$ and both lengths themselves. By (B1) at scale $h$ and the prime number theorem (PNT), the remaining primes have log sum $(1+o(1))h$ uniformly for $h\ge (1+\eta)L-O(1)$. Their product divides both exterior multiples and exceeds $3k$. The two multiples differ by less than $3k$, hence coincide. If any exists write $W$ for this common multiple. Then $W>0$, $0<|a-W|\le2k$ for $a\in I$, and
$$
 2\le d\le M,\ d\nmid W\quad\Longrightarrow\quad
 d\mid a\ \text{for some }a\in D.                           \tag{B2}
$$

### B2. Fractional parts on the primes

For fixed $A\ge4$ and $P^4\le b\le P^A$, the average of $\{b/q\}$ over primes $P<q\le2P$ is $1/2+o(1)$ uniformly in $b$. For a fixed integer $j\ne0$ write $e(t)=\exp(2\pi i t)$. We use [Tao, 254A Notes 5, Theorem 2(ii)](https://terrytao.wordpress.com/2015/02/07/254a-notes-5-bounding-exponential-sums-and-the-zeta-function/). Set $N=R$, $T=|B|/R$ and $K=\lceil 6(A+2)\rceil$. If $P^{1/6}\le R\le P$ and $P^2\ll T\ll_{A,j}P^{A+1}$, then $2\le N\ll T\le N^K$ for large $P$. On $(R,2R]$ the derivative of order $i\ge1$ of $B/r$ has absolute value between $2^{-i-1}i! T/R^i$ and $i! T/R^i$. This gives the two-sided $\exp(O(i^2))$ bounds of that theorem. Every subinterval $E$ has length at most $R$, so the theorem gives
$$
 \left|\sum_{r\in E}e(B/r)\right|\ll_{A,j} R P^{-c_A},\qquad c_A>0.
$$
In particular the saving is relative to $R$ even for a short $E$.

To pass to primes put $V=P^{1/5}$, truncate $\mu,\Lambda$ to $[1,V]$ with subscript $0$ and use $1$ for their tails. Dirichlet convolution gives
$$
 \Lambda=\Lambda_0+\mu_0*\log-\mu_0*\mathbf1*\Lambda_0
             +(\mu_1*\mathbf1)*\Lambda_1
$$
by $\mathbf1*\Lambda=\log$ and Möbius inversion. Sum against $e(jb/v)$ on any subinterval of $(P,2P]$. The first term vanishes. For the next two terms the short product $m\le V^2$ leaves $R=P/m$ and $B=jb/m$, with $T=|j|b/P$. Partial summation handles $\log r$. Summing the absolute short coefficients divided by $m$ costs $O((1+\log P)^3)$ by the harmonic sum.

For the last term take boxes $u\in(U,2U]$, $v\in(R,2R]$ with $U,R\gg V$, $UR\asymp P$. Both coefficients are $P^{o(1)}$ by the divisor bound. Cauchy in $v$ removes its coefficient. Each off-diagonal pair $u\ne u'$ leaves a subinterval of the $v$ range, with
$$
 B=jb(1/u-1/u'),\qquad
 P^2\ll b/(PU)\ll |B|/R\ll_j b/P .
$$
The squared box sum is thus $\ll P^{o(1)}R(UR+U^2RP^{-c_A})$, a power saving over $P^2$ since $U\gg V$. The logarithmically many splits preserve a power saving. Removing higher prime powers costs $O(\sqrt P\log^2 P)$, and partial summation removes $\log q$. By PNT each fixed nonzero Fourier average tends uniformly to zero. Continuous periodic upper and lower bounds for the sawtooth can be chosen with integral gap arbitrarily small, and approximated uniformly by trigonometric polynomials. Taking the gap to zero last proves the assertion.

### B3. A clean modulus and its amplification

Suppose $J\le k^{1/2-\epsilon}$ with $0<\epsilon<1/4$ fixed. For $0\le j<k$ put $a=j,c=k-1-j$. Choose $P=k^{\epsilon/4}$ or $k^{\epsilon/40}$ so that each of $a,c$ is either $\le P^{1/2}$ or $\ge P^4$. The larger exceeds both fourth powers, and the two intervening ranges are disjoint. With $A=40/\epsilon$, B2 shows that
$$
 \{a/q\}+\{c/q\}-\{(k-1)/q\}
$$
has mean at most $1/2+o(1)$ over $P<q\le2P$. The small inputs contribute $o(1)$. This expression is zero or one and only $O_\epsilon(1)$ primes there divide $k$. Hence some prime $q\le k^{\epsilon/2}$ has zero carry and $q\nmid k$. Then $j\bmod q< k\bmod q$, so $q\nmid n-j$ by A2.

Each pair of members of $D$ shares at most one prime in $(k^{1-\epsilon},2k^{1-\epsilon}]$ by its difference. There are more such primes than $\binom J2$ by PNT. Pick $p$ hitting at most one member. Either $p$ is clean or the preceding $q$ for its unique hit makes $pq$ clean. This gives a clean $d\le2k^{1-\epsilon/2}<M$, with $h\gg k^{\epsilon/2}$. Consequently $W$ exists and all primes through $L^{7/2}$ divide it by A1.

Put $Z=\lfloor M/(2L)\rfloor$. For $p\le Z$ missing from $W$, every $ps$ for prime $s\le2L$ hits $D$ by (B2). If all hits were at the same $a$, the primorial through $2L$ would divide $|a-W|\le2k$, impossible. Such $p$ have total log weight at most $\binom J2 L=o(Z)$ by differences. Hence $H\ge\log W-O(1)\gg k/L^2$, and (A2) gives $J\ll L^2$. If some positive $d\le y=k/L^5$ fails to divide $W$, use (B2) on every $ds$ for primes $s\le L^{7/2}$. Their product divides $\prod_{a\in D}|a-W|\le (2k)^J$, contradicting PNT. Thus every integer through $y$ divides $W$.

### B4. Concentration on each smooth term

For $a\in D$ put $x=a-W$. Among its prime factors $p>y$, at most $J-1$ hit a second member by differences and at most one divides $W$ by $0<|x|\le2k$. Discard these. For a fixed nonzero bounded $t$ with $a+tp\in I$, put $u=|x+tp|$. Then $p\nmid u$ and $a+tp\notin D$. There are $O(k/\sqrt y)$ offsets through $2k$ divisible by a prime power $q^v>y$, $v\ge2$, by summing $2/y$ per $q\le\sqrt y$ and $2/q^2$ above. Exclude these and $u\le k/p\le L^5$. Each specified signed offset determines at most one $p$. Otherwise $u$ has a prime factor $>y$, since if all its exact prime powers were $\le y$ then $u\mid W$ and $pu\mid a+tp$, contradicting A2. The complementary factor is $\le2L^5$. Thus $x+tp$ avoids the sieve interval in (B1).

For $y<p\le M$ use the five shifts $1,\ldots,5$ in the direction with at least $(k-1)/2$ places available. The total log weight over all $a$ from this range is
$$
 \ll JL\{J+k/\sqrt y+L^5+k(\ell/L)^6\}=o(k/L).
$$
All other primes through $M$ divide $W$ by (B2) and B3, so $H\ge(1-o(1))M$. Letting $\eta\downarrow0$ after taking a lower limit gives $H\ge(1-o(1))k/L$.

For $y<p\le k/3$ at least three multiples occur. Use one of $(-2,-1),(-1,1),(1,2)$ as shifts and sum over these three choices. For **each** $a$ the error in log weight is now
$$
 \ll L\{J+k/\sqrt y+L^5+k(\ell/L)^3\}=o(k/L).
$$
Primes through $y$ cost at most $Ly$ with multiplicities by A2. For $p>y$ we have $p^2>k$, so A2 excludes repeated factors. Since $\log a=H+O(1)$ this proves
$$
 \sum_{k/3<p\le k,\ p\mid a}\log p=H+o(k/L)
 \quad\text{uniformly for }a\in D.                         \tag{B3}
$$
Sharing costs at most $\binom J2L=o(k)$ by differences. Summing gives $J(H-o(k/L))\le(2/3+o(1))k$ by PNT. The height lower bound absorbs the relative error, giving $JH\le(2/3+o(1))k$ and $J\ll L$.

### B5. Unrestricted consequences and exceptional widths

For $J=o(L/\ell^2)$ use a single shift $\pm1$ up to $k/2$. In the preceding error replace the power $3$ by $2$. Its product with $J$ is $o(k)$, hence $JH\le(1/2+o(1))k$. This covers $J=1$. For $J\ge2$ apply (A2) to two terms to get $H\le(1/2+o(1))k$.

Always $JH\le(1+o(1))kL$ by (A2). If $J>k^{1/4}$ then every prime $\le M$ divides a member of $D$ or the common $W$ if one exists. Thus $(1+o(1))M\le JH+\log(n+3M)$, and the last term is $o(JH)$. For smaller $J$ use B4. This yields $JH\ge(1-o(1))k/L$ on letting $\eta\downarrow0$. In particular $H=k^{\alpha+o(1)}$ implies $J=k^{1-\alpha+o(1)}$. If $H\ge k^{1/2+\delta}$ for fixed $\delta>0$, then $J\le k^{1/2-\epsilon}$ with $\epsilon=\min(1/8,\delta/2)$ eventually, so B4 applies and any such fixed exponent $\alpha>1/2$ equals $1$.

In this last height range, if all exact prime powers of $k$ were $\le y$, then $k\mid W$. By B3 the distance of $W$ to $I$ is $O(k^{1-\epsilon/2})<k$. The unique multiple $a=n-j$ of $k$ in $I$ is then $W\pm k$, within $O(k^{1-\epsilon/2})$ of the opposite endpoint. Put $b=\min(j,k-1-j)$. For $p\mid a$, $j\bmod p\ge r=k\bmod p$ and $(k-1-j)\bmod p=p+r-1-(j\bmod p)\ge r$. Thus every such $p>k/3$ has $k=dp+r$, $d=1$ or $2$, $0\le r\le b$. Their log weight is $O((b+1)L)=o(k/L)$, contradicting (B3). Therefore in $K<k\le2K$ one must have $k=up^v$ with $u\le\log^5(2K)$. Summing the prime bound for $2K/u$ and $O(\sqrt K\log K)$ higher powers per $u$ gives $O(K\log\log K/\log K)$ widths. Dyadic summation gives natural density zero.

## C. The large-deficiency branch in hed84e

Use $R$ for the progression length parameter called $H$ in that note, reserving $H$ for $\log n$. For $d\le k/(4L)$ clean, A2 gives $h\ge4L-2$. All primes up to $3L/2$ divide $W_d$ by A1 and have product exceeding $5k$ by PNT. Thus all these $W_d$ coincide. Take $W=1$ if there are none. In both cases (B2) holds with $M=k/(4L)$. This argument uses no sieve or fractional-part estimate.

### C1. The reciprocal-sum lemma

Let $U\subseteq\{0,\ldots,R\}$ have size at least $R^{7/20}-1$ and let $y\in\mathbb C\setminus U$. For large $R$ some equality of two ordered triple sums from $U$ fails after applying $t\mapsto1/(t-y)$. Repetitions are allowed.

Otherwise for every such equality write $\sigma=(1,1,1,-1,-1,-1)$ and
$$
 A(X)=\sum_{i=1}^6 \sigma_i\prod_{j\ne i}(t_j-X).
$$
All $A$ vanish at $y$. Some equality has unequal multisets since $|U|^3>6(3R+1)$, and its $A$ is nonzero by the noncancelling simple pole at an entry with different multiplicities. The primitive minimal polynomial $F$ of $y$ divides every $A$ in $\mathbb Z[X]$ by Gauss's lemma. It has degree at most five and height $R^{O(1)}$, by the root bound for a nonzero $A$ and divisibility of leading coefficients. None of the integers $F(t)$ on $U$ vanishes by irreducibility.

Fix one equality and a prime $q$, and put $e_i=v_q(F(t_i))$. Then $e_i\le\sum_{j\ne i} e_j$. For a repeated $t_i$ this is immediate. Otherwise evaluate $F\mid A$ at $t_i$ to get $e_i\le\sum_{j\ne i}v_q(t_j-t_i)$, and use $e_j\ge\min(e_i,v_q(t_j-t_i))$. Truncating each summand at $e_i$ still leaves a sum at least $e_i$.

Consequently $|F(t_i)|=\prod_{S\ni i}d_S$ for positive integers indexed by subsets $S\subseteq\{1,\ldots,6\}$ of size at least two. To see this, for each prime with $m=\max e_i>0$ concatenate runs of $e_i$ copies of symbol $i$. There are at least $2m$ places. Each residue modulo $m$ contains at least two symbols and no repeated symbol. Multiply $d_S$, initially one, by $q$ once for each residue with symbol set $S$.

For each $i$ there are at most $|U|R^{o(1)}$ lists of its incident labels by the divisor bound. A uniform random admissible array has entropy at most half the sum of the six list entropies. Indeed order all labels, use the chain rule on each list and condition further on every earlier label. Each label occurs at least twice. There are thus at most $|U|^3R^{o(1)}$ arrays, and each fixes every $t_i$ up to $2\deg F$ choices. Cauchy gives at least $|U|^6/(3R+1)$ equalities, a contradiction since $|U|^3/R\gg R^{1/20}$.

### C2. Bounded complexity and the projections

For all sufficiently large integers $R$, suppose $P$ distinct rational slopes index functions $f_p(t)=u_p+tp$ with rational intercepts, each hitting a finite $E\subset\mathbb Q$ on a set $T_p\subseteq\{0,\ldots,R\}$ of at least $R^{7/20}$ positions. We prove
$$
 P\ll R^{O(1)}|E|^{2-\eta}                                    \tag{C1}
$$
for an absolute $0<\eta\le1$. We may assume $P\ge1$. Work first with a single $T=T_p$. Choose distinct $a,b,c\in T$, put $\lambda=(c-b)/(c-a)$, $r(t)=\lambda(t-a)/(t-b)$ and $U=T\setminus\{b\}$. Regard $r(b)$ as infinity. For all triple equalities on $U$ form
$$
 Q(Z)=\sum_i\sigma_i\prod_{j\ne i}(r(t_j)-Z).
$$
Some $Q$ is nonzero by injectivity and the multiset argument. All vanish at $\lambda$ since $1/(r(t)-\lambda)=(t-b)/(\lambda(b-a))$. A further common root $z$ outside $r(U)$ would make all reciprocal sums agree for $y=(\lambda a-zb)/(\lambda-z)\notin U$, because $1/(r(t)-z)$ is a constant plus a nonzero multiple of $1/(t-y)$. This contradicts C1.

Starting with one nonzero polynomial, adjoin another whenever the monic gcd degree decreases. When no such polynomial remains the gcd divides every $Q$. At most five decreases are possible. Delete from the gcd the linear factors at $r(U)$ with multiplicity, at most five divisions. The remaining monic polynomial is $(Z-\lambda)^m$ with $1\le m\le5$. Its penultimate coefficient yields $\lambda$. Euclidean division in degree at most five uses boundedly many field operations, dividing only by tested nonzero leading coefficients. Thus only boundedly many $r(t)$ are needed. Clearing denominators gives a ratio of integer polynomials of absolutely bounded degree and coefficients with nonvanishing denominator. Branch choices only select one of finitely many expressions. We can retain a common list of indices, including $a,b,c$, on at least $P/R^{O(1)}$ functions and use one valid expression there.

On this family set
$$
 x=\frac{b-c}{b-a}f_p(a),\qquad y=\frac{c-a}{b-a}f_p(b).
$$
For finite listed $r(t)$ one has $x+r(t)y=(c-b)f_p(t)/(t-b)$, while $x+\lambda y=(c-b)p$. The input projections at $0,1,\infty$ and all additional listed slopes have at most $|E|$ values each. The target $\lambda$ is distinct from all inputs and is injective on the family. For the uniform distribution on the family, [Tao, Definition 1.1, (1.1) and Theorem 1.3(ii)](https://arxiv.org/pdf/2511.15135v1#page=3) now apply. With $d$ further input slopes and complexity at most $D_0$ the saving is at least $c_d/D_0^{d+1}$, positive uniformly because both parameters are bounded. The target entropy equals the logarithm of the family size, proving (C1). The next argument also proves this implication directly.

### C3. The path count and a finite alternative

Take $M_0\ge1$ distinct pairs $(X,Y)$ with at most $A,B$ values respectively, and at most $C_i$ values at $X+r_iY$ for three finite nonzero ratios. In the bipartite graph of these pairs, at least $3M_0/4$ edges have at least $M_0^3/(64A^2B^2)$ walks
$$
 (X,v),\ (z,v),\ (z,Y).
$$
Indeed, the graph of $R_0$ failing edges contains at least $R_0^4/(A^2B^2)$ rooted four-cycles allowing repetitions. Sum squared common-neighbor counts and use Cauchy twice. Rooting at a failing edge bounds this by $R_0 M_0^3/(64A^2B^2)$, proving the claim. On each good edge use
$$
 X+(r_1r_3/r_2)Y=(X+r_1v)-(r_1/r_2)(z+r_2v)+(r_1/r_2)(z+r_3Y).
$$
Choose one good edge per distinct output attained on good edges. The first and third entries of each triple recover $v,z$ for that fixed edge. Triples for distinct outputs are disjoint by the identity. Thus the number of outputs on this retained subfamily is at most $64 A^2B^2 C_1C_2C_3/M_0^3$.

For C2 write $M$ for the retained size, $N=|E|$, $Q_0=N^2/M\ge1$. If necessary, include one extra position giving a slope outside $0,1,\infty$ in the list before pigeonholing. Starting with the input projections, call a projection available if it takes $O(N Q_0^{O(1)})$ values. In independent available coordinates $X,Y$, the count just proved makes $r_1r_3/r_2$ available from three available ratios, since $M_0\gg M$ throughout boundedly many steps. Repeated ratios are allowed. Multiplication and division follow with the ratio $1$. In coordinates $x,x+y$ a slope $t$ becomes $t/(1-t)$ and infinity becomes $-1$. Two copies of $-1$ divided by $t/(1-t)$ give the reciprocal ratio, corresponding to $1-t$ in the original coordinates if $t\ne0,1$. For the extra slope, $t(1-1/t)/(1-t)=-1$ gives negation in the original coordinates. Addition follows from $v+w=v(1-(-w/v))$ for $v\ne0$, treating zero and unit special cases directly. This evaluates the bounded expression above after only boundedly many restrictions. Hence $M\ll N Q_0^{O(1)}$ by injectivity, yielding (C1) with some absolute saving.

### C4. From many divisors to common positions

Reduce $\eta$ to at most one. Choose $0<\epsilon<\min(1/100,\eta/16)$, $B_0>100/\epsilon$, $R=\lceil L^{B_0}\rceil$. Suppose $J>L^{B_0+3}$. Then $\log(n+3k)=o(k/R)$ by (A2). Of the primes $k/R<p\le2k/R$ discard divisors of $W$ and of the unique term in $I$ divisible by all primes through $2L$, if such a term exists. Uniqueness follows by the primorial bound. These exclusions cost $o(k/(RL))$ primes since each costs $\gg L$ in log weight.

Let $S$ be the primes in $(R/(32L^2),R/(16L^2)]$. Then $|S|=R^{1-2/B_0+o(1)}$. For $\xi=3/5$ or $1/2-\epsilon$, at most $k^{1-\xi+o(1)}$ terms of $I$ have more than $R^\xi$ prime divisors in $S$. Indeed take $r=\lfloor L/\log R\rfloor$, $b=\lfloor R^\xi\rfloor$. Products of $r$ distinct such primes are $\le k$, so each product $d$ has at most $2k/d$ multiples in $I$. Multiply the desired count by $\binom br$ to bound it by $(2k/r!)(\sum_{s\in S}1/s)^r$. Now $r=o(b)$, $r!\binom br\ge(b/2)^r$, and the reciprocal sum is bounded.

Call the two sets bad and $E$, respectively. Primes with two bad multiples cost at most $k^{4/5+o(1)}$ by differences. Let $u_p$ be the first multiple of $p$ in $I$. Apply (C1) to $u_p+tp$ to discard primes with at least $R^{7/20}$ multiples in $E$. Their number is at most $R^{O(1)}k^{(1/2+\epsilon)(2-\eta)+o(1)}=o(k/(RL))$. There remain $\gg k/(RL)$ primes.

For each remaining $p$, choose $q\le2L$ prime missing from its one bad multiple, or $q=1$ if there is none. For every $s\in S$, $pqs\le k/(4L)$ and $p\nmid W$, so $pqs$ divides a member of $D$ which cannot be bad. Those in $E$ account for at most $R^{7/20+3/5}=R^{19/20}$ choices of $s$. Each outside $E$ accounts for at most $R^{1/2-\epsilon}$. The set $T$ of positions hitting $D$ therefore has
$$
 |T|\ge(|S|-R^{19/20})R^{-1/2+\epsilon}\ge R^{1/2+\epsilon/2}.
$$

### C5. The midpoint and the exponent

At most $30(2R+1)$ ordered pairs $(a,t)$ have fewer than 30 representations of $a+t$ in $T^2$, and the analogous bound for $a+2t$ is $30(3R+1)$. Since $|T|^2/R\to\infty$ choose $a\ne t$ passing both tests. Choose $b,w$ with $b+2w=a+2t$ and $s,u$ with $s+u=a+t$ with all entries distinct. At most five and nine choices respectively are forbidden by coincidences. Thus $m=s+u-w=(a+b)/2$. Pigeonholing loses at most $(R+1)^6$, leaving $M=k^{1-o(1)}$ functions with these same six positions and at most $N=J$ values at each position.

In coordinates $X=f_p(s),Y=f_p(u)$ the projection at $r(v)=(v-s)/(u-v)$ is proportional to $f_p(v)$ for $v=a,w,t$. The pairs are distinct by slope recovery. Here $r(a)r(t)=1$ and $r(m)=1/r(w)$, with $m\ne s,u$ since $w\ne u,s$. Applying C3 with these three ratios in order gives $M'\ge3M/4$ functions with at most $C=64N^7/M^3$ values at $m$.

Reparameterize as $x+vy$ taking $a,b,m$ to $0,1,1/2$, and let $\rho\ne0,1$ correspond to $t$. Slopes $y$ remain distinct. As in the vertical count of [Katz and Tao, §3](https://arxiv.org/abs/math/9906097v3), form the set $V$ of triples $(x,y,z)$ of two functions with the same intercept. Then $|V|\ge M'^2/N$. Use
$$
 F_1=(x+\rho y,x+\rho z),\quad F_2=(x+y,x+z),\quad F_3=(2x+y,x+z)
$$
with image bounds $N^2,N^2,CN$. Chains $v_0,\ldots,v_3$ with $F_i(v_{i-1})=F_i(v_i)$ number at least $|V|^4/(CN^5)$. Start uniformly and resample uniformly in each successive fiber. Each marginal stays uniform, and the conditional entropy gained at step $i$ is $\log|V|$ minus the entropy of $F_i$. This gives the lower bound by the chain rule.

A chain is determined by $v_0,x_2,x_3+y_3$. Indeed $y_2-z_2=y_0-z_0$ and the third map gives
$$
 z_3=(x_3+y_3)-x_2-(y_0-z_0).
$$
That slope determines its function, hence $x_3,y_3$. The third map then gives $y_2,z_2$, and $F_2(v_1),F_1(v_1)$ recover $v_1$ since $\rho\ne1$. Thus there are at most $|V|N^2$ chains. We obtain $|V|^3\le CN^7$, $M'^6\le CN^{10}$, and $M^9\ll N^{17}$. For $J>L^{B_0+3}$ this gives
$$
 J\ge k^{9/17-o(1)},\qquad H\le k^{8/17+o(1)}
$$
by (A2). Finally $(J+1)\log(n+3k)\gg k/L$ by covering primes through $k/(4L)$ with $W$ and $D$. Together with (A2) this excludes $H=k^{\alpha+o(1)}$ for $8/17<\alpha<1$ without using B.

## D. The two height estimates in jpysnv

We now assume $J\le k^{1/2-\epsilon}$ with $0<\epsilon<1/4$ fixed. The inputs from B are $J\ll L$, $H\ge(1-o(1))k/L$, (B3), the uniform sieve (B1), and the common exterior multiple for all clean $d\le k/(2L)$, divisible by every integer through $y=k/L^5$. We use the classical quantitative PNT with error $O_A(k/L^A)$ for every fixed $A$. For this and the progression version see D7 below.

### D1. Oriented offsets and missing primes

For $\sigma=\pm1$ write the terms of $I$ as $W+\sigma u$ with $a<u\le a+k$, $a\ge0$. List the offsets of $D$ as $x=x_1<\cdots<x_J$. Some prime through $C L^2$ is clean for $C$ large, since otherwise their product divides $\prod_i x_i\le(2k)^J$. Hence $a\ll L^2$ by the exterior distance bound. For $p>k/2$ dividing the term at $x_i$, the second multiple at $x_i+p$ is excluded, so $p>k-x_i$. For $k/3<p\le k/2$, similarly $p>(k-x_i)/2$ when $x_i\le k/3$. Otherwise the full latter interval has length at most $x_i/2$. Apply (B3) to the first $i$ terms and PNT to the two containing intervals of total length at most $3x_i/2$. Shared primes cost $O(J^2L)=o(H)$. Moving the uniform $o(iH)$ error to the left gives
$$
 iH\le(3/2+o(1))x_i.                                       \tag{D1}
$$
In particular at most $4s$ offsets of $D$ are $\le st+a$ if $s\ge1$ is integral and $0<t\le2H$.

Call a prime missing if it does not divide $W$. Every missing $p\le k$ exceeds $y$. Its $h=\lfloor k/p\rfloor\le L^5$ multiples occur at offsets
$$
 w_j=u+(j-1)p,\qquad 1\le j\le h,\quad
 a<u\le a+p,\quad u-a>k-hp,
$$
where the last inequality excludes an extra multiple. A regular offset means one outside $D$. At a regular position put $b_j$ equal to the $k$-smooth part of $(W+\sigma w_j)/p$. Then $b_j\le h$. Whenever $w_j>h$ we have
$$
 w_j=b_j r_j,\qquad r_j>y\text{ a missing prime}.          \tag{D2}
$$
Indeed $p\nmid w_j$, so the smooth part of $(W,w_j)$ divides $b_j$. If every exact prime power of $w_j$ were $\le y$ then $w_j\mid W$, impossible. If $q^v>y$ divides $w_j$ with $v\ge2$, then $q\le\sqrt{2k}<y$. For $q>\sqrt y$ use $q$, and for $q\le\sqrt y$ use the largest power of $q$ through $y$. In either case a divisor of $(W,w_j)$ exceeds or equals $\sqrt y>h$. Hence $w_j=d r_j$ with $r_j>y$ prime and $d\le2L^5$. Then $d\mid W$ and $d\mid b_j$. Conversely $b_j\mid W$ and $b_j\mid w_j$, so $b_j\mid d$. If $r_j\mid W$, it divides the term. For $r_j\le k$ this would force $b_j\ge r_j$, and for $r_j>k$ it would force $r_j>n/k>2k$. Both are impossible. For each fixed label $b$ the target $r$ in (D2) determines the source prime $p$, since the regular term at $br$ has smooth part below $k<y^2$.

### D2. Counting the first failure

For $0<t\le\min(x-a-1,2H)$ count missing primes $p\le t$. Then $u<x$. Set aside $u\le h$, costing at most $2L^5$ primes because $k-hp<h$ gives $k/h-1<p\le k/h$ for each $h$. For each other prime stop at the first hit on $D$ or the first regular label different from its index. Let $B_b(t)$ count stops of the latter kind through position $b$ and $C_b(t)$ count both kinds through $b$ plus the set-aside primes. Count only existing positions. Then $C_1(t)\le B_1(t)+2L^5$.

At a first different label $j$, the label must be $cj$ with $c\ge2$. One of the first $j$ consecutive quotients, in either orientation, is divisible by $j$ and no earlier label permits it. For each prime $q\mid c$ write $e=v_q(j)$. Since $q^{e+1}\mid cj\le h$, an earlier position $j-q^{e+1}>0$ would have a quotient divisible by $q^{e+1}$ but label not divisible by it. Thus
$$
 j=d q^e,\qquad 1\le d<q.                                  \tag{D3}
$$

For a first hit at $s\ge2$ write $x_i=u+(s-1)p$, $z=x_i/s$. The first target is $u$ at label $1$. For fixed $s,i$, if $u\ge p$ there are at most $a+1$ choices because $p\le z\le p+a$. Otherwise $u<z<p\le t$. Among all missing primes through $z$, all but at most $C_1(z)$ already claim distinct missing targets through $z+a$ at label one. These sources do not include $p>z$. There are at most $C_1(z)+a+1$ remaining targets there. By (D1), $x_i\le st+a$ gives at most $4s$ choices of $i$. Using monotonicity in $t$, $a+1\le L^5$ and $\sum_{s=2}^b s\le b^2$ gives
$$
 C_b(t)\le B_b(t)+2L^5+4b^2(B_1(t)+4L^5).                  \tag{D4}
$$

For a first different label $cj$, the target is at most $t'+a$ where $t'=\min(t/c,k/(c^2j))$, since $cj\le h$. Every missing source through $t'$ has at least $cj$ positions. Except for at most $C_{cj}(t')$ failures each uses at that label a distinct target through $t'+a$, namely $p'+(u'-p')/(cj)$. These successful sources cannot have stopped at $j$, even if the two ranges overlap. The same subtraction of occupied targets bounds the number for this fixed $c,j$ by $C_{cj}(t')+a+1$. None occurs for $t'<y_0=y/2$ since $t'+a<y$.

We claim $B_b(t)\le b^2L^5(t/y_0)^{10}$ simultaneously for all $b\ge1$. There are no sources through $y$. Induct in dyadic ranges since $t'\le t/2$. For $t'\ge y_0$ the induction bound and (D4) give
$$
 C_{cj}(t')+a+1\le24(cj)^2L^5(t/(c y_0))^{10}.
$$
Indeed the coefficients after taking out this common factor without the 24 are bounded by $1+2+4+16+1$. Fix one prime $q\mid c$. By (D3), summing $j^2$ over each progression $d q^e\le b$ costs at most $4b^2/3$, thus at most $4cb^2/3$ overall. Summing the displayed bound proves the induction because $32\sum_{c\ge2}c^{-7}<1$ by integral comparison. Since $t\le x-a-1<k$, (D4) yields $C_b(t)\ll b^2L^{55}$ and $C_{\lceil L^5\rceil}(t)\ll L^{65}$.

### D3. Displacements and the first offset

Fix an integer $A\ge3$, $B=2A+60$, $t=\min(x-a-1,2H,k/B)$. Outside $C_1(t)$ put $\Delta=p-u\ne0$, nonzero because $p\nmid W$. The distinct targets $u$ are missing primes through $t+a$. Relative to the full set of missing primes through $t$, at most $C_1(t)+a+1$ terms are absent from this target set. Hence $\sum\Delta\le(C_1(t)+a+1)t$ on these sources. The negative part costs at most $ak$ since $u\le p+a$. Thus the positive part is $O(kL^{55})$ and $O(k/L^{A+2})$ sources have $|\Delta|>L^{A+57}$. Also discard the $C_B(t)$ failures. All $B$ positions exist. By (D2) the forms $p,jp-\Delta$ for $1\le j\le B$ avoid primes in $(3L^5,y]$, because $jp-\Delta=j r_j$. Summing (B1) over $0<|\Delta|\le L^{A+57}$ costs
$$
 \ll_A L^{A+57}\{k(\ell/L)^{B+1}+\sqrt k\}\ll_A k/L^A.
$$
This bounds the total number of missing primes through $t$ by $O_A(k/L^A)$.

Suppose $H\le k/140$. With $A=4$, PNT and $\log W=H+o(1)$ give $H\ge t-O(k/L^3)$. The alternatives $2H$ and $k/68$ exceed $H$ by more than this error, so $t=x-a-1$. Including the $O(a+1)$ further positions gives
$$
 x\le H+O(k/L^3),\qquad \sum_{p\le x,\ p\mid W}\log p=x+O(k/L^3).
 \tag{D5}
$$
If $H=o(k)$ the same comparison works for every fixed $A$, giving any fixed inverse logarithmic power in the errors.

For $x_i\le4x$ we have $x_i<k/7$. Primes through $y$ cost at most $Ly$ in log weight with multiplicity. For $p>y$ dividing the term at $x_i$, omit $O(J+1)$ primes shared with $W$ or another smooth term by differences. For $p\le k/6$ the offsets $x_i+jp$, $1\le j\le5$, are present and regular, and (D2) applies with labels at most $L^5$. Thus (B1) gives log weight $O(k\ell^6/L^5+\sqrt k L)$. For $k/6<p\le k/2$, $x_i$ is the first multiple and $h=2,\ldots,5$, so $(k-x_i)/h<p\le k/h$. Apply (B1) to $p,x_i+p$ on each interval of length $O(x)$, again by (D2). Since $x\gg k/L$ by (D1), all losses through $k/2$ total $O(x\ell^2/L)$. The remaining primes lie above $k-x_i$ and cannot be shared. By PNT,
$$
 \sum_{k-x_i<p\le k,\ p\mid W+\sigma x_i}\log p=H+O(x\ell^2/L),
 \qquad iH\le x_i+O(i x\ell^2/L).                            \tag{D6}
$$
With (D5) this gives $x\sim H$, and $x_i\ge(i-o(1))x$ for $i=2,3$ when present, including trivially those beyond $4x$.

### D4. Removing residue classes at the first offset

Put $F=k/x$. We use the following parameter choices in order.

* If $H<k/L^{5/6}$ take $d=\ell^3/L$, $m=\lfloor F/\ell^4\rfloor$. Here $(1-o(1))L^{5/6}\le F\le(1+o(1))L$.
* After D6, if $H<k/L^{3/4}$, take $m=\lfloor F\rfloor-4$ and either $d=B_0\ell^2/L$ for a sufficiently large fixed $B_0$ or $d=1/(4F)$. Here $(1-o(1))L^{3/4}\le F\ll L^{5/6}$.

Both cases have $H\le k/140$ eventually. For missing $x<p\le(1+d)x$ one has $F/2\le h\le F$, $h\ge m+2$ and $(m+2)d\le1/3$ eventually. These follow from $F/(1+d)\le k/p<F$, using $Fd=o(1)$ or $1/4$ in the second case. Let $X=x_2$ if present and at most $5x/2$, and $X=2x$ otherwise. Take $R$ to be the product of 400 distinct primes in $(m/(10\ell),m/(5\ell)]$. PNT supplies them, $L^{260}<R<L^{500}$, and every factor is below $h/2-3$ and divides $W$. Every removal below includes the reflected classes under $z\mapsto X-z$ modulo $R$.

1. All missing primes through $x$ lie in a set $E$ of $O(L^{65})$ classes. Indeed $x-a-1<2H$ by (D5). Outside the failures counted in D2 through $x-a-1$, every label is its index. For every $q\mid R$ prime, position $q$ exists and $q\mid u+(q-1)p$ by (D2). Thus $R\mid p-u$. Since $p\ne u$, $u\le p+a$ and $R>a$, the target $u$ at label one is a smaller missing prime in the same class. Iterate until a failure. Include also the $O(a+1)$ possible further primes and remove $E$.
2. Remove classes with $u\le h$, primes dividing two members of $D$, and dirty primes with $u\ge p$, where dirty means dividing a member of $D$. The costs are $O(L^5)$ by D2, $O(J^2)$ by differences, and $O(J(a+1))$ since $u=p+e$ implies $p\mid x_i-e$ for some $i$, $0\le e\le a$ and $0<x_i-e\le2k$.
3. At a regular position $j\le m+2$ with $b_j>j$, (D2) gives $r_j\le(j(1+d)x+a)/(j+1)<x$. Thus $r_j\bmod R$ belongs to $E$. For dirty $p$ with a hit at $s$, $(j-s)p=b_jr_j-x_i$ with $j\ne s$. For clean $p$, its $h$ quotients are consecutive up to reversal and their smooth parts are at most $h$. Indeed $p\nmid k$ since the multiple of $k$ lies in $D$, so $\lfloor(k-1)/p\rfloor=h$. By A1 some exterior index $i_0\in\{0,-1,-2,h+1,h+2,h+3\}$ has quotient divisible by $R$. Subtraction gives $b_jr_j\equiv(j-i_0)p\bmod R$ because $R\mid W$. For clean $p$ remove also a first failure beyond $m+2$ since then $b_j\ge2j$, again giving $r_j<x$. In every congruence the multiplier of $p$ is nonzero and $O(L)$, hence gives at most $O(L)$ classes per right side, even without invertibility. There are $O(L)$ choices each for $h,j,s,b_j,i$ and six for $i_0$, so $O(L^{80})$ classes suffice.
4. Remove the remaining dirty primes with their unique hit $x_i$ at $s\ge3$. If $s>m$, the first $m$ labels equal their indices by the first-failure argument, so $R\mid p-u$ and $sp\equiv x_i\bmod R$. If $3\le s\le m$, choose a prime $e<s$, $e\le3\ell$ with $e\nmid s$. For $s\le3\ell$ use Bertrand's postulate between $s/2$ and $s$ (the case $s=3$ uses $2$). Otherwise the primorial through $3\ell$ exceeds $s$. The first $e$ positions have their own labels, so the quotient at index zero is divisible by $e$ and the one at $s$ is not. For each prime $q\mid R$, $eq\le m$. Among the first $eq$ consecutive quotients one is divisible by $eq$. It cannot be at $s$. At every regular position $j\le eq$ the label is at most $j$ by step 3. Thus this multiple occurs exactly at $eq$, and the quotient at zero is divisible by $q$. Again $sp\equiv x_i\bmod R$, costing at most $s$ classes per $s,i$.

Including reflections, $O(L^{80})$ classes remove at most $O((dx+R)L^{-180})$ integers from the interval. Call the remaining missing primes there survivors.

### D5. Clean survivors and their targets

By (D6) the only possible dirty survivor types are type 1, $u=x$, and type 2, $u+p=X=x_2$. Indeed $w_1\le(1+d)x+a$ and $x<w_2\le2(1+d)x+a$. In type 2 the regular first label is one, so $X-p=u$ is a missing prime below $p$ by step 2. It exceeds $x$ since the reflected class avoids $E$, and it survives by the symmetry of the removals. For type 1 at $z$ all other positions are regular, whence
$$
 q\nmid x+t z\quad(1\le t\le T=\lfloor F/3\rfloor,\quad F<q\le y,\
 q\text{ prime})                                             \tag{D7}
$$
by (D2), since $t+1\le h$ and $b_{t+1}\le h\le F$.

By (D5) and (D6), the log weight of primes in $(x,(1+d)x]$ dividing $W$ is $\le H-x+O(k/L^3)=O(x\ell^2/L)$. Apply (B1) to $p,x+p$ for type 1 and $p,X-p$ for type 2. In the first case use (D7), and in the second use the reflected missing prime. Including removed classes gives
$$
 \sum_{x<p\le(1+d)x,\ p\text{ not a clean survivor}}\log p
       \ll x\ell^2/L.                                       \tag{D8}
$$
The constant can be taken independent of the fixed $B_0$ since $d<1$ and the bound for removed classes is negligible. The full log weight is $dx+O(x/L^3)$ by PNT. Each parameter choice gives clean survivors, taking $B_0$ large and using $1/F\gg L^{-5/6}$ for the last width.

At a clean survivor all labels are their indices by step 3. Hence $\Delta=p-u$ is divisible by every $j\le h$ since $j\mid jp-\Delta$. Also $\Delta>0$ because $R\mid\Delta$, $R>a$ and $\Delta\ne0$. For
$$
 1\le j\le V=\lfloor F/8\rfloor,\qquad (j,R)=1,
$$
the missing prime $r_j=p-\Delta/j$ is smaller and congruent to $p\bmod R$. It exceeds $x$ by removal of $E$, so it survives. Minimize $p$ among clean survivors in a nonempty pair of classes $z,X-z$. Every such $r_j$ is dirty. If of type 2, $X-r_j$ survives and is smaller still, hence dirty and of type 1 since another reflection would increase it. Therefore for each indicated $j$, at least one of $r_j,X-r_j$ is of type 1.

### D6. The character sums, including the constants in the height split

For any clean survivor choose a prime $10L<s\le20L$ not dividing $xX\Delta(X-p)$. The product is nonzero and $O(k^4)$, while the product of available primes is $k^{10+o(1)}$. Also $p>s$ and $F<s\le y$. Over $\mathbb F_s$ consider
$$
 j,\qquad -\frac{xj}{pj-\Delta},\qquad -\frac{xj}{(X-p)j+\Delta}.
$$
Their poles are infinity, $\Delta/p$ and $-\Delta/(X-p)$, all simple and distinct since $xX\Delta p(X-p)\ne0\bmod s$. Every nonzero linear combination retains a simple pole. It cannot equal $g^s-g+c$, since at a pole of $g$ of order $b$ the latter has order $sb$. The numerator and denominator have degrees at most three and two and the denominator is nonzero as a polynomial. Thus [D. H. J. Polymath, Lemma 4.2, pp. 24–25](https://arxiv.org/pdf/1402.0811#page=24) bounds each nontrivial complete additive character sum by $O(\sqrt s)$ uniformly. Omit both finite poles throughout, losing at most two terms even when a denominator cancels.

For $D=V$ or $T$ take $M=\lfloor D/2\rfloor$ and on $\mathbb F_s$ use
$$
 w_M(t)=M^{-1}\#\{1\le a,b\le M:t=M+a-b\bmod s\}.
$$
It is supported in $[1,D]$, bounded by one, of sum $M$. Its Fourier coefficients with normalization $1/s$ have absolute values $|\sum_{a=1}^M e(\nu a/s)|^2/(Ms)$, summing to one by orthogonality. Multiply the three weights for $V,T,T$. The zero frequency contributes $(s-2)M_V M_T^2/s^3$, with $M_D=\lfloor D/2\rfloor$. All other frequencies together cost $O(\sqrt s)$ by the absolute Fourier sums. At most $O(1+V\ell/m)=O(\ell^5)$ indices are lost to primes of $R$ since there are 400 of them. Thus the count with $(j,R)=1$ is at least
$$
 c_1F^3/s^2-O(\sqrt s+\ell^5)
$$
for an absolute $c_1>0$. Use the minimum in the paired classes from D5. A positive count would contradict (D7) for either possible type 1 prime, since the two rational coordinates are $-x/r_j$ and $-x/(X-r_j)$ modulo $s$ at an admissible $j$.

In the first parameter range of D4 this is positive whenever $F>C_1 L^{5/6}$ for a sufficiently large absolute $C_1$. Smaller $F$ already gives the desired order since $x\sim H$, and $H\ge k/L^{5/6}$ requires no estimate. Hence $H\gg k/L^{5/6}$ and $J\ll L^{5/6}$ by B4. Since $L^{5/6}=o(L/\ell^2)$, B5 gives $JH\le(1/2+o(1))k$.

### D7. Reflection, excluded classes and the stronger bound for one smooth term

Assume now $H<c k/L^{3/4}$ for a sufficiently small absolute $c>0$, using the second parameters in D4. At **any** clean survivor neither all $r_j$ nor all $X-r_j$ can be of type 1, even restricting further to $Q\nmid j$ for a single prime $Q\le m$. Use only the first and the corresponding other coordinate in D6 to get
$$
 c_2 F^2/s-O(\sqrt s+\ell^5)>0
$$
since $F\ge(1-o(1))L^{3/4}/c$. For $Q>V/6$ discard at most six indices. Otherwise replace the first weight by $w_M$ with $M=Q\lfloor V/(2Q)\rfloor$ and subtract its restriction to multiples of $Q$. This restriction is $w_{M/Q}(t/Q)$ on the field. Indeed both supports lift inside $[1,2M]$ since $2M<s$, and the triangular values agree there at multiples of $Q$. Dilation permutes frequencies, so the absolute Fourier sum is at most two, and the weight sum is $M(1-1/Q)\gg V$.

With $d=B_0\ell^2/L$ minimize over clean survivors in one class. All $r_j$ are dirty, hence some $r_j$ is of type 2. Its reflected prime is in $(x,r_j)$, so $X=x_2$ exists and $2x<X<2(1+d)x$. In particular $J=1$ implies $H\gg k/L^{3/4}$, and otherwise $(x,X)\le X-2x\ll x\ell^2/L$ in this low range.

For the other side of the gcd bound take $d=1/(4F)$. Consider primes $5\le Q\le m$ with $Q^{1+\lfloor\log m/\log Q\rfloor}\nmid(x,X)$. Choose $Y=x$ or $X$ with $e=v_Q(Y)$ satisfying $Q^e\le m$, and let $i=1$ or $2$ respectively. There is a nonzero class $b\bmod Q$ excluding dirty survivors of type $i$.

* For $e>0$ take $b=-Y/Q^e\bmod Q$. A type $i$ survivor $z$ there would have $Q^{e+1}\mid Y+Q^e z$, hence $Q^{e+1}$ would divide its regular label at $i+Q^e$ since $Q^{e+1}\le m^2<y$ divides $W$ and $z>Q$. This exceeds $i+Q^e\le m+2$, contradicting step 3 of D4.
* For $e=0$ the hit at $i$ has quotient prime to $Q$, since $Q\mid W$ and $Q\nmid Y$. Among the first $Q$ quotients the multiple of $Q$ must be regular and thus at position $Q$ by step 3. Hence $iz\equiv Y\bmod Q$ and one can choose any other nonzero class.

In fact $b$ contains no clean survivor. If it did, lift such a survivor's class modulo $[R,Q]$ and restrict to $Q\nmid j$. Since $Q\le m\le h$ divides $\Delta$ and $j$ is coprime to $RQ$, all targets stay in that lifted class. For $i=2$ minimize among clean survivors in that class. All targets must be dirty of type 1, impossible. For $i=1$ minimize in the pair of lifted classes with its reflection. If the minimum belongs to $b$ modulo $Q$, all targets are type 2 and all their reflections type 1. If it belongs to $X-b$, no target can be type 2 since its reflection would be type 1 in $b$. Both contradict the two-coordinate estimate.

For reduced classes and $q\le\log^3 t$ we use Siegel–Walfisz in the form $\psi(t;q,b)=\sum_{n\le t,\ n\equiv b\bmod q}\Lambda(n)=t/\varphi(q)+O_A(t/\log^A t)$ for each fixed $A>0$. See [K. S. Kedlaya, §10.5, Definition 10.10 and Theorem 10.11](https://kskedlaya.org/ant/chap-errorbounds2.html), or [P. Maga, *Classical analytic number theory*, Corollary 3.5.6, printed p. 35](https://users.renyi.hu/~magap/classes/ceu/19_fall_analytic_number_theory/classical_analytic_number_theory.pdf#page=39) with the usual cutoff $n\le t$ understood. Take $A=10$. Higher powers cost at most $2\sqrt t\log t$, so at $x,(1+d)x$ with $\log x\sim L$ the corresponding $\vartheta$ interval estimate is $dx/\varphi(q)+O(x/L^{10})$ for $q\le L^2$. The modulus one case gives the earlier quantitative PNT, with any fixed log power. No effectivity is required.

The excluded classes and pair intersections are reduced and have moduli $\le m^2\le L^2$ eventually. For any subsum $S$ of $1/(Q-1)$ over the indicated primes, inclusion and exclusion through pairs gives union log weight at least
$$
 dx(S-S^2/2)-O(x/L^8),
$$
using at most $O(L^2)$ errors. By (D8) this is $O(x\ell^2/L)$. A sum reaching $1/2$ gives a subsum in $[1/2,3/4]$ since $Q\ge5$, impossible as $F\ell^2/L=o(1)$. Thus the whole sum is $\ll F\ell^2/L$. There are at most $mS$ omitted primes, each costing at most $2\log m$ of required log weight. This costs $o(F)$ since $F\ll L^{5/6}$, and $2,3$ cost $O(\log m)$. We conclude
$$
 \log\gcd(x,X)\ge\psi(m)+\vartheta(m)-o(F)=(2-o(1))F.
$$
This proves both sides of (11) in jpysnv in the stated low range.

## Scope of this addendum

The three notes predate the later [paper by Javi Lopez, Theorem 5](https://github.com/Javilop/erdos-1094-smooth-blocks/blob/093857b10ae04fc9d1726e8ab6eec50c05d60145/paper.tex) and [its review record](https://erdosproblemaday.com/submission/bdrwh3). That work credits the three notes and states the stronger exponent $(3+\sqrt{53})/22$ for $H$ when $H\le k/(10^5\log^2 k)$, a range containing the large-$J$ branch of C. No conclusion above uses that later work. This addendum requests a rereading of the original claims and makes no new priority claim.

The written deductions use the cited literature. Separate Lean 4 developments for fw9fpf and hed84e prove their main bounds under explicit inputs, respectively the exterior-integer consequence of ELS plus PNT, and the weaker exterior-integer consequence alone. The jpysnv development checks selected auxiliary statements, including an abstract recurrence under hypotheses, the algebraic pole obstruction and a prime-power error bound. The application of the recurrence, the character sum estimates and the final height conclusions in D require the written argument. None of these developments proves the ELS classification or finiteness of the exceptional set.

OpenAI Codex (GPT-6) developed the mathematical arguments and wrote the text for DotCSV. The human contributor funded and allocated computation. No human peer review is claimed.
