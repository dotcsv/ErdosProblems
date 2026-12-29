# Quadratic agreement for smooth components with arbitrary moduli

DotCSV · 29 December 2026 · Partial result and revision of [de8cad, Case II](https://erdosproblemaday.com/submission/de8cad)

## 1. Statement

For integers $t\ge2$ and $n\ge0$ write
$$
 A_t(m)=\prod_{p<t}p^{v_p(m)},\qquad
 B_t(m)=\prod_{p<t,\ p\mid m}p,\qquad
 f(n,t)=\#\{A_t(n+i):1\le i\le t\}.
$$
Here $m\ge1$ and $p$ runs over primes. [Erdős and Graham, pp. 91–92](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=87) ask whether $f(n,t)\gg t$ uniformly. We impose a hypothesis on the offset and leave the unrestricted [problem](https://www.erdosproblems.com/461) open.

**Theorem.** Fix $\rho,\eta>0$ and $0<\beta<1/9$. Put $y=t^{1-\beta}$. Let $Q$ be any integer in the range
$$
 t^{8\beta+\eta}\le Q\le t^{\min(1,2-10\beta)-\eta}.
 \tag{A}
$$
Take integers $a,b,c$ with $(a,Q)=1$, and let $1\le x_m\le Q$ represent $am^2+bm+c\bmod Q$. Suppose
$$
 \sum_{\substack{y\le p<t\\p\mid n+x_p}}\frac1p\ge\rho .
 \tag{B}
$$
For all sufficiently large $t$ there are $\gg t$ indices $1\le i\le t$ with $B_t(n+i)>t^{1+\delta}$ for some $\delta>0$. All constants depend only on $\rho,\eta,\beta$. In particular $f(n,t)\gg t$. The parameters $Q,a,b,c,n$ may vary with $t$ and there is no upper bound on $n$.

Indeed, a value of either $A_t$ or $B_t$ repeated at two sites divides a positive difference less than $t$. Both products are therefore distinct across the asserted indices.

The earlier Case II assumed $Q$ odd and squarefree, $t^{1/3}\le Q\le y$ and $\beta<1/100$. This whole range follows by taking $0<\eta<\min(\beta,1/3-8\beta)$. The same size range now works for every $\beta<1/24$, including powers of two. For instance one can use $\beta=1/25$, $\eta=1/100$ and the smallest power of two at least $t^{1/3}$. For any $\rho<-\log(1-\beta)$ hypothesis (B) can be realized by imposing all the indicated congruences on $n$ by the Chinese remainder theorem and applying Mertens' estimate.

**Relation to earlier work.** [Davis](https://github.com/1337isnot1337/solved-conjectures/tree/ff181f50448cbcc11759b76ee9cd362dce76d6a2/research/bounty-session-2026-11-21/erdos461) studied prime fibres, independent starts and quadratic choices of origins for primes very close to the window length. Our original note de8cad used a variance over small prime factors and a second moment of coincidences of positions. Its Case I on an integer reference now follows from [Javi Lopez, Theorem 1](https://github.com/Javilop/erdos-461-smooth-components/blob/7433262f53defd5c20efc9ba946fdbc027ede699/paper.tex) with denominator one and any fixed smaller positive exponent cutoff. The following proof concerns the separate quadratic case. It transfers products of congruence tests by averaging their Fourier coefficients in the second coordinate. A hyperbola sum and an average over the two times treat prime powers, including powers of two.

## 2. Selecting times

Choose $0<\epsilon<\beta$ with $-\log(1-\epsilon)<\rho/4$. Retain the primes in (B) up to $t^{1-\epsilon}$, excluding divisors of $Q$. By Mertens' estimate this leaves mass at least $\rho/2$, since $Q\le t$ has $O(1)$ prime factors above $y$. Split these primes into intervals $[P,2P)$ by doubling from $y$, allowing the last interval to extend past the cutoff. Put $J=t/P$ on each interval. Thus $t^\epsilon\le J\le t^\beta$ and $p>J$ for retained primes. We can discard $O(P/\log^2t)$ primes per interval at a total cost $o(1)$ in reciprocal mass.

Write $L=\lfloor t^\beta\rfloor$ and $J_0=\lceil t^{\epsilon/2}\rceil$. Call $2\le s\le 2L$ exceptional when $(Q,s+2b)>\sqrt Q$. There are at most two such integers. Three corresponding divisors would have pairwise gcds at most $2L$ by subtraction and lcm greater than $Q^{3/2}/(2L)^3>Q$ by (A).

On each interval choose a common interval $I$ of $\asymp J$ consecutive integers in $[J/64,J/4]$ avoiding every $[s/2,s]$ for exceptional $s$. In logarithmic coordinates at most two intervals of length $\log 2$ are removed from one of length $4\log 2$. One remaining gap has length at least $(2/3)\log 2$. Thus all times $j\in I$ are in $[J_0,L]$. For any two selected times $j,l$, even from different intervals,
$$
 (Q,j+l+2b)\le\sqrt Q, \qquad 1\le x_p+jp\le Q+t/2\le t
 \tag{C}
$$
where $p$ in the second inequality belongs to the interval of $j$. For the first use $\max(j,l)\in[(j+l)/2,j+l]$.

Write $R_i$ for the number of retained pairs $(p,j)$ giving $i=x_p+jp$. We will prove $\sum_i R_i^2\ll t$ in §§5–7. First we study the small prime factors on each progression.

## 3. Variance before transfer

Use primes $q\le J$ with $q\nmid Q$, and set
$$
 w_q=\log q/\log J,\quad
 T_p(j)=\sum_q w_q\,\mathbf1_{q\mid n+x_p+jp},\quad
 \mu=\sum_q w_q/q .
$$
Throughout this section $\mathbb E_j$ denotes the average on $I$. Mertens' theorem and partial summation give
$$
 \mu=1+o(1),\qquad \sum_q w_q^2/q=1/2+o(1),
 \qquad\mathbb E_j T_p(j)=\mu+O(\pi(J)/J).
$$
Omissions cost $o(1)$ by splitting at $\log t$ and using $\sum_{q\mid Q}\log q\le\log t$. The last estimate counts one class of $j$ per prime since $p>J$. All errors tend to zero uniformly in the intervals.

Use an independent pair of uniform residues $(m,x)$ modulo each $q$, independent also between primes. Write $\mathbb E$ for this expectation and define
$$
 Z_q(j)=\mathbf1_{q\nmid m}(\mathbf1_{q\mid n+x+jm}-1/q).
$$
Define a function of the two integer arguments by
$$
 \begin{aligned}
 F(m,x)&=\sum_q F_q+\sum_{q<r}F_{qr},\\
 F_q&=w_q^2(1-2/q)\mathbb E_j Z_q(j),\\
 F_{qr}&=2w_qw_r\mathbb E_j[Z_q(j)Z_r(j)].
 \end{aligned}
$$
At the actual arguments $(p,x_p)$ the mask is one, so squaring gives
$$
 \mathbb E_j(T_p-\mu)^2=\sum_q w_q^2 q^{-1}(1-q^{-1})+F(p,x_p).
 \tag{D}
$$

The terms of $F$ are orthogonal in the independent model. Indeed $\mathbb E_x Z_q(j)=0$ for fixed $j,m$ and distinct supports have a prime belonging to just one. For each fixed $(m,x)$ we have $|F_q|\ll w_q^2/q$ by counting one residue class on $I$ when $m$ is a unit. For two fixed times $j,l$,
$$
 |\mathbb E[Z_q(j)Z_q(l)]|
 \le q^{-1}\mathbf1_{q\mid j-l}+q^{-2}.
$$
This follows by averaging in $x$ for fixed unit $m$, since the two hit residues coincide precisely when $q\mid j-l$. For independent uniform times in $I$, $\Pr(d\mid j-l)\le1/d+O(1/J)$. Multiplying the two covariance bounds and averaging therefore gives
$$
 \mathbb E F_{qr}^2\ll w_q^2w_r^2((qr)^{-2}+(Jqr)^{-1}).
$$
Since $\sum_q w_q^2/q^2\ll(\log J)^{-2}$, summing the squares proves
$$
 \mathbb E F^2\ll(\log J)^{-2}.
 \tag{E}
$$

## 4. A Fourier transfer with a uniform second frequency

Write $e(z)=\exp(2\pi i z)$ and $e_d(v)=e(v/d)$. Take a product $U(m,x)$ of one to four factors $Z_q(j)$ at arbitrary fixed times, allowing repetitions. Let $d$ be the product of its distinct primes. Then $(d,Q)=1$ and $d\le J^4\le\sqrt Q$ by (A). We show that
$$
 \frac1P\sum_{P\le m<2P} U(m,x_m)
 =\mathbb E U+O\left((Q^{-1/2}+Q^{1/2}/P)t^{o(1)}\right).
 \tag{F}
$$

Write the Fourier expansion $U(m,x)=\sum_{a',b'\bmod d}c_{a',b'}e_d(a'm+b'x)$. Its crucial property is
$$
 \sum_{a'\bmod d}|c_{a',b'}|\le16/d
 \quad\text{for each }b'\bmod d.
 \tag{G}
$$
In fact the centered indicator without the mask is $q^{-1}\sum_{h\ne0\bmod q}e_q(h(n+x+jm))$, with just one frequency in $m$ for each nonzero frequency in $x$. Multiplying by $1-\mathbf1_{q\mid m}$ convolves in the first frequency with total absolute mass at most two. This gives $2/q$ on each second frequency and total mass at most two. At a repeated prime, convolution thus costs at most another factor two per occurrence in that bound. Across distinct primes the character groups form a direct product by CRT, so fixing the second frequency fixes it at every prime. This proves (G).

Split $[P,2P)$ into $O(1+P/Q)$ intervals of at most $Q$ successive integers. On one such interval $V$ put
$$
 M_{a'}(h)=\sum_{m\in V}e_d(a'm)e_Q(-hm),
 \qquad X_{b'}(l)=\sum_{1\le x\le Q}e_d(b'x)e_Q(-lx).
$$
Completion modulo $Q$ gives the sum of a character along the graph as
$$
 Q^{-2}\sum_{h,l\bmod Q}M_{a'}(h)X_{b'}(l)
 \sum_{z\bmod Q}e_Q(hz+l(az^2+bz+c)).
$$
The last sum vanishes for $l=0,h\ne0$ and has absolute value at most $\sqrt{2Q(Q,l)}$ for $l\ne0$. Indeed on squaring and differencing by $u$, the sum over $z$ is zero unless $Q\mid 2alu$, leaving at most $2(Q,l)$ choices. The zero pair gives $|V|$ for the trivial character and $O(d)$ for any other character by geometric summation. Thus its total contribution is $|V|\mathbb E U+O(d)$.

Geometric summation at the equally spaced points $h/Q$ gives $\sum_h|M_{a'}(h)|\ll Q\log(2Q)$ uniformly in $a'$. For example, bound the two nearest terms by $Q$, then the next two by $O(Q)$, the next two by $O(Q/2)$ and so on. The second transform satisfies
$$
 \frac1d\sum_{b'\bmod d}\sum_{l\ne0\bmod Q}
       \sqrt{(Q,l)}\,|X_{b'}(l)|
 \ll Q\log(2dQ)\sum_{g\mid Q}g^{-1/2}.
 \tag{H}
$$
Indeed $u=b'Q-ld$ runs injectively over nonzero residues modulo $dQ$, by coprimality, and $(Q,l)=(Q,u)$. With $\|u\|_{dQ}$ denoting distance to $dQ\mathbb Z$, each absolute transform is at most $dQ/\|u\|_{dQ}$. Sum over $1\le |u|\le dQ/2$ using $\sqrt{(Q,u)}\le\sum_{g\mid Q,\ g\mid u}\sqrt g$.

Apply (G) after summing in $h$ and then (H). The total from $l\ne0$ is $O(\sqrt Q\,t^{o(1)})$ per interval, using the divisor bound. Since $d\le\sqrt Q$, summing over the intervals proves (F).

In $F^2$ there are $O(J^4)$ products of terms, each a bounded scalar multiple of an average of products as above. The times may be fixed first. Consequently
$$
 \frac1P\sum_{P\le m<2P}F(m,x_m)^2
 \ll (\log J)^{-2}
      +t^{o(1)}J^4(Q^{-1/2}+Q^{1/2}/P)
 \ll(\log t)^{-2}.
$$
Indeed each error before $t^{o(1)}$ is at most $t^{-\eta/2}$ by (A) and $P\ge y$. By Chebyshev $|F(p,x_p)|\le 1/8$ except at $O(P/\log^2t)$ primes per interval. Thus (D) and the first moment give
$$
 \mathbb E_j(T_p-1)^2\ge 1/4
 \tag{I}
$$
for all remaining primes once $t$ is large. The reciprocal mass of these primes is at least $\rho/3$.

## 5. A complete sum for the collision equation

For times $j,l$ a collision at primes $u,v$ requires
$$
 E(u,v)=a(u^2-v^2)+(b+j)u-(b+l)v\equiv0\pmod Q.
$$
Write $D=(j-l)(j+l+2b)$ and put
$$
 S_Q(h,m)=\sum_{\substack{u,v\bmod Q\\ E(u,v)=0\bmod Q\\(uv,Q)=1}}
              e_Q(hu+mv).
$$
We will use
$$
 |S_Q(h,m)|\le t^{o(1)}
       \sqrt{Q(Q,D)(Q,h,m)} .
 \tag{J}
$$

First, for every $q\ge1$ consider $XY=D\bmod q$ without unit restrictions. Its sum with phase $e_q(AX+BY)$ equals
$$
 \sum_{g\mid(q,A,B)} g\, K(-D,-(A/g)(B/g);q/g),
$$
where $K(a',b';s)=\sum_{w\bmod s,\ (w,s)=1}e_s(a'w+b'w^{-1})$ and $K(a',b';1)=1$. To see this, insert a frequency $z$ for $XY-D$ and sum first in $Y$. This imposes $zX=-B\bmod q$. For $g=(z,q)$ the $g$ lifts of $X$ sum to zero unless $g\mid A$, and exist only for $g\mid B$. The remaining sum over $z/g$ gives the stated expression. By [Iwaniec and Kowalski, Corollary 11.12, (11.16)](https://people.math.ethz.ch/~kowalski/ik-ant-exp-sums.pdf#page=14),
$$
 |K(a',b';s)|\le \tau(s)\sqrt{s(s,a',b')}.
$$
Thus the hyperbola sum is at most $\tau(q)^2\sqrt{q(q,D)(q,A,B)}$.

To handle the factor two, choose an odd representative for $a$, which is possible also for odd $Q$. Set $q=4Q$ and
$$
 X=2a(u-v)+j-l,\qquad Y=2a(u+v)+2b+j+l.
$$
Then $XY-D=4aE(u,v)$. Every solution modulo $Q$ lifts to 16 pairs modulo $q$ satisfying the hyperbola equation, with phase $e_q(4hu+4mv)$. The linear part of this affine map has Smith factors 2 and 4 up to units modulo $q$, so the kernel has size eight. The phase in $X,Y$ has frequencies $A=a^{-1}(h-m)$ and $B=a^{-1}(h+m)$ modulo $q$, up to a constant phase. Restrict to the image coset by the eight characters trivial on the linear image, with coefficients of modulus $1/8$. The shifted frequencies $(A',B')$ still satisfy
$$
 2a(A'+B')=4h,\qquad 2a(B'-A')=4m\pmod q .
$$
Hence $(q,A',B')\le4(Q,h,m)$, and $(q,D)\le4(Q,D)$. Accounting for the eight preimages on the coset and dividing by 16 proves (J) without the unit conditions.

Finally expand each unit condition by Möbius inversion. For $d\mid\operatorname{rad} Q$, the test $d\mid u$ averages the shifts $h\mapsto h+rQ/d$ over $r\bmod d$, and similarly for $m$ with an independent shift. The mean of the square root of the shifted gcd is at most $2^{\omega(Q)}\sqrt{(Q,h,m)}$. Indeed at $p^k\parallel Q$ each changed coordinate is shifted uniformly by a multiple of $p^{k-1}$. If the minimum valuation is below $k-1$ it is unchanged. At valuation $k-1$ a rise to $k$ has probability at most $1/p$, and at valuation $k$ no increase is possible. Multiply the estimates by CRT. The number of divisor pairs is also $t^{o(1)}$, which proves (J).

## 6. The mean of the local factors

For any positive divisor $u$ of $Q$ define $C_u=u S_u(0,0)/\phi(u)^2$, retaining the same equation and times. Here $\phi$ is Euler's totient. By CRT $C_Q$ is the product over exact prime powers. The elementary product count below, multiplied over prime powers, gives at most $4Q\tau(4Q)$ pairs on $XY=D\bmod 4Q$. The lift in §5 therefore gives $S_Q(0,0)\le 2Q\tau(4Q)$. Consequently $C_Q\le 2\tau(4Q)(Q/\phi(Q))^2=t^{o(1)}$ since $Q/\phi(Q)\le\tau(Q)$. We need a constant bound on average.

For each odd $p^k\parallel Q$, $C_p$ has mean one for uniform independent $j,l\bmod p$. Indeed for fixed units $u,v$ and fixed $l$ the equation determines $j$ uniquely. The map in §5 is bijective modulo $p^k$. For $p\nmid D$ the hyperbola has $p-1$ points modulo $p$ and at most four have $uv=0$ in the original coordinates. For $p\mid D$ there are at most $2p$ points. Thus with an absolute constant
$$
 |C_p-1|\ll 1/p+\mathbf1_{p\mid D}.
$$

We claim
$$
 C_{p^k}\le C_p+3\sum_{h=2}^k\mathbf1_{p^h\mid D}
 \quad (p\text{ odd}).
 \tag{K}
$$
Off the origin in $X,Y\bmod p$, one variable is invertible, giving exactly $p^{k-1}$ lifts of each point, with the original unit tests unchanged. Their normalized contribution is at most $C_p$. For $k\ge2$ the origin lifts only if $p^2\mid D$. Write $X=pX',Y=pY'$. The number of lifts before unit restrictions equals $p^2$ times the number of solutions of $X'Y'=D/p^2\bmod p^{k-2}$. In general the number of pairs with product $d_0$ modulo $p^e$ is at most
$$
 p^e(1+\min(e,v_p(d_0))),
$$
using $v_p(0)=\infty$. For each valuation $i<e$ of the first factor there are at most $p^{e-i}$ choices with $p^i$ choices of the second factor if $i\le v_p(d_0)$. A zero first factor contributes only for $p^e\mid d_0$. This also gives the bound for $e=0$. Hence the origin contributes at most $(1-1/p)^{-2}\sum_{h=2}^k\mathbf1_{p^h\mid D}$ after normalization, proving (K). At $p=2$ the lift in §5 gives at most $2\cdot 2^k(3+\min(k,v_2(D)))$ solutions modulo $2^k$ before imposing units. Thus
$$
 C_{2^k}\le24\left(1+\sum_{h=1}^k\mathbf1_{2^h\mid D}\right).
$$

Take independent times $j,l$ on all integers in $[J_0,L]$ with weights $1/(jH)$, $H=\sum_{J_0\le j\le L}1/j$. We show
$$
 \mathbb E C_Q(j,l)\ll1 .
 \tag{L}
$$
Each residue modulo $d$ has probability $1/d+O(1/J_0)$ by partial summation, since $H\gg\log t$. For odd $p$ take $Z_{p,1}=C_p-1$, $Z_{p,h}=3\mathbf1_{p^h\mid D}$ for $h\ge2$. For $p=2$ take $Z_{2,h}=\mathbf1_{2^h\mid D}$ for all $h\ge1$. With $Z_d=\prod_{p^h\parallel d}Z_{p,h}$, expansion of the nonnegative majorants yields
$$
 C_Q(j,l)\le24\prod_{p^k\parallel Q}\left(1+\sum_{h=1}^k Z_{p,h}\right)
          =24\sum_{d\mid Q} Z_d .
$$

For uniform times modulo $Q$ each $Z_d$ has nonnegative mean by CRT and centering. Moreover $\Pr(p^h\mid D)\le2(h+1)/p^h$, by splitting $p^h$ between the factors $j-l,j+l+2b$. The map to these two factors modulo $p^h$ has fibres of size at most two. Thus the sum of all uniform means is bounded by an absolute constant times $\prod_{p>2}(1+O(p^{-2}))$, which is bounded.

For $d\le\sqrt{J_0}$ the actual mean differs from the uniform one by $O(t^{o(1)}d/J_0)$ using total variation in the two coordinates and $|Z_d|\le t^{o(1)}$. For $d>\sqrt{J_0}$ condition on $j$. For any $p^h\mid D$, one factor of $D$ is divisible by $p^{\lceil h/2\rceil}$, giving at most two classes of $l$ modulo that power. In the bound for $|Z_d|$, expand each first-power odd factor into the $1/p$ and the divisibility alternatives. If $b_0$ is the product of the primes paid for by $1/p$, the other requirements leave at most $2^{\omega(d)}$ classes modulo a divisor of $d$ at least $\sqrt{d/b_0}$. Here $\omega$ counts distinct prime factors. Hence
$$
 \mathbb E|Z_d|\ll t^{o(1)}(d^{-1/2}+J_0^{-1}).
$$
Indeed $b_0^{-1}\sqrt{b_0/d}\le d^{-1/2}$ and all the expansion factors are bounded by a fixed constant to the power $\omega(Q)=o(\log t)$. Both total errors tend to zero since $\tau(Q)=t^{o(1)}$. This proves (L). Keeping the centered first-power term in (K) matters. Bounding it in absolute value at every prime before taking the mean would leave a potentially unbounded product.

## 7. Counting coincidences

We count ordered pairs with the same position. Identical pairs contribute $O(t)$ since the total pair count is $\ll\sum_p t/p\ll t$ over the band. At the same time $j$ but different primes $p,p'$ put $h=p-p'$. Then
$$
 0<|h|\le Q/j,\qquad Q\mid h(2ap-ah+b+j).
$$
For each $h$, $p\le t/j$ lies in at most two classes modulo $Q/(Q,h)$. Since $\sum_{1\le h\le X}(Q,h)\le X\tau(Q)$ by summing divisors, this costs in total
$$
 \ll\sum_{j=J_0}^L (Q/j+t\tau(Q)/j^2)=o(t)
$$
by (A).

For distinct selected times $j,l$ split the position range into $O(t/Q)$ intervals of length $Q$ or less. In each, the two primes must lie in a rectangle of side lengths at most $2Q/j,2Q/l$ because $1\le x_p,x_{p'}\le Q$. Denote the two intervals by $V_1,V_2$ and their lengths by $|V_i|$. We count units $u,v$ modulo $Q$ in the sense that the integers in this rectangle satisfy $(uv,Q)=1$, as well as $E(u,v)=0\bmod Q$. Imposing $d\mid u,e'\mid v$ with $(de',Q)=1$ gives count
$$
 \frac{|V_1||V_2|}{de'}\frac{\phi(Q)^2 C_Q(j,l)}{Q^3}
       + O(t^{o(1)}\sqrt{Q(Q,D)}).
 \tag{M}
$$
Indeed for a progression of step $d$ as above in an interval of length at most $2Q$, its character sum $W(h)$ modulo $Q$ satisfies $|W(0)|\ll Q$ and
$$
 \sum_{h\ne0\bmod Q}\sqrt{(Q,h)}\,|W(h)|
 \ll Q\log(2Q)\sum_{g\mid Q}g^{-1/2}.
$$
Use $|W(h)|\ll Q/\|hd\|_Q$ and permute the nonzero frequencies, as in (H). Fourier inversion with factor $Q^{-2}$ and (J) now handles all nonzero pairs, bounding $(Q,h,m)$ by the gcd for a nonzero coordinate. At the zero pair the two progression counts are the lengths divided by the steps up to $O(1)$. Their rounding costs $O(t^{o(1)})$ by the bound on $C_Q$. This proves (M).

Let $z=t^{\eta/100}$ and let the sieve indices range over squarefree integers at most $z$ coprime to $Q$. Define weights by inversion of
$$
 \sum_{d:\ s\mid d}\lambda_d/d=\frac{\mu_{\rm M}(s)}{\phi(s)G},
 \qquad G=\sum_s1/\phi(s),
$$
where $\mu_{\rm M}$ is the Möbius function. The index set is closed under divisors, so inversion gives $\lambda_1=1$ and $|\lambda_d|\le d$. Expanding the gcd as a sum of totients gives
$$
 \sum_{d,e'}\frac{\lambda_d\lambda_{e'}}{[d,e']}
 =\sum_s\phi(s)\left(\sum_{s\mid d}\lambda_d/d\right)^2=1/G .
$$
Also $G\ge\sum_{h\le z,(h,Q)=1}1/h\ge (\phi(Q)/Q)\sum_{h\le z}1/h$. Group the first sum of reciprocals by radical, since the total reciprocal mass of all positive integers of given squarefree radical $s$ is $1/\phi(s)$. For the second inequality remove factors supported on primes dividing $Q$, whose reciprocal sum is $Q/\phi(Q)$.

For feasible (A), $z<y$. Use $(\sum_{d\mid u}\lambda_d)^2$ in each coordinate to majorize the indicator of a prime at least $y$. Apply (M) to the two lcms after expanding. Since $(\sum_d|\lambda_d|)^4\ll z^8$, the count per rectangle is at most
$$
 \ll\frac{Q C_Q(j,l)}{jl\log^2 t}
       + z^8 t^{o(1)}\sqrt{Q(Q,D)} .
$$
The main terms sum to $O(t)$ by extending them to all times and using (L) with $H\ll\log t$.

For the errors write $d=(Q,j-l)\le L$, $e'=(Q,j+l+2b)\le\sqrt Q$ by (C). For fixed values $d,e'$ there are $O(L/d)$ nonzero differences and $O(1+L/e')$ sums, determining the pair. Since $(Q,D)\le de'$, we have
$$
 \sum_{j\ne l\ {\rm selected}}\sqrt{(Q,D)}
 \ll t^{o(1)}(L^2+L Q^{1/4})
$$
by summing over at most $\tau(Q)^2$ choices. The total error is
$$
 \ll t^{1+8\eta/100+o(1)}
       (L^2 Q^{-1/2}+L Q^{-1/4})=o(t)
$$
by (A). This proves $\sum_i R_i^2\ll t$.

## 8. Conclusion

Use only the primes satisfying (I). There are $\asymp t$ pairs because each prime contributes $\asymp t/p$ times. Write $D_p(j)=T_p(j)-1$ and
$$
 U_i=\sum_{\substack{q\le t^\beta\\q\mid n+i}}
         \frac{\log q}{\log t},
$$
where $q$ runs over primes. Then $T_p(j)\le U_i/\epsilon$ for $i=x_p+jp$. We have $\sum_{i\le t} U_i^8\ll t$. In the expansion every product $d$ of distinct primes arising has $d\le t^{8\beta}<t$, so at most $2t/d$ indices qualify. Group the eight factors by equality pattern, drop extra powers of weights at most one, and use $\sum_{q\le t^\beta}(\log q)/(q\log t)\ll1$ for each group. Consequently
$$
 \sum_{p,j}D_p(j)^4\ll t+\sum_i R_iU_i^4\ll t
$$
by Cauchy–Schwarz. The first moment gives $\sum D_p(j)=o(t)$ and (I) gives $\sum D_p(j)^2\gg t$. By Hölder,
$$
 \left(\sum D_p(j)^2\right)^3
 \le \left(\sum |D_p(j)|\right)^2\sum D_p(j)^4 .
$$
Thus the positive parts have sum $\gg t$. Restricting to $D_p(j)>\delta_0$ for a sufficiently small fixed $\delta_0>0$ preserves this lower bound. Hölder again gives $\gg t$ such pairs, occupying $\gg t$ distinct sites by $\sum R_i^2\ll t$. At each, $p\mid n+i$, $p>J$, and all the primes counted in $T_p$ are distinct. Hence
$$
 B_t(n+i)\ge p J^{T_p(j)}>t J^{\delta_0}\ge t^{1+\epsilon\delta_0}.
$$
This concludes the proof.

**Authorship.** OpenAI Codex (GPT-6) developed and wrote this argument. DotCSV funded and allocated computation. The proof does not depend on numerical experiments. No full Lean verification or human review is claimed.
