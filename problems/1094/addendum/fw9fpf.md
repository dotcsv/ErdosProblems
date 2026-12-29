# A gap in the deficiencies and heights of binomial exceptions

DotCSV, 18 December 2026. Partial result on Erdős problem 1094.

Erdős, Lacampagne and Selfridge [1, pp. 521–522] conjecture that there are exactly fourteen exceptions to a bound on the least prime factor of a binomial coefficient. Bloom [3] asks whether the exceptional set is finite. We give necessary conditions that leave both questions open.

Let $k\ge2$, $n\ge 2k$, and assume that every prime divisor of $\binom nk$ exceeds $\max(k,n/k)$. In the interval $I=(n-k,n]$ let $D$ be the set of integers with all their prime factors at most $k$, and write $J=|D|$.

**Theorem.** Fix $0<\epsilon<1/4$. If $k$ tends to infinity through such exceptions with $J\le k^{1/2-\epsilon}$, then
$$
 \log n\ge (1-o(1))\,k/\log k,\qquad
 J\log n\le(2/3+o(1))k.
 \tag{1}
$$
In particular $1\le J\le(2/3+o(1))\log k$ in this range. In fact, uniformly over $a\in D$,
$$
 \sum_{\substack{k/3<p\le k\\p\mid a}}\log p
     =\log n+o(k/\log k).
 \tag{2}
$$
**Consequences without any restriction on $J$.** For all exceptions as $k$ tends to infinity,
$$
 (1-o(1))\, k/\log k\le J\log n \le (1+o(1))\, k\log k .
 \tag{3}
$$
Consequently if $\log n=k^{\alpha+o(1)}$ then $J=k^{1-\alpha+o(1)}$ and either $0\le\alpha\le1/2$ or $\alpha=1$. More precisely, for each fixed $\delta>0$, every sufficiently large exception with $\log n\ge k^{1/2+\delta}$ satisfies (1) and (2).

**Further consequences.** For every exception $\log n\le(1/2+o(1))k$. In the range $J=o(\log k/(\log\log k)^2)$ this holds even with $J\log n$ on the left. Also, for each fixed $\delta>0$ the widths $k$ admitting any exception with $\log n\ge k^{1/2+\delta}$ have natural density zero.

For comparison, Konyagin [4] gives a lower bound of order $\log^2 k$ for $\log n$ under the weaker condition that all prime factors exceed $k$. For positive deficiency [5, Theorem 3] gives $n\ll 2^k\sqrt k$. Related work includes a difference bound [6] and reductions by deficiency [7,8].

Throughout $p$ denotes a prime. Sections 1 and 2 establish an exterior multiple via the classification in [1]. Sections 3 and 4 force this multiple to have many prime factors and locate almost all the logarithmic weight of each member of $D$. Sections 5 and 6 supply the analytic estimates.

## 1. The clean progressions

For every prime power $p^b\le k$ the number of its multiples in $I$ is exactly $\lfloor k/p^b\rfloor$, and no higher power of the same prime exceeding $k$ has any multiple there. Indeed the number for each power is at least its floor, and the total valuation agrees with that of $k!$. Any element of $I\setminus D$ has its $k$-smooth part strictly below $k$, since dividing it by one of its prime factors exceeding $k$ leaves a quotient less than $k$. Such a prime factor divides the binomial. In particular the multiple of $k$ belongs to $D$, and
$$
 1\le J,\qquad J\log(n/2)\le\log(k!).
 \tag{4}
$$

Call $2\le m\le k-1$ clean if it divides no element of $D$. The multiples of $m$ in $I$, divided by $m$, form an interval of exactly $h=\lfloor (k-1)/m\rfloor$ consecutive integers. Indeed there are at least $h$, and among $h+1$ consecutive quotients one is divisible by $h+1$. That multiple in $I$ would have $k$-smooth part at least $m(h+1)\ge k$. For the same reason the $k$-smooth parts of the quotients are at most $h$, and therefore coincide with their $h$-smooth parts.

We use the classification of Erdős, Lacampagne and Selfridge [1, Theorems 1 and 2]. In an interval of $h$ consecutive positive integers whose $h$-smooth parts are at most $h$, the parts are a permutation of $1,\ldots,h$. There is an integer $b$ just outside the interval, at distance at most three from the nearest term, divisible by every prime $p\le h$ with the following possible exceptions:
$$
 p\in[h/2-3,h]\quad\text{and}\quad
 (p=h \text{ or at least one of } p-2, p+2 \text{ is prime}).
 \tag{5}
$$
Here and below the classification consequence is used only for large $h$. To check it directly against the list on pp. 508–509, number the interval from 1. Use index 0 for the identity, $-1$ after a cyclic shift by one, and $-2$ for the family starting at 3. Reflect these indices when the sequence is flipped. For an unaffected prime, the indices with labels divisible by $p$ are congruent to the chosen exterior index modulo $p$. This remains true for the final labels 1, or 1 and 2, of the shifted families, since the primes $h+1$ in the first family, and $h+2$ and $(h+1)/2$ in the second, exceed $h$ or are covered by (5). A prime-power swap between $p^b$ and $p^{b-1}$ for $b>1$ preserves all prime supports. For $b=1$ the swap requires $h=p$. The twin switches affect only the twin primes in (5), since the double switch keeps the factor 2 at its previous positions. For the special family $h=12u-3$, the pair $6u-1,6u+1$ and the optional twins above $6u$ are also covered by (5). There is always at least one multiple of each $p\le h$ in the interval.

By the prime number theorem and the upper bound for twins proved in Section 5, the primes not excepted have sum of logarithms $(1+o(1))h$. Moreover for two lengths $h'\ge h$ the primes common to both conclusions have sum $(1+o(1))h$ uniformly, by discarding all primes belonging to twin pairs, as well as $h,h'$.

Fix $0<\eta<1$, put $L=\log k$ and
$$
 M=\left\lfloor k/((1+\eta)L)\right\rfloor.
$$
For a clean $m\le M$, let $W_m=mb$ with $b$ as above. This is a multiple of $m$, outside $I$ and in $[n-k-3m,n+3m]$. For any two such $m$, the two exterior values differ by $O(k)$ and share a divisor of size at least
$\exp((1+o(1))(1+\eta)L)>3k$
for sufficiently large $k$. They are equal. Write $W$ for this common value if it exists. Then
$$
 \begin{gathered} W>0,\quad W\notin I,\quad 0<|a-W|\le 2k\quad(a\in I),\\
 2\le d\le M,\ d\nmid W\ \Longrightarrow\ d\mid a\text{ for some }a\in D .\end{gathered}
 \tag{6}
$$
Also $W$ is divisible by every prime up to $0.4L$.

**Proof of the consequences assuming (1) and (2).** The upper bound in (3) follows by (4). If $J\le k^{1/4}$, apply (1) with $\epsilon=1/8$ and use $J\ge1$ for the lower bound. Otherwise every prime up to $M$ divides either a member of $D$ or $W$ if it exists. Indeed in the absence of any clean modulus all such primes divide members of $D$. In either case
$$
 (1+o(1))M\le J\log n+\log(n+3M).
$$
As $J>k^{1/4}$, the last term is negligible compared with $J\log n$. Let $\eta$ tend to zero after taking a lower limit. This proves (3). If $\log n\ge k^{1/2+\delta}$ then (3) implies $J\le k^{1/2-\epsilon}$ for $\epsilon=\min(1/8,\delta/2)$ and all sufficiently large $k$. The asserted alternatives for $\alpha$ follow. We now return to the hypothesis on $J$ of the theorem.


## 2. Obtaining a clean progression

First, for every $0\le j<k$ and every sufficiently large $k$, there exists a prime $q\le k^{\epsilon/2}$ with
$$
 j\bmod q < k\bmod q .
 \tag{7}
$$
Put $a=j,\ c=k-1-j$, so $a+c=k-1$. Among $P=k^{\epsilon/4}$ and $P=k^{\epsilon/40}$ choose one for which each of $a,c$ is either at most $P^{1/2}$ or at least $P^4$. This is possible since the larger of $a,c$ exceeds both fourth powers and the intervening ranges are disjoint. On the primes $P<q\le2P$, the mean of $\{b/q\}$ is $1/2+o(1)$ uniformly for $P^4\le b\le k$, by Section 6. For $0\le b\le P^{1/2}$ the mean is $o(1)$. The mean of the carry
$$
 \{a/q\}+\{c/q\}-\{(k-1)/q\}
$$
is at most $1/2+o(1)$. It is zero at many primes not dividing $k$, since $k$ has only $O_\epsilon(1)$ prime factors exceeding $P$. At any such prime the residues of $a,c$ sum to $k\bmod q-1$, proving (7).

For a prime as in (7), $q$ cannot divide $n-j$. In fact $n\bmod q$ must be at least $k\bmod q$ by the exact count in Section 1. Now take primes $p$ in
$$
 k^{1-\epsilon}<p\le 2k^{1-\epsilon}.
$$
Any two distinct members of $D$ share at most one such prime, since their difference is at most $k-1$. At most $\binom J2\le k^{1-2\epsilon}/2$ primes divide two or more members. Hence there is a prime dividing at most one. If none, $p$ is clean. Otherwise, applying (7) to its one multiple $n-j\in D$, we have a clean $pq\le 2k^{1-\epsilon/2}$. In either case the clean modulus is at most $M$, so (6) applies.

## 3. Extending divisibility

Set $Z=\lfloor M/(2L)\rfloor$. For every prime $p\le Z$ not dividing $W$, each of the numbers $ps$ for primes $s\le 2L$ divides a member of $D$ by (6). If this were always the same member $a$, then $|a-W|$ would be divisible by every $s\le 2L$ dividing $W$. At this stage we can use the clean modulus from Section 2, whose quotient length is $\gg k^{\epsilon/2}$, so every such $s$ divides $W$. Their product exceeds $2k$, impossible. Therefore $p$ divides at least two elements of $D$. These primes have total log weight at most $\binom J2 L=o(Z)$ by multiplying the differences of pairs. Consequently
$$
 \log W\ge (1-o(1))Z,\qquad \log n\gg k/L^2,\qquad J\ll L^2 .
 \tag{8}
$$
The last assertion follows by applying the prime power count more sharply than (4). For each prime, the maximal exponent on $D$ costs at most $\lfloor L/\log p\rfloor$, while all remaining exponents are accounted for by pairwise differences. Thus
$$
 J\log(n/2)\le \sum_{p\le k}\lfloor L/\log p\rfloor\log p+\binom J2 L
 \le (1+o(1)) k .
$$
Here we used the original assumption on $J$ and the prime number theorem.

Now all positive integers through $y=k/L^5$ divide $W$. Indeed otherwise let such an integer $d$ fail. Then $ds\le M$ for every prime $s\le L^{7/2}$ and all large $k$. Each $ds$ must divide some $a\in D$ by (6). Each $s$ already divides $W$ by Section 2 and (5). The product of these primes divides $\prod_{a\in D}|a-W|\le (2k)^J$, contradicting (8) and the prime number theorem.

## 4. What can divide a member of the deficiency set?

We work relative to $W$. The number of integers $u$ with $1\le u\le 2k$ divisible by a prime power $p^b>y$ with $b\ge2$ is $O(k/\sqrt y)$. Indeed for $p\le\sqrt y$ the reciprocal sum of these powers for each prime is at most $2/y$, and above $\sqrt y$ it is at most $2/p^2$. Call these integers exceptional offsets.

Let $a\in D$, $x=a-W$ (so $0<|x|\le 2k$). We count primes $p>y$ with $p\mid a$. If $p$ divides a second member of $D$, there are at most $J-1$ possibilities for fixed $a$, since $y>\sqrt k$. If $p\mid W$, it divides $x$, giving at most one further possibility. In the remaining case, whenever $a+t p\in I$ with $t$ a nonzero integer of bounded absolute value, we have
$$
 a+t p\notin D,\qquad p\nmid x+t p .
$$
If $u=|x+t p|$ is not an exceptional offset and $u>k/p$, then $u$ must have a prime factor exceeding $y$. Otherwise every exact prime power of $u$ is at most $y$, so $u\mid W$. Thus $pu\mid a+t p$, forcing its $k$-smooth part to exceed $k$, impossible. In particular $u$ has no prime factor in $(3L^5,y]$, since the complementary factor is at most $2k/y$.

First count the primes in $(y,M]$ dividing $a$. In one of the two directions all five points $a+\sigma i p$, $1\le i\le 5$, lie in $I$, with a fixed sign $\sigma$ depending only on $a$. Omit the $O(J+k/\sqrt y+L^5)$ possible primes producing any exceptional offset or any $u\le k/p\le L^5$. This bound follows by solving each of the five linear equations for a specified signed offset. For the remaining primes the six linear forms in $p$
$$
 p,\ x+\sigma p,\ x+2\sigma p,\ \ldots,\ x+5\sigma p
$$
all avoid prime factors in $(3L^5,y]$. Section 5 bounds their number by $O(k(\log L/L)^6)$. Summing over $a$ and using $J\ll L^2$ shows that primes in $(y,M]$ dividing any member of $D$ have total log weight $o(k/L)$. By (6) all the others divide $W$, and smaller primes already divide $W$. Hence
$$
 \log n\ge \log W-O(1)\ge (1-o(1))M .
$$
Letting $\eta$ tend to zero after taking the lower limit proves the first bound of (1).

Next consider the whole interval $(y,k/3]$ for fixed $a$. As $I$ contains at least three multiples of $p$, two further multiples are available with shifts $t$ forming one of the three pairs $(-2,-1),(-1,1),(1,2)$. Count each of the three patterns separately and apply the same argument to three forms. The log weight of these prime divisors of $a$ is
$$
 \ll L\left(J+k/\sqrt y+L^5+k(\log L/L)^3\right)=o(k/L).
$$
The primes $p\le y$ contribute at most $L y=o(k/L)$ with multiplicity, by the prime power count. For $p>y$ no squares occur. This proves (2) since $a>n/2$. The excess log weight from primes $p>k/3$ shared by members of $D$ is at most $\binom J2 L$ by the differences of pairs. By (8) this is $o(k)$. Summing (2) now gives
$J(\log n-o(k/L))\le (2/3+o(1))k$, proving (1) by its first bound.

**Further consequences.** For $J=o(L/(\log L)^2)$ repeat the argument up to $k/2$ instead of $k/3$. Each $a$ has at least one neighbor at distance $p$ for every $p\le k/2$. Counting the two directions using two forms gives error
$$
 O\left(L(J+k/\sqrt y+L^5+k(\log L/L)^2)\right)
$$
per member of $D$. This time we need only that its product with $J$ be $o(k)$, which holds. Hence $J\log n\le(1/2+o(1))k$. For arbitrary $J\ge2$, the known two-term bound [6, Theorem 3] gives this height estimate already. Thus the new case for the universal upper bound is $J=1$. Indeed taking two distinct members of $D$ in the difference argument after (8) gives $2\log(n/2)\le(1+o(1))k$.

For the density claim we are in the range of (1). We show that $k$ has a prime power divisor exceeding $y$. Otherwise $k\mid W$ by Section 3. The multiple of $k$ in $I$ then lies within $O(k^{1-\epsilon/2})$ of an endpoint, since $W$ is outside $I$ but within that distance of it by the clean modulus from Section 2. Write this multiple as $a=n-j\in D$ and let $b=\min(j,k-1-j)$. For every prime $p\mid a$ we have $j\bmod p\ge k\bmod p$ by Section 1, and likewise for $k-1-j$ by subtraction. Hence any $p>k/3$ dividing $a$ satisfies $k\bmod p\le b$. There are $O(b+1)$ such primes since $\lfloor k/p\rfloor$ is 1 or 2. Their log weight is $o(k/L)$, contrary to (1) and (2).

For $K<k\le2K$ this leaves only $k=u p^a$ with $u\le(\log(2K))^5$ and $a\ge1$. The number of such $k$ is $O(K\log\log K/\log K)$ by summing the prime counting bound for $2K/u$ and including $O(\sqrt K\log K)$ higher powers per $u$. Summing dyadically proves the claim.

## 5. The upper sieve used above

For $s=2,3$ or $6$ and $1\le |x|\le2k$, consider the $s$ forms $v$ and $x+t v$ for $s-1$ distinct nonzero integers $t$ of absolute value at most five. At a prime $r>3L^5$ not dividing $x$ there are exactly $s$ forbidden classes for $v$. On the squarefree products of such primes use the multiplicative functions $g(r)=s/r$, $h(r)=g(r)/(1-g(r))$. Put $z=k^{1/20}$ and $G=\sum_{d\le z}h(d)$ on this support. For the integer variable $1\le v\le k$ the count on which the product of the forms is divisible by $d$ is $kg(d)+O(s^{\omega(d)})$.

Choose weights by the triangular system
$$
 \sum_{d\le z,\ l\mid d}\lambda_d g(d)=\mu(l)h(l)/G,\qquad l\le z.
$$
Möbius inversion gives $\lambda_1=1$, $|\lambda_d|\le1/g(d)\le d$. Squaring the sum of weights over divisors of the product gives a majorant of the indicator of avoidance. Its main term is
$$
 k\sum_{d,e}\lambda_d\lambda_e g([d,e])
 = k\sum_l h(l)^{-1}\left(\sum_{l\mid d}\lambda_d g(d)\right)^2=k/G.
$$
Indeed $1/g((d,e))=\sum_{l\mid d,e}1/h(l)$. The total error is $O(z^6)$ since $s^{\omega([d,e])}\le de$.

The product of $1+h(r)$ over the sieving primes through $w=z^{1/(4s)}$ is $\gg (L/\log L)^s$ by Mertens' theorem. Omitting primes dividing $x$ costs a bounded factor since $\sum_{r\mid x,\ r>3L^5}1/r\ll L^{-4}$. Normalize the expansion of this product to probability one. The mean of $\log d$ is at most $s\sum_{r\le w}\log r/r\le(\log z)/4+O_s(1)$, so at least half the mass has $d\le z$. Thus $G\gg(L/\log L)^s$. This proves the required upper bound $O(k(\log L/L)^s)$ since $z<y$. The same proof with the two forms $v,v+2$ gives $O(k(\log L/L)^2)=o(k/L)$ twin pairs up to $k$, sufficient for Section 1. Use the length $h$ in place of $k$ in that application. Twin pairs meeting a prime below the sieve cutoff contribute at most $O(z)$ further pairs.

## 6. A prime fractional-part estimate

We give details to avoid needing a uniformity assumption about prime sums. For any fixed $A\ge4$, uniformly in $P^4\le b\le P^A$, the mean of $\{b/q\}$ over primes $P<q\le 2P$ is $1/2+o(1)$. This suffices for Section 2 by taking $A=40/\epsilon$.

Write $e(x)=\exp(2\pi i x)$ and fix a nonzero Fourier frequency $j$. We show that the sum of $\Lambda(v)e(jb/v)$ on any subinterval of $(P,2P]$ is $O_{A,j}(P^{1-\delta})$ for some $\delta>0$, with $\Lambda$ the von Mangoldt function. Removing prime powers, partial summation, the prime number theorem and Weyl's criterion then give the assertion. For the bounded sawtooth one can sandwich it by continuous periodic functions with arbitrarily small integral difference.

We use the following consequence of [2, Theorem 2(ii)]. If $R\ge P^{1/6}$, $R\le P$, and $P^2\ll |B|/R\ll_{A,j}P^{A+1}$, then
$$
 \sum_{r\in E}e(B/r)\ll_{A,j} R P^{-c_A}
$$
on any subinterval $E\subseteq(R,2R]$, for some $c_A>0$. Indeed the absolute derivatives of order $i$ are $i!|B|/r^{i+1}$, equal to $(|B|/R)R^{-i}\exp(O(i^2))$ in the two-sided sense of that theorem. The parameter $|B|/R$ lies between $R$ and $R^{\lceil 6(A+2)\rceil}$ for large $P$. Replace the phase by its negative if needed.

Let $V=P^{1/5}$, $\mu_0=\mu\,\mathbf 1_{[1,V]}$, $\Lambda_0=\Lambda\,\mathbf 1_{[1,V]}$, and use subscript 1 for the complementary parts. The convolution identity
$$
 \Lambda=\Lambda_0+\mu_0*\log-\mu_0*\mathbf1*\Lambda_0
                +(\mu_1*\mathbf1)*\Lambda_1
$$
follows from $\log=\mathbf1*\Lambda$ and $\mu*\mathbf1$ being the convolution identity. The first term vanishes here. In the next two terms the short product $m$ is at most $V^2$. On the other factor in $(P/m,2P/m]$ the displayed estimate applies with $B=jb/m$. Partial summation handles a logarithmic weight. Summing the absolute values of the coefficients with weight $1/m$ costs at most a power of $\log P$, so these terms have a power saving.

For the last term split both variables dyadically, $u\asymp U$, $v\asymp R$, $UR\asymp P$, $U,R\gg V$, using intervals $(U,2U]$ and $(R,2R]$. Both sets of coefficients are $O(P^{o(1)})$ by the elementary divisor bound. Apply Cauchy in $v$ to remove its coefficient. For $u\ne u'$ the inner sum in $v$ has $B=jb(1/u-1/u')$ and
$$
 |B|/R\gg b/(P U)\gg P^2,\qquad |B|/R\ll_j b/P .
$$
Its range remains an interval after intersecting the two restrictions on the product. Including $u=u'$ trivially, the squared sum is
$$
 \ll P^{o(1)} R(UR+U^2 R P^{-c_A}).
$$
This gives the required saving even after summing over the dyadic boxes.

## References

[1] P. Erdős, C. B. Lacampagne and J. L. Selfridge, Prime factors of binomial coefficients and related problems, Acta Arith. 49 (1988), 507–523.

[2] T. Tao, 254A, Notes 5, Bounding exponential sums and the zeta function, 2015, Theorem 2(ii).

[3] T. F. Bloom, Erdős Problem 1094, accessed 18 December 2026.

[4] S. V. Konyagin, Estimates of the least prime factor of a binomial coefficient, Mathematika 46 (1999), 41–55.

[5] P. Erdős, C. B. Lacampagne and J. L. Selfridge, Estimates of the least prime factor of a binomial coefficient, Math. Comp. 61 (1993), 215–224.

[6] Is It Solved, iis:2611.00189, v3, on problem 1093, Section 1.

[7] Open Proof Network, 1094, reduction with one smooth element, December 2026.

[8] Open Proof Network, 1094, reduction with few smooth elements, December 2026.
