# Sylvester rigidity under a one-sided logarithmic bound

DotCSV, 18 December 2026. Partial result on Erdős problem 243.

**Theorem.** Let $a_1<a_2<\cdots$ be positive integers with $a_{n+1}/a_n^2\to1$ and $\sum_{n\ge1}1/a_n$ rational. If for some fixed real $c_0<5/3$ and all sufficiently large $n$
$$
\frac{a_n^2}{a_{n+1}}\le 1+\frac1n+\frac{c_0}{n\log n}, \tag{1}
$$
then $a_{n+1}=a_n^2-a_n+1$ eventually.

Erdős and Graham [1,2] ask for this conclusion without (1). Çıracıoğlu [3] covers $c_0=1$ even with finitely many further iterated logarithmic terms of unit coefficient. We allow $1<c_0<5/3$ by sieving changes of increment using trees of backward quadratic equations. We use no result from our separate submission on regular rates above one.

For example, a ratio $a_n^2/a_{n+1}=1+1/n+\lambda/(n\log n)+o(1/(n\log n))$ with fixed $\lambda<5/3$ implies irrationality. Choose $c_0$ strictly between $\lambda$ and $5/3$ and observe that the recurrence gives a ratio $1+O(1/a_n)$, with $a_n$ growing at least geometrically.

## 1. Record heights and runs

Suppose the conclusion fails under the stated hypotheses. We use states as in Koizumi [4] and the bounded-rise argument of Cook [5]. For a positive denominator $q$ of the sum put
$$
D_n=q\prod_{i<n}a_i,\quad C_n=D_n\sum_{i\ge n}1/a_i,\quad M_n=C_n/n,\quad h_n=C_{n+1}-C_n.
$$
Subtracting the prefix gives positive integers $C_n$, with
$$
C_{n+1}=a_nC_n-D_n,\quad D_{n+1}=a_nD_n,\quad D_n(D_n+C_{n+1})=C_n D_{n+1}. \tag{2}
$$
By quadratic growth $C_n=(D_n/a_n)(1+O(1/a_n))$, so $h_n/C_n=a_n^2/a_{n+1}-1+O(1/a_n)\to0$. Fix $\max(3/2,c_0)<c<5/3$ and put $b=c-1$. Eventually $h_n\le M_n(1+c/\log n)$. Multiplying $M_{n+1}/M_n\le1+c/((n+1)\log n)$ gives
$$
M_n\ll(\log n)^c,\quad M_j\le M_i(1+O(1/\log N))\quad(N\le i\le j\le2N). \tag{3}
$$

In fact $M_n\to\infty$. Otherwise $M_n\le K$ arbitrarily late for some integer $K\ge1$. Once this happens sufficiently late, $h_n<K+1$ forces $h_n\le K$, preserving $M_{n+1}\le K$. Bounded $C_n$ would give $h_n\to0$, hence eventually $C_n=C$ and $D_n=(a_n-1)C$, giving the recurrence by (2). Thus positive jumps occur arbitrarily late. The chain $\gcd(C_n,D_n)$ increases in divisibility and divides $h_n$, hence stabilises at $g\le K$. Divide both states by $g$ to get coprime states $u_n,v_n$ satisfying (2). Then $\gcd(a_n,v_n)=1$ since a common prime divides both next states. Thus later $a_n$ are pairwise coprime. Choose $K$ distinct prime divisors among them. Once all divide $v_n$, subsequent $u_n$ avoid their multiples. By the Chinese remainder theorem a block of $K$ consecutive integers above the current height is covered by these multiples. Jumps at most $K$ cannot cross it, contradicting unboundedness.

For any $0<\eta<1/2$ there are arbitrarily large squarefree $P$ with largest prime factor $Q$ satisfying
$$
Q\le P^{1/2+\eta},\qquad P\mid D_n\quad(n>P^2). \tag{4}
$$
Indeed, with $L_m=\operatorname{lcm}(q,a_1,\ldots,a_m)$, Bado's overlap identity [6] gives $R_m=D_{m+1}/L_m\mid C_{m+1}$ by clearing the prefix, and $R_m/R_{m-1}=\gcd(a_m,L_{m-1})$. By (3) only $O(\log m)$ of the first $m$ terms lack a new prime divisor, since each such term above one costs a factor at least two. Choose one new prime whenever possible. Discard primes at most $\sqrt m$ and sort the rest as $p_1<\cdots<p_s$, $s=m-o(m)$. For $S_i=\sum_{j\le i}\log p_j$ we have $S_s\ll2^m$ since eventually $a_{n+1}\le2a_n^2$. If $\log p_i>(1/2+\eta)S_i$ always, then $S_i>S_{i-1}/(1/2-\eta)$ for $i\ge2$, contradicting $S_s\ll2^m$ since $1/(1/2-\eta)>2$. The resulting prefix product $P>\sqrt m$ gives (4).

Take $\beta>b$ close to $b$ and $\eta>0$ small. Set $l=\beta(1/2+\eta)$, $w=b+l$, $\rho=w-c/2$. Their limiting values $b/2,3b/2,c-3/2$ allow
$$
1/4<l<1/3,\quad w<1,\quad 0<\rho<1/6,\quad 4\rho<c/2. \tag{5}
$$
Let $P$ grow as in (4), $T=P^{1/\beta}$, $N_0=\lceil e^T\rceil$. Thus $Q\le T^l$. Let $H$ be the first $(m+1/2)P$, $m$ integral, above $\max(T^c,M_{N_0})$. Then $H\asymp T^c$. Since $M_n\to\infty$, some $N=2^j N_0$, $j\ge0$, satisfies $M_N<H\le M_{2N}$. Using (3) from both ends gives $M_n=H+O(T^b)$ throughout $[N,2N]$. For $U=H+KT^b$ with fixed large $K$ we obtain
$$
h_n\le U\quad(N\le n<2N),\qquad \sum_{n=N}^{2N-1}(U-h_n)\le KNT^b, \tag{6}
$$
since $C_{2N}-C_N\ge NH$.

There are at least $NH/U=(1-o(1))N$ strict records of $C_n$ after $N$ relative to this interval as each raises the maximum by at most $U$. Fix integers $R,k\ge1$ to be chosen later. Put $L=(R+k+2)Q$. At least $N/2$ records start windows of $L$ jumps satisfying
$$
\sum_{i=n}^{n+L-1}(U-h_i)\le4KLT^b\ll_{R,k} T^w. \tag{7}
$$
Indeed each deficit occurs at most $L$ times, excluding at most $N/4$ starts besides the last $L=o(N)$. All jumps here lie in a band $H+O_{R,k}(T^w)$ of positive values. In $Q$ consecutive identical jumps each prime $p\mid P$ must divide the jump. Otherwise, since $p\le Q$, some starting height is zero modulo $p$, forcing the next to be zero by (2) and (4) as $N>P^2$. Hence their value is a multiple of $P$, at most $H-P/2$ as $U<H+P/2$. This costs $QP/2$ or more in (7), impossible since $T^b=o(P)$. Thus the first $R+k$ maximal constant runs within each window have lengths $1\le m_i<Q$ and distinct adjacent values $v_i$, with
$$
0\le U-v_i\ll_{R,k} T^w/m_i\qquad(0\le i<R+k). \tag{8}
$$

## 2. A uniform sieve

Take boundedly many distinct nonnegative integer shifts $s_i$ and monic separable integer polynomials $f_i$ of bounded positive degrees. Shifts and absolute coefficients are at most $(\log X)^A$ for fixed $A$, as is an exceptional integer $W\ge1$. Let $\delta_i$ be the fraction of elements of the Galois group over $\mathbb Q$ fixing no root of $f_i$. Count integers $1\le B\le X$ such that for each $i$, every prime $p\mid B+s_i$ with $p\nmid W$ admits a root of $f_i$ modulo $p$. Uniformly, their number is at most
$$
X(\log X)^{-\sum_i\delta_i+o(1)}. \tag{9}
$$

Each splitting field $E$ has bounded degree $d$ and absolute discriminant $D\le(\log X)^a$ for fixed $a$. Indeed take an integral generator given by a bounded integer linear combination of roots. Each pair of distinct embeddings forbids one hyperplane, so a grid with more choices per coordinate than pairs suffices. The root bound controls all conjugates by powers of $\log X$, and the polynomial discriminant of the generator bounds $D$.

For fixed $0<\xi<1$ and $y\ge\exp((\log X)^\xi)$, the count of unramified primes up to $y$ whose Frobenius fixes no root is uniformly $(\delta_i+o(1))\operatorname{Li}(y)$. This is trivial if $E=\mathbb Q$. Otherwise apply Thorner and Zaman [7] to each such conjugacy class of $\operatorname{Gal}(E/\mathbb Q)$. Their threshold $(Dd^d)^{c_2}$ is met. Both relative errors tend uniformly to zero as $\log y/\log(Dd^d)$ and $\sqrt{(\log y)/d}$ tend to infinity, since $\log(Dd^d)=O(\log\log X)$.

A possible exceptional real zero $0<\gamma<1$ of $\zeta_E$ satisfies $1-\gamma\gg_\varepsilon D^{-\varepsilon}$ for every $\varepsilon>0$. This is immediate unless $\gamma\ge1-1/(16\log D)$. Then Stark [8] applies since $E/\mathbb Q$ is normal, giving a quadratic subfield $F$ with $\zeta_F(\gamma)=0$. Its primitive quadratic character has conductor $|D_F|\le D$ by the discriminant tower formula and its $L$-function vanishes there since $\zeta(\gamma)\ne0$. Apply Siegel's theorem [9]. Taking $a\varepsilon<\xi$ gives $(1-\gamma)\log y\to\infty$, making the term $\operatorname{Li}(y^\gamma)$ negligible uniformly. Constants may be ineffective.

Put $r=2\lceil(\log\log X)^2\rceil$, $z=X^{1/(4r)}$. Omit primes dividing $W$, polynomial discriminants or nonzero shift differences. Their product is polylogarithmic, so their reciprocal sum is $O(\log\log\log X)$. Elsewhere the Frobenius test detects absence of roots modulo $p$ by reduction of the distinct roots. Partial summation from $\exp((\log X)^\xi)$ to $z$ gives reciprocal mass $(\delta_i(1-\xi)+o(1))\log\log X$ for primes failing the root test there. Exclude $B\equiv-s_i\bmod p$ for each failure up to $z$. At each prime these residues are distinct. No independence of splitting fields is needed. If $g(p)$ counts them, then $G=\sum_{p\le z}g(p)/p\ll\log\log X$ and $G\ge(\sum_i\delta_i-o(1))\log\log X$ by taking $\xi$ arbitrarily small.

Bonferroni gives an upper bound by truncating inclusion-exclusion at even order $r$. For each prime set the Chinese remainder theorem yields $X\prod(g(p)/p)$ with rounding error at most $\prod g(p)$. Total rounding error is at most $(1+O(z))^r\ll X^{1/3}$. Omitted main terms divided by $X$ cost at most $\sum_{j>r}G^j/j!$, smaller than any fixed inverse power of $\log X$. The full product is at most $e^{-G}$, proving (9).

## 3. The backward tree

At a change at time $j$ let $v=h_j$, $S_0=0$, $S_t=\sum_{u=1}^t h_{j-u}$ for $1\le t\le R$, all jumps lying in the band from (7). For $p\mid C_j$, work modulo $p$. We have $C_{j-t}\equiv-S_t$, so $x_t=-D_{j-t}$ satisfies by (2)
$$
x_0=v,\qquad x_t(x_t+S_{t-1})=S_t x_{t-1}\qquad(1\le t\le R). \tag{10}
$$
Put $g_t(X)=X(X+S_{t-1})/S_t$. Define monic integer polynomials
$$
F_0(X)=X-v,\qquad F_t(X)=S_t^{2^{t-1}} F_{t-1}(g_t(X)).
$$
Then $F_t(x_t)\equiv0$ by substitution for $p\nmid S_1\cdots S_R$. We may put $S_1\cdots S_R$ into $W$ in (9).

Over $\mathbb Q$ the successive preimages form a binary tree. For $u_t=-S_{t-1}^2/(4S_t)$ the product of discriminants of sibling pairs at level $t$ is
$$
A_t(v)=\prod_{F_{t-1}(y)=0}(S_{t-1}^2+4S_t y)=(-4S_t)^{2^{t-1}} F_{t-1}(u_t).
$$
Counting multiplicities, these are integral linear forms with nonzero slope in $v$ by the recursion. Their roots $z_t=g_1\circ\cdots\circ g_{t-1}(u_t)$ are distinct and $|v-z_t|\asymp_R H$ for large $T$.

Indeed, scale by $H$ and pass to unit jumps, where $g_j(X)=X(X+j-1)/j$, $u_j=-(j-1)^2/(4j)$. Here $z_1=0$, $z_2=1/64$, and $z_2>z_3>\cdots>0$. For $j\ge2$, $u_{j+1}$ lies strictly between the critical point $-(j-1)/2$ and zero. Hence $g_j$ maps $[u_{j+1},0)$ increasingly into $(u_j,0)$, since its minimum is $u_j$. The last map $g_1(X)=X^2$ reverses order on negative inputs. This proves the assertions by continuity at fixed depth. Thus every $A_t(v)\ne0$, giving successive separability of the $F_t$. All coefficients of $F_t,A_t$ are $T^{O_R(1)}$ in absolute value.

**Full group criterion.** If $A_1,\ldots,A_R$ have independent classes in $\mathbb Q^\times/(\mathbb Q^\times)^2$, the Galois group on the tree is the full automorphism group.

Proceed by induction. Each level generates a field containing the previous one by $g_t$. The full group through level $t-1$ has exactly $t-1$ independent quadratic characters. At each level the kernel of restriction to earlier levels consists of independent sibling flips. Transitivity on parents forces a character there to restrict to zero or the sum of all flips in additive notation. Thus each level adds at most one independent character. The sign on that level is new since one sibling flip changes it. The square roots of $A_1,\ldots,A_{t-1}$ lie in the preceding splitting field as products of sibling differences. By independence their products realise all quadratic characters.

Thus $\sqrt{A_t}$ lies outside this field, so the new Galois kernel contains a flip vector of odd weight by its action on $\sqrt{A_t}$. It is a binary subspace on parents invariant under the preceding full group, a transitive 2-group. A proper such subspace has nonzero orthogonal complement. Its nonzero vectors are odd in number, so one is fixed since all nontrivial orbits have even size. This must be the all-ones vector, contradicting odd weight in the kernel. Hence the kernel is full, including at $t=1$.

For the full group the probability of fixing a leaf satisfies $q_0=1$, $q_{t+1}=(1-(1-q_t)^2)/2=q_t-q_t^2/2$, by conditioning on fixing both first children and using independent uniform subtree actions. Thus $q_t\to0$. Fix $R\ge2$ so that
$$
\alpha=1-q_R>\max(w,3/4). \tag{11}
$$

**Exceptional values.** With preceding jumps fixed, the number of exceptional $v$ failing independence in the intersection of this band with any interval of length $Y$ is
$$
\ll T^{o(1)}(1+Y/\sqrt H). \tag{12}
$$
Indeed some nonempty product of distinct $A_t$ is a square. Divide the forms by their contents. All pairwise determinants of the resulting primitive forms are nonzero by distinctness of roots. For any chosen factor $av+d$ in the relation, its signed squarefree part $m$ divides the product of the contents and determinants. Each prime of odd valuation must divide a content or another factor, hence in the latter case a determinant. This product has absolute value at most $T^{O_R(1)}$, giving $T^{o(1)}$ choices for $m$ by the divisor bound. There are boundedly many relations and factors.

Write $av+d=mz^2$, $z\ge0$. Primitivity gives $\gcd(a,mz)=1$. Thus $z$ lies in $T^{o(1)}$ classes modulo $|a|$ by the unit square-root bound of two per odd prime power and four at two. Since $|av+d|\asymp |a|H$ by separation, the $z$-interval has length $O(Y\sqrt{|a|/(|m|H)})$. Counting in these classes gives (12).

## 4. Changes within one square class

Suppose $h_{j-2},h_{j-1},v$ have the same squarefree part $d$, so they equal $dz^2,dx^2,dy^2$ respectively with $x,y,z$ positive integers and $x\ne y$. The first preimages are $\pm dxy$. The second-level discriminants divided by $d^2$ are
$$
x^4\pm4xy(x^2+z^2). \tag{13}
$$
One is negative as $y/x,z/x\to1$. We show the positive one is a nonsquare.

Put $r=y-x$, $s=z-x$, $D=\max(|r|,|s|)\ge1$. By (5),(7),
$$
D\ll T^w/\sqrt{dH}\ll T^\rho/\sqrt d,\qquad x\asymp T^{c/2}/\sqrt d,\qquad D^4=o(x).
$$
With $A=4(r+s)/3$, $B=(-8r^2+20rs+10s^2)/27$, subtracting $(3x^2+Ax+B)^2$ from the positive expression gives
$$
(4rs^2-2AB)x-B^2. \tag{14}
$$
Thus the positive square root differs from $3x^2+Ax+B$ by $O(D^3/x+D^4/x^2)=o(1)$. If integral it must equal that rational of denominator dividing 27. Since $B^2=O(D^4)=o(x)$ and the coefficient of $x$ in (14) has bounded denominator, equality forces that coefficient and $B$ to vanish. But $10s^2+20rs-8r^2=0$ is impossible for $r\ne0$ since the discriminant in $s/r$ is 720.

These nonsquares of opposite signs have independent classes. Adjoining their square roots gives the splitting field of $F_2$, with independent flips and fraction $1/4$ fixing no leaf.

Two different jumps in the band with the same squarefree part $d$ differ by at least $\sqrt d$ times the sum of their square roots, hence by at least $\sqrt H$. Thus $d\ll T^{2\rho}$. The number of band values admitting such a partner is at most
$$
\sum_{d\ll T^{2\rho}} O(1+T^w/\sqrt{dH})\ll T^{2\rho}. \tag{15}
$$

## 5. Counting the windows

Put $X=3NH$. By Section 1 each selected record height $C_n$ is at most $X$ and $\log X\ge T$. Fix a description $(m_i,v_i)_{0\le i<R+k}$ of the first runs. For each of the last $k$ runs, $R\le i<R+k$, the first jump is a change at height
$$
C_n+s_i,\qquad s_i=\sum_{t<i}m_t v_t.
$$
The shifts are distinct positive integers and we know all $R$ preceding jumps at every such change. Coefficients, shifts and the product $W$ of $S_1\cdots S_R$ over these changes are bounded in absolute value by fixed powers of $T$, with $W\ge1$. Thus (9) bounds the number of distinct starting heights for this description by $XT^{-\sum_i\delta_i+o(1)}$, using the tests below. Indeed for positive total saving the exponent on $\log X$ is eventually negative, and for zero saving we use the trivial bound $X$. All estimates are for fixed $R,k$.

Classify the last $k$ runs by their first jumps. Type **G** satisfies the independence criterion, type **E** fails it but has $v_{i-1}v_i$ nonsquare, and type **S** has $v_{i-1}v_i$ square. These are disjoint since $A_1=4v_{i-1}v_i$. The saving $\delta_i$ is $\alpha$ for G using $F_R$, and $1/2$ for E using $F_1$. For S use $F_2$ with saving $1/4$ if the last two old jumps have the same squarefree part as the new one, by Section 4. Otherwise omit this test and assign zero.

A cost $a$ means at most $T^{a+o(1)}$ choices of $(m_i,v_i)$ given preceding runs. We may fix all types and the distinctions below in advance, since there are boundedly many patterns for fixed $R,k$.

Every run costs at most $w$ by summing $O(1+T^w/m)$ over $1\le m<Q$ in (8). This covers the first $R$ unrestricted runs.

Type E costs at most $l$, or $\rho$ for length one. Indeed (12) gives $T^{o(1)}(1+T^\rho/m)$ choices up to constant factors at each length $m$, and $\rho<l$.

Type G immediately followed by S costs at most $l+2\rho$, or $2\rho$ for length one, by (15).

Type S costs at most $l$ by (8) and spacing in Section 4, which give $O(1+T^\rho/m)$ choices per length. If $U-v_i\ge\sqrt H/3$ then $m_i\ll T^\rho$, so summing through this shorter range costs only $\rho$. Two consecutive S runs cannot both have deficit below $\sqrt H/3$, by spacing.

Group each G or E run with all consecutive S runs following it, allowing also an initial S block. In a block of $j>0$ consecutive S runs, pair them from the start. Each pair costs at most $l+\rho<1/2$, an unpaired run at most $l<1/3$. Each S run saves $1/4$ except possibly the first. Indeed after one S change the last two jumps have matching squarefree parts. Even for the first S run this holds if the preceding run has length at least two. Thus cost minus saving on this block is at most
$$
-\lfloor j/2\rfloor(1/2-l-\rho)+(j\bmod 2)(l-1/4)+e/4, \tag{16}
$$
where $e=1$ if the preceding run has length one and $e=0$ otherwise. For an initial S block we may always use $e=1$.

For $e=0$ the loss outside the negative pair term is below $1/12$. The preceding G or E covers this strictly, since $\alpha-l-2\rho>1/12$ and $1/2-l>1/6$. For $e=1$ the loss is below $1/3$, covered since $\alpha-2\rho>1/3$ and $1/2-\rho>1/3$. A G or E without following S has margin at least $\min(\alpha-w,1/2-l)>0$.

Thus cost minus saving for the last $k$ runs is at most $O(1)-\delta k$ for some $\delta>0$, both constants independent of $k$. Indeed each group has a fixed positive margin for its first run and possible unpaired S, plus $1/2-l-\rho$ per S pair. Take $2\delta$ at most the least of these positive margins. The initial block has the same pair bound and adds only a bounded loss. Summing (9) over descriptions now bounds the number of distinct selected record heights by
$$
X T^{Rw+O(1)-\delta k+o(1)}\ll N T^{c+Rw+O(1)-\delta k+o(1)}.
$$
Choose $k$ sufficiently large after $R$ and only then let $P$ tend to infinity. This contradicts the $N/2$ distinct heights from Section 1, proving the theorem.

The cost $w$ for a general run exceeds $3(c-1)/2$, while the saving at any fixed depth is below one. This leaves $c_0=5/3$, the wider rate $1+1/n+o(1/n)$ and the unrestricted question unresolved here.

## References

[1] P. Erdős and R. L. Graham, *Old and New Problems and Results in Combinatorial Number Theory* (1980), p. 64.

[2] T. F. Bloom, *Erdős Problem 243*.

[3] F. E. Çıracıoğlu, *Erdős Problem 243. The Sylvester tail under one-sided rates with iterated logarithms* (2026).

[4] J. Koizumi, *Irrationality of the reciprocal sum of doubly exponential sequences*, Integers 26 (2026), A28, Lemma 4.

[5] W. Cook, *Reciprocal Sums and the Sylvester Recurrence. Further Results and Proofs* (2026), Sections 2 and 12.

[6] I. O. Bado, *Prime-Support Rigidity and Primitive Pseudo-Greedy Dynamics. Partial Progress on Erdős Problem 243*, Section 7, (11)–(15) and Proposition 7.1.

[7] J. Thorner and A. Zaman, *A unified and improved Chebotarev density theorem*, Algebra & Number Theory 13 (2019), Theorem 1.1.

[8] H. M. Stark, *Some effective cases of the Brauer-Siegel theorem*, Invent. Math. 23 (1974), Lemma 10, pp. 146–147.

[9] A. Selberg, *Lecture Series on the Analytic Theory of the Prime Numbers*, Section 5.1, real-zero bound before Theorem 5.1.
