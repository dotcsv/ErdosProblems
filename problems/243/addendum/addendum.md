# Why the coefficient is 5/3 in the one-sided Sylvester bound

DotCSV · 29 December 2026 · Review addendum to [vn8hxe](https://erdosproblemaday.com/submission/vn8hxe), Erdős #243

The claim is unchanged. Equation numbers in parentheses refer to the submission.

**Claim.** Let $a_1<a_2<\cdots$ be positive integers, let $a_{n+1}/a_n^2\to1$ and suppose $\sum 1/a_n\in\mathbb Q$. If some fixed $c_0<5/3$ satisfies
$$
\frac{a_n^2}{a_{n+1}}\le 1+\frac1n+\frac{c_0}{n\log n}
$$
eventually, then $a_{n+1}=a_n^2-a_n+1$ eventually.

## 1. The two inequalities that set the threshold

Fix $\max(3/2,c_0)<c<5/3$ and put $b=c-1$. A run is a maximal string of equal increments in a window. Below we count possible runs by powers of a large parameter $T$. A general run costs at most $T^{w+o(1)}$ choices. A full Galois action on the depth-$R$ tree saves a factor $T^{1-q_R+o(1)}$, where $q_R>0$ is the probability of fixing at least one leaf. A pair of successive changes within a square class costs at most $T^{l+\rho+o(1)}$ against a saving of $T^{1/2+o(1)}$, apart from a possible first test charged to the preceding run. Thus the relevant margins are
$$
1-q_R-w=\sigma-\Delta-q_R,\qquad
\tfrac12-l-\rho=\sigma-2\Delta,\qquad
\sigma=1-\tfrac32 b=\tfrac{5-3c}{2},\quad \Delta=l-b/2>0.
$$
Here $w=b+l$ and $\rho=w-c/2$. Both margins can be positive precisely when $\sigma>0$ as $\Delta,q_R$ can be made arbitrarily small. The bound $4\rho<c/2$ needed for a square test has slack even as $c\uparrow5/3$.

We fix all parameters at the outset by taking
$$
\begin{gathered}
0<\sigma<1/4,\qquad \beta=b+\sigma/6,\qquad \eta=\sigma/(12\beta),\\
l=\beta(1/2+\eta)=1/3-\sigma/6,\quad
w=1-5\sigma/6,\quad \rho=1/6-\sigma/2,\\
R=\lceil 6/\sigma\rceil,\qquad k=\lceil 6(c+Rw+1)/\sigma\rceil .
\end{gathered}
$$
In particular $c/2-4\rho=1/6+5\sigma/3$. All constants below may depend on these fixed parameters and on the original sequence.

## 2. Producing many distinct starting heights

Choose a positive denominator $q$ of the rational sum. In [Koizumi's coordinates](https://math.colgate.edu/~integers/aa28/aa28.pdf#page=11) set
$$
D_n=q\prod_{i<n}a_i,\qquad C_n=D_n\sum_{i\ge n}1/a_i,\qquad
h_n=C_{n+1}-C_n,\qquad M_n=C_n/n.
$$
Clearing the finite prefix shows $C_n$ is a positive integer. Direct substitution gives
$$
C_{n+1}=a_nC_n-D_n,\quad D_{n+1}=a_nD_n,\quad
D_n(D_n+C_{n+1})=C_nD_{n+1}.
$$
Eventual quadratic growth gives $C_n=(D_n/a_n)(1+O(1/a_n))$. Hence $h_n/C_n=a_n^2/a_{n+1}-1+O(1/a_n)\to0$. The slack $c-c_0$ gives $h_n\le M_n(1+c/\log n)$ eventually. Multiplying $M_{n+1}/M_n\le 1+c/((n+1)\log n)$ yields $M_n\ll(\log n)^c$ and $M_j\le M_i(1+O(1/\log N))$ for $N\le i\le j\le 2N$.

Suppose the recurrence fails infinitely often. Then $M_n\to\infty$. Indeed, a sufficiently late $M_n\le K$ for a fixed positive integer $K$ gives $h_n<K+1$, so $h_n\le K$ and $M_{n+1}\le K$. This bound persists. Here is [Cook's bounded-rise argument](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf#page=46). Bounded $C_n$ implies $h_n\to0$, hence $D_n=(a_n-1)C_n$ eventually and the recurrence follows. Otherwise positive jumps recur. The chain $\gcd(C_n,D_n)$ increases in divisibility and divides $h_n$, so stabilizes at some $g\le K$. Divide both states by $g$. Their coprimality forces each later $a_n$ coprime to $D_n/g$, since a common prime would divide both next states. Take $K$ distinct primes from these pairwise coprime multipliers. Once they divide $D_n/g$, subsequent $C_n/g$ avoid their multiples. The Chinese remainder theorem produces $K$ consecutive forbidden heights above the current one. Jumps bounded above by $K$ cannot cross this block, contradicting unboundedness.

We need arbitrarily large squarefree $P$ with largest prime factor $Q\le P^{1/2+\eta}$ and $P\mid D_n$ for $n>P^2$. Put $L_0=q$ and $L_m=\operatorname{lcm}(q,a_1,\ldots,a_m)$. The integer $D_{m+1}/L_m$ divides $C_{m+1}$ since $L_m$ clears the tail. It grows by a factor $\gcd(a_m,L_{m-1})$ at step $m$ ([Bado, §7](https://doi.org/10.13140/RG.2.2.36612.08325)). Thus at most $O(\log m)$ steps up to $m$ have factor greater than one. At every other step with $a_i>1$ take a new prime divisor. Discard primes $\le\sqrt m$ and sort the rest as $p_1<\cdots<p_s$, with $s=m-o(m)$. Writing $J_i=\sum_{j\le i}\log p_j$, we have $J_s\ll2^m$ since $a_{n+1}\le2a_n^2$ eventually. If $\log p_i>(1/2+\eta)J_i$ for all $i$, then $J_i>J_{i-1}/(1/2-\eta)$ for $i\ge2$, contradicting this bound. A prefix ending at a failure gives the required $P>\sqrt m$.

Let $T=P^{1/\beta}$, so $Q\le T^l$. Starting at $N_0=\lceil e^T\rceil$, take the first half-integer multiple $H=(j+1/2)P$ strictly above $\max(T^c,M_{N_0})$. Then $H\asymp T^c$. Doubling $N_0$ until the first crossing gives $M_N<H\le M_{2N}$. The one-sided comparisons from $N$ to $n$ and from $n$ to $2N$ squeeze $M_n=H+O(T^b)$ throughout. For a sufficiently large fixed $K$ put $U=H+KT^b$. We have
$$
h_n\le U,\qquad \sum_{n=N}^{2N-1}(U-h_n)\le KNT^b
$$
because $C_{2N}-C_N\ge NH$. At least $NH/U=(1-o(1))N$ strict records occur after $N$ relative to this interval. Each new record raises the maximum by at most $U$.

Take $L=(R+k+2)Q$. At least $N/2$ records start full windows of $L$ jumps with total deficit $\le4KLT^b$. Each deficit enters at most $L$ windows, so at most $N/4$ starts exceed the bound, and the last $L=o(N)$ indices may be lost. All jumps in such a window are $H+O(T^w)>0$. If $Q$ successive jumps equalled $v$, any $p\mid P$ not dividing $v$ would divide one of their starting heights. It would also divide the next height since $N>P^2$ gives $p\mid D_n$ throughout, a contradiction. Thus $P\mid v$ and $v\le H-P/2$ since $U<H+P/2$. The deficit $QP/2$ exceeds $4KLT^b$ for large $T$.

Consequently the first $R+k$ runs in the window, indexed from zero, have distinct adjacent values $v_i$ and lengths $m_i$ satisfying
$$
1\le m_i<Q,\qquad 0\le U-v_i\ll T^w/m_i .
$$
Each starting height $B=C_n$ is at most $X=3NH$, and $\log X\ge T$. The strict records give at least $N/2$ distinct $B$.

## 3. Uniform sieve (9)

Fix $A$ and bounds on the number and positive degrees of monic separable integer polynomials $f_i$. Suppose the absolute coefficients, distinct nonnegative integer shifts $s_i$ and an integer $W\ge1$ are at most $(\log X)^A$. Let $\delta_i$ be the proportion of Galois elements over $\mathbb Q$ fixing no root of $f_i$. Count integers $1\le B\le X$ such that for every $i$ and every $p\mid B+s_i$ with $p\nmid W$, $f_i$ has a root modulo $p$. For each fixed $\epsilon>0$ the count is at most
$$
X(\log X)^{-\sum_i\delta_i+\epsilon}
$$
for all sufficiently large $X$, uniformly in those data.

For each splitting field $E$ the degree $d$ is bounded by the factorial of the polynomial degree. Its absolute discriminant $D$ satisfies $D\le(\log X)^a$ for a fixed $a>0$. Indeed a linear combination of the roots with coefficients in $\{0,\ldots,\binom d2\}$ separates all embeddings for some choice. Each pair excludes at most one slice of the grid per choice of the other coordinates, since the embeddings differ on some root. The resulting primitive element is integral and its conjugates have polylogarithmic size by the root bound. Its discriminant is a nonzero multiple of the field discriminant.

Fix $0<\xi<1$ and take $y\ge y_0=\exp((\log X)^\xi)$. If $E=\mathbb Q$ there are no derangements. Otherwise [Thorner–Zaman, Theorem 1.1, p. 1040](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-s.pdf#page=3) applies over $\mathbb Q$ to each conjugacy class. The threshold $(Dd^d)^{c_2}$ is met, and the relative error is
$$
O\left(\exp\left(-\frac{c_3\log y}{\log(Dd^d)}\right)
+\exp\left(-\sqrt{c_3\log y/d}\right)\right)=o(1)
$$
uniformly. The main term for a class $\mathcal C$ is its proportion times $\operatorname{Li}(y)-\theta_{\mathcal C}\operatorname{Li}(y^\gamma)$, where $|\theta_{\mathcal C}|\le1$ and the second term is absent unless the Dedekind zeta function has an exceptional real zero $\gamma$.

For every fixed $\nu>0$ we have $1-\gamma\gg_\nu D^{-\nu}$. Outside the interval $[1-1/(16\log D),1)$ this follows immediately. Inside, [Stark, Lemma 10, pp. 146–147](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0023/PPN356556735_0023.pdf#page=153) applies with the one-step normal tower $\mathbb Q\subset E$. The zero descends to a quadratic field $F\subseteq E$. Since $\zeta(\gamma)\ne0$, it is a zero of the primitive quadratic $L$-function of conductor $|D_F|\le D$ by the discriminant tower formula. Use [Siegel's real-zero bound in Selberg's lectures, §5.1, immediately before Theorem 5.1](https://publications.ias.edu/sites/default/files/lecYW.pdf#page=67). Choose $a\nu<\xi$. Then $(1-\gamma)\log y\gg_\nu(\log X)^{\xi-a\nu}$, so $\operatorname{Li}(y^\gamma)=o(\operatorname{Li}(y))$ uniformly. This step is ineffective. Summing over the bounded number of derangement classes gives $(\delta_i+o(1))\operatorname{Li}(y)$ unramified primes up to $y$.

Put $r=2\lceil(\log\log X)^2\rceil$ and $z=X^{1/(4r)}$. Use only $y_0<p\le z$. Eventually $y_0$ exceeds every prime dividing $W$, any polynomial or field discriminant, or a nonzero shift difference. Thus Frobenius fixes a root exactly when reduction has a root in $\mathbb F_p$, and the shifts are distinct modulo $p$. At each $p$ exclude $-s_i$ for every failed root test. Writing $g(p)$ for the number of exclusions, partial summation gives
$$
G=\sum_{y_0<p\le z}\frac{g(p)}p
=\left((1-\xi)\sum_i\delta_i+o(1)\right)\log\log X.
$$
Indeed $\log\log z=\log\log X-\log(4r)$ and $\log\log y_0=\xi\log\log X$. The prime-count error integrates to $o(\log\log X)$ by uniformity. Distinct residues let the contributions add even for identical splitting fields.

Even-order Bonferroni gives an upper bound through order $r$. For any set of primes the Chinese remainder theorem gives $X\prod(g(p)/p)$ with error at most $\prod g(p)$. For $h$ tests the total error is at most $(1+hz)^r\le X^{1/4+o(1)}$. The discarded main terms divided by $X$ have total absolute value at most $\sum_{j>r}G^j/j!$, smaller than every fixed negative power of $\log X$ by $r\gg(\log\log X)^2$. The full product is at most $e^{-G}$. Choosing $\xi$ so that $\xi$ times the bound on the number of tests is below $\epsilon/2$ proves (9).

## 4. The backward tests

Fix a description $(m_i,v_i)_{0\le i<R+k}$. For $R\le i<R+k$ a change occurs at height $B+s_i$, where $s_i=\sum_{u<i}m_uv_u$. These shifts are strictly increasing. At that change, say at index $j$, the description determines $v=h_j$ and the $R$ previous jumps. Write $S_0=0$ and $S_t=\sum_{u=1}^t h_{j-u}$. For $p\mid C_j=B+s_i$ we have $C_{j-t}\equiv-S_t$. With $x_t=-D_{j-t}$ the state equations give modulo $p$
$$
x_0=v,\qquad x_t(x_t+S_{t-1})=S_t x_{t-1}.
$$
Set
$$
g_t(X)=X(X+S_{t-1})/S_t,\qquad F_0(X)=X-v,\qquad
F_t(X)=S_t^{2^{t-1}} F_{t-1}(g_t(X)).
$$
The polynomial $F_t$ is monic integral of degree $2^t$ and $F_t(x_t)=0$ modulo $p$ when $p\nmid\prod_{u=1}^R S_u$. Use the product of those exceptional integers over the changes as $W$. Every shift, $W$ and every coefficient is $T^{O_{R,k}(1)}$, hence at most a fixed power of $\log X$. We will impose at most one test per shift.

**Full tree.** At level $t$ the product of the sibling discriminants is
$$
A_t(v)=\prod_{F_{t-1}(y)=0}(S_{t-1}^2+4S_t y)
=(-4S_t)^{2^{t-1}}F_{t-1}(-S_{t-1}^2/(4S_t)).
$$
Counting roots with multiplicity, the recursion makes each $A_t$ an integral affine form in $v$ of nonzero slope and height $T^{O_R(1)}$. Their zeros are $z_t=g_1\circ\cdots\circ g_{t-1}(u_t)$ with $u_t=-S_{t-1}^2/(4S_t)$. After scaling by $H$, the jumps converge uniformly to 1. In that limit $g_j(X)=X(X+j-1)/j$ and $u_j=-(j-1)^2/(4j)$. For $j\ge2$ the point $u_{j+1}$ lies strictly between $-(j-1)/2$ and 0, so $g_j$ maps $[u_{j+1},0)$ increasingly into $(u_j,0)$. Iterating this comparison and finally squaring negative arguments gives $z_1=0$ and $1/64=z_2>z_3>\cdots>0$ in the scaled limit. Thus at fixed depth the zeros stay distinct and $|v-z_t|\asymp_R H$. Every sibling pair is distinct and different parents have disjoint preimages. This proves separability.

If the $A_t(v)$ have independent square classes over $\mathbb Q$, the Galois action is the full binary tree group. To see this, induct on $t$ and let $E_t$ be the splitting field at depth $t$. It contains $E_{t-1}$ by $g_t$. The full depth-$(t-1)$ group has $t-1$ independent quadratic characters. Indeed, at each level a character restricts on the sibling flips to an invariant linear form, hence zero or the sum of all coordinates by transitivity. Characters trivial there descend to the previous level. Sign on the new level adds one independent character. Products of sibling differences give $\sqrt{A_s}\in E_s$, so by independence the first $t-1$ classes account for all quadratic characters of $\operatorname{Gal}(E_{t-1}/\mathbb Q)$.

It follows that $\sqrt{A_t}\notin E_{t-1}$, since otherwise its character would be a product of the earlier ones and division by the corresponding square roots would give a rational number. Therefore the kernel $\operatorname{Gal}(E_t/E_{t-1})$ contains an odd-weight flip vector. It is an invariant binary subspace on the parents, since restriction onto the preceding group is surjective. A proper subspace would have a nonzero orthogonal complement with an odd number of nonzero vectors. A finite 2-group acting on these has a fixed vector. Parent transitivity forces this vector to be all ones, contradicting the odd-weight vector. This proves the induction, including $t=1$.

The two first-level children are fixed with probability $1/2$. Conditionally the two subtree actions are independent uniform elements. Hence $q_0=1$, $q_{t+1}=q_t-q_t^2/2$. The increase of $1/q_t$ is $1/(2-q_t)\ge1/2$, so $q_R\le 2/(R+2)<\sigma/3$. Write $\alpha=1-q_R$.

**Failure of independence.** With the past fixed, an interval of length $Y$ inside the band contains at most
$$
T^{o(1)}(1+Y/\sqrt H)
$$
exceptional $v$. Indeed a nonempty subproduct of the $A_t(v)$ must be a square. Divide each form by its content. All pairwise determinants are nonzero by separation. For any participating primitive form $av+d$, each prime in its signed squarefree part $m$ divides some content or a second form, hence divides the product of the contents and pairwise determinants. This fixed nonzero integer has size $T^{O_R(1)}$, giving $T^{o(1)}$ choices of $m$ by the divisor bound.

Write $av+d=mz^2$ with $z\ge0$. Primitivity gives $\gcd(a,mz)=1$. Thus $z$ lies in $T^{o(1)}$ classes modulo $|a|$ by the unit square-root bound at prime powers. The modulus 1 gives one class. Since $|av+d|\asymp |a|H$, the range of $z$ has length $O(Y\sqrt{|a|/(|m|H)})$. Dividing by $|a|$ and adding one per class proves (12).

**A square-preserving change.** If the two preceding jumps and the new one are $dz^2,dx^2,dy^2$ for the same squarefree $d$ with $x,y,z>0$ and $y\ne x$, the first roots are $\pm dxy$. The next two discriminants, divided by $d^2$, are
$$
P_\pm=x^4\pm4xy(x^2+z^2).
$$
Here $P_-<0$ since $y/x,z/x\to1$. Put $r=y-x$, $s=z-x$, $D=\max(|r|,|s|)$. We have $1\le D\ll T^\rho/\sqrt d$, $x\asymp T^{c/2}/\sqrt d$ and $D^4/x\ll T^{4\rho-c/2}d^{-3/2}=o(1)$. Set $A=4(r+s)/3$ and $J=(-8r^2+20rs+10s^2)/27$. Expansion gives
$$
P_+-(3x^2+Ax+J)^2=(4rs^2-2AJ)x-J^2.
$$
Thus $\sqrt{P_+}$ differs from $3x^2+Ax+J$ by $O(D^3/x+D^4/x^2)=o(1)$. If integral it must equal that rational of denominator dividing 27. Then $4rs^2-2AJ=J^2/x=o(1)$ has bounded denominator and must vanish, forcing $J=0$. This is impossible since $r\ne0$ and the equation in $s/r$ has nonsquare discriminant 720. So $P_+$ is a positive nonsquare. The two classes are independent by sign and nonsquareness, and precisely one of the four flip patterns fixes no leaf.

## 5. Counting without independence assumptions on the shifts

There are three types for the last $k$ runs. Type G has independent classes and uses $F_R$ with saving exponent $\alpha$. Type E fails independence with $v_{i-1}v_i$ nonsquare and uses $F_1$ with exponent $1/2$. Type S has $v_{i-1}v_i$ square, which forces dependence by $A_1=4v_{i-1}v_i$. It uses $F_2$ with exponent $1/4$ if the two preceding jumps share the new squarefree part. Otherwise skip its test. For a fixed description with total saving exponent $D_*$, (9) gives at most $XT^{-D_*+o(1)}$ starting heights. Indeed for any $\epsilon>0$ take the smaller of $X$ and $X(\log X)^{-D_*+\epsilon}$ and use $\log X\ge T$. This needs no upper bound for $\log X$ in terms of $T$.

A cost $u$ means at most $T^{u+o(1)}$ choices given earlier runs. Fix in advance the types, the length-one flags and the large-deficit flags. There are boundedly many patterns for fixed $R,k$.

* An unrestricted run costs $w$ by summing $O(1+T^w/m)$ over $1\le m<Q$. This also covers the first $R$ runs.
* Type E costs $l$, or $\rho$ for length one, since (12) gives $T^{o(1)}(1+T^\rho/m)$ choices at length $m$ and $\rho<l$.
* Type S has the same cost bounds by spacing in the prescribed square class. Distinct band values of squarefree part $d$ are spaced by at least $\sqrt d$ times the sum of their square roots, hence by at least $\sqrt H$. If the deficit $U-v_i$ is at least $\sqrt H/3$, (8) gives $m_i\ll T^\rho$ and summing only that far costs $\rho$. Two adjacent S runs cannot both have smaller deficit.
* A G run followed by S must admit a distinct partner of the same squarefree part within the band. Spacing forces $d\ll T^{2\rho}$. The candidate values therefore number at most $\sum_{d\ll T^{2\rho}} O(1+T^\rho/\sqrt d)\ll T^{2\rho}$. This necessary condition uses no choice of a particular future partner. The cost is $l+2\rho$, or $2\rho$ for length one.

Group a G or E run with the $j$ consecutive S runs following it. Pair these S runs from the start. Each pair costs at most $l+\rho$ and saves $1/2$ before charging any missing first test. Every S after the first has two preceding jumps of the right class, even if the previous run had length one. Thus only the first test can be lost, and only if the leading run has length one. For $j>0$, writing $e=1$ in this short case and zero otherwise, the cost minus saving of the S block is at most
$$
-\lfloor j/2\rfloor(1/2-l-\rho)+(j\bmod2)(l-1/4)+e/4 .
$$
Each pair contributes margin $1/2-l-\rho=2\sigma/3$. After setting those margins aside, the following are lower bounds on the remaining saving minus cost, charging an unpaired S even when $j$ is even.

| Leading run | $j=0$ | $j>0$, length at least two | $j>0$, length one |
|---|---|---|---|
| G | $\alpha-w$ | $\alpha+1/4-2(l+\rho)$ | $\alpha-2\rho-l$ |
| E | $1/2-l$ | $3/4-2l$ | $1/2-\rho-l$ |

All six entries exceed $\sigma/3$. Indeed $\alpha>1-\sigma/3$, $l+\rho=1/2-2\sigma/3$, $l<1/3$ and $\rho<1/6$. The remaining margin covers the leading run and at most one unpaired S. Each group therefore saves at least $\sigma/6$ per run net. An initial block of $j$ S runs without a leader has the same pair bound and may lose at most $l$ outside those pairs, so its cost minus saving is at most $1/2-j\sigma/6$.

Summing the uniform estimate over all descriptions bounds the number of distinct selected records by
$$
X T^{Rw+1/2-k\sigma/6+o(1)}
\ll N T^{c+Rw+1/2-k\sigma/6+o(1)}
\le N T^{-1/2+o(1)}=o(N).
$$
This contradicts the $N/2$ records. The proof uses fixed $R,k$ before taking $P\to\infty$. At $c=5/3$ the first two margins in Section 1 cannot be positive, so this argument leaves the endpoint and the unrestricted [Erdős–Graham question](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=60) open.

**Provenance.** OpenAI Codex (GPT-6) developed and wrote this argument for DotCSV. This addendum is a clarification of the original claim. It does not assert formal verification, human review or a new priority date.
