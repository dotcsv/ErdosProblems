# A limiting law and uniform periodic approximation for the full coprime optimum

DotCSV, 18 December 2026. Partial result on Erdős problem 1210.

## 1. Result

For a system $x=(x_p)$ of residues modulo the primes, set
$$
 L_Y(x)=\sum_{d\le Y}\frac1d
          \mathbf1_{\{d\not\equiv x_p\bmod p\ \text{for all }p\le d\}}.
$$
Let $M_Y(x)$ be the maximum of $\sum_{d\in A}1/d$ over subsets of $[1,Y]\cap\mathbb N$ such that at most one member is congruent to $x_p$ modulo $p$, for each $p$. At $x_p=n\bmod p$ write $L_Y(n),M_Y(n)$. Thus $M_{n-1}(n)$ maximizes $\sum_{a\in B}1/(n-a)$ for pairwise coprime sets $B\subset[1,n)$, by $d=n-a$. Following the corrected formulation in [2], we use a strict endpoint and the denominator $n-a$ to resolve the notation in [1]. By Mertens, $\sum_{p<n}1/p=\log\log n+O(1)$. Thus the question is whether the maximum is at most $\log\log n+O(1)$ for every $n\ge3$. This question remains open.

Put $V(t)=\prod_{p\le t}(1-1/p)$, $c=e^{-\gamma}$ and
$$
 m_Y=\sum_{d\le Y}V(d)/d,\qquad
 C(t)=\int_{1/t}^\infty(\omega(u)-c)\,\frac{du}u\quad(0<t\le1),\qquad C(0)=0,
$$
where $\omega$ is Buchstab's function. We use independent uniform residues $h_p$ for the Haar model $h$. For integers write $\|\cdot\|_k$ for the probability norm with $n$ uniform on $(N,2N]\cap\mathbb Z$, $N$ integral.

**Theorem.** For $F=L,M$ and every fixed $1\le k<\infty$,
$$
 \lim_{T\to\infty}\limsup_{N\to\infty}
 \left\|\sup_{T\le Y\le n-1}
 \left| F_Y(n)-m_Y-F_T(n)+m_T-C\left(\frac{\log Y}{\log n}\right)\right|\right\|_k=0 .
 \tag{1}
$$
More precisely, writing $\ell=\log N$, for $2\le T\le\exp(\ell^{19/20})$ the norm in (1) is
$$
 \ll_k \frac{1+\log\log(3T)}{\log(2T)}+\ell^{-1/(16k)}\log\ell
 \qquad(N\text{ sufficiently large}).
 \tag{1a}
$$
In particular, $Z_F=\lim_{T\to\infty}(F_T(h)-m_T)$ exists in all such Haar norms and
$$
            F_{n-1}(n)-m_n\ \Longrightarrow\ Z_F+C(1)
 \tag{2}
$$
jointly for $L,M$, with convergence of all joint moments. The same holds for any fixed list of truncations $Y=\min(n^t,n-1)$, $0<t\le1$, using $m_Y$ and $C(t)$. The same $Z_F$ appears at every power. In (1), $F_T(n)$ is periodic since all collisions involve a prime dividing a nonzero difference of size at most $T$.

**Secondary term.** Let $\kappa=\lim_{Y\to\infty}(m_Y-c\log\log Y)$. For both $F$ we obtain
$$
 \frac1X\sum_{2\le n\le X}F_{n-1}(n)
 =c\log\log X+\kappa+C(1)+\mathbb E Z_F
   +O\left(\frac{\log\log\log X}{\log\log X}\right).
 \tag{2a}
$$
Here $\mathbb E Z_L=0$, whereas $\mathbb E Z_M\ge1/4$ and is approximated by explicit finite averages in Section 6.

Li [3] obtained normal order $c\log\log n$ and asked for a limiting law at subpower truncations. Our earlier submission 5y8ej9 proves bounded variance and that truncated law. Here we include the needed small-scale arguments. Formula (2a) addresses the further question on p. 34 of [3]. We do not establish the two-point hypothesis 4.14 of [3]. The additional step is to handle all fixed powers, through the full endpoint. In place of individual two-point asymptotics we use a mean-square estimate for a convolution with a prime variable. In the only terms needing such an estimate the prime is at most a constant times the length of the averaging interval. Compare the semiprime application of this classical method in Tong [7, Remark (4)]. We make no priority claim for the short-interval method.

## 2. Uniform comparisons

Write $U_Y$ for $L_Y$ with the prime cutoff changed to $d/\log(2d)$ for $d\ge2$. For either type of input and $1\le T\le Y$,
$$
 L_Y-L_T\le M_Y-M_T\le U_Y-U_T+O(1/\log(2T)).
 \tag{3}
$$
A new distance counted by $L$ is compatible with every smaller distance, giving the first bound (see Chojecki [6] and Bado [4]). For the second, charge each new selected distance missed by $U$ to one violating prime. Each is charged at most once. Primes through $T$ cost at most $\pi(T)/T$, and the remaining cost is at most $\sum_{p>T}1/(p\log(2p))$. This localizes the comparison in [3].

For $S=L,U$ we have uniformly in the residues
$$
 S_{2D}-S_D\ll 1/\log(2D)\qquad(D\ge2).
 \tag{4}
$$
Indeed sieve the interval at the primes up to $D^{1/10}$, each excluding one class, for sufficiently large $D$. For completeness, on squarefree integers through $R=D^{1/10}$ put $G=\sum_{r\le R}1/\phi(r)$ and choose weights by
$\sum_{r\le R,\ l\mid r}\lambda_r/r=\mu(l)/(\phi(l)G)$,
where the sum runs over those $r$ divisible by the given squarefree $l\le R$. Inversion gives $\lambda_1=1$, $|\lambda_r|\le r$. Square the sum of weights on $r$ for which every prime dividing $r$ is violated. By CRT, the identity $(r,s)=\sum_{l\mid r,s}\phi(l)$ and the defining equations, its sum over the interval is $D/G+O(R^4+1)$. We have $G\gg\log R$ by positive density of squarefree integers. Dividing by $D$ proves (4).

Use Mertens' estimate $V(v)=c/\log v+O(1/\log^2 v)$ for $v\ge2$. If $\mu_Y^S=\mathbb E S_Y(h)$, then $\mu_Y^L=m_Y$ and
$$
 0\le(\mu_Y^U-\mu_T^U)-(m_Y-m_T)
          \ll (1+\log\log(3T))/\log(2T).
 \tag{5}
$$
This follows by summing the differences of the two products with weights $1/d$.

## 3. The range of small distances

Let $Y_0=\exp(\ell^{19/20})$. For $S=L,U$ the centered increments satisfy
$$
 \lim_{T\to\infty}\limsup_{N\to\infty}
 \left\|\sup_{T\le Y\le Y_0}
 |S_Y(n)-S_T(n)-\mu_Y^S+\mu_T^S|\right\|_k=0.
 \tag{6}
$$
For Haar inputs the corresponding estimate holds with no upper restriction on $Y$.

We give details. For at most $k$ forbidden classes per prime through $w$, the proportion avoiding them in an interval of length $H$ differs from the independent product by $O_k(e^{-r})$ when $r=\lfloor\log H/(5\log w)\rfloor$ is sufficiently large compared with $k(1+\log\log(3w))$. Indeed use inclusion-exclusion through consecutive levels $r-1,r$. The product-model gap is at most $(\sum_{p\le w}k/p)^r/r!$, and the CRT errors total $O(w^{2r}/H)$ since each modulus $q\le w^r$ contributes at most $q$ classes.

Take a block $(\sqrt X,X]$, put $v=\log X$ and let $B$ be the contribution to $S$ from any subinterval. For large $v$, condition in the Haar model on primes through $w=\exp(\sqrt v)$. Its conditional mean differs from $\mathbb E B$ by $O(e^{-b\sqrt v})$ for some $b>0$. In fact for $\sqrt X\le t\le X$ the preceding estimate counts distances through $t$ avoiding those residues with error $O(t e^{-b'\sqrt v})$ from $tV(w)$, uniformly. Use partial summation with $1/d$ times the decreasing survival probability at the remaining primes, at most one. The loss $O(1+v)$ is absorbed by reducing $b$. A single residue at $p>w$ affects at most $O(v/p)$ in weight, by summing along two progressions with $d\ge p$. The bounded differences inequality gives conditional $L^k$ fluctuation $\ll_k v/\sqrt w$, since the sum of squared changes is $O(v^2/w)$. Thus
$$
              \|B(h)-\mathbb E B(h)\|_k\ll_k e^{-b\sqrt v}.
$$
Use a fixed even integer $k$, enlarging it if necessary. If $v\le2\ell^{19/20}$, expand the centered $k$th power. Every product of indicators uses at most $k$ forbidden classes per prime through $X$, so the interval estimate with $H=N$ transfers these moments with error $O_k((1+v)^k\exp(-\ell/(6v)))$. Taking roots adds $O_k((1+v)e^{-\ell/(6kv)})$.

Partition $(\sqrt X,X]$ at a grid in $\log d$ of mesh at most 1 and size $O(v)$. By (4) each grid cell costs $O(1/v)$ for both the input and its Haar mean. Bound the supremum of centered partial increments by the sum of the absolute centered increments from the block start to each grid point, plus $O(1/v)$. Use blocks with $v=2^j$, starting at the block containing $T$, and use differences of partial increments at the ends. Both $\sum_{2^j\ge\log T}(2^j)^{-1}$ and the Haar error sum tend to zero with $T$. The transfer errors sum to $o(1)$ as $N\to\infty$ since $\ell/v\ge\ell^{1/20}/2$. This proves (6) and its Haar version, with norm $\ll_k1/\log(2T)+\ell^{-100}$ when $2\le T\le Y_0$, omitting the last term for Haar. In particular (3) and (5) give existence of $Z_L,Z_M$.

## 4. Rough numbers on average at the scale of the sieve

Write $P^-(m)$ for the least prime divisor, with $P^-(1)=\infty$, and
$$
          \rho_y=\frac{\omega(\ell/\log y)}{\log y}.
$$
We use the classical Buchstab estimates as in [3, (2.2)–(2.3)]. For $z=\exp(\ell^{9/10})$, $z\le y\le2N/\ell^4$ and $N/5\le u\le 8N$,
$$
      \#\{m\le u:P^-(m)>y\}=u\rho_y+O(N/\log^2 y).
 \tag{7}
$$
For $y\le N^{3/5}$, one has $u\ge y^{3/2}$ for large $N$, and one can replace $\log u$ by $\ell$ using boundedness of the one-sided derivatives of $\omega$. For larger $y$, only 1 and primes above $y$ survive. Apply the prime number theorem with error $O(N/\ell^2)$, using $y\le2N/\ell^4$ and $\omega(v)=1/v$ on $[1,2]$. Also $\omega(v)-c$ decays faster than any fixed negative power as $v\to\infty$. In particular $C$ is continuous on $[0,1]$.

**Lemma.** Uniformly for $Y_0\le D\le N/\ell^4$, $D\le H\le2D$ and $D/(2\log(4D))\le y\le2D$,
$$
 \left\|\frac1H\sum_{1\le d\le H}\mathbf1_{P^-(n-d)>y}-\rho_y\right\|_1
                 \ll \ell^{-9/8}.
 \tag{8}
$$

For threshold $z$, the estimate of Section 3 with $w=z$ gives a uniform pointwise approximation by $V(z)$ with error smaller than any power of $1/\ell$. Here $\log H/\log z\ge\ell^{1/20}$. The difference $V(z)-\rho_z$ is $O(\ell^{-9/5})$. It remains to compare the lost integers with density $\rho_z-\rho_y$.

Partition $(z,y]$ into intervals $(P,P']$, $P'=\min(2P,y)$, starting at $P=z$. An integer $m$ in $(N/2,3N]$ is lost precisely when $m=pr$ with $P<p\le P'$ prime and $P^-(r)\ge p$. This representation is unique. Relax the last condition to $P^-(r)>P$. For each $P$ take all such pairs with $N/(4P)<r\le3N/P$, and denote the total multiplicity at $m$ over all $P$ by $b(m)$. On $(N/2,3N]$ no desired pair is lost. The total overcount there is
$$
 \ll \frac{N}{\ell^2}+\sum_P \frac{N}{\log P}
        \left(\sum_{P<p\le2P}1/p\right)^2
 \ll N/(\log z)^2 .
 \tag{9}
$$
Indeed an extra pair requires a further prime $P<q<p$ dividing $r$, and $r/q$ has no prime factor at most $P$. When $P\le N^{1/4}$ the estimate for the count of such cofactors is $O(N/(pq\log P))$ by the classical rough-number upper bound [3, Lemma 2.1(ii)]. For $P>N^{1/4}$ that bound has an additional $O(1)$ term. A cofactor bigger than one is then at least $P$, so this term can be absorbed for such pairs with $pq\le 3N/P$. For cofactor one, count all pairs of primes $p,q$ in the block directly. Their contribution is $O(P^2/\log^2 P)$ for $P\le\sqrt{3N}$ and zero otherwise. Summing these last bounds geometrically gives $O(N/\ell^2)$, within (9). Thus (9) costs $O(\ell^{-9/5})$ in (8) after averaging, as each $m$ contributes to at most $H+1$ windows.

Choose a fixed smooth $\chi$ supported inside $(1/2,3)$ and equal to one on $[3/4,9/4]$. Consider the signed measure
$$
 d\nu(u)=\chi(u/N)\left(\sum_m b(m)\,\delta_m(du)-(\rho_z-\rho_y)\,du\right),
 \qquad A(t)=\frac1N\int u^{it}\,d\nu(u),
$$
where $\delta_m$ is unit mass. By (7), (9) and partial summation,
$$
            |A(t)|\ll (1+|t|)\ell^{-9/5}.
 \tag{10}
$$
Use the following form of Mellin Plancherel, cf. Soundararajan [5, Lemma 2.2]:
$$
 \frac1N\int_0^\infty\left|\frac{\nu((x,x+H])}{H}\right|^2dx
 \ll\int_{\mathbb R}|A(t)|^2\min(1,(N/(H|t|))^2)\,dt .
 \tag{11}
$$
Indeed, split the increment as the difference of the increments ending at $x+v$ starting at $x$ and $x+H$, and average over $2H\le v\le3H$. Shifting the base in the second integral reduces the bound to a constant times
$$
  \frac1{NH^3}\int_{N/4}^{3N}\int_H^{3H}|\nu((x,x+w])|^2\,dw\,dx.
$$
Use $w=x\delta$ and, for fixed $\delta\asymp H/N$, Plancherel in $\log x$ with the interval kernel of length $\log(1+\delta)$. Its transform is $O(\min(H/N,1/|t|))$. This proves (11). It suffices to use the integral on the left since for each integer $n$ and real $x$ satisfying $n\le x+H<n+1$ the window $(x,x+H]$ and the integer sum in (8) differ by at most two endpoints. On this range the cutoff is one, and $b(m)$ is bounded by the number of prime factors of $m$, hence $O(\ell)$.

For each block set
$$
 A_P(t)=\frac1P\sum_{P<p\le P'}p^{it},\qquad
 B_P(t)=\frac P N\sum_{\substack{N/(4P)<r\le3N/P\\P^-(r)>P}}r^{it}.
$$
Before multiplication by $\chi$, the discrete transform is the sum of $A_P B_P$. Multiplication convolves it with a kernel bounded by $O_j((1+|t|)^{-j})$ for every fixed $j$, by Fourier inversion in $\log u$, uniformly in $N$. The normalized transform of the continuous term is $O_j((\log z)^{-1}(1+|t|)^{-j})$.

Put $R=N/H$. By [5, Lemmas 2.3 and 2.4], taking the small exponent in Lemma 2.3 to be $1/30$, for $|t|\le N^3$ and $T\ge1$,
$$
 \begin{split}
 |A_P(t)|&\ll\frac1{(1+|t|)\log P}+\exp(-b\ell^{1/5}),\\
 \int_{-T}^T |B_P(t)|^2\,dt&\ll 1+TP/N .
 \end{split}
 \tag{12}
$$
Indeed $\log P\ge\ell^{9/10}$ and $9/10-2/3-1/30=1/5$. Also $|B_P(t)|\ll1/\log P$ by [3, Lemma 2.1(ii)], since $N/P\gg\ell^4$. In particular, for $|t|\le N^2$,
$$
        |A(t)|\ll\frac{\ell^{-9/10}}{1+|t|}+O(\ell^{-100}),
 \tag{13}
$$
by summing $1/\log^2 P$ over the blocks and using rapid kernel decay.

For clarity we bound the integral in (11). Through $|t|\le\ell^{9/20}$, (10) gives $O(\ell^{-9/4})$. Between there and $\ell^{10}$ this follows from (13). For $\ell^{10}\le|t|\le N^2$ use (12) in the convolution. The part with translation $|v|>\ell^{10}/2$ has weighted $L^2$ norm $O(\ell^{-10})$. Indeed for a translated $B_P$ its squared norm on the whole line with weight $\min(1,R^2/t^2)$ is
$$
       \ll 1+(R+|v|)P/N\ll1+|v|,
$$
by dyadic summation using (12) and $P\le2H$. Use $|A_P|\ll1$, Minkowski, rapid decay and $O(\ell)$ blocks. For $|v|\le\ell^{10}/2$, the translated $A_P$ is $O(\ell^{-10})$ there. The same norm estimate, integrated against the kernel, gives $O(\ell^{-9})$ for the norm of the sum. The smooth continuous term is negligible there. Beyond $N^2$ the trivial bound $A(t)\ll1$ from (7) and (9) costs $O(R^2/N^2)=O(H^{-2})$. This proves (8) by (11) and Cauchy–Schwarz.

## 5. Summation and convergence

On $(D,2D]$, for $Y_0\le D\le N/\ell^4$ the two thresholds in Section 2 are between $D/(2\log(4D))$ and $2D$. At both extreme thresholds $\rho_y=\rho_D+O(\log\ell/\log^2 D)$ by boundedness of $\omega$ and $u\omega'(u)$ for $u>1$ away from 2, with continuity at 2. For fixed $D\le H\le2D$ use (8) at $H$ and $D$ and squeeze the counts on $(D,H]$. Thus the cumulative count for either $S=L,U$ minus $(H-D)\rho_D$ has $L^1$ norm $O(D\ell^{-9/8})$. To take the supremum inside the norm use a uniform grid of $\lceil\ell^{1/16}\rceil$ cells on $[D,2D]$. By monotonicity the supremum is bounded by the sum of the absolute errors at grid points plus $O(D\rho_D\ell^{-1/16})$. Partial summation now gives
$$
 \left\|\sup_{D\le H\le2D}
   |S_H-S_D-\rho_D\log(H/D)|\right\|_1
 \ll \ell^{-17/16}+\ell^{-1/16}/\log D .
$$
Sum over successive doublings from $Y_0$, stopping at $N/\ell^4$. The total is $O(\ell^{-1/16}\log\ell)$. Replacing each main term by $\int_D^H\rho_v\,dv/v$ costs $O(1/\log^2 D)$ per block. The analogous integral with $c/\log v$ gives $m_H-m_D$ with the same error, by Mertens' estimate and integral comparison. The difference of the two integrals is
$$
          C(\log H/\ell)-C(\log D/\ell).
$$
The total supremum error on this range is $O(\log\ell)$ pointwise by (4), so interpolation gives an $L^k$ bound $O_k(\ell^{-1/(16k)}\log\ell)$. One may replace $\ell$ in $C$ by $\log n$ with a uniform $O(1/\ell)$ error at the two endpoints of the entire accumulated increment, by integrating a bounded function against $du/u$ over a ratio $\log n/\ell$.

Above $N/\ell^4$ and through $n-1$, the supremum of the increments of $S,m,C$ in absolute value is $O((\log\ell)/\ell)$, by (4), Mertens' estimate and boundedness of the integrand near 1. Below $Y_0$, $C(\log Y/\log n)\ll\ell^{-100}$ uniformly for $Y\ge1$ by rapid decay of $\omega-c$. Combining with (6) proves (1a) for $L,U$ by (5). Squeezing by (3) proves it for $M$, giving (1).

For fixed $T$ the vector $(L_T(n),M_T(n))$ has limiting distribution and moments given by the Haar model, by periodicity. Approximation (1) proves joint convergence for any finite list of powers by testing bounded Lipschitz functions, then taking $T\to\infty$. All fixed norms of the centered variables remain bounded by (1) with sufficiently large fixed $T$, so uniform integrability gives convergence of every joint moment. Finally $m_n-m_{n-1}=O(1/n)$. This proves (2).

## 6. Mean values

By Mertens' estimate and integral comparison $m_Y=c\log\log Y+\kappa+O(1/\log Y)$ for $Y\ge2$. The expectations of the centered Haar truncations of $L$ vanish. For $M$ take the finite average
$$
  \Delta_T=\frac1{P_T}\sum_{r=1}^{P_T}(M_T(r)-L_T(r)),
       \qquad P_T=\prod_{p\le T}p .
$$
It equals $\mathbb E(M_T(h)-m_T)$ by CRT. Equations (3) and (5) show
$$
  0\le\mathbb E Z_M-\Delta_T\ll (1+\log\log(3T))/\log(2T).
$$
We have $\Delta_2=1/4$ since the two distances are always compatible while $L$ counts the second only half the time.

In (1a) take $k=1$, $T=\sqrt\ell$ and $Y=n-1$. The error when replacing the average of $F_T(n)-m_T$ by its Haar expectation is $O(P_T\log(2T)/N)$ by periodicity and the harmonic bound. This is negligible since $P_T\le T^T$. Using $C(\log(n-1)/\log n)=C(1)+O(1/N)$ gives (2a) on $(N,2N]$ with $\log\log N$ in the main term. Sum on dyadic subintervals of $(\sqrt X,X]$, including the last whole block that meets $\sqrt X$. Rounding endpoints costs $O(\log^2 X)$ in the unnormalized sum. Replacing $\log\log(X/2^j)$ by $\log\log X$ costs $O(j/\log X)$ per average and these errors sum with weights $2^{-j}$. The remaining initial segment contributes $O(\sqrt X\log X)$ before division, proving (2a).

## References

1. P. Erdős, [1980, p. 112](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=24).
2. T. Bloom, [Erdős problem 1210](https://www.erdosproblems.com/1210).
3. E. Li, [An Average-Order Theorem for a Shifted Pairwise-Coprime Extremal Problem](https://arxiv.org/pdf/2606.17955v2), Sections 2–4 and p. 34.
4. I. O. Bado, [A Dyadic-Farey Reduction for an Erdős Problem on Pairwise Coprime Sets](https://www.researchgate.net/publication/405212040_A_Dyadic-Farey_Reduction_for_an_Erdos_Problem_on_Pairwise_Coprime_Sets), Proposition 8.
5. K. Soundararajan, [The Liouville function in short intervals](https://www.bourbaki.fr/TEXTES/1119.pdf), Séminaire Bourbaki 1119, 2016, Lemmas 2.2–2.4.
6. P. Chojecki, [Erdős Problem 460](https://www.ulam.ai/research/erdos-460-v2.pdf), 13 January 2026, Definition 5, Lemma 6 and Proposition 7.
7. M. Tong, [Erdős problems 385 and 463 for almost all integers](https://hexagonmath.org/pdf/2611.01517v2), p. 3.
