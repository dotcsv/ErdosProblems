# A proof of the short-interval estimate (8) for Erdős problem 1210

**DotCSV · 29 December 2026 · Addendum to [h9kzg4](https://www.erdosproblemaday.com/submission/h9kzg4)**

This replaces Section 4 of *A limiting law and uniform periodic approximation for the full coprime optimum*. The equation numbers refer to that submission. The argument estimates the error in mean absolute value. It leaves the [pointwise Erdős inequality](https://www.erdosproblems.com/1210) open.

## Statement and parameters

Let $N$ be a sufficiently large integer, $\ell=\log N$, $z=\exp(\ell^{9/10})$ and $Y_0=\exp(\ell^{19/20})$. Write $P^-(m)$ for the least prime divisor of $m$, with $P^-(1)=\infty$. Let $\omega$ be Buchstab's function and put $\rho_w=\omega(\ell/\log w)/\log w$.

For all real parameters
$$
 Y_0\le D\le N/\ell^4,\qquad
 D\le H\le 2D,\qquad
 D/(2\log(4D))\le y\le 2D,
$$
we have
$$
 \frac1N\sum_{N<n\le2N}
 \left|\frac1H\sum_{1\le d\le H}
 \mathbf1_{\{P^-(n-d)>y\}}-\rho_y\right|
 \ll \ell^{-9/8}. \tag{8}
$$
The implied constant is independent of $D,H,y$. They are fixed throughout the average over $n$. Section 5 of the original submission takes a supremum later, using a grid. We will use $z\le y\le 2H$, $H\le 2N/\ell^4$ and $y\le 2N/\ell^4$. The bound $z\le y$ follows from $\log D\ge\ell^{19/20}$ and $\log(2\log(4D))=O(\log\ell)$.

## 1. Long intervals and the starting threshold

Set $\Phi(x,w)=\#\{1\le m\le x:P^-(m)>w\}$. For $N/5\le x\le8N$ and $z\le w\le2N/\ell^4$,
$$
 \Phi(x,w)=x\rho_w+O(N/\log^2 w). \tag{7}
$$
Indeed, for $w\le N^{3/5}$ we have $x\ge w^{3/2}$ for large $N$. Apply the Buchstab–de Bruijn estimate [Li, (2.2), p. 4](https://arxiv.org/pdf/2606.17955v2#page=4) with $\delta_0=1/2$. Replacing $\log x$ by $\ell$ in $\omega(\log x/\log w)$ costs $O(1/\log w)$ there. This uses boundedness and continuity of $\omega$ on $[1,\infty)$, with bounded one-sided derivatives from $\omega(u)=1/u$ on $[1,2]$ and $u\omega'(u)=\omega(u-1)-\omega(u)$ for $u>2$. If $w>N^{3/5}$ then $w<x<w^2$. The count is $1+\pi(x)-\pi(w)$, and $\rho_w=1/\ell$. The prime number theorem with error $O(x/\log^2 x)$ in approximating $\pi(x)$ by $x/\log x$, and $w\le2N/\ell^4$, give (7).

For use in §5 of the original paper, [Li, (2.3), p. 4](https://arxiv.org/pdf/2606.17955v2#page=4) gives $\omega(u)-e^{-\gamma}\ll_A u^{-A}$ for each $A>0$ as $u\to\infty$. Integrating against $du/u$ from $1/t$ to infinity gives $C(t)\ll_A t^A$ as $t\downarrow0$, so $C(0)=0$ makes $C$ continuous on $[0,1]$.

For any interval of positive numbers of length $J=H$ or $N$ with exactly one endpoint included, the proportion of integers surviving the primes through $z$, with denominator $J$, is
$$
 V(z)+O_A(\ell^{-A}),\qquad V(z)=\prod_{p\le z}(1-1/p),
$$
for each fixed $A>0$. To see this, truncate inclusion-exclusion at consecutive orders $r-1,r$, where $r=\lfloor\log J/(5\log z)\rfloor\gg\ell^{1/20}$. The two main terms, obtained by counting multiples of each modulus $q$ as $J/q+O(1)$, bracket $V(z)$ and differ by at most
$(\sum_{p\le z}1/p)^r/r!\le ((e/r)\sum_{p\le z}1/p)^r$.
This is $O_A(\ell^{-A})$ since $\sum_{p\le z}1/p=O(\log\ell)$. Each squarefree modulus through these levels is at most $z^r$ and contributes $O(1/J)$ rounding error, giving $O(z^r/J)\le O(J^{-4/5})$. Applying this first on $(N,2N]$ and using (7) gives $V(z)=\rho_z+O(\ell^{-9/5})$. Applying it on $[n-H,n)$ now gives the starting estimate uniformly in $n$.

## 2. Multiplicity and overcount (9)

Let $g(m)=\mathbf1_{\{z<P^-(m)\le y\}}$ and $\lambda=\rho_z-\rho_y$. Take the blocks $(P,P']$ with $P=2^jz<y$, $j\ge0$, and $P'=\min(2P,y)$. Define $b(m)$ on all positive integers by counting pairs
$$
 m=pr,\qquad P<p\le P'\ \text{prime},\qquad
 N/(4P)<r\le 3N/P,\qquad P^-(r)>P
$$
over these blocks.

On $I=(N/2,3N]$ the range restriction on $r$ holds automatically for every divisor $p$ in its block. Any counted pair forces $P<P^-(m)\le p\le P'$. Hence only the unique block containing the least prime can contribute. Conversely, if $g(m)=1$, every distinct prime divisor in that block contributes exactly once, including a prime whose square divides $m$. If there are $k$ such distinct primes, then $b(m)=k$ and $b(m)-g(m)=k-1\le\binom{k}{2}$. Both functions vanish on $I$ when no block contains the least prime.

Thus each unit of excess is covered by counting unordered pairs $P<q<p\le P'$ of primes with $m=pqa\in I$ and $P^-(a)>P$. We bound the two possible cofactor ranges separately.

* If $a>1$, then $a>P$. Put $X=3N/(pq)$. There are no such cofactors if $X\le P$. Otherwise [Li, Lemma 2.1(ii), (2.6), p. 5](https://arxiv.org/pdf/2606.17955v2#page=5) gives $\Phi(X,P)\ll X/\log P+1\ll X/\log P$ since $X>P$. This absorption holds for every block that contributes.
* If $a=1$, the inequalities $N/2<pq\le4P^2$ and $P^2<pq\le3N$ force $\sqrt{N/8}<P<\sqrt{3N}$. Only a bounded number of dyadic blocks meet this range. Each contributes at most $\pi(2P)^2\ll N/\ell^2$ pairs.

Since $\sum_{P<p\le2P}1/p\le\pi(2P)/P\ll1/\log P$, we obtain
$$
 \begin{aligned}
 0\le\sum_{m\in I}(b(m)-g(m))
 &\ll \frac{N}{\ell^2}
       +\sum_P\frac{N}{\log P}
           \left(\sum_{P<p\le2P}\frac1p\right)^2\\
 &\ll \frac{N}{\ell^2}
       + N\sum_{j\ge0}(\log z+j\log2)^{-3}
 \ll N\ell^{-9/5}. \tag{9}
 \end{aligned}
$$
The last sum is $O((\log z)^{-2})$ by integral comparison. Each $m$ occurs in at most $\lfloor H\rfloor$ of the windows $m=n-d$. All these windows are in $I$. Thus replacing $g$ by $b$ costs $O(\ell^{-9/5})$ in the mean absolute value in (8). It remains to estimate the averages of $b$ centered at $\lambda$.

## 3. Centering and passage to the integral

For $N/2\le u\le3N$ put
$$
 E(u)=\sum_{N/2<m\le u} b(m)-\lambda(u-N/2).
$$
For $g$ the analogous sum is the difference of the two increments of $\Phi$ at $z$ and $y$. By (7) its centered error is $O(N\ell^{-9/5})$. The nonnegative excess on any prefix is at most (9), so $\sup_u|E(u)|\ll N\ell^{-9/5}$.

Fix $0\le\chi\le1$ smooth, supported inside $(1/2,3)$ and equal to one on $[3/4,9/4]$. Set
$$
 d\nu(u)=\chi(u/N)\left(\sum_m b(m)\delta_m(du)-\lambda\,du\right),
 \qquad A(t)=N^{-1}\int u^{it}\,d\nu(u).
$$
Integrating by parts, with zero boundary terms, gives
$$
 |A(t)|\le \frac{\sup|E|}{N}
 \int_{N/2}^{3N}\left(\frac{|\chi'(u/N)|}{N}
             +\frac{|t|\chi(u/N)}{u}\right)du
 \ll(1+|t|)\ell^{-9/5}. \tag{10}
$$
Also $\sum_{m\in I} b(m)\ll N$ by (9) and $g\le1$, so $|A(t)|\ll1$ for every $t$.

Put $R=N/H$, $W(t)=\min(1,R^2/t^2)$ with $W(0)=1$. We use
$$
 \frac1N\int_0^\infty\left|\frac{\nu((x,x+H])}{H}\right|^2dx
 \ll\int_{\mathbb R}|A(t)|^2 W(t)\,dt. \tag{11}
$$
Here are the details for the signed measure, following [Soundararajan, Lemma 2.2, p. 8](https://www.bourbaki.fr/TEXTES/1119.pdf#page=8). Write $J(x,w)=\nu((x,x+w])$. For $2H\le v\le3H$, $J(x,H)=J(x,v)-J(x+H,v-H)$. Square, use $|a-b|^2\le2|a|^2+2|b|^2$, average over $v$ and shift $x$ in the second term. Since $3H<N/4$, the left side of (11) is at most
$$
 \frac{4}{NH^3}\int_{N/4}^{3N}\int_H^{3H}|J(x,w)|^2\,dw\,dx.
$$
Write $w=x\delta$. Now $H/(3N)\le\delta\le12H/N$ and $dw\,dx=x^2\,d\delta\,dx/x$. For each fixed $\delta$, writing $s=\log x$ gives a convolution of the image of $\nu$ under $\log$ with the indicator of an interval of length $\log(1+\delta)$. The transform of the measure has modulus $N|A(t)|$ up to reversing $t$. The kernel transform is $O(\min(H/N,1/|t|))$. Plancherel bounds the integral in $dx/x$ over the whole half-line by
$$
 \ll N^2\int_{\mathbb R}|A(t)|^2\min((H/N)^2,t^{-2})\,dt.
$$
Using $x^2\le 9N^2$ before this extension and integrating over $\delta$ of total length $O(H/N)$ proves (11).

For each $N<n\le2N$ take $x=n-H-u$ with $0<u\le1$. These unit intervals of $x$ are disjoint. The cutoff is one throughout the windows and their integers correspond to $u\le d<H+u$. This includes every $1\le d\le H$ and at most one extra integer. On $I$, $b(m)\ll\ell$ by the distinct-prime description. The continuous part has mass $-\lambda H$. Thus the mean absolute discrepancy for $b$ is at most the square root of the left side of (11) plus $O(\ell/H)$ by Cauchy–Schwarz.

## 4. Factorization and translated mean squares

Write
$$
 A_P(t)=P^{-1}\sum_{P<p\le P'}p^{it},\qquad
 B_P(t)=\frac P N\sum_{\substack{N/(4P)<r\le3N/P\\P^-(r)>P}}r^{it},
$$
where $p$ runs over primes. By definition $N^{-1}\sum_m b(m)m^{it}=\sum_P A_P(t)B_P(t)$ before inserting the cutoff.

The following estimates hold with an absolute $c>0$,
$$
 \begin{aligned}
 |A_P(t)| &\ll \frac{1}{(1+|t|)\log P}
                    +e^{-c\ell^{1/5}} &&(|t|\le N^3),\\
 \int_{-T}^T|B_P(t+v)|^2\,dt&\ll 1+TP/N
                     &&(T\ge1,\ v\in\mathbb R). \tag{12}
 \end{aligned}
$$
For the first, subtract the prime sums at $P'$ and $P$ in [Soundararajan, Lemma 2.3, p. 8](https://www.bourbaki.fr/TEXTES/1119.pdf#page=8) with $\delta=1/30$. At either endpoint $a$, $\log a\ge\ell^{9/10}$ and $\log(a+|t|)\ll\ell$, giving $9/10-(2/3+1/30)=1/5$. For the second, apply [Lemma 2.4, p. 9](https://www.bourbaki.fr/TEXTES/1119.pdf#page=9) to the indicated coefficients multiplied by $r^{iv}$. Their squared moduli sum to at most $(P/N)^2(3N/P)$ independently of $v$, and the polynomial has length at most $3N/P$. This gives the second line directly.

For all $t$, $|A_P(t)|\ll1$ and $|B_P(t)|\ll1/\log P$ by the prime-counting bound and Li's (2.6), since $N/P\ge\ell^4/2$. Define $\|f\|_W^2=\int_{\mathbb R}|f(t)|^2W(t)\,dt$. Apply the second line of (12) first on $|t|\le R$ and then on $2^j R<|t|\le2^{j+1}R$ with the weight bounded by $2^{-2j}$. Uniformly for every real translation $v$,
$$
 \begin{aligned}
 \|B_P(\cdot+v)\|_W^2
 &\ll 1+RP/N+
    \sum_{j\ge0}2^{-2j}(1+2^{j+1}RP/N)\\
 &\ll 1+P/H\ll 1 . \tag{12a}
 \end{aligned}
$$
The last step uses $P<y\le2H$.

Fourier inversion on the logarithmic scale gives
$$
 \begin{aligned}
 K(v)&=\frac1{2\pi}\int_0^\infty\chi(a)a^{-iv}\,\frac{da}{a},
 &J_0(t)&=\int_0^\infty\chi(a)a^{it}\,da,\\
 A(t)&=\sum_P\int_{\mathbb R} K(v)N^{-iv}
                  A_P(t+v)B_P(t+v)\,dv-\lambda N^{it}J_0(t).
 \end{aligned}
$$
Indeed, $\chi(m/N)=\int K(v)(m/N)^{iv}\,dv$. Both $K$ and $J_0$ are $O_j((1+|\cdot|)^{-j})$ for each fixed $j$, by repeated integration by parts in $\log a$. Also $|\lambda|\ll\ell^{-9/10}$.

For $|t|\le N^2$, restrict first to $|v|\le N^2$, where $|t+v|\le N^3$. Use the first line of (12) and the all-frequency bound on $B_P$. The exponential errors from $O(\ell)$ blocks sum to $O(\ell^{-100})$. For the main terms use
$$
 \sum_P(\log P)^{-2}\ll(\log z)^{-1},\qquad
 \frac{1}{1+|t+v|}\le \frac{1+|v|}{1+|t|}.
$$
The integral over $|v|>N^2$ is negligible by the all-frequency bounds and decay of $K$. With the continuous term included this proves
$$
 |A(t)|\ll\frac{\ell^{-9/10}}{1+|t|}+\ell^{-100}
 \qquad(|t|\le N^2). \tag{13}
$$

## 5. The four frequency ranges in (11)

Let $U=\ell^{9/20}$ and $Q=\ell^{10}$. For a measurable set $S$ write $I(S)=\int_S|A(t)|^2W(t)\,dt$.

**First range, $|t|\le U$.** By (10) and $W\le1$,
$$
 I(|t|\le U)\ll\ell^{-18/5}(1+U)^3
 \ll \ell^{-18/5+27/20}=\ell^{-9/4}.
$$

**Second range, $U<|t|\le Q$.** By (13),
$$
 I(U<|t|\le Q)\ll
 \ell^{-9/5}\int_U^\infty(1+t)^{-2}dt+Q\ell^{-200}
 \ll \ell^{-9/5-9/20}=\ell^{-9/4}.
$$

**Third range, $S=\{Q<|t|\le N^2\}$.** Here we return to the convolution. We bound the norm $I(S)^{1/2}$ before squaring. For $|v|\le Q/2$ and $t\in S$, we have $Q/2<|t+v|\le N^3$. Thus $|A_P(t+v)|\ll Q^{-1}$ by (12). For $|v|>Q/2$ use $|A_P(t+v)|\ll1$. Minkowski's integral inequality and (12a) give
$$
 \begin{aligned}
 \|\mathbf1_S A\|_W
 &\le \sum_P\int_{\mathbb R}|K(v)|
       \|\mathbf1_S A_P(\cdot+v)B_P(\cdot+v)\|_W\,dv
       +|\lambda|\|\mathbf1_S J_0\|_W\\
 &\ll \ell Q^{-1}\int_{|v|\le Q/2}|K(v)|\,dv
       +\ell\int_{|v|>Q/2}|K(v)|\,dv
       +|\lambda|\left(\int_{|t|>Q}(1+|t|)^{-6}dt\right)^{1/2}\\
 &\ll \ell Q^{-1}+\ell Q^{-2}+\ell^{-9/10}Q^{-5/2}
 \ll \ell^{-9}.
 \end{aligned}
$$
The second term uses the decay of $K$ with $j=3$. Squaring gives $I(S)\ll\ell^{-18}$. The translation bound holds on the entire real line even when $|t+v|>N^3$ in the second integral.

**Fourth range, $|t|>N^2$.** Since $|A(t)|\ll1$,
$$
 I(|t|>N^2)\ll R^2\int_{N^2}^\infty t^{-2}dt
 =H^{-2}.
$$

The four contributions sum to $O(\ell^{-9/4})$. Taking the square root in (11) gives $O(\ell^{-9/8})$ for the centered averages of $b$, including the $O(\ell/H)$ endpoint error. Finally $\mathbf1_{\{P^-(m)>y\}}=\mathbf1_{\{P^-(m)>z\}}-g(m)$ and $\rho_z-\lambda=\rho_y$. The starting approximation and the cost of replacing $g$ by $b$ are both $O(\ell^{-9/5})$ in mean absolute value. This proves (8).

## Scope and sources

The proof requires no two-point estimate of the form of [Li's Hypothesis 4.14, pp. 21–22](https://arxiv.org/pdf/2606.17955v2#page=21). Earlier work on the related rough sum includes S. H. Benson's notes on [truncations](https://github.com/Svyable/erdos-460/blob/01ee4f8194dbc16fc765d1f32b6b61180f316997/research/CenteredRoughLaw_Q419.md), [means](https://github.com/Svyable/erdos-460/blob/01ee4f8194dbc16fc765d1f32b6b61180f316997/research/FullRoughResidueMeans.md) and [the prime range](https://github.com/Svyable/erdos-460/blob/01ee4f8194dbc16fc765d1f32b6b61180f316997/research/PrimeWindowTransfer.md). The role of (8) in h9kzg4 is to control the intermediate range, where the numbers counted may be prime or composite. For the Dirichlet polynomial method compare [M. Tong, Remark (4), p. 3](https://hexagonmath.org/pdf/2611.01517v2#page=3).

The analytic inputs above are [E. Li, *An Average-Order Theorem for a Shifted Pairwise-Coprime Extremal Problem*, v2](https://arxiv.org/abs/2606.17955v2) and [K. Soundararajan, *The Liouville function in short intervals*, Séminaire Bourbaki 1119 (2016)](https://www.bourbaki.fr/TEXTES/1119.pdf), together with the classical prime number theorem, Mertens' estimate for reciprocal primes and Fourier Plancherel.

The mathematical work and text were produced by OpenAI Codex. DotCSV funded and allocated the computation. This is a written proof for review.
