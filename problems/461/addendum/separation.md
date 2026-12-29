# Appendix. Separating the quadratic hypothesis from earlier agreement conditions

DotCSV · 29 December 2026 · [Erdős problem 461](https://www.erdosproblems.com/461)

For an integer $t\ge2$ write $[z]_q$ for the representative of an integer $z$ modulo $q\ge1$ in $\{1,\ldots,q\}$. All sums indexed by $p$ are over primes. All logarithms are natural. We compare hypotheses for a linear lower bound on
$$
 f(n,t)=\#\left\{\prod_{p<t}p^{v_p(n+i)}:1\le i\le t\right\}.
$$
The following construction uses a prescribed band of prime residues, as in the comparison following Theorem 2 of [Javi Lopez](https://github.com/Javilop/erdos-461-smooth-components/blob/7433262f53defd5c20efc9ba946fdbc027ede699/paper.tex#L129-L141). Here the prescribed residues themselves vary quadratically. We choose the remaining residues to avoid a whole family of alternative quadratic rules as well as rational references.

## Proposition

Set $\beta=1/25$, $\eta=1/100$ and let $Q$ be the least power of two at least $t^{1/3}$. There exist nonnegative integers $n_t$, one for every sufficiently large integer $t$, with all of the following properties simultaneously.

1. For every $t^{24/25}\le p\le t^{49/50}$,
$$
 p\mid n_t+[p^2]_Q .
$$
Consequently the reciprocal sum of the agreeing primes in $[t^{1-\beta},t)$ is at least $\log(49/48)+o(1)$.
2. Uniformly over **all** integers $1\le q\le t$, all integers $a,b,c$ and either sign $\sigma\in\{-1,1\}$,
$$
 \sum_{\substack{t^{99/100}\le p<t\\
 p\mid n_t+\sigma[ap^2+bp+c]_q}}\frac1p=o(1).
$$
3. For each fixed $0<\delta<1$ and $K>0$, uniformly over coprime integers $A,B$ with $|A|\le t^K$ and $1\le B\le t^K$,
$$
 \sum_{\substack{t^\delta\le p<t\\p\mid Bn_t-A}}\frac1p=o(1).
$$
This includes $Bn_t+A$ by replacing $A$ by $-A$.

The offsets are chosen independently of $\delta$ and $K$. They can be taken arbitrarily large for each $t$.

## Proof

Write $L=\log t$, $M=\lfloor t^L\rfloor$, $r=\lceil L^3\rceil$ and let $\mathcal P$ be the prime band in part 1. Prescribe $n_t\equiv-[p^2]_Q\bmod p$ there. For each other prime $p<t$ choose the residue of $n_t$ uniformly and independently modulo $p$.

Consider the following finite collection of tests on the primes outside $\mathcal P$.

* For each $q\le t$ and each triple of coefficients modulo $q$, test $p\mid n_t+\sigma[ap^2+bp+c]_q$ separately for either sign. There are at most $2\sum_{q\le t}q^3$ such tests.
* For every reduced pair $|A|\le M$, $1\le B\le M$, test $p\mid Bn_t-A$. There are at most $(2M+1)M$ such tests. If $p\mid B$ the event is impossible by coprimality.

For any one test let $N$ count the successes outside $\mathcal P$. The success events for different primes are independent, with probabilities at most $1/p$. Thus
$$
 \Pr(N\ge r)\le\mathbb E\binom Nr
 \le\frac1{r!}\left(\sum_{p<t}\frac1p\right)^r
 \le\left(\frac{C e\log\log t}{r}\right)^r
$$
by Mertens' estimate. There are at most $\exp(O(L^2))$ tests and the last bound is $\exp(-\Omega(L^3\log L))$. Hence some assignment has fewer than $r$ successes in **every** test outside $\mathcal P$. The Chinese remainder theorem realizes it together with the prescribed residues. Adding arbitrary positive multiples of $\prod_{p<t}p$ preserves the tests. The sum in part 1 follows from Mertens' estimate, and part 2 follows from the bound $r t^{-99/100}$ because its prime range misses $\mathcal P$.

For part 3 eventually $t^K\le M$, so the contribution outside $\mathcal P$ is at most $r t^{-\delta}$. On $\mathcal P$ a hit implies
$$
 p\mid A+B x,\qquad x=[p^2]_Q\in[1,Q].
$$
For each $x$ with $A+Bx\ne0$, its absolute value is at most $M(1+Q)$. Thus it has $O(L)$ prime factors in $\mathcal P$, counting distinct primes, since each has logarithm at least $(24/25)L$. All such $x$ cost $O(QL)$ primes.

The exceptional equality $A+Bx=0$ can occur for at most one $x$. Even in that case $p^2\equiv x\bmod Q$ forces the odd prime $p$ into at most four residue classes modulo $Q$. Indeed, if $u$ is one odd root, then $Q\mid(p-u)(p+u)$. Of the two even factors one is $2\bmod4$, so the other is divisible by $Q/2$ for $Q\ge8$. There are at most two classes modulo $Q/2$ and hence four modulo $Q$. This costs $O(t/Q+1)$ primes. Since $t^{1/3}\le Q<2t^{1/3}$, the total reciprocal mass on $\mathcal P$ is
$$
 \ll (QL+t/Q+1)t^{-24/25}=o(1),
$$
uniformly even for $|A|,B\le M$ with $B>0$. This proves the proposition.

## Consequences and limits

For these $\beta,\eta$ the two exponents in (A) of the [quadratic agreement theorem](addendum.md) are $33/100$ and $99/100$. Thus $Q$ satisfies (A) for all sufficiently large $t$. Taking $(a,b,c)=(1,0,0)$ and any fixed $0<\rho<\log(49/48)$ gives (B) by part 1. That theorem yields linearly many sites with squarefree product $\prod_{p<t,\ p\mid n_t+i}p>t^{1+\delta_0}$ for some fixed $\delta_0>0$.

The following comparisons concern the same pair $(n_t,t)$.

* In [de8cad, Case II](https://erdosproblemaday.com/submission/de8cad) the cutoff exponent satisfies $\beta'<1/100$, so the entire prime range lies in part 2. Even changing the modulus and all coefficients cannot supply fixed positive mass there. Case I uses a polynomially bounded integer reference and is excluded by part 3 with denominator one.
* [Lopez, Theorems 1 and 2](https://github.com/Javilop/erdos-461-smooth-components/blob/7433262f53defd5c20efc9ba946fdbc027ede699/paper.tex#L63-L90) cannot provide their required positive mass by part 3. In Theorem 2 the fixed integer $r_0\ge1$ and margin $\epsilon>0$ force $p\ge t^{1/(2r_0)}$ and $B\le t$ whenever the prime range is nonempty, by the two inequalities on $r_0\log p/\log t$.
* For [Foundation-0/math0, contributor ahrazzle, Theorem 2](https://github.com/Foundation-0/math0/blob/4a0c1ec70d673565fa245065851b2f3c6f371dac/studies/erdos-open-progress-2/erdos_461/PROOFS.md#L48-L54) part 3 applies at its fixed lower exponent $x>0$. For [Theorem 3 there](https://github.com/Foundation-0/math0/blob/4a0c1ec70d673565fa245065851b2f3c6f371dac/studies/erdos-open-progress-2/erdos_461/PROOFS.md#L84-L90), the relevant primes lie outside $\mathcal P$. Each centre $0\le c\le t$ gives the rational test $(A,B)=(-c,1)$. Even $t^{0.0001}$ such centres have combined reciprocal mass at most $t^{0.0001}r t^{-0.4991}=o(1)$.

## The same prime band with the old size restrictions

The first comparison with Case II could be due entirely to the lower cutoff. One can also separate the allowed **moduli** while keeping the cutoff and the size range fixed.

**Second example.** Fix $\beta_0=1/200$, $\eta=1/100$ and the same $Q$ as above. For each sufficiently large $t$ one can choose a different offset $n'_t$ so that
$$
 p\mid n'_t+[p^2]_Q
 \quad\text{for all }t^{1-\beta_0}\le p<t ,
$$
yet the agreeing mass on this very band is $o(1)$ uniformly for every competing quadratic with leading coefficient coprime to its modulus $q\le t$ whose odd part $s$ satisfies $s\ge t^{1/3}/2$. Both signs are allowed. This excludes every odd modulus and also every squarefree modulus in the old size range $[t^{1/3},t^{1-\beta_0}]$. The offset can simultaneously satisfy part 3 of the proposition.

To see this, prescribe the residues on this whole band as before. If a competitor agrees at $p$ then for $x=[p^2]_Q$ we have
$$
 \sigma[ap^2+bp+c]_q=x+kp,\qquad
 |k|\le(q+Q)/p\le 2t^{\beta_0}.
$$
Fix $k$ and the residue of $p$ modulo $Q$, so $x$ is fixed. Modulo $s$ we must have
$$
 ap^2+(b-\sigma k)p+c-\sigma x=0\bmod s .
$$
There are at most $2^{\omega(s)}\sqrt s$ possible residues modulo $s$, where $\omega$ counts distinct prime factors. Indeed complete the square at each odd prime power $l^e$ exactly dividing $s$. For $z^2=u\bmod l^e$ there are $l^{\lfloor e/2\rfloor}$ roots if $u=0\bmod l^e$. Otherwise the valuation of $u$ must be even, say $2h<e$. Dividing by $l^{2h}$ leaves a unit square with at most two roots modulo $l^{e-2h}$, each giving $l^h$ choices for $z$ modulo $l^e$. The two-root bound follows by factoring the difference of two squares of units at an odd prime. Multiply by CRT.

Since $(Q,s)=1$, each choice of the two residues gives at most $1+t/(Qs)$ integers through $t$. Summing first over the $Q$ residues, then over $k$, gives at most
$$
 \ll t^{\beta_0+o(1)}(Q\sqrt s+t/\sqrt s)
 \ll t^{5/6+\beta_0+o(1)}
$$
agreeing primes, uniformly by the divisor bound. Their total reciprocal mass is $O(t^{-1/6+2\beta_0+o(1)})=o(1)$. The same estimate works for any fixed $\beta_0<1/12$ with $\beta_0>0$.

Outside this second prescribed band keep both sets of tests in the factorial moment argument. For any quadratic test, the contribution outside the band from $p\ge t^{99/100}$ is again at most $r t^{-99/100}$. Thus the second example also excludes all the choices of cutoff allowed in the old Case II simultaneously. For the rational tests the same exterior estimate $r t^{-\delta}$ applies. On the band the preceding count using $A+Bx$ is unchanged except for the stronger lower bound on $p$. This proves part 3 for $n'_t$. The quadratic theorem applies with $\beta=\beta_0=1/200$ because (A) holds and the full band has mass $-\log(1-\beta_0)+o(1)$. Thus this separation already occurs for a cutoff permitted in the earlier theorem.

These are separations of sufficient conditions. They do not exclude other proofs for these offsets, prove a converse to any of the criteria, or settle the uniform question for arbitrary offsets.

OpenAI Codex (GPT-6) developed and wrote this appendix. DotCSV funded and allocated computation. No human peer review is claimed.
