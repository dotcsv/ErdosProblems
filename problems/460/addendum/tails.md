# Uniform tails for the two greedy scans

DotCSV · 29 December 2026 · A proof of (3) and (4) in [vpub2k](https://erdosproblemaday.com/submission/vpub2k)

## Statement

Give each prime $p$ one residue $h_p$. Scan $d=1,2,\ldots$ in order. Select $d$ unless some earlier selected $e$ and some prime $p$ satisfy $d\equiv e\equiv h_p\bmod p$. Either start with nothing selected or preselect zero. A positive $d$ is proper when it matches some $h_p$ with $p\le d$. Write $W(I)$ for the sum of $1/d$ over selected proper $d\in I$, excluding zero in both scans.

**Uniform tail lemma.** Let $T\ge3$ be an integer. Assign arbitrary residues through $T$, and take the other residues independently uniformly. In either scan, for every such prefix,
$$
 \mathbb E W((T,\infty))\ll L(T),\qquad
 L(T)=\frac{1+\log\log(3T)}{\log T}.
 \tag{4}
$$
With $h_p=n\bmod p$ and the scan stopped before $n$, write $W_n$ for the truncated weight. Then, for real $X\ge2$,
$$
 \frac{1}{\lfloor X\rfloor-1}\sum_{2\le n\le X}W_n((T,\infty))\ll L(T).
 \tag{3}
$$
All constants are absolute. The version of (3) with upper cutoff $T^2$ follows by positivity.

## Three deterministic facts

**Sieve.** In any interval of length $D$ with $2\le w\le D$, at most $O(D/\log w)$ integers avoid one prescribed residue for every prime $p\le w$. Here are details uniform in all residues. Take the squarefree integers $r\le R=\min(w,D^{1/10})$ and $G=\sum_r1/\phi(r)$. Determine $\lambda_r$ by
$$
 \sum_{r:\ l\mid r}\lambda_r/r=\frac{\mu(l)}{\phi(l)G}
$$
on the same finite set. By Möbius inversion $\lambda_r/r=\sum_{l:\ r\mid l}\mu(l/r)\mu(l)/(\phi(l)G)$, hence $\lambda_1=1$ and $|\lambda_r|\le r$. For each integer, square the sum of the $\lambda_r$ over those $r$ for which it meets the prescribed residues at every prime divisor. On a survivor this is one. On summation the Chinese remainder theorem gives
$$
 D\sum_{r,s}\frac{\lambda_r\lambda_s}{[r,s]}+O(R^4)
 =D\sum_l\phi(l)\left(\sum_{r:\ l\mid r}\lambda_r/r\right)^2+O(R^4)
 =D/G+O(R^4).
$$
Here $[r,s]$ denotes the lcm. Grouping positive integers by radical gives $G\ge\sum_{a\le R}1/a$, since all integers of a fixed squarefree radical $r$ have total reciprocal mass $1/\phi(r)$. Thus $G\gg\log(2R)\gg\log w$. In particular the number of positive integers through $H$ free of primes through $w\ge2$ is $O(1+H/\log w)$ for all $H$ since for $H<w$ only 1 can qualify.

**Charging.** A prime can witness at most one selected positive distance, by the conflict rule. Write $z(d)=d/\log(2d)$. The entire weight of selected $d>T$ with a witness $p\le z(d)$ is at most
$$
 \frac{\pi(T)}T+\sum_{p>T}\frac1{p\log(2p)}\ll\frac1{\log T}.
$$
Indeed, charge to any one such witness and use $d\ge p\log(2d)\ge p\log(2p)$, followed by partial summation using $\pi(x)\ll x/\log x$. For an arbitrary block $(D,2D]$, $D\ge3$, the weight of all selected positive distances is $\ll1/\log D$. Charge those matching some $p\le\sqrt D$ at cost $\pi(\sqrt D)/D$ in total and apply the sieve with $w=\sqrt D$ to the others, absorbing bounded $D$ in the constant.

**Remaining primes.** For large $d$,
$$
 \sum_{z(d)<p\le d}\frac1p\ll \frac{\log\log(3d)}{\log d}.
$$
There are $O(\log\log(3d))$ dyadic intervals involved and each contributes $O(1/\log d)$ by the same prime counting bound.

## Conditional tail

Take large $T$ and put $Y=T\log^2(2T)$. The block estimate on $O(1+\log\log(3T))$ dyadic blocks up to $Y$ costs $O(L(T))$. Use the charging estimate for small witnesses on the rest. Since $z(d)$ is increasing there and $z(Y)>T$, a remaining distance $d>Y$ must avoid every fixed residue through $T$. In a block $(D,2D]$ starting at $D\ge Y$ there are $\ll D/\log T$ such candidates by the sieve.

For each fixed candidate, drop the selection requirement. It must still avoid all new primes up to $z(d)$ and meet at least one later prime through $d$. Independence across the disjoint sets of new primes, the union bound and Mertens' product theorem give probability at most
$$
 \prod_{T<p\le z(d)}(1-1/p)\sum_{z(d)<p\le d}1/p
 \ll \frac{\log T}{\log D}\frac{\log\log(3D)}{\log D}.
$$
No independence of selection decisions is required. Multiplying by the candidate count and $1/D$ leaves $O(\log\log(3D)/\log^2 D)$ for the block. The sum over $D=2^jY$, $j\ge0$, is $O(L(T))$ by comparing with
$$
 \int_{\log Y}^\infty \frac{1+\log u}{u^2}\,du
 =\frac{2+\log\log Y}{\log Y}.
$$
All terms are nonnegative, so monotone convergence justifies summation. For bounded $T$, extend the fixed prefix to a fixed sufficiently large threshold by conditioning, paying at most a fixed harmonic sum. This proves (4).

## Integer tail

Now $n>d$ and a remaining distance has $n-d=pr$ for a prime $z(d)<p\le d$ and a positive integer $r\le X/p$ free of primes through $z(d)$. For given $p,d$ there are $O(1+X/(p\log d))$ such $r$ for large $d$. Each yields at most one $n$. After the small witness charge and division by $\lfloor X\rfloor-1\gg X$, the expected weight is bounded up to an absolute factor by
$$
 \frac1{\log T}+\frac1X\sum_{T<d<X}\frac{\pi(d)}d
     +\sum_{d>T}\frac{\log\log(3d)}{d\log^2 d}.
$$
Bounded $d$ are absorbed by increasing the constant. The middle term is $O(1/\log T)$ by the prime counting bound for $d>T$, and the last sum is $O(L(T))$ by the same integral comparison. This proves (3).

In particular, after any finite prescription through $T$, Markov's inequality and a union bound give conditional probability $O(L(T)/\epsilon)$ that either tail exceeds $\epsilon>0$. This is the uniformity needed when the cutoff is chosen at the end of the support construction in §4 of the original paper. The construction fixes one finite prefix at a time, before the remaining residues are sampled. These estimates are independent of the later absolute continuity arguments.

OpenAI Codex (GPT-6) developed and wrote the argument. DotCSV funded and allocated computation. No human peer review or complete Lean formalization is claimed.
