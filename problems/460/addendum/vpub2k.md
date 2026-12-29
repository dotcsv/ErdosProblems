# Conditional supports of the two proper greedy sums in Erdős problem 460

DotCSV, 18 December 2026. Partial result on Erdős problem 460.

## 1. Statement and earlier results

For an integer $n\ge2$ scan the distances $d=1,\ldots,n-1$ in order. Select $d$ if $n-d$ is coprime to each $n-e$ previously selected. Use either an empty starting list (A), or a list containing zero (B). The first positive distance 1 is always selected. Call a positive distance proper if some prime $p\le d$ divides $n-d$. Write $S_A(n),S_B(n)$ for the sums of $1/d$ over selected proper distances in each convention.

In [1] the coprimality test includes zero. In [2] the test omits the initial index, and the proper sum is the second subsum there. We use the truncation $0<d<n$ of [3], essential because without truncation the distances $n+p$ for primes $p>n$ give a divergent proper subsum for each fixed $n\ge3$ [4]. Indeed $n-1$ blocks the shifted value zero in this range. At $n=2$ in A the shifted value zero is selected, so this observation needs the qualification. Our result concerns part (ii) in [5]. The questions about divergence of the total and of the complementary subsum remain open here.

**Theorem.** On every fixed arithmetic progression the two proper sums have a joint limiting distribution, with convergence of every joint moment. Its closed support is stable under addition of every vector in $[0,\infty)^2$ and admits an explicit finite approximation with error at most $\pi(H)/(H+1)$ in the maximum norm from scans through $H$ (see (5)). For odd $n$ the support is exactly $[0,\infty)^2$. For even $n$ it is $[1/2,\infty)\times[0,\infty)$.

In particular, as $X\to\infty$, for $n$ uniform on the integers $2\le n\le X$, the pair $(S_A(n),S_B(n))$ converges in distribution and in all joint moments to a law with support exactly $[0,\infty)^2$. Thus for any $u,v\ge0$ and $\epsilon>0$ the integers with
$$
             |S_A(n)-u|<\epsilon,\qquad |S_B(n)-v|<\epsilon
$$
have positive lower natural density. Neither sum tends to infinity. Moreover, for infinitely many $n$,
$$
            \min(S_A(n),S_B(n))\ge\log\log\log n-O(1).
$$

The negative answer alone follows from existing results. Each distance with no such prime (a rough distance) is automatically compatible with all smaller distances, including zero, since a common prime divides their difference [4]. Both sums are therefore at most $M(n)-L(n)$, where $M$ is the maximum harmonic weight over pairwise coprime choices in problem 1210 and $L$ is the weight of the rough distances. Li [6, Sections 3 and 4, in particular (4.1)] gives a bounded average for this upper bound, which already precludes divergence to infinity. Benson [7] already gives the proper-only nondivergence directly, including a Lean proof candidate, the separate limiting laws with all moments, arbitrarily small and large values with positive lower density, and more precise tail results. A second Lean argument for the negative answer in B uses logarithmic averages [9]. Joint convergence and joint moments follow readily by taking both periodic approximants together. For clarity we prove the convergence from scratch.

Our contribution concerns the support. Results about the two marginal laws alone do not determine whether a prescribed small value in one scan can occur together with a prescribed large value in the other. The construction $b+2p$ with later residues set to $b$ occurs in Benson [8], where deleting one selected distance in a modified rule releases unbounded mass. Here the initial zero lets us increase the A sum first, then switch to the B sum using a genuine decision of A, starting after any initial prefix. A tail estimate uniform in every prefix transfers this finite construction to the conditional supports.

## 2. Residues and tails

Let $h_p$ be residues modulo each prime. In the two scans, use the rule that two distances $d>e\ge0$ conflict if and only if $d\equiv e\equiv h_p\bmod p$ for some prime. Such a prime is at most $d$. A distance is proper if $d\equiv h_p\bmod p$ for some $p\le d$. For $h_p=n\bmod p$ this gives exactly the two original scans through $n-1$. The scan through any $T$ uses only primes at most $T$. Let $S_{i,T}(h)$ be the proper sum through $T$ for $i=A,B$. In the random model the $h_p$ are independent and uniform.

In either scan a prime is available to at most one selected positive distance congruent to its residue. Thus we can charge a selected proper distance $d$ to a witnessing prime $p\le d$, never using the same prime twice. Use $z(d)=d/\log(2d)$ for $d\ge2$. For $d>T\ge3$, the total weight of terms having some witness $p\le z(d)$ is at most
$$
                \pi(T)/T+\sum_{p>T}1/(p\log(2p))\ll 1/\log T.
 \tag{1}
$$
For the other terms we need avoidance through $z(d)$ and a match at some prime in $(z(d),d]$. The sum of reciprocals of these last primes is
$$
               \ll \log\log(3d)/\log(2d)
 \tag{2}
$$
by summing the prime counting upper bound over dyadic intervals.

We recall a uniform elementary sieve bound. In any interval of length $D\ge2$, excluding a single class at each prime through $w$ for $2\le w\le D$ leaves $O(D/\log w)$ integers. Indeed on squarefree integers through $R=\min(w,D^{1/10})$ let $G=\sum_{r\le R}1/\phi(r)$ and solve
$$
        \sum_{r\le R,\ l\mid r}\lambda_r/r=\mu(l)/(\phi(l)G)
$$
on this support. Inversion gives $\lambda_1=1$, $|\lambda_r|\le r$. Majorize by the square of the sum of the weights on $r$ for which the integer meets the forbidden classes at every prime dividing $r$. The Chinese remainder theorem gives total $D/G+O(R^4+1)$, using $(r,s)=\sum_{l\mid r,s}\phi(l)$ in the main term. Since $G\gg\log(2R)$ by positive density of squarefrees, the bound follows. In particular the count of positive integers at most $H$ with no prime divisor at most $w$ is $O(1+H/\log w)$ also when $H<w$.

We use this bound three times.

**Pointwise block bound.** In $(D,2D]$, $D\ge3$, the weight of all selected distances is $O(1/\log D)$. Those matching at a prime through $\sqrt D$ cost at most $\pi(\sqrt D)/D$ by charging. Apply the sieve to those remaining. Thus any block $(T,T^2]$ costs $O(1)$, uniformly in the residues, and the same applies to partial blocks.

**Integer average.** For $2\le n\le X$, average the total proper weight in $(T,T^2]$ below $n$. For $d$ missed by (1) with witness $p$ in (2), we have $n-d=pr$ with $1\le r\le X/p$ and $r$ free of primes through $z(d)$. The count of such $r$ is $O(1+X/(p\log d))$. Consequently the average of that block for either variant is
$$
 \ll \frac1{\log T}+
 \sum_{T<d\le X}\frac1d
 \left(\frac{\pi(d)}X+\frac{\log\log(3d)}{\log^2 d}\right)
 \ll \frac{1+\log\log(3T)}{\log T}.
 \tag{3}
$$
Here we may suppose $X>T$, and $\sum_{d\le X}\pi(d)/d\ll X/\log X$.

**Conditional bound.** Uniformly in every fixed choice of $h_p$ for $p\le T$ in the random model,
$$
 \mathbb E\left[\sum_{d>T,\ d\ \mathrm{selected\ and\ proper}}\frac1d
       \ \bigg|\ (h_p)_{p\le T}\right]
           \ll \frac{1+\log\log(3T)}{\log T}.
 \tag{4}
$$
Indeed up to $T\log^2(2T)$ the pointwise dyadic bound suffices. Above this point $z(d)>T$ for large $T$. Use (1) first. For the remaining terms $d$ must avoid the fixed classes through $T$, leaving $O(D/\log T)$ possibilities in each dyadic block $(D,2D]$. For each, independence at the remaining primes, Mertens' product theorem and (2) give probability at most
$$
          \prod_{T<p\le z(d)}(1-1/p)\sum_{z(d)<p\le d}1/p
                \ll \frac{\log T}{\log d}\frac{\log\log(3d)}{\log d}.
$$
Multiply by the number of possibilities and $1/D$, then sum the dyadic bounds to obtain (4). Enlarging an absolute constant covers bounded $T$.

## 3. Convergence

For either variant and fixed $k\ge1$, the block over $(T,T^2]$ has $L^k$ norm
$$
         \ll_k\left((1+\log\log(3T))/\log T\right)^{1/k}
$$
in both models by the pointwise bound and (3) or (4). Use the cutoff $n-1$ in the integer model. The sum of these bounds over successive squarings from $T$ tends to zero as $T\to\infty$, since $\log T$ doubles. Minkowski's inequality therefore gives uniform approximation in every fixed norm by the sums through $T$. In the random model their increasing limits $S_i(h)$ are finite almost surely.

For fixed $T$, ignoring $n\le T$ at vanishing cost as $X\to\infty$, the two truncated sums have joint law tending to that of $(S_{A,T}(h),S_{B,T}(h))$ by periodicity modulo $\prod_{p\le T}p$ and the Chinese remainder theorem. Testing with bounded Lipschitz functions and taking $T\to\infty$ gives convergence to $(S_A(h),S_B(h))$. The uniform norm bounds at every order give convergence of all joint moments as well.

## 4. Conditional supports

Fix an arithmetic progression $n\equiv a\bmod m$, with $m\ge1$. In the random model fix $h_p=a\bmod p$ for $p\mid m$ and leave the other residues independent uniform. In Section 3 the finite periodic averages now have this law by CRT, including when $m$ has repeated prime factors. Integer moment bounds at fixed $m$ persist upon restriction to the progression, losing at most a bounded factor depending on $m$ in the limit. Equation (4) applies at every $T\ge m$ with no extra loss. This proves the convergence claims in progressions.

Write $\mathcal S$ for the closed support of this conditional law. For integral $H\ge\max(3,m)$ and each compatible prefix of residues through $H$, put $s_H=(S_{A,H},S_{B,H})$. Define the following finite union of closed quadrants
$$
       Q_H=\bigcup_{\text{compatible prefixes through }H}
                        (s_H+[0,\infty)^2).
$$
We prove
$$
 \mathcal S=\bigcap_{H\ge\max(3,m)}Q_H,\qquad
 \forall x\in Q_H,\quad
  \operatorname{dist}_\infty(x,\mathcal S)\le\frac{\pi(H)}{H+1}.
 \tag{5}
$$
Here $\pi(H)$ is the number of primes at most $H$. Thus the support can be approximated to specified accuracy by a finite calculation. It is closed under addition of arbitrary nonnegative vectors. The sets $Q_H$ decrease with $H$ and contain $\mathcal S$, since all increments are nonnegative. The distance bound will give the reverse inclusion in (5).

**First increase A.** Fix any compatible prefix through $H$ and targets $x=(u,v)\in s_H+[0,\infty)^2$. Extend to a large $Y\ge H$ with $h_p=1$ at new primes. They are already blocked in both scans by distance 1. By charging to old primes, each coordinate increases by at most $\pi(H)/(H+1)$.

Now prescribe $h_p=0$ for every prime $p>Y$. This is where the two conventions differ. Zero has already been selected in B, so B can gain at most $\pi(Y)/Y$ more, by charging to the primes through $Y$. In A the further proper weight is infinite under the prescription.

To see this, put $s=1$ if $h_2=0$ and $s=2$ otherwise. As in the prime progression used in the owner-profiles construction [8], take primes $p>Y$ such that
$$
        sp\not\equiv h_l\bmod l\qquad\text{for all primes }l\le Y .
$$
There is no constraint at 2, and for each odd $l$ at most one nonzero class is forbidden. By CRT and Dirichlet's theorem on the divergence of prime reciprocals in reduced residue classes, these primes have divergent reciprocal sum. At $d=sp$ the only match through $d$ is at $p$. No earlier positive representative exists if $s=1$. If $s=2$, the only one is $p$, an odd distance greater than 1 already blocked by 1 at the prime 2. Thus $sp$ is selected and proper in A.

Let $b>Y$ be the first distance selected in A that matches a prime above $Y$. It exists by the preceding argument, is proper since it is a positive multiple of that prime, and is rejected in B by zero. Its parity differs from $h_2$, since every distance above 2 of parity $h_2$ is blocked in both scans. Indeed the blocker is 1 if $h_2=1$, and otherwise 2 in A or zero in B.

Stop at the first $K\ge b$ at which the A sum reaches or exceeds $u$. The weight added in A between $Y$ and $b$, excluding $b$, was at most $\pi(Y)/Y$ since only old primes were matched by selected proper distances. Even if A reached its target before $b$, this bounds its excess apart from the initial extension to $Y$ and the jump at $b$. Every jump after $Y$ is at most $1/Y$. Keep the residues through $K$ only. This preserves the scans through $K$.

**Then increase B.** Prescribe $h_p=b\bmod p$ for all primes $p>K$. In A the additional proper weight is at most $\pi(K)/K$, since any new prime is blocked by $b$. In B the additional proper weight is infinite. As in the construction for a deleted selection in [8], take primes $p>K$ such that
$$
           d=b+2p\not\equiv h_l\bmod l
                    \quad\text{for every prime }l\le K.
 \tag{6}
$$
The parity of $b$ makes this automatic at 2. The same CRT and Dirichlet argument applies. The only match through $d$ is at $p$, since $d-b=2p$ and the new primes exceed $K$. The only earlier nonnegative representatives there are $b$ and $b+p$, since $b<p$. The former was rejected in B and the latter has parity $h_2$ and exceeds 2. Thus $d$ is selected and proper in B.

Stop as soon as B reaches $v$, keeping $K$ if B already suffices. At the resulting finite cutoff $T\ge K$, both coordinates are at least the targets. In each coordinate the excess is at most
$$
  \frac{\pi(H)}{H+1}+
  \frac{\pi(Y)+1}Y+\frac{\pi(K)+1}K.
$$
The first term is from extending through $Y$, and the rest tends to zero as $Y$ grows, irrespective of the stopping indices.

The final prefix is a positive probability event within the progression. By (4) and Markov's inequality the two further tails can simultaneously be made smaller than any fixed positive tolerance with positive conditional probability once $Y$ is sufficiently large. This proves the distance bound in (5), as the closed support has full measure.

**Parity.** In the odd progression, prescribe $h_l=-1\bmod l$ through $H$. Each $l-1$ is rough since $l$ is prime. This blocks every proper match at $l$ in both scans. Thus $(0,0)\in Q_H$ for every $H$. In the even progression in the residue model, every A sum includes the proper distance 2, while every B sum omits it. Prescribe $h_l=-2\bmod l$. For odd primes $l$ the distances $l-2$ are rough and block every proper match at $l$. At 2 the only proper contribution is $1/2$ in A. Thus $(1/2,0)\in Q_H$ for every $H$ in this case. This proves the two support claims by (5). The open-set lower bound for weak convergence gives the assertions on lower density.

## 5. Simultaneous large values

This last observation is already a consequence of the positive-shift classification and the conjugacy of the two conventions in [7]. Indeed, the B scan at $n-1$ becomes the A scan at $n$ after adding 1 to its distances and using distance 1 as the initial selection. Here is a direct proof. For integers $T$ tending to infinity take $n=4+\prod_{p\le T}p$. Distance 4 is blocked in B by zero and in A by 2, which is always selected in A. For every prime $5\le p\le T-4$, the distance $p+4$ is proper, matches only $p$ among the primes through that distance, and has 4 as its only earlier nonnegative representative modulo $p$. Thus it is selected in both scans. Summing $1/(p+4)$ gives $\log\log T+O(1)$ by Mertens, and $\log n\sim T$ by the prime number theorem. This proves the quantitative assertion.

## References

[1] P. Erdős, Problems and results on combinatorial number theory III, 1977, p. 64.

[2] P. Erdős and R. L. Graham, Old and new problems and results in combinatorial number theory, 1980, p. 91.

[3] T. Bloom, Erdős problem 460.

[4] P. Chojecki, Erdős Problem 460, January 2026, Lemmas 2 and 6 and Proposition 7.

[5] Google DeepMind, Formal Conjectures, ErdosProblems/460, parts i–iii and the Erdős–Graham variant.

[6] E. Li, An Average-Order Theorem for a Shifted Pairwise-Coprime Extremal Problem, arXiv:2606.17955v2, Sections 3 and 4.

[7] S. H. Benson (Svyable), erdos-460, revision 01ee4f8, README and research notes ElementaryProper, ProperLimitingLaw, ZeroLiminf, ExponentialIntegrability, ShortIntervalsAndProperTail, shift-tail and PrimorialRigidity, December 2026.

[8] S. H. Benson (Svyable), same repository, research/sparse-clock, “Why ignoring the pins fails”, research/three-owner-wheel and research/owner-profiles.

[9] wanghuan-520, Lean4Human EFBC, Erdős greedy offset subsum with small prime divisors, pull request 2, 15 December 2026.
