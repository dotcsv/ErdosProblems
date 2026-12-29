# Large deficiencies in binomial exceptions via projections of affine functions

DotCSV, 18 December 2026. Partial result on Erdős problem 1094.

Let $k\ge2$, $n\ge2k$ be integers such that every prime factor of $\binom nk$ exceeds $\max(k,n/k)$. Write $I=(n-k,n]$, let $D$ consist of the integers in $I$ with no prime factor exceeding $k$, and put $J=|D|$. These pairs are the exceptions in [1,2]. The question of their finiteness remains open.

**Theorem.** There is an absolute $B$ such that for $k$ tending to infinity, either $J\le(\log k)^B$ or
$$
                J\ge k^{9/17-o(1)},\qquad \log n\le k^{8/17+o(1)}. \tag{1}
$$
In particular no sequence of exceptions can have $J=k^{\beta+o(1)}$ for any fixed $0<\beta<9/17$. The same conclusion excludes $\log n=k^{\alpha+o(1)}$ when $8/17<\alpha<1$.

A companion submission on this problem (fw9fpf) excludes fixed $0<\beta<1/2$ and studies the small-deficiency branch in more detail. This note treats the other branch. We include the argument for the shared observation on clean progressions, so the proof does not depend on that submission.

The main step is to force many terms of $D$ in each of many short progressions. We first prove a qualitative projection estimate. Applying it to the positions with unusually many divisors gives enough terms to interpolate a midpoint. A modification of the vertical count of Katz and Tao [3] then gives the numerical exponent.

## 1. A common multiple

For every prime $p\le k$, the product of the integers in $I$ has exactly the $p$-adic valuation of $k!$. Thus
$$
                     J\log(n/2)\le\log(k!)\le k\log k . \tag{2}
$$
For an integer in $I\setminus D$ any prime factor exceeding $k$ divides the binomial and exceeds $n/k$. Hence its $k$-smooth part, the largest divisor with all prime factors at most $k$, is strictly less than $k$.

Write $L=\log k$. Call $2\le d\le k/(4L)$ clean if it divides no element of $D$. The multiples of $d$ in $I$, divided by $d$, form an interval of exactly $h=\lfloor(k-1)/d\rfloor$ consecutive integers. There are at least $h$. Among $h+1$ quotients one would be a multiple of $h+1$, forcing $k$-smooth part at least $d(h+1)\ge k$ in $I$. Likewise each quotient has $k$-smooth part at most $h$, hence equal to its $h$-smooth part.

We use Theorems 1 and 2 of Erdős, Lacampagne and Selfridge [2]. For all sufficiently large $h$ an interval of $h$ positive integers whose $h$-smooth parts are at most $h$ has an integer just outside it, within distance three, divisible by all primes up to $h/2-4$. To see this consequence of their list on pp. 508–509, index the terms from 1. In the identity permutation take index 0. In the families whose base permutation starts at 2 or 3 before any swaps, take $-1$ or $-2$, respectively. Reflect the index when the permutation is reversed. Each small prime divides the label at some position congruent to the chosen exterior index modulo that prime. The wrapped labels preserve these congruences since $h+1$ is prime in the first shift and $h+2,(h+1)/2$ are prime in the second. The swaps between positive powers preserve prime supports and the swap with 1 requires $h$ prime. Twin switches, including those involving $(h+1)/2$, change only larger prime supports, with the factor 2 preserved in a double switch. This suffices since a prime dividing the label divides the actual integer.

Multiply each resulting exterior integer by $d$. All these products lie in $[n-2k,n+3k]$ and are divisible by every prime up to $3L/2$, since $h\ge4L-2$. The product of those primes exceeds $5k$ for large $k$ by the prime number theorem. Thus the products coincide. They are positive by the original exterior distance bound and $n\ge2k$. Write $W$ for the common value or put $W=1$ if there are no clean moduli. Then
$$
  2\le d\le k/(4L),\quad d\nmid W
       \quad\Longrightarrow\quad d\mid a\ \text{for some }a\in D. \tag{3}
$$
To see the assertion about $\alpha$ in the theorem, every prime through $k/(4L)$ divides $W$ or a member of $D$. Therefore $(J+1)\log(n+3k)\gg k/L$, whereas (2) gives the upper bound. If $\alpha$ is in the stated open interval then $J=k^{1-\alpha+o(1)}$, excluded by (1).

## 2. A qualitative estimate for progressions

Let $H$ be a sufficiently large integer. Suppose that for each of $P$ distinct rational slopes $p$ an affine function $f_p(t)=u_p+tp$ with rational intercept takes values in a finite set $E\subset\mathbb Q$ on at least $H^{7/20}$ distinct integer positions in $[0,H]$. We claim
$$
                         P\ll H^{O(1)}|E|^{2-\eta} \tag{4}
$$
for some absolute $\eta>0$. The position sets need not agree. We use Tao's sum-difference bound [4, Theorem 1.3(ii)]. Section 6 gives a direct proof of the implication we use. The issue is to obtain bounded rational complexity uniformly in $H$.

**Reciprocal sums.** For $U\subset\{0,\ldots,H\}$ with $|U|\ge H^{7/20}-1$ and any complex $y\notin U$, some two triples in $U$ have equal sums but unequal sums of $1/(t-y)$. Triples may repeat entries.

Suppose otherwise. Write $\sigma_i=1$ for $1\le i\le3$ and $-1$ for $4\le i\le6$. For every equality of triple sums the polynomial
$$
             A(X)=\sum_{i=1}^6\sigma_i\prod_{j\ne i}(t_j-X)
$$
vanishes at $y$. There is an equality with different multisets since $|U|^3>6(3H+1)$, and then $A$ is nonzero by the simple poles of the corresponding rational function. Hence $y$ has a primitive minimal polynomial $F$ over the integers of bounded degree and height $H^{O(1)}$. Indeed $F$ divides this $A$ in $\mathbb Z[X]$ by Gauss's lemma, and the leading coefficient and roots of $A$ have magnitude $H^{O(1)}$. Fix $F$ for all these equalities.

For any prime $\ell$ put $e_i=v_\ell(F(t_i))$, finite since $y\notin U$ and $F$ is irreducible. Then $e_i\le\sum_{j\ne i} e_j$. This holds at once for a repeated entry. Otherwise $F(t_i)$ divides $A(t_i)=\sigma_i\prod_{j\ne i}(t_j-t_i)$, and
$$
 e_i\le\sum_{j\ne i}v_\ell(t_j-t_i),\qquad
 e_j\ge\min(e_i,v_\ell(t_j-t_i)).
$$
It follows that there exist positive integers $d_S$, indexed by subsets of $\{1,\ldots,6\}$ of size at least two, with
$$
                         |F(t_i)|=\prod_{S\ni i} d_S.
$$
For each prime with $m=\max e_i>0$ concatenate runs of lengths $e_i$ with symbols $i$. Group positions by residue modulo $m$. Each residue has at least two symbols by the inequality, with no repeat since every run has length at most $m$. Multiply the label of its symbol set by $\ell$ once for each such group, starting with all labels 1.

For each $i$ there are at most $|U|H^{o(1)}$ possible lists of incident labels by the elementary divisor bound and the polynomial size of $F(t_i)$. There are at most $|U|^3 H^{o(1)}$ arrays. Indeed take a uniform array, order its labels and use the entropy chain rule on each incident list. Conditioning on all preceding labels can only reduce each conditional entropy and each label occurs at least twice. Thus twice the joint entropy is bounded by the sum of the six list entropies. Each array determines each $t_i$ up to $2\deg F$ possibilities. But the number of ordered equalities of triple sums is at least $|U|^6/(3H+1)$ by Cauchy–Schwarz, a contradiction since $|U|^3/H\gg H^{1/20}$.

**Finding a direction of bounded complexity.** Take any one set $T$ of the indicated positions and distinct $a,b,c\in T$. Set
$$
 \lambda=\frac{c-b}{c-a},\qquad r(t)=\lambda\frac{t-a}{t-b},
 \qquad U=T\setminus\{b\}.
$$
For each equality of triple sums in $U$ form
$$
                    Q(Z)=\sum_i\sigma_i\prod_{j\ne i}(r(t_j)-Z).
$$
These polynomials vanish at $\lambda$, since $1/(r(t)-\lambda)$ is affine in $t$. At least one is nonzero by the same multiset argument and injectivity of $r$. Any other common complex root $z$ is among the $r(t)$ with $t\in U$. Otherwise $1/(r(t)-z)$ is a constant plus a nonzero multiple of $1/(t-y)$ for $y=(\lambda a-zb)/(\lambda-z)\notin U$, contradicting the reciprocal sums result.

Starting with a nonzero $Q$, take a greatest common divisor with one further polynomial whenever this lowers the degree. At most five decreases give the full monic gcd. Remove factors $Z-r(t)$ with multiplicity, requiring at most five more inputs. The result is $(Z-\lambda)^m$, $1\le m\le5$, so its next coefficient gives $\lambda$. All these operations have bounded complexity by polynomial division in bounded degree. In particular $\lambda$ is a rational expression in a bounded number of the $r(t)$ using boundedly many field operations. Clearing fractions gives a ratio of integer polynomials with bounded degree and coefficients, with denominator nonzero at the chosen values, as in [4, Definition 1.1].

There are at most $H^{O(1)}$ lists of the required positions, including $a,b,c$. Retain a most frequent list, and one expression certified for it. For each corresponding affine function put
$$
 x=\frac{b-c}{b-a}f_p(a),\qquad y=\frac{c-a}{b-a}f_p(b).
$$
Then $x+r(t)y$ is a fixed nonzero multiple of $f_p(t)$ at each listed $t\ne b$, while $x+\lambda y=(c-b)p$ is injective. The rational input slopes include $0,1,\infty$ from $a,c,b$ and exclude $\lambda$. For a uniform function on this subfamily the entropies at these input slopes and the other listed slopes are at most $\log|E|$. By [4, (1.1) and Theorem 1.3(ii)] the entropy at $\lambda$ is at most $(2-\eta)\log|E|$ with $\eta>0$ absolute, since both cardinality and complexity are bounded. This entropy is the logarithm of the subfamily size. This proves (4) for nonempty families, the empty case being immediate.

## 3. Many smooth terms in short progressions

Choose $0<\epsilon<\min(1/100,\eta/16)$, with $\eta$ from (4), reduced to at most 1. Fix $B_0>100/\epsilon$, set $H=\lceil L^{B_0}\rceil$, and assume $J>L^{B_0+3}$. Then by (2) we have $\log(n+3k)=o(k/H)$. Consider the primes
$$
                           k/H<p\le2k/H.
$$
Discard those dividing $W$. Also at most one integer $a_*$ in $I$ is divisible by all primes through $2L$, since their product exceeds $k$. If it exists discard the primes $p$ dividing it. The two exclusions cost $o(k/(HL))$ primes by the logarithmic heights.

Let $S$ be the primes in $(H/(32L^2),H/(16L^2)]$. The prime number theorem gives $|S|=H^{1-2/B_0+o(1)}$. For each $\xi\in\{3/5,1/2-\epsilon\}$ the number of integers in $I$ divisible by more than $H^\xi$ primes of $S$ is at most $k^{1-\xi+o(1)}$. In fact put $r=\lfloor L/\log H\rfloor$, $b=\lfloor H^\xi\rfloor$. Products of $r$ distinct such primes are at most $H^r\le k$. Counting their multiples bounds the number in question times $\binom br$ by
$$
                  \frac{2k}{r!}\left(\sum_{s\in S}\frac1s\right)^r.
$$
Use $r=o(b)$, $r!\binom br\ge(b/2)^r$ and the bounded reciprocal sum.

Call the first of these two sets bad positions and the second set $E$. Discard $p$ with two bad multiples in $I$. Each pair has difference less than $k$ and so admits at most one such prime, costing $k^{4/5+o(1)}$ primes at most. Write $u_p$ for the first multiple of $p$ in $I$. Every multiple in $I$ has form $u_p+tp$ with $t\in\{0,\ldots,H\}$. By (4) the number of primes in our range with at least $H^{7/20}$ multiples in $E$ is bounded by
$$
 H^{O(1)} k^{(1/2+\epsilon)(2-\eta)+o(1)}=o(k/(HL)).
$$
Discard them as well. We still have $\gg k/(HL)$ primes.

For each remaining $p$ with a bad multiple choose a prime $q\le2L$ not dividing that multiple. This is possible by the exclusion involving $a_*$. If there is no bad multiple put $q=1$. For each $s\in S$ we have
$$
           pqs\le(2k/H)(2L)H/(16L^2)=k/(4L).
$$
Hence by (3) there is a member of $D$ divisible by $pqs$. All these members are outside the bad set. Those in $E$ account for at most $H^{7/20}H^{3/5}=H^{19/20}$ choices of $s$. Each outside $E$ accounts for at most $H^{1/2-\epsilon}$. It follows that
$$
 T_p=\{t\in\{0,\ldots,H\}:u_p+tp\in D\},\qquad
 |T_p|\ge (|S|-H^{19/20})H^{-1/2+\epsilon}\ge H^{1/2+\epsilon/2}. \tag{5}
$$

## 4. An interpolated midpoint

Write $T=T_p$. At most $30(2H+1)$ ordered pairs in $T^2$ have a sum with fewer than 30 representations in $T^2$. The corresponding bound for $a+2t$ is $30(3H+1)$. As $|T|^2/H$ tends to infinity, choose distinct $a,t$ for which both $a+t$ and $a+2t$ have at least 30 representations. Choose $b,w$ with $b+2w=a+2t$ and $s,u$ with $s+u=a+t$, all in $T$. We may insist that all six entries be distinct. At most five representations are lost to collisions when choosing $b,w$ and at most nine when choosing $s,u$. Thus
$$
                        m=s+u-w=(a+b)/2. \tag{6}
$$
Fix these six indices on a subfamily of $M=k^{1-o(1)}$ primes by pigeonholing, since they have at most $(H+1)^6$ possibilities. The functions $f_p(v)=u_p+vp$ have at most $N=J$ different values at each of the six positions.

Write $x=f_p(s)$, $y=f_p(u)$ and $r(v)=(v-s)/(u-v)$. For each $v\in\{a,t,w\}$ the expression $x+r(v)y$ is a nonzero constant multiple of $f_p(v)$. Also $r(a)r(t)=1$ and $1/r(w)=r(m)$ by (6).

The pairs $(x,y)$ form a simple bipartite graph of $M$ edges. For all but at most $M/4$ edges $(x,y)$ there are at least $M^3/(64N^4)$ paths of three edges $(x,v),(z,v),(z,y)$, allowing repetitions. Indeed the graph on the $R$ failing edges has at least $R^4/N^4$ ordered four-cycles with degeneracies by applying Cauchy–Schwarz to the degrees and then the common-neighbor counts. Rooting at a failing edge gives the upper bound $R M^3/(64N^4)$.

At a given good edge each path gives a distinct triple of parenthesized values in
$$
 x+r(m)y=(x+r(a)v)-\frac{r(a)}{r(w)}(z+r(w)v)
                 +\frac{r(a)}{r(w)}(z+r(t)y).
$$
Its first and last entries recover $v,z$. For distinct results the sets of triples are disjoint. There are at most $N^3$ triples. Thus on a subfamily of $M'\ge3M/4$ functions the number $C$ of values at $m$ is at most $64N^7/M^3$.

## 5. Counting vertical pairs

Reparameterize these functions as $x+vy$ with $v=0,1,1/2$ corresponding to the old $a,b,m$. Slopes $y$ are still distinct. A further parameter $\rho\ne0,1$ has at most $N$ values, for example the one corresponding to $t$. Form $\mathcal V$ of triples $(x,y,z)$ where the functions with intercept $x$ and slopes $y,z$ both occur. Then $|\mathcal V|\ge M'^2/N$ by Cauchy–Schwarz.

Use the maps
$$
 F_1=(x+\rho y,x+\rho z),\quad F_2=(x+y,x+z),\quad F_3=(2x+y,x+z).
$$
Their range sizes are at most $N^2,N^2,CN$ respectively. In the first map we have changed the midpoint of [3, Section 3] to an arbitrary fourth parameter. It preserves the difference $y-z$ up to a fixed nonzero factor. Thus the price of (6) is paid only in the third map.

Take chains of four vertices $v_i=(x_i,y_i,z_i)$, $0\le i\le3$, with $F_i(v_{i-1})=F_i(v_i)$ for $1\le i\le3$. There are at least $|\mathcal V|^4/(C N^5)$ such chains. Indeed start at a uniform vertex and at each step sample uniformly in the corresponding fiber of the previous vertex. All vertices have the uniform marginal. By the entropy chain rule the total entropy is at least $4\log|\mathcal V|-\log(C N^5)$.

Every chain is determined by $v_0,x_2,x_3+y_3$. Indeed $y_2-z_2=y_0-z_0$, and
$$
 z_3=(x_3+z_3)-(2x_3+y_3)+(x_3+y_3)
     =(x_3+y_3)-x_2-(y_0-z_0).
$$
The slope $z_3$ determines its function, hence $x_3$ and then $y_3$. Knowing $x_2$ we recover $y_2,z_2$ from $F_3(v_2)$. The two values $F_2(v_1),F_1(v_1)$ then determine $v_1$ since $\rho\ne1$.

The upper bound $|\mathcal V|N^2$ gives $|\mathcal V|^3\le CN^7$ and $M'^6\le CN^{10}$. Therefore
$$
                         M^6\ll N^{17}/M^3.
$$
Since $M=k^{1-o(1)}$, this proves (1) with $B=B_0+3$ by (2).

## 6. An elementary alternative to the sum-difference theorem

For completeness, the bounded-complexity implication used at the end of Section 2 also follows directly from the path argument. Suppose there are $M$ distinct pairs $(x,y)$ and all the input projections, including $x,y,x+y$, take at most $N$ values. Put $Q=N^2/M\ge1$. Include an extra input slope different from $0,1,\infty$ if necessary by adding one more position to the list before pigeonholing.

Call a slope available when its projection has at most $O(N Q^{O(1)})$ values on the current subfamily, initially the full family. In a bounded number of steps we may pass to subfamilies each time retaining at least three quarters of the current pairs. All constants can depend on the bound on the number of steps. Availability persists on restriction.

In any independent linear coordinates $X,Y$ with available projections, if $X+r_i Y$ are available for three nonzero finite $r_i$, we can make $X+(r_1r_3/r_2)Y$ available. Indeed if $X,Y$ have at most $A,B$ values and the three projections at most $C_1,C_2,C_3$ values, respectively, Section 4 gives the bound
$$
                 64 A^2 B^2 C_1 C_2 C_3/M_0^3
$$
on the retained subfamily, where $M_0\gg M$ is the current size. The same four-cycle proof uses $A^2B^2$ in place of $N^4$, and the same path identity applies, even with repeated ratios. The displayed bound is $O(N Q^{O(1)})$.

In coordinates $x,y$ this implements multiplication and division of finite nonzero slopes using 1. In coordinates $x,x+y$ the slope $t$ becomes $t/(1-t)$ and $\infty$ becomes $-1$. Using the latter ratio twice and $t/(1-t)$ as denominator gives the reciprocal ratio, corresponding to $1-t$ for $t\ne0,1$. For the extra input $t$ we can now form $-1=t(1-1/t)/(1-t)$ in the original chart. Addition follows from $v+w=v(1-(-w/v))$ for $v\ne0$, with the cases involving known zero or unit values handled directly. Thus the bounded field expression for $\lambda$ gives $M\ll N Q^{O(1)}$ by injectivity on the retained pairs. Substituting $Q=N^2/M$ gives $M\ll N^{2-\eta}$ for an absolute $\eta>0$, as required.

## References

[1] T. F. Bloom, Erdős Problem 1094, accessed 18 December 2026.

[2] P. Erdős, C. B. Lacampagne and J. L. Selfridge, Prime factors of binomial coefficients and related problems, Acta Arith. 49 (1988), 507–523.

[3] N. H. Katz and T. Tao, A new bound on partial sum-sets and difference-sets, and applications to the Kakeya conjecture, arXiv:math/9906097v3, Sections 2 and 3.

[4] T. Tao, Sum-difference exponents for boundedly many slopes, and rational complexity, arXiv:2511.15135v1, Theorem 1.3.
