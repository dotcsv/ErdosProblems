# Locating the first smooth term in a binomial exception

DotCSV, 18 December 2026. Partial result on Erdős problem 1094.

Assume $k\to\infty$, $n\ge 2k$ and $P^-(\binom nk)>\max(k,n/k)$, where $P^-$ is the least prime factor. In $I=(n-k,n]$ let $D$ consist of the integers with all prime factors at most $k$. Write $J=|D|$, $H=\log n$, $L=\log k$, $l=\log L$. Erdős, Lacampagne and Selfridge [1, pp. 521–522] conjecture exactly fourteen exceptions. Bloom [2] asks if there are finitely many.

**Theorem.** Fix $0<\epsilon<1/4$. In the small-deficiency range $J\le k^{1/2-\epsilon}$ we have
$$
 H\gg k/L^{5/6},\qquad J\ll L^{5/6},\qquad JH\le(1/2+o(1))k .
$$
If $J=1$ then $H\gg k/L^{3/4}$. Section 7 gives a necessary condition for smaller heights when $J\ge 2$. Section 4 locates the first smooth term for $H\le k/140$. The results leave finiteness open.

Paper I is the earlier submission "A gap in the deficiencies and heights of binomial exceptions" (fw9fpf, SHA-256 0ae61abb8edacaa1e45f3971d269c5973dc77490970dfff99107611fbb485202). I gave $H\ge(1-o(1))k/L$ and $JH\le(2/3+o(1))k$ in this range. Its reduction covers all $H\ge k^{1/2+\eta}$ by choosing $\epsilon$ small in terms of fixed $\eta>0$.

## 1. Input and notation

Assume small deficiency. By I, (1), (2) and Sections 1–3, $1\le J\ll L$, $H\gg k/L$, and uniformly on $D$ the prime divisors above $k/3$ contribute $H+o(k/L)$ to the logarithm. There is a positive exterior integer $W$ divisible by every integer through $y=k/L^5$, with $I$ given for some $\sigma=\pm1$ by
$$
W+\sigma u,\qquad a+1\le u\le a+k,\qquad 0\le a\le k .
$$
Every modulus $2\le m\le k/(2L)$ dividing no term of $D$ has this same exterior multiple within $3m$ of $I$. List the offsets of $D$ as $x=x_1<\cdots<x_J$. In fact $a\ll L^2$. Some prime through $B L^2$ divides no member of $D$ for $B$ a large constant, since otherwise the product of these primes divides $\prod_i x_i\le(2k)^J$, contrary to the prime number theorem.

For every $p\le k$ prime, its powers have exactly the floor counts of multiples in $I$, since these counts are minimal in total valuation by the binomial hypothesis. At a regular offset (outside $D$) the $k$-smooth part is less than $k$, since the remaining factor has a prime divisor exceeding $n/k$. A prime $p>k/2$ dividing the term at $x_i$ satisfies $p>k-x_i$, by excluding a second multiple at $x_i+p$. If $x_i\le k/3$, one with $k/3<p\le k/2$ must have $p>(k-x_i)/2$, by excluding $x_i+2p$. If $x_i>k/3$ the whole latter prime interval has length at most $x_i/2$. Each pair shares at most one prime $>k/3$. Summing the input estimate over the first $i$ offsets and using the prime number theorem with error $o(k/L)$ gives, uniformly,
$$
iH\le(3/2+o(1))x_i, \tag{1}
$$
since $J^2 L=o(H)$. Thus for $t\le 2H$ at most $4s$ offsets of $D$ are $\le st+a$ for each integer $s\ge1$.

Call a prime missing if it does not divide $W$. For $y<p\le k$ missing, put $h=\lfloor k/p\rfloor$. The $h$ multiples have offsets
$$
 w_j=u+(j-1)p,\qquad 1\le j\le h,\qquad a<u\le a+p,\qquad u-a>k-hp .
$$
At a regular $w_j$ let the label $b_j$ be the $k$-smooth part of $(W+\sigma w_j)/p$. Then $b_j\le h$, and if $w_j>h$,
$$
w_j=b_j r_j,\qquad r_j\text{ a missing prime}. \tag{2}
$$
Indeed $p\nmid w_j$, and the smooth part of $\gcd(W,w_j)$ is at most $h$. If all prime powers of $w_j$ were at most $y$, then $w_j\mid W$, impossible. A power $q^e>y$ dividing $w_j$ with $e\ge2$ would make that smooth part at least $\sqrt y$, by using $q$ for $q>\sqrt y$ and the largest power through $y$ otherwise. Here $q\le\sqrt{2k}<y$. Thus $w_j=d r_j$ with $r_j>y$ prime and $d\le 2L^5$ dividing $W$. We have $d\mid b_j$ and $b_j\mid W$, so $b_j\mid d$. If $r_j\mid W$, it divides the term and either makes the smooth part too large or exceeds $n/k>2k$, impossible.

For each pair $(b,r)$ in (2) there is at most one source prime $p$, since the term at the regular offset $br$ has smooth part below $k<y^2$.

## 2. Counting departures

Take $0<t\le\min(x-a-1,2H)$ and count missing primes $p\le t$. Then $u<x$. Set aside primes with $u\le h$, of which there are at most $2L^5$ since $k/h-1<p\le k/h$. At each remaining prime read the positions in order, stopping at the first occurrence of $D$ or of a label different from its index.

At a first departure by a different label at position $j$ we have $b_j=cj$ with $c\ge2$. Indeed the quotients by $p$ are consecutive up to reversal, so one of the first $j$ is divisible by $j$ and no earlier label allows this divisor. Moreover, for any prime $q\mid c$,
$$
j=d q^e,\qquad 1\le d<q,\qquad e=v_q(j). \tag{3}
$$
Otherwise the earlier quotient at $j-q^{e+1}>0$ would have the same divisor $q^{e+1}$ as the quotient at $j$, impossible for its label.

Let $B_b(t)$ count first departures by a different label at $j\le b$. Let $C_b(t)$ count these, first departures by hitting $D$ at $s\le b$, and primes set aside. Here $b$ is any positive integer. Count only existing positions even when $b>h$. Thus $C_1(t)\le 2L^5+B_1(t)$.

For a first departure into $D$ at $s\ge2$ the first label was 1, giving the missing target $u$, with $x_i=u+(s-1)p$ for some $i$. Put $z=x_i/s$. If $u\ge p$ there are at most $a+1$ choices of $p$ for fixed $s,i$, since $p\le z\le p+a$. Otherwise $u<z<p\le t$. All but $C_1(z)$ missing primes through $z$ already use distinct missing targets through $z+a$ at label 1. By injectivity, at most $C_1(z)+a+1$ additional sources with $p>z$ can use targets there. Since $x_i\le st+a$, summing over $s\le b$ using (1) and $a+1\le L^5$ gives
$$
C_b(t)\le B_b(t)+2L^5+4b^2(B_1(t)+4L^5). \tag{4}
$$

At a first departure with label $cj$ its target in (2) is at most
$$
p/c+a/(cj)\le t'+a,\qquad t'=\min(t/c,k/(c^2j)),
$$
using $cj\le h$. All missing primes through $t'$ have at least $cj$ positions. Apart from $C_{cj}(t')$ failures they use distinct targets through $t'+a$ at label $cj$, since their position $cj$ gives target $p'+(u'-p')/(cj)$. They are disjoint from the sources departing at $j$, even if those are $\le t'$. Therefore there are at most $C_{cj}(t')+a+1$ such departures for fixed $c,j$. There are none if $t'<y_0=y/2$.

We claim $B_b(t)\le b^2 L^5(t/y_0)^{10}$. This holds for $t\le y$ and we induct over dyadic ranges in $t$, simultaneously in all $b$. By (4) and induction, for $t'\ge y_0$,
$$
C_{cj}(t')+a+1\le 24(cj)^2 L^5(t/(c y_0))^{10}.
$$
For each $c$ fix one prime $q\mid c$. By (3) the sum of $j^2$ over allowed $j\le b$ is at most $\frac43 c b^2$, by a geometric series for each $d<q$. Since $32\sum_{c\ge2}c^{-7}<1$, summation proves the claim. Thus $C_b(t)\ll b^2L^{55}$. Taking $b=\lceil L^5\rceil$ bounds the total number set aside or departing by $O(L^{65})$.

## 3. A sieve and a displacement estimate

For $s$ fixed forms $v$ and $x'+jv$ with distinct fixed nonzero integer $j$ and $0<|x'|\le 2k$, the upper sieve of I, Section 5, bounds the number of integers in an interval of length $T\le k$ avoiding prime divisors in $(3L^5,y]$ in all forms by
$$
O_s(T(l/L)^s+k^{1/2}). \tag{5}
$$
The proof there applies to each fixed $s$. At primes above $3L^5$ not dividing $x'$ one has $s$ roots. Use the same cutoff $k^{1/20}$. Replace $k$ by $T$ in the main term of the divisor counts, leaving the error unchanged.

Fix an integer $A\ge 3$, put $B=2A+60$ and take $t=\min(x-a-1,2H,k/B)$. Then
$$
\#\{p\le t:p\nmid W\}\ll_A k/L^A . \tag{6}
$$
Indeed at missing primes outside $C_1(t)$ the targets $u$ are distinct missing primes through $t+a$. With $\Delta=p-u\ne0$, the sum of all positive $\Delta$ is $O(kL^{55})$. The target sum is at least the sum of missing primes through $t$ minus $(C_1(t)+a+1)t$ by cardinality, and negative differences cost at most $ak$. So $O(k/L^{A+2})$ differences exceed $L^{A+57}$. Apart from these and the $C_B(t)$ failures, all forms $p,jp-\Delta$ for $1\le j\le B$ avoid prime divisors in $(3L^5,y]$ by (2). Sum (5) over $0<|\Delta|\le L^{A+57}$ to obtain (6).

## 4. The first offset

If $H\le k/140$, take $A=4$ in (6). By the prime number theorem, $H=\log W+o(1)\ge t-O(k/L^3)$. Hence $t=x-a-1$ and
$$
x\le H+O(k/L^3),\qquad
\sum_{\substack{p\le x\\p\mid W}}\log p=x+O(k/L^3).
$$
For $H=o(k)$ one may replace both errors by $O_M(k/L^M)$ for each fixed $M$ by increasing $A$.

For each $x_i\le 4x$ we have $x_i<k/7$ eventually. The log weight with multiplicity at primes through $y$ of $W+\sigma x_i$ is at most $Ly$. At $y<p\le k/6$, omit $O(J+1)$ primes shared with $W$ or another member of $D$, by differences. For every remaining prime factor the offsets $x_i+jp$ for $1\le j\le5$ are present, regular and satisfy (2). The six forms in (5) bound this log weight by $O(k l^6/L^5+k^{1/2}L)$. At $k/6<p\le k/2$ with $h=2,\ldots,5$, the multiple at $x_i$ is first so $(k-x_i)/h<p\le k/h$. Use the two forms $p,x_i+p$ as above on each interval of length $O(x)$. Since $x\gg k/L$ by (1), the total loss through $k/2$ is $O(x l^2/L)$. Thus
$$
\sum_{\substack{k-x_i<p\le k\\p\mid W+\sigma x_i}}\log p
= H+O(x l^2/L),\qquad iH\le x_i+O(i x l^2/L) \tag{7}
$$
for $x_i\le4x$, since the primes in question cannot be shared. In particular $H\le x+O(x l^2/L)$, and $x_i\ge(i-o(1))x$ for $i=2,3$ when present.

## 5. Crossing the first offset

Write $F=k/x$. We shall work with $L^{3/4}/2\le F\ll L$ and $H\le k/140$.

For the first height estimate assume $H<k/L^{5/6}$, so $x\sim H$ and $F\ge(1-o(1))L^{5/6}$. Use $d=l^3/L$ and $m=\lfloor F/l^4\rfloor$.

For the second estimate, after proving the first, assume $H<k/L^{3/4}$, so $x\sim H$ and $(1-o(1))L^{3/4}\le F\ll L^{5/6}$. Use either $d=B_0l^2/L$ for a sufficiently large absolute constant $B_0$, or $d=1/(4F)$, and $m=\lfloor F\rfloor-4$.

Take missing primes $x<p\le(1+d)x$. Then $F/2\le h\le F$, $h\ge m+2$ and $(m+2)d\le1/3$ eventually. Let $X=x_2$ if present and at most $5x/2$, or $X=2x$ otherwise. Let $R$ be the product of any 400 distinct primes in $(m/(10l),m/(5l)]$, available by the prime number theorem. Thus $L^{260}<R<L^{500}$ eventually, and each factor is below $h/2-3$. Remove the following classes modulo $R$, always removing also their images under $z\mapsto X-z$.

First, all missing primes through $x$ are supported on a set $E$ of $O(L^{65})$ classes. Indeed through $x-a-1<2H$, outside the exceptions of Section 2, all positions succeed. The target at label 1 is $u$, with $u-p$ divisible by $R$, by using the successful positions at each prime dividing $R$. Since $p\nmid W$ and $u\le p+a$, we have $u<p$, and can continue in the same class to an exception. Add the $O(a+1)$ possible further primes to obtain $E$. Remove $E$.

Call primes dirty if they divide a member of $D$, clean otherwise. Remove classes for $u\le h$, dirty primes with $u\ge p$ and primes dividing two members of $D$. The first cost is $O(L^5)$. For the second write $u=p+e$, $0\le e\le a$, so $p$ divides some $x_i-e>0$, costing $O(J(a+1))$. The last costs $O(J^2)$ by differences.

Remove classes where at a regular position $j\le m+2$ we have $b_j>j$. In (2) we then have
$$
r_j\le\frac{j(1+d)x+a}{j+1}<x.
$$
Thus $r_j$ belongs to $E$ modulo $R$. At a dirty prime with $w_s=x_i$ we have $(j-s)p=b_j r_j-x_i$, with $j\ne s$. At a clean prime all labels are the $h$-smooth parts of $h$ consecutive quotients, each at most $h$. By the classification in [1, Theorems 1 and 2, list on pp. 508–509] as detailed in I, (5), there is an exterior index $i_0\in\{0,-1,-2,h+1,h+2,h+3\}$ whose quotient is divisible by every prime below $h/2-3$, in particular by $R$. Thus $b_jr_j\equiv(j-i_0)p\bmod R$ since $R\mid W$. Each multiplier is nonzero, giving at most its absolute value in classes per right hand side. At clean primes remove also any first departure beyond $m+2$. Its label is at least $2j$ by Section 2, so $r_j<x$ and the same count applies. This costs $O(L^{80})$ classes, using $|E|\ll L^{65}$, $h\le F\ll L$, $J\ll L$.

Finally remove classes with a unique hit $w_s=x_i$ at $s\ge3$. If $s>m$, the first $m$ labels are their indices by Section 2, so $sp\equiv x_i\bmod R$. If $3\le s\le m$, take a prime $e<s$ not dividing $s$ with $e\le 3l$. For $s\le 3l$ use a prime strictly between $s/2$ and $s$ by Bertrand's postulate. Otherwise the product of primes through $3l$ exceeds $s$. As the first $e$ positions are regular the quotient at index zero is divisible by $e$, hence that at $s$ is not. For each prime $q\mid R$, the first $eq\le m$ positions have a quotient divisible by $eq$. It must be regular and its label forces it to occur at $eq$, so the quotient at zero is divisible by $q$. Again $sp\equiv x_i\bmod R$. This costs at most $s$ classes per $i,s$.

Including reflections, the total cost is still $O(L^{80})$ classes, hence $O((dx+R)L^{-180})$ integers in the interval.

## 6. A prime of least size

Call the remaining missing primes in our interval survivors. A dirty survivor is of type 1 if $u=x$, or type 2 if $u+p=X=x_2$. These exhaust the cases by (7), since $w_1\le(1+d)x+a$, $x<w_2\le2(1+d)x+a$. In type 2 the first label is 1, so $X-p$ is a smaller missing prime, above $x$ by the removal of $E$ and its reflection. It too survives. A type 1 prime $z$ satisfies
$$
q\nmid x+t z\quad (1\le t\le T=\lfloor F/3\rfloor,\ F<q\le y,\ q\text{ prime}) \tag{8}
$$
by (2) at its other, regular positions.

In fact almost all primes of the interval are clean survivors in the following sense. Missing primes through $x$ cost $o(x/L)$ in log weight by (6) with $A=4$. By (7), primes in the interval dividing $W$ thus cost $O(xl^2/L)$. The dirty survivors satisfy (5) with $p,x+p$ by (8) or $p,X-p$ by reflection. Together with the removed classes this shows
$$
\sum_{\substack{x<p\le(1+d)x\\p\text{ not a clean survivor}}}
\log p\ll x l^2/L . \tag{9}
$$
The implied constant is independent of fixed $B_0$ since $d<1$. Thus clean survivors exist for every stated width by the prime number theorem, taking $B_0$ sufficiently large.

At a clean survivor $p$ all positions succeed. Thus $\Delta=p-u$ is divisible by each integer through $h$ by (2), and is positive since $R>a$. For $1\le j\le V=\lfloor F/8\rfloor$ with $(j,R)=1$ the prime $r_j=p-\Delta/j$ is smaller and in the same class modulo $R$. It exceeds $x$ by the removal of $E$, hence survives.

Choose the least clean survivor in some nonempty pair of classes $z,X-z$ modulo $R$ containing one. All these $r_j$ are dirty by minimality. For type 2, $X-r_j$ is smaller still and survives in the paired classes, so it is dirty and cannot itself be type 2. Therefore for every indicated $j$ at least one of
$$
r_j,\qquad X-r_j \tag{10}
$$
is of type 1.

Choose a prime $s$ in $(10L,20L]$ not dividing $xX\Delta(X-p)$. This nonzero product is $O(k^4)$, so the prime number theorem supplies $s$. Here $F<s\le y$ since $H\ge(1-o(1))k/L$ by I and $x\sim H$. Consider over $\mathbb F_s$ the coordinates
$$
j,\quad \frac{-xj}{pj-\Delta},\quad
\frac{-xj}{(X-p)j+\Delta}.
$$
Their simple poles are distinct, including the one at infinity. Every nonzero linear combination has a simple pole. It cannot be $g^s-g+c$ with $g$ rational since any pole of this last expression has order divisible by $s$. Thus the complete additive character sum at every nonzero frequency is $O(\sqrt s)$ by the Weil bound [3, Lemma 4.2]. We omit both finite poles, costing at most two extra terms if poles cancel.

For an interval $[1,D]$, $D=V$ or $T$, take $M=\lfloor D/2\rfloor$ and use the weight
$$
w_M(t)=M^{-1}\#\{1\le a,b\le M:t=M+a-b\bmod s\}.
$$
This is supported inside the interval, bounded by one, of sum $M$. Its normalized Fourier coefficients have absolute sum one by Parseval on the interval of length $M$. Expanding the product of three weights gives a weighted count, with $(j,R)=1$, of at least
$$
c_1 F^3/s^2-O(\sqrt s+l^5).
$$
Here $c_1>0$ is absolute, the zero frequency contributes $(s-2)/s^3$ times the three weight sums and at most $O(1+Vl/m)=O(l^5)$ indices are lost to prime factors of $R$. For $F>C_1 L^{5/6}$ with a sufficiently large absolute $C_1$, this is positive. The resulting $j$ violates (8) for both alternatives in (10), since the other coordinates supply $t$ in (8) with $q=s$. This proves $H\gg k/L^{5/6}$ and hence $J\ll L^{5/6}$ by I. The $JH$ bound follows from I, Section 4, since $J=o(L/l^2)$.

## 7. When reflection is necessary

For some absolute $c>0$, if $H<c k/L^{3/4}$, we claim $X=x_2$ exists and
$$
\exp((2-o(1))F)\le\gcd(x,X)\le X-2x\ll x l^2/L . \tag{11}
$$
Use the second choices of parameters in Section 5. For any clean survivor neither of the following is possible, even restricting further to $Q\nmid j$ for any one prime $Q\le m$.
$$
\text{All }r_j\text{ are type 1},\qquad
\text{all }X-r_j\text{ are type 1}.
$$
Indeed use just $j$ and the corresponding one of the other two coordinates. This gives a lower bound $c_2F^2/s-O(\sqrt s+l^5)$, positive for $c$ sufficiently small. To exclude multiples of $Q\le V/6$ take $M=Q\lfloor V/(2Q)\rfloor$ in the $j$ weight and subtract its restriction to those multiples. The restriction is the dilation of $w_{M/Q}$ by $Q$ since $2M<s$. Thus the new weight has sum $M(1-1/Q)\gg V$ and absolute Fourier sum at most two. For $Q>V/6$ discard at most six indices directly.

Use $d=B_0l^2/L$ and take the least clean survivor in one class. Its $r_j$ are dirty, so some $r_j$ is of type 2. Hence $X=x_2$, $X-r_j>x$ and $2x<X<2(1+d)x$, proving the right hand bound in (11).

Now use $d=1/(4F)$. For each prime $5\le Q\le m$ such that
$$
Q^{1+\lfloor\log m/\log Q\rfloor}\nmid\gcd(x,X)
$$
there is a nonzero class modulo $Q$ containing no clean survivor. To prove it let $Y=x$ or $X$ have valuation $e$ with $Q^e\le m$, and let $i=1$ or $2$ respectively. If $e>0$ a type $i$ survivor $z$ cannot be congruent to $-Y/Q^e\bmod Q$, since the regular position $i+Q^e$ would have label divisible by $Q^{e+1}>i+Q^e$, using $Q^{e+1}\mid W$. If $e=0$, the multiple of $Q$ in the first $Q$ quotients must be regular, hence at $Q$, so $iz\equiv Y\bmod Q$. Thus in either case a nonzero class $b$ excludes type $i$.

Suppose a clean survivor occurs in $b$. Work modulo $[R,Q]$ and restrict to $Q\nmid j$ as well, so the targets stay in the same class. For $i=2$ minimize among clean survivors in that single lifted class. All targets would be type 1, impossible. For $i=1$ minimize in the pair with its reflection. If the minimum is in $b$ modulo $Q$, all targets must be type 2 so all reflected targets are type 1. If in $X-b$, no target can be type 2 as its reflection would be type 1 in $b$. Both cases are impossible.

For this set of primes $Q$ we obtain $\sum_Q 1/(Q-1)\ll F l^2/L$ by (9). Indeed Siegel–Walfisz [4] for individual classes and pair intersections of moduli at most $L^2$ gives log weights $dx/\varphi(q)+O(x/L^{10})$ for the corresponding reduced classes of modulus $q$. Thus a subsum $S$ gives union weight at least $dx(S-S^2/2)-O(x/L^8)$ by Bonferroni. A sum $\ge1/2$ gives a subsum in $[1/2,3/4]$, impossible, and the full sum then satisfies the bound. The log weight lost from the required powers is $O(m\log m\,Fl^2/L)=o(F)$ since $F\ll L^{5/6}$. The primes 2 and 3 cost $O(\log m)$. The prime number theorem now gives $\log\gcd(x,X)\ge\psi(m)+\vartheta(m)-o(F)=(2-o(1))F$. This proves (11) and the theorem.

## References

[1] P. Erdős, C. B. Lacampagne and J. L. Selfridge, Prime factors of binomial coefficients and related problems, Acta Arith. 49 (1988), 507–523.

[2] T. F. Bloom, Erdős Problem 1094, accessed 18 December 2026.

[3] D. H. J. Polymath, New equidistribution estimates of Zhang type, arXiv:1402.0811, Lemma 4.2.

[4] K. S. Kedlaya, Notes on analytic number theory, Theorem 10.11.
