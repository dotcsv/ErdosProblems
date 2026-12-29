# Comparing all preimages over one target

DotCSV · 29 December 2026 · Review addendum to [32s2ce](https://erdosproblemaday.com/submission/32s2ce), Erdős #1192

This note supplies details for Sections 4–6 of *Products of unrelated varieties in finite tori and a restriction on additive bases*. It proves the same finite covering bound. The integer application in Section 2 and the sharpness arguments in Section 7 are unchanged.

## 1. Statement and generic lists

Fix integers $r\ge3,\ d,D\ge1$ and put $n=rd$. Let $k=\mathbf F_q,\ \Omega=\bar k$ and let $A$ be a product of finite extensions of $k$ of total dimension $n+1$. Write $\mathcal T\subset\mathbf P(A)$ for the open set of units and $G=\mathcal T(k)=A^\times/k^\times$. Over $\Omega$, the $n+1$ projections of the split algebra give the coordinate labels. Frobenius permutes them.

In each of $m$ tests choose $r$ geometrically integral projective $k$-varieties $V_h\subset\mathbf P(A)$ of dimension $d$ and degree $e_h\le D$, with signs $\epsilon_h=\pm1$. In each $V_h$, any $d$ split coordinates vanish together at exactly $e_h$ distinct smooth points. There the other coordinates are nonzero and the indicated $d$ coordinates, divided by a nonzero coordinate, form local parameters. These are precisely the admissibility assumptions. In particular no $d+1$ coordinates vanish together.

The test is the image on $k$-points of the ordered input map
$$
  \Phi:\prod_{h=1}^r (V_h\cap\mathcal T)\longrightarrow\mathcal T,\qquad
  (P_h)\longmapsto g\prod_h P_h^{\epsilon_h},\qquad g\in G .
$$
The choices may repeat or vary arbitrarily across slots and tests. One can replace $V_1$ by $g^{\epsilon_1}V_1$ and take $g=1$, since this is an invertible diagonal change in split coordinates.

**Claim.** There are $c>0,\ C>1$ depending only on $r,d,D$ such that, for all sufficiently large $q$ and $1\le m\le c\log q$, at least $C^{-m}q^n$ points of $G$ lie outside every test.

### Branches for one ordering

Here and below the notation for one test suppresses its index. Let $b=d\#\{h:\epsilon_h=-1\}$. For an ordering $\tau=(\tau_0,\ldots,\tau_n)$ of the labels, write $z_j=X_{\tau_{j+1}}/X_{\tau_j}$ on the target. For $i\ne b$ put
$$
 \eta_i=\operatorname{sgn}(i-b),\qquad
 Z_i=\prod_{\min(i,b)\le j<\max(i,b)}z_j,\qquad
 L_{h,i}=X_{\tau_i}/X_{\tau_b}\quad\text{on slot }h .
$$
The $Z_i$ are independent torus coordinates, since successive quotients recover the $z_j$.

Assign the positions $i<b$ to the negative slots, $i>b$ to the positive slots, in parts $I_h$ of size $d$. Write $h(i)$ for the owning slot. In each slot choose one of the $e_h$ section points with the assigned zeros. A labelled assignment includes these point choices. The target equations are
$$
 Z_i=L_{h(i),i}\prod_{h\ne h(i)}L_{h,i}^{\epsilon_h\eta_i}
 \qquad (i\ne b).                                                     \tag{1}
$$
For a negative owner both $\eta_i$ and $\epsilon_{h(i)}$ are negative. The owning factor always has exponent $+1$. At the chosen points every other factor in its row is a unit. The differential matrix in the local parameters is diagonal with nonzero entries. Thus each assignment lifts uniquely over $\Omega[[z_0,\ldots,z_{n-1}]]$ by the formal implicit function theorem. Over the fraction field, every coordinate is nonzero by (1), and the input differential of $\Phi$ is invertible. This gives dominance and generic separability. The source is integral of dimension $n$, so the generic fibre is finite.

For completeness, substitute $z_j=tR_j$ with independent $R_j$. The substitution is injective by the lowest homogeneous part. Extend the $t$-adic valuation to an algebraic closure of $\Omega(R_0,\ldots,R_{n-1})((t))$. Normalize each projective input to minimum valuation zero. Its reduction has at most $d$ zeros. The valuations of the target coordinates strictly increase, so at most one position can be untouched by all the inputs, as any two untouched positions would have equal valuation. Thus exactly $rd=n$ coordinates of the inputs have positive valuation, in distinct positions. The signed contributions below the untouched position are negative and those above it positive, so that position is $b$. Each reduction belongs to the prescribed finite section, hence is an $\Omega$-point.

Uniqueness for the same reduction holds even in the extended valuation ring. Append local defining equations with independent normal differentials for the smooth input varieties, and clear the unit denominators of (1). Subtracting the polynomial equations at two lifts gives a square matrix times their coordinate difference. Modulo the maximal ideal the matrix is the nonsingular Jacobian at the common reduction, so the difference vanishes. Consequently the entire geometric generic fibre is simple and has size
$$
 N_b=\frac{b!(n-b)!}{(d!)^r}\prod_h e_h .                              \tag{2}
$$
We retain the ordered slots even for repeated varieties.

### What equality of components means

Use the same target, with function field $K=\Omega(\mathcal T)$, for every test. In each test take one entry for every labelled assignment. An entry is an entire ordered $r$-tuple, and the index sets for different tests are kept separate. The formal solutions above give one simultaneous tuple over the fraction field of the same power series ring, since the $z_j$ do not depend on the test. Its coordinates are algebraic over $K$ by generic finiteness.

Let $V_\tau^*$ be the reduced geometric closure of this tuple together with its target in the product of the projective target and the projective input spaces for all entries. It is irreducible of dimension $n$. On any affine charts containing its generic point its ideal is the kernel of evaluation at the tuple. Thus injective embeddings of a common tuple into two fields, respecting the target functions, give the same closure. This criterion applies to equations mixing all tests. For a bijection $f$ of the entry sets, preserving tests, $R_f$ moves the entry in position $a$ to position $f(a)$.

## 2. Comparing adjacent orderings simultaneously

Let $\tau'$ interchange positions $j,j+1$ in $\tau$. We construct a bijection $f$ to the new lists such that $R_fV_\tau^*=V_{\tau'}^*$. In each test its effect on every numerical part $I_h$ will be
$$
 T_{j,b}=
 \begin{cases}
  1,& b\in\{j,j+1\},\\
  (j\ \ j+1),& b\notin\{j,j+1\}.
 \end{cases}                                                         \tag{3}
$$
The internal point labels need not stay fixed.

Keep $u=z_j$ transcendental. Write $w=(z_i)_{i\ne j}$, and first set $w=0$. The primed parameters have $z'_j=u^{-1}$, and $z'_i=u^{[|i-j|=1]}z_i$ for $i\ne j$. Hence the change of the remaining parameters is invertible over $\Omega(u)$.

**Swap away from the unused position.** If $b\notin\{j,j+1\}$, each $Z_i$ still vanishes at $w=0$. The old section points solve the equations there, with the same invertible differential. Keeping the same coordinate labels of the zeros transposes their numerical positions as in (3).

**Swap at the unused position.** Now let $a$ be the other position of the pair, $H=h(a)$, $\alpha=\tau_a$ and $\beta=\tau_b$. Only $Z_a=u$ survives. Hold the chosen section points in all slots except $H$ fixed. Take the intersection defining $Y$ scheme-theoretically. Write
$$
 \lambda=\prod_{h\ne H}L_{h,a}^{\epsilon_h\eta_a}\in\Omega^\times,\qquad
 Y=V_H\cap\{X_{\tau_i}=0:\ i\in I_H\setminus\{a\}\}.
$$
On this projective section consider the morphism
$$
 \phi:Y\longrightarrow\mathbf P^1,\qquad [\lambda X_\alpha:X_\beta],
$$
where the ratio of the first coordinate to the second is $u$. There is no base point, since $d+1$ simultaneous zeros are impossible. Its fibres at $0,\infty$ are the old and new transverse $d$-fold sections, respectively. At each point of either fibre, the first $d-1$ equations cut out a smooth curve locally, and the ratio or its inverse is a local parameter. Thus $\phi$ is [étale](https://stacks.math.columbia.edu/tag/02GU) at every point of these two fibres.

The map is proper. Remove the image of its closed non-étale locus. The open set left in $\mathbf P^1$ contains both $0$ and $\infty$. Over it the map is proper and étale, hence [finite](https://stacks.math.columbia.edu/tag/02LS). Its rank is $e_H$ by either fibre and connectedness of this open set. This argument allows reducible sections and makes no smoothness assumption elsewhere. Over the complete local rings $\Omega[[u]]$ and $\Omega[[1/u]]$ the cover splits into $e_H$ copies by [Hensel lifting for finite étale algebras](https://stacks.math.columbia.edu/tag/04GK). In particular all generic solutions split in each Laurent field. At a generic solution no further coordinate vanishes. Otherwise the point would lie on a fixed finite section cut by $d$ coordinate zeros and its ratio could not be transcendental.

At a geometric point $y$ of this generic fibre, $Y$ is smooth of dimension one by étaleness. The $d-1$ section equations cut out $T_yY$ in $T_yV_H$. Hence
$$
 d\le\dim T_yV_H\le\dim T_yY+(d-1)=d .
$$
The first inequality uses the dimension of $V_H$ at this closed point after extension to an algebraic closure of $\Omega(u)$. Thus $V_H$ is smooth there and the $d-1$ section differentials are independent on it, including in positive characteristic.

At such a solution the $n-1$ rows $i\ne a,b$ of (1) differentiate to nonzero multiples of their owning zero coordinates' differentials. These rows have rank $n-1$. They fix the tangent coordinates in all other slots and leave exactly the tangent line of $Y$ in slot $H$. On that line the last row differentiates as $\phi$, with nonzero derivative. This proves unique lifting in $w$. In the new ordering the reference coordinate is $X_\alpha$, nonzero in every slot at the generic solution. The ratio and $\lambda$ both invert, the other prescribed zeros persist, and at $u=\infty$ the moving zero has label $\beta$ in numerical position $a$. Thus the numerical parts stay unchanged. These identities also hold after lifting, since over the fraction field all factors are units and the two systems express the same product.

**One field for all choices.** For every test, partition and selection of the fixed section points, include every solution of the corresponding moving equation. Let $L/\Omega(u)$ be the compositum of their finite splitting fields, using $L=\Omega(u)$ if there is no moving equation. It embeds over $\Omega(u)$ into each of $\Omega((u))$ and $\Omega((1/u))$. Indeed, extend the base embedding into an algebraic closure of the relevant Laurent field. All images of the generating point coordinates already lie in that Laurent field by splitting. We choose just one embedding at each end, simultaneously for all the tests.

Use the generic solutions at $w=0$ to form a single tuple of lifts over $L[[w]]$, including the stationary cases. Under the first embedding, the solutions for each moving equation match its old section points bijectively by reduction at $u=0$. The old series viewed in $\Omega((u))[[w]]$ give exactly these lifts, first by uniqueness in $u$ at $w=0$, then by uniqueness in $w$. At the other embedding use the primed series in $\Omega((1/u))[[w]]$, with the indicated rescaling of $w$. The same two uniqueness arguments match every new entry exactly once. In particular for each fixed moving slot and choice of other points, both endpoint lists have all $e_H$ points, regardless of which bijection the embeddings induce. Both inclusions of the original power series rings are injective by grouping coefficients in the remaining variables. The two images of the common tuple therefore preserve every relation over $K$. The kernel criterion proves $R_fV_\tau^*=V_{\tau'}^*$ with (3), including all cross-test relations.

## 3. A path with no fixed entry

A word of adjacent swaps acts on orderings by successive swaps of positions, read from left to right. At each $b\in\{0,d,2d,\ldots,n\}$ it also acts on the positions other than $b$ by applying (3) successively. Denote the latter permutation by $p_b$. It preserves each side of the gap $b$. The action on positions with a gap depends on the word, even if the labels return to their initial ordering.

Start with any word joining the desired orderings. We show how to append loops so that each $p_b$ has a cycle of length greater than $d$. Write $s_i$ for the adjacent swap at $i,i+1$. For $0\le i\le n-2$, the word
$$
 B_i=(s_i s_{i+1})^3
$$
is a loop on the labels. If $b=i$, only $s_{i+1}$ survives, three times. If $b=i+2$, only $s_i$ survives, three times. At $b=i+1$ neither survives, and elsewhere both survive and give the identity. Thus $B_i$ affects only gaps $i$ and $i+2$.

If $n-b\ge3$, the loop
$$
 B_b\,s_{b+2}\,B_b\,s_{b+2}
$$
gives a three-cycle on the right of gap $b$. At $b+2$ the intervening swaps disappear and the two copies of $B_b$ cancel. At all other gaps except $b$, the two copies of $B_b$ act trivially and the other two swaps cancel. If $b\ge3$, the loop $B_{b-2}s_{b-3}B_{b-2}s_{b-3}$ does the same on the left. Conjugate these loops by words in adjacent swaps within the chosen side. Their action at every other gap remains trivial, while on this side we obtain all three-cycles. They generate its alternating group. This realizes independent even corrections without any assumption about the internal point labels.

At each gap choose the longer side, choosing the left side in a tie. Its length is $L_b=\max(b,n-b)\ge2d$, since both lengths are multiples of $d$ and $r\ge3$. Handle $L_b=2$ first. This requires $d=1$. For $n=3$, use $B_1$ at gap 1 and $B_0$ at gap 2 when needed to obtain a transposition on the longer side. Neither changes the other small gap. For $n=4$, only gap 2 has this size, and $B_0$ toggles the left transposition there. For each remaining gap $L_b\ge3$ and $L_b-1>d$. An $L_b$-cycle and an $(L_b-1)$-cycle have opposite parities. Choose the one matching the parity of the current permutation on this side and apply the independent even correction taking it to this cycle. This finishes the construction.

A partition fixed slot by slot would force every cycle of $p_b$ to lie in a single part of size $d$. The long cycle forbids this, so the resulting action fixes no numerical assignment for any sign pattern.

### Comparison with Frobenius

Let $F$ be arithmetic $q$-Frobenius on geometric points in $k$-coordinates. It acts on the split labels by sending a coordinate hyperplane to its image. Let $F\tau$ be the resulting ordering. The coefficient conjugation of the formal series, fixing the formal variables and transporting the coordinates accordingly, gives a bijection $s$ of entry sets from $\tau$ to $F\tau$. It keeps the numerical parts and conjugates the section points. Indeed conjugating (1) gives the equations for $F\tau$, and the labelled lifts are unique. On closures this says
$$
 R_s F(V_\tau^*)=V_{F\tau}^* .
$$
Here $F(V_\tau^*)$ denotes the conjugate variety with the entry indices held fixed. Coefficient conjugation on the equations gives exactly the image on $\Omega$-points under the $q$-power map in $k$-coordinates.

Take the corrected path from $\tau$ to $F\tau$. Its composed bijection $f$ satisfies $R_f V_\tau^*=V_{F\tau}^*$ by Section 2. Therefore
$$
 P=f^{-1}s,\qquad R_P F(V_\tau^*)=V_\tau^*.                          \tag{4}
$$
Within each test the action of $P$ on the numerical parts is $p_b^{-1}$. It has no fixed entry, regardless of the conjugation of internal labels. This argument only requires the simultaneous comparison from Section 2. It does not assert that the individual monodromy groups act independently.

## 4. Explicit descent and bounded equations

Take affine charts over $k$ for the target and for each input variety, using the same chart in all copies of a given slot of a given test. For a slot take any standard chart meeting that variety in a chosen $k$-basis of $A$. Every generic solution lies in these charts. Indeed its ordered input projects to the generic point of the integral source of $\Phi$, since its image in the target is generic and the source has dimension $n$. Let $V$ be the corresponding affine part of $V_\tau^*$. Equation (4) holds on this affine space.

For each cycle $a_0,\ldots,a_{h-1}$ of $P$, in the order $P(a_i)=a_{i+1}$ modulo $h$, fix a $k$-basis $\theta_1,\ldots,\theta_h$ of $\mathbf F_{q^h}$. For each of the $rn$ input coordinates of an entry make the change
$$
 x_{a_i}=\sum_{\ell=1}^h\theta_\ell^{q^i} y_\ell
 \qquad(0\le i<h),                                                   \tag{5}
$$
with a separate set of variables for each cycle and coordinate. Leave the target coordinates fixed. Write $M$ for this block linear map. It is invertible over $\Omega$, since the distinct embeddings of the separable field $\mathbf F_{q^h}$ identify $\mathbf F_{q^h}\otimes_k\Omega$ with $\Omega^h$. Directly, the $a_i$ coordinate of $R_P F(My)$ is the $q$-th power of the $a_{i-1}$ coordinate of $My$. Thus
$$
 R_P F M=M F .
$$
It follows from (4) that $W=M^{-1}V$ is stable under ordinary Frobenius. It is defined over $k$. For instance, in every bounded degree its space of vanishing polynomials is stable under coefficient conjugation. Its unique reduced row echelon basis in a fixed monomial order is therefore fixed by conjugation and has coefficients in $k$. The variety $W$ is geometrically irreducible of dimension $n$.

### Auxiliary equations on the input charts

Work over $\Omega$. For an affine input chart $U\subset\mathbf A^n$ of dimension $d$ and degree $e\le D$, choose $d$ of its coordinate functions $u_1,\ldots,u_d$ whose differentials are independent at the generic point. They exist since the ambient coordinates generate the function field and the variety is generically smooth. They are a separating transcendence basis. Indeed a polynomial relation of least positive total degree would have a nonzero partial derivative, since $\Omega$ is perfect, and differentiation would contradict independence and minimality. The function field is then finite over $\Omega(u_1,\ldots,u_d)$, with zero relative differentials, hence separable.

For each remaining coordinate $v_j$, let $Q_j(u,v_j)$ be the irreducible equation of the closure of the coordinate projection to these $d+1$ coordinates. Its derivative in $v_j$ is nonzero at the generic point by separability. The degree bound $\deg Q_j\le e$ can be seen directly from the Hilbert polynomial. Pullback injects the space of degree at most $s$ polynomial functions on the projected image closure into the corresponding space on $U$. By homogenization these are the degree $s$ pieces of the homogeneous coordinate rings of the projective closures. The Hilbert polynomial degree formula (Hartshorne, *Algebraic Geometry*, I.7) gives leading terms $(\deg Q_j)s^d/d!$ and $e s^d/d!$, respectively. This proves the bound, including projections with a centre meeting the boundary at infinity.

The $n-d$ differentials of these equations are independent generically by their diagonal minor in the $v_j$. We only use equations vanishing on $U$ with this independence. They need not generate the ideal globally. At any point of $U$ where the rows are independent, its tangent space has dimension at most $d$, and at a closed point has dimension at least $d$. Thus that point is smooth and these rows span the normal equations there.

### One square Jacobian per entry

In the chosen target chart write the target as $[1:t_1:\cdots:t_n]$. Normalize each input in its own chart. For an input representative $x\in A$, let $L_x$ be multiplication by $x$. The norm $\det L_x$ has degree $n+1$. On units, $\operatorname{adj}(L_x)1$ represents the projective inverse, since its product with $x$ equals $(\det L_x)1$. It has degree at most $n$. Multiplying the signed representatives in the algebra gives polynomials $P_0(x),\ldots,P_n(x)$ of degree at most $rn$ in the $rn$ coordinates of a single ordered input tuple $x$. Here the $P_i$ are polynomial coordinates, distinct from the entry permutation $P$ of (4). Put
$$
 E_j(x,t)=P_j(x)-t_jP_0(x)\qquad(1\le j\le n).
$$
On units with $P_0\ne0$ these express the correct product. At a solution and with $t$ held fixed, the differentials of the $E_j$ on the input tangent space equal $P_0$ times the differentials of $P_j/P_0$.

For each entry take the $r(n-d)$ auxiliary rows from all slots and these $n$ product rows. Their total number is $rn$. Let $J(x,t)$ denote their square determinant with respect to the input variables alone. At a generic entry the auxiliary rows span the normal equations of the product and the last $n$ rows are independent on its tangent space by Section 1. Hence $J\ne0$ there. Conversely, at a tuple of actual input points with units and $P_0\ne0$, $J\ne0$ guarantees smooth inputs and an invertible differential of the ordered product map. We call such an input *simple* whenever it is smooth with invertible differential, whether or not a particular auxiliary determinant detects it.

Set
$$
 N_* = n!D^r,\quad S=\sum_{\text{tests}}N_b\le mN_*,
 \quad B=\max(2,D,rn+1),\quad D_0=B^{rnN_*}.
$$
The ambient affine dimension is $n+rnS$. Before (5) there are $rnS$ equations of degree at most $B$ whose input Jacobian is block diagonal with generically invertible blocks. Thus along $V$ their common zero set has local dimension at most $n$ on a dense open, and $V$ itself has dimension $n$. It follows that $V$ is an irreducible component of that zero set. The same holds after (5), which is an invertible linear change. The affine Bézout inequality gives
$$
 H=\deg W\le B^{rnS}\le D_0^m .                                     \tag{6}
$$
In particular no bound for generators of a full defining ideal or for degrees of a splitting field enters (6).

## 5. Counting good twisted points and removing exceptional targets

We use [Cafure and Matera, equation (7), Lemma 2.1 and Theorem 7.1](https://arxiv.org/html/math/0405302v1). The degree estimates use Bézout over the algebraic closure, counting the sum of degrees of irreducible components. We will also use the bound $\#(Z\cap k^a)\le\delta q^s$ for any affine algebraic set over $\Omega$ of dimension at most $s$ and degree sum $\delta$. To see it without a field-of-definition condition, reduce to an irreducible component. In positive dimension slice by a nonconstant coordinate at each of its $q$ possible values in $k$. Each slice has smaller dimension and degree sum at most the original degree by Bézout. Induction from dimension zero proves the bound.

For $q>2(n+1)H^2$, Theorem 7.1 gives
$$
 \big|\# W(k)-q^n\big|
 \le (H-1)(H-2)q^{n-1/2}+5H^{13/3}q^{n-1}.                          \tag{7}
$$
Its dimension parameter is $n=\dim W$, even as the ambient dimension grows. On the transformed component require the following quantities to be nonzero, evaluated in the original coordinates by (5).

* The target norm and every slot norm.
* $P_0$ and $J$ for each entry.
* For every pair of different entries of one list, one affine coordinate difference chosen to be nonzero generically.

All are nonzero generically by construction. The original affine input varieties contain the corresponding points throughout $V$, since their equations hold on its dense generic tuple. Thus the auxiliary equations create no spurious input points in $W$. There are at most $1+(r+2)S+m\binom{N_*}{2}$ exclusions, each of degree at most $\max(n+1,rn,rn(B-1))$, since a determinant block has only $rn$ rows. Each costs $O(Hq^{n-1})$ points by the preceding slice bound and Bézout, even if its coefficients after (5) are in $\Omega$.

Take
$$
 K_*=N_*!,\qquad L_*=\max(2,K_*,D_0),\qquad c=\frac1{16\log L_*}.
$$
For $m\le c\log q$ we have $H,K_*^m\le q^{1/16}$. The hypothesis in (7) holds for large $q$. After division by $q^n$, the two errors in (7) are $O(q^{-3/8}+q^{-35/48})$, and the exclusions cost $O(mq^{-15/16})$. Thus at least $q^n/2$ good twisted rational points remain.

### Why these lists exclude all simple rational preimages

Over any fixed geometric target a test has at most $N_b$ distinct simple preimages, even if the fibre contains other components. For any finite collection of simple preimages, vary the target in its completed local ring $\Omega[[t_1',\ldots,t_n']]$. The implicit function theorem lifts every selected preimage separately, with distinct reductions. The fraction field describes a generic target, so by (2) there can be at most $N_b$ such lifts. This argument uses charts around the selected points individually.

For a good twisted rational point the target is $k$-rational and the list in each test contains exactly $N_b$ distinct simple preimages, exhausting them. In the original coordinates the tuple is fixed by $R_P F$, so $F(x_a)=x_{P(a)}$. No entry is fixed by $F$, since the entries are distinct and $P$ has no fixed index. Consequently there is no simple rational preimage. A fixed target supports at most $\prod_{\text{tests}}N_b!\le K_*^m$ such tuples, since only their orders can vary and (5) is injective. This leaves at least $q^n/(2K_*^m)$ distinct targets.

### Rational preimages not detected by the lists

It remains to subtract targets having a rational input tuple that is not simple. For one test count rational input tuples directly. On any nonempty product of standard affine charts the integral input product has dimension $n$ and degree bounded by $D^{r(n-d)}$. Indeed the same $r(n-d)$ auxiliary equations there have independent rows on a dense open, so the product is a component of their zero set. Use at most $(n+1)^r$ such chart products. The inputs outside the chosen slot charts are contained on these charts in a union of proper hyperplane sections, since the original charts meet each integral factor. They contribute $O(q^{n-1})$.

Inside the chosen charts, for a target under consideration $P_0\ne0$. A nonsimple tuple must have $J(x,t)=0$. Only the $n$ product rows depend on $t$, and each is linear in $t$, so
$$
 J^\#(x)=P_0(x)^n J\left(x,P_1(x)/P_0(x),\ldots,P_n(x)/P_0(x)\right)
$$
is a polynomial of degree at most $rn(B-1)+n(rn)$. It is nonzero generically on the actual input product. Its vanishing costs $O(q^{n-1})$ tuples, with an absolute implied constant once $r,d,D$ are fixed. Every rational tuple maps to just one target. Union over the $m$ tests therefore removes at most $O(mq^{n-1})$ targets. The number missed by every test is at least
$$
 \frac{q^n}{2K_*^m}-O(mq^{n-1})
 \ \ge\ \frac{q^n}{4K_*^m}
 \ \ge\ (4K_*)^{-m}q^n
$$
for all sufficiently large $q$. This proves the claim with $C=4K_*$.

The argument applies to the product of fields specified above in every characteristic. It supplies a common lower bound for missed targets. The sharper joint density formula for a common line belongs to [OpenAI Codex and Cinna Davis, Theorem 2](https://itsdavis.com/solved-conjectures/results/erdos-1192-quadratic-energy/signed/). The order-$r$ existence question in [Erdős #1192](https://www.erdosproblems.com/1192) is not decided by this argument.

**Provenance.** OpenAI Codex (GPT-6) developed and wrote this clarification for DotCSV. It does not claim a new priority date, formal verification or human peer review.
