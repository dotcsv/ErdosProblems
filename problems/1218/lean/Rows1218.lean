module

public import Trace1218

/-!
# The two tests and separated rows

Formalization by OpenAI Codex. The tests and the separated-row argument
are due to Svyable, *Separated-list transversal compactness*. We use
triangle-free relations as the positive colors of the pair construction
of Erdős, Hajnal and Rado. We select a single witnessing color at the end.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

theorem subset_card {X : Type u} {A : Set X} {c : Cardinal.{u}} (ha : c ≤ #A) :
    ∃ B ⊆ A, #B = c := by
  obtain ⟨f⟩ := (Cardinal.le_def ..).mp ((mk_out c).trans_le ha)
  let g : c.out → X := fun i => (f i).val
  have hg : Injective g := fun _ _ he => f.injective (Subtype.ext he)
  refine ⟨range g, ?_, (mk_range_eq _ hg).trans (mk_out _)⟩
  rintro _ ⟨i, rfl⟩
  exact (f i).property

theorem small_bound {X I : Type u} [LinearOrder X] {f : I → X} (h : #I < Order.cof X) :
    ∃ b, ∀ i, f i < b := by
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp
    (show ¬IsCofinal (range f) from fun hc => (mk_range_le.trans_lt h).not_ge (Order.cof_le hc))
  exact ⟨b, fun i => hb _ (mem_range_self i)⟩

/-- A family of positive pair colors with the hitting property (2). -/
structure Pair (K P : Type u) [LinearOrder K] (mu : Cardinal.{u}) where
  E : P → K → K → Prop
  symm : ∀ p x y, E p x y → E p y x
  tri : ∀ p x y z, E p x y → E p x z → E p y z → False
  hits : ∀ A : Set K, #A = mu → ∃ t, ∀ b > t, ∃ a ∈ A, ∃ p, E p a b

variable {K V P : Type u} [LinearOrder K] [LinearOrder V] {mu lam : Cardinal.{u}}

namespace Pair
variable (e : Pair K P mu)

/-- Simultaneous failure of both tests. -/
def Zero (q : V → V → K) (H : Set V) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → ∀ p,
    ¬e.E p (q x y) (q x z) ∧ ¬e.E p (q x z) (q y z)

variable [NoMaxOrder K]

theorem bounded (hmu : mu < Order.cof K) {A : Set K}
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ p, ¬e.E p a b) :
    ∃ t, ∀ a ∈ A, a < t := by
  apply not_isCofinal_iff.mp
  intro hc
  obtain ⟨B, hB, hb⟩ := subset_card (hmu.le.trans (Order.cof_le hc))
  obtain ⟨t, ht⟩ := e.hits B hb
  obtain ⟨s, hts⟩ := exists_gt t
  obtain ⟨b, hb', hsb⟩ := hc s
  have htb := hts.trans_le hsb
  obtain ⟨a, ha, p, he⟩ := ht b htb
  exact hA a (hB ha) b hb' p he

variable {e} {q : V → V → K} {H : Set V}

theorem Zero.row (hz : e.Zero q H) (hmu : mu < Order.cof K) {x : V} (hx : x ∈ H) :
    ∃ i, ∀ z ∈ H, x < z → q x z < i := by
  let A := q x '' (H ∩ Ioi x)
  have hA : ∀ a ∈ A, ∀ b ∈ A, ∀ p, ¬e.E p a b := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz', rfl⟩ p he
    rcases lt_trichotomy y z with h|rfl|h
    · exact (hz x hx y hy.1 z hz'.1 hy.2 h p).1 he
    · exact e.tri p _ _ _ he he he
    · exact (hz x hx z hz'.1 y hy.1 hz'.2 h p).1 (e.symm p _ _ he)
  obtain ⟨i, hi⟩ := e.bounded hmu hA
  exact ⟨i, fun z h hxz => hi _ ⟨z, ⟨h, hxz⟩, rfl⟩⟩

theorem Zero.col (hz : e.Zero q H) (hmu : mu < Order.cof K) {z : V} (hz' : z ∈ H) :
    ∃ i, ∀ x ∈ H, x < z → q x z < i := by
  let A := (fun x => q x z) '' (H ∩ Iio z)
  have hA : ∀ a ∈ A, ∀ b ∈ A, ∀ p, ¬e.E p a b := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ p he
    rcases lt_trichotomy x y with h|rfl|h
    · exact (hz x hx.1 y hy.1 z hz' h hy.2 p).2 he
    · exact e.tri p _ _ _ he he he
    · exact (hz y hy.1 x hx.1 z hz' h hx.2 p).2 (e.symm p _ _ he)
  obtain ⟨i, hi⟩ := e.bounded hmu hA
  exact ⟨i, fun x h hxz => hi _ ⟨x, ⟨h, hxz⟩, rfl⟩⟩

end Pair

/-- A uniform numerical bound for the low entries of each column. -/
def Sparse (q : V → V → K) (lam : Cardinal.{u}) : Prop :=
  ∀ i, ∃ c < lam, #K ≤ c ∧ ℵ₀ ≤ c ∧ ∀ z, #{x | x ≤ z ∧ q x z ≤ i} ≤ c

variable [NoMaxOrder K] [WellFoundedLT V] {e : Pair K P mu}
  {q : V → V → K} {H : Set V}

omit [WellFoundedLT V] in
theorem Pair.Zero.initial (hz : e.Zero q H) (hmu : mu < Order.cof K)
    (hs : Sparse q lam) {z : V} (hz' : z ∈ H) : #↥(H ∩ Iio z) < lam := by
  obtain ⟨i, hi⟩ := hz.col hmu hz'
  obtain ⟨c, hc, _, _, h⟩ := hs i
  exact (mk_le_mk_of_subset (show H ∩ Iio z ⊆ {x | x ≤ z ∧ q x z ≤ i} from
    fun x hx => ⟨le_of_lt hx.2, (hi x hx.1 hx.2).le⟩)).trans_lt ((h z).trans_lt hc)

theorem Pair.Zero.order (hz : e.Zero q H) (hmu : mu < Order.cof K)
    (hs : Sparse q lam) (hH : #H = lam) : typeLT H = lam.ord := by
  refine le_antisymm (part_bound (fun _ h => hz.initial hmu hs h)) (ord_le.mpr ?_)
  rw [card_type, hH]

theorem Pair.Zero.cofinality (hz : e.Zero q H) (hmu : mu < Order.cof K)
    (hs : Sparse q lam) (hH : #H = lam) (hcf : lam.ord.cof = #K) :
    Order.cof H = #K := by
  rw [← cof_type, hz.order hmu hs hH, hcf]

section Supremum

variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {A : Set X}

/-- H has a strict supremum top internal to the ambient order. -/
def Limit (A : Set X) (top : X) : Prop :=
  (∀ x ∈ A, x < top) ∧ ∀ y < top, ∃ x ∈ A, y < x

omit [WellFoundedLT X] in
theorem Limit.cof {top : X} (h : Limit A top) : Order.cof (Iio top) = Order.cof A := by
  let f : A → Iio top := fun a => ⟨a.val, h.1 _ a.property⟩
  have hf : StrictMono f := fun _ _ hab => hab
  refine (Order.cof_congr_of_strictMono hf ?_).symm
  intro y
  obtain ⟨x, hx, hyx⟩ := h.2 y.val y.property
  exact ⟨_, mem_range_self (f := f) ⟨x, hx⟩, hyx.le⟩

theorem exists_limit (hA : #A < Order.cof X) (hco : 1 < Order.cof A) :
    ∃ top, Limit A top := by
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp (fun hc => hA.not_ge (Order.cof_le hc))
  obtain ⟨top, ht⟩ := WellFoundedLT.exists_minimal inferInstance (upperBounds A)
    ⟨b, fun x hx => (hb x hx).le⟩
  have hl : IsLUB A top := minimal_iff_isLeast.mp ht
  refine ⟨top, fun x hx => ?_, fun y hy => ?_⟩
  · have : Nonempty A := ⟨⟨x, hx⟩⟩
    have : NoMaxOrder A := by
      rw [← noTopOrder_iff_noMaxOrder, ← Order.one_lt_cof_iff]
      exact hco
    obtain ⟨w, hw⟩ := exists_gt (⟨x, hx⟩ : A)
    exact lt_of_lt_of_le hw (hl.1 w.property)
  · obtain ⟨x, hx, hyx, _⟩ := hl.exists_between hy
    exact ⟨x, hx, hyx⟩

end Supremum

/-- The rank inequalities on separated cofinal rows and columns. -/
structure Rows (q : V → V → K) (H : Set V) (top : V) where
  J : K → V
  r : K → V
  cols : ∀ k, J k ∈ H
  rows : ∀ i, r i ∈ H
  clim : Approaches J top
  rlim : Approaches r top
  strict : StrictMono r
  high : ∀ i k, r i < J k → i < q (r i) (J k)
  sep : ∀ i j, i < j → ∀ k l, r i < J k → r j < J l → q (r i) (J k) < q (r j) (J l)

section Construct
variable [WellFoundedLT K] [IsRegularCardinalOrder K] {top : V}

omit [NoMaxOrder K] [WellFoundedLT V] in
theorem columns (hK : ℵ₀ ≤ #K) (hco : Order.cof H = #K) (hl : Limit H top) :
    ∃ J : K → V, (∀ i, J i ∈ H) ∧ Approaches J top := by
  obtain ⟨A, hc, ha⟩ := Order.exists_cof_eq H
  obtain ⟨f⟩ := Cardinal.eq.mp (ha.trans hco).symm
  have step (i : K) : ∃ b : H, ∀ j ≤ i, (f j).val < b := by
    obtain ⟨b, hb⟩ := small_bound (f := fun j : Iic i => (f j.val).val)
      ((mk_Iic_lt i ord_cardinalMk hK).trans_eq hco.symm)
    exact ⟨b, fun j hj => hb ⟨j, hj⟩⟩
  choose g hg using step
  refine ⟨fun i => (g i).val, fun i => (g i).property, fun i => hl.1 _ (g i).property,
    fun y hy => ?_⟩
  obtain ⟨z, hz, hyz⟩ := hl.2 y hy
  obtain ⟨w, hw, hzw⟩ := hc ⟨z, hz⟩
  obtain ⟨i, hi⟩ := f.surjective ⟨w, hw⟩
  refine ⟨i, fun k hk => ?_⟩
  have h := hg k i hk
  rw [hi] at h
  exact hyz.trans (lt_of_le_of_lt hzw h)

omit [WellFoundedLT K] [IsRegularCardinalOrder K] [WellFoundedLT V] in
theorem Pair.Zero.choose_row (hz : e.Zero q H) (hmu : mu < Order.cof K)
    (hs : Sparse q lam) (hH : #H = lam) (J : K → V)
    (y : H) (b : K) : ∃ x : H, y < x ∧ ∀ k, x.val < J k → b < q x.val (J k) := by
  let F (k : K) := {x | x ≤ J k ∧ q x (J k) ≤ b}
  obtain ⟨c, hc, hkc, hic, bound⟩ := hs b
  have small : #(⋃ k, F k) < lam := (many_bound hic hkc (fun k => bound (J k))).trans_lt hc
  have hli := (hic.trans hc.le)
  have init : #↥(insert y.val (H ∩ Iio y.val)) < lam :=
    mk_insert_le.trans_lt (add_one_lt_of_lt hli (hz.initial hmu hs y.property))
  by_contra! hn
  have sub : H ⊆ insert y.val (H ∩ Iio y.val) ∪ ⋃ k, F k := by
    intro x hx
    rcases lt_trichotomy x y.val with h|h|h
    · exact Or.inl (Or.inr ⟨hx, h⟩)
    · exact Or.inl (Or.inl h)
    · obtain ⟨k, hk, hk'⟩ := hn ⟨x, hx⟩ h
      exact Or.inr (mem_iUnion.mpr ⟨k, hk.le, hk'⟩)
  exact hH.not_lt ((mk_le_mk_of_subset sub).trans_lt
    ((mk_union_le ..).trans_lt (add_lt_of_lt hli init small)))

theorem Pair.Zero.separate (hz : e.Zero q H) (hmu : mu < Order.cof K)
    (hinf : ℵ₀ ≤ #K) (hs : Sparse q lam) (hH : #H = lam) (hcf : lam.ord.cof = #K)
    (hl : Limit H top) : Nonempty (Rows q H top) := by
  have hco := hz.cofinality hmu hs hH hcf
  obtain ⟨J, hJ, hlim⟩ := columns hinf hco hl
  choose U hU using fun x : H => hz.row hmu x.property
  have step (i : K) (f : (j : K) → j < i → H) :
      ∃ x : H, J i < x.val ∧ (∀ j, ∀ hj : j < i, f j hj < x) ∧
        ∀ k, x.val < J k → i < q x.val (J k) ∧
          ∀ j, ∀ hj : j < i, U (f j hj) < q x.val (J k) := by
    have hi := mk_Iio_lt i ord_cardinalMk
    obtain ⟨v, hv⟩ := small_bound (f := fun j : Iio i => f j.val j.property) (hi.trans_eq hco.symm)
    obtain ⟨b, hb⟩ := small_bound (f := fun j : Iio i => U (f j.val j.property))
      (hi.trans_eq Order.cof_eq_cardinalMk.symm)
    obtain ⟨x, hx, hr⟩ := hz.choose_row hmu hs hH J (max v ⟨J i, hJ i⟩) (max b i)
    obtain ⟨hvx, hjx⟩ := max_lt_iff.mp hx
    refine ⟨x, hjx, fun j hj => (hv ⟨j, hj⟩).trans hvx, fun k hk => ?_⟩
    obtain ⟨hbk, hik⟩ := max_lt_iff.mp (hr k hk)
    exact ⟨hik, fun j hj => (hb ⟨j, hj⟩).trans hbk⟩
  let F (i : K) (f : (j : K) → j < i → H) := (step i f).choose
  let r : K → H := wellFounded_lt.fix (C := fun _ => H) F
  have hr (i : K) : J i < (r i).val ∧ (∀ j < i, r j < r i) ∧
      ∀ k, (r i).val < J k → i < q (r i).val (J k) ∧ ∀ j < i, U (r j) < q (r i).val (J k) := by
    have he : r i = F i (fun j _ => r j) := wellFounded_lt.fix_eq F i
    rw [he]
    exact (step i (fun j _ => r j)).choose_spec
  refine ⟨⟨J, fun i => (r i).val, hJ, fun i => (r i).property, hlim,
    ⟨fun i => hl.1 _ (r i).property, ?_⟩, fun i j h => (hr j).2.1 i h,
    fun i k hk => ((hr i).2.2 k hk).1, ?_⟩⟩
  · intro y hy
    obtain ⟨j, hj⟩ := hlim.2 y hy
    exact ⟨j, fun k hk => (hj k hk).trans (hr k).1⟩
  · intro i j hij k l hk hl'
    exact (hU (r i) _ (hJ k) hk).trans (((hr j).2.2 l hl').2 i hij)

end Construct

omit [NoMaxOrder K] [WellFoundedLT V] in
/-- A common cofinal vector on μ separated rows would give a pair
color hit in a later column. -/
theorem Rows.exclude {top d : V} {a : K} (D : Rows q H top)
    (hz : e.Zero q H) (cut : Cut D.r a d) (size : ∀ i < a, mu ≤ #(Ioo i a))
    (h : ∃ i < a, ∃ Q : V → K, ∀ j, ∃ k ≥ j, d < D.J k ∧
        ∀ x, D.r i < x → x < d → q x (D.J k) = Q x) : False := by
  obtain ⟨i, hi, Q, hQ⟩ := h
  obtain ⟨k, _, hdk, hk⟩ := hQ i
  have mono : StrictMonoOn (Q ∘ D.r) (Ioo i a) := by
    intro x hx y hy hxy
    have hxd := cut.2.1 x hx.2
    have hyd := cut.2.1 y hy.2
    simp only [comp_apply]
    rw [← hk _ (D.strict hx.1) hxd, ← hk _ (D.strict hy.1) hyd]
    exact D.sep x y hxy k k (hxd.trans hdk) (hyd.trans hdk)
  obtain ⟨A, hA, ha⟩ := subset_card ((size i hi).trans_eq
    (mk_image_eq_of_injOn _ _ mono.injOn).symm)
  obtain ⟨b, hb⟩ := e.hits A ha
  let j := max b a
  obtain ⟨l, hl⟩ := D.clim.2 _ (D.rlim.1 j)
  obtain ⟨n, hn, _, hh⟩ := hQ l
  have hjn := hl n hn
  obtain ⟨v, hv, p, he⟩ := hb _ ((le_max_left b a).trans_lt (D.high j n hjn))
  obtain ⟨m, hm, rfl⟩ := hA hv
  have hmj := hm.2.trans_le (le_max_right b a)
  rw [comp_apply, ← hh _ (D.strict hm.1) (cut.2.1 m hm.2)] at he
  exact (hz _ (D.rows m) _ (D.rows j) _ (D.cols n) (D.strict hmj) hjn p).2 he

end Erdos1218
