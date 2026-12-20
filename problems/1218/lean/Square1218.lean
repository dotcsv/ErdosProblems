module

public import Club1218

/-!
# Two square hypotheses

Formalization by OpenAI Codex. We use Schimmerling's square with width
bound and the indexed square of Cummings, Foreman and Magidor as in
Lambie-Hanson, *Aronszajn trees, square principles, and stationary
reflection*, Definitions 1.3 and 2.1.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

variable {V K : Type u} [LinearOrder V] [WellFoundedLT V]
  [LinearOrder K] {mu lam : Cardinal.{u}}

/-- A club in the initial segment below t. At zero and successors
this convention admits the empty set and the predecessor singleton,
respectively. -/
structure ClubAt (t : V) (D : Set V) : Prop where
  down : D ⊆ Iio t
  hits : ∀ x < t, ∃ y ∈ D, x ≤ y
  closed : ∀ d < t, (∃ x, x < d) → Acc D d → d ∈ D

/-- Schimmerling's coherent families of clubs of width at most μ. -/
def SquareWidth (lam mu : Cardinal.{u}) : Prop :=
  ∃ F : Points lam → Set (Set (Points lam)),
    (∀ t, (F t).Nonempty) ∧ (∀ t, #(F t) ≤ mu) ∧
    (∀ t, ∀ D ∈ F t, ClubAt t D ∧ typeLT D ≤ lam.ord) ∧
    (∀ t, ∀ D ∈ F t, ∀ d < t, (∃ x, x < d) → Acc D d → D ∩ Iio d ∈ F d)

/-- Lemma 4, ordinary width. The representative for a trace can
be the trace itself. -/
theorem SquareWidth.traces (hs : SquareWidth lam mu) (hm : mu.IsSingular)
    (hl : lam.IsSingular) (hcf : lam.ord.cof = Order.succ mu) : TraceCondition mu lam := by
  obtain ⟨F, hF, hsize, hclub, hc⟩ := hs
  choose C hC using hF
  let L : Ladder (Points lam) lam := {
    C := C
    down := fun t => (hclub t _ (hC t)).1.down
    hits := fun t => (hclub t _ (hC t)).1.hits
    closed := fun t => (hclub t _ (hC t)).1.closed
    otp := fun t => (hclub t _ (hC t)).2
  }
  obtain ⟨base, hb⟩ := exists_base lam
  refine traces_of_few hm hl hcf hb L (fun d hd top tau _ =>
    ⟨F d, hsize d, fun t ht _ ha _ => ?_⟩)
  exact ⟨C t ∩ Iio d, hc t _ (hC t) d ht ⟨base, hd⟩ ha, base, hd,
    fun y _ hy => ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩⟩

/-- The indexed clubs, with their first available indices. The separate
type bounds will be varied below. Values before the first available
index play no role. -/
structure Indexed (V K : Type u) [LinearOrder V] [LinearOrder K] where
  start : V → K
  C : V → K → Set V
  club : ∀ t i, start t ≤ i → ClubAt t (C t i)
  mono : ∀ t i j, start t ≤ i → i < j → C t i ⊆ C t j
  coherent : ∀ t i, start t ≤ i → ∀ d < t, (∃ x, x < d) → Acc (C t i) d →
    start d ≤ i ∧ C t i ∩ Iio d = C d i
  cover : ∀ d t, d < t → Order.IsSuccLimit d → Order.IsSuccLimit t →
    ∃ i, start d ≤ i ∧ start t ≤ i ∧ Acc (C t i) d

/-- The common weaker type bound used in the proof, with μ⁺ indices. -/
def BoundedIndexed (lam mu : Cardinal.{u}) : Prop :=
  ∃ D : Indexed (Points lam) (Points mu),
    ∀ t i, D.start t ≤ i → typeLT (D.C t i) ≤ lam.ord

/-- Cummings–Foreman–Magidor indexed square, for cf λ = μ⁺. -/
def IndexedSquare (lam mu : Cardinal.{u}) : Prop :=
  ∃ (D : Indexed (Points lam) (Points mu)) (r : Points mu → Cardinal.{u}),
    StrictMono r ∧ (∀ i, (r i).IsRegular) ∧ (∀ i, r i < lam) ∧
    (∀ c < lam, ∃ i, c ≤ r i) ∧
    ∀ t i, D.start t ≤ i → typeLT (D.C t i) < (r i).ord

theorem IndexedSquare.bounded (h : IndexedSquare lam mu) : BoundedIndexed lam mu := by
  obtain ⟨D, r, _, _, hr, _, ht⟩ := h
  exact ⟨D, fun t i hi => ((ht t i hi).trans (ord_lt_ord.mpr (hr i))).le⟩

omit [WellFoundedLT V] in
theorem limit_of_acc {d : V} {A : Set V} (hd : ∃ x, x < d) (ha : Acc A d) :
    Order.IsSuccLimit d := by
  refine ⟨not_isMin_iff.mpr hd, fun y hy => ?_⟩
  obtain ⟨x, _, hyx, hxd⟩ := ha y hy.lt
  exact hxd.not_ge (hy.ge_of_gt hyx)

theorem limit_of_typein {d : V} (hd : Order.IsSuccLimit (typein LT.lt d)) :
    Order.IsSuccLimit d := by
  have hc : 1 < Order.cof (Iio d) := by
    rw [Order.cof_Iio]
    exact Ordinal.one_lt_cof_iff.mpr hd
  have : NoMaxOrder (Iio d) := by
    rw [← noTopOrder_iff_noMaxOrder, ← Order.cof_ne_one_iff]
    exact hc.ne'
  obtain ⟨x⟩ := Order.cof_ne_zero_iff.mp (zero_lt_one.trans hc).ne'
  apply limit_of_acc (A := Iio d) ⟨x.val, x.property⟩
  intro y hy
  obtain ⟨z, hz⟩ := exists_gt (⟨y, hy⟩ : Iio d)
  exact ⟨z.val, z.property, hz, z.property⟩

/-- Below the initial ordinal of every uncountable λ there are already
λ nonzero limits, as witnessed by α ↦ ω · (α + 1). -/
theorem many_limits (hl : ℵ₀ < lam) {base : V} (hb : typein LT.lt base = lam.ord) :
    lam ≤ #{x | x < base ∧ Order.IsSuccLimit x} := by
  let X := lam.ord.ToType
  let a (x : X) := ω * Order.succ (typein LT.lt x)
  have hlt (x : X) : a x < lam.ord := by
    have hω : (ω : Ordinal) < lam.ord := lt_ord.mpr (card_omega0.trans_lt hl)
    have hx : typein LT.lt x < lam.ord := (typein_lt_type LT.lt x).trans_eq (type_toType _)
    unfold a
    rw [lt_ord, card_mul]
    exact mul_lt_of_lt hl.le (lt_ord.mp hω) (lt_ord.mp ((isSuccLimit_ord hl.le).succ_lt hx))
  have hex (x : X) : ∃ y : V, typein LT.lt y = a x :=
    typein_surj LT.lt ((hlt x).trans (hb.symm.trans_lt (typein_lt_type LT.lt base)))
  choose f hf using hex
  have hstrict : StrictMono f := by
    intro x y h
    apply (typein_lt_typein LT.lt).mp
    rw [hf x, hf y]
    exact (isNormal_mul_right omega0_pos).strictMono
      (Order.succ_lt_succ_iff.mpr ((typein_lt_typein LT.lt).mpr h))
  have hsub : range f ⊆ {x | x < base ∧ Order.IsSuccLimit x} := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(typein_lt_typein LT.lt).mp ((hf x).trans_lt ((hlt x).trans_eq hb.symm)),
      limit_of_typein ?_⟩
    rw [hf x]
    exact isSuccLimit_mul_left isSuccLimit_omega0 (lt_of_le_of_lt bot_le (Order.lt_succ _))
  have hsize := mk_le_mk_of_subset hsub
  rw [mk_range_eq _ hstrict.injective, mk_toType, card_ord] at hsize
  exact hsize


namespace Indexed
variable (D : Indexed V K)

def smallIndices (d : V) (tau : Cardinal.{u}) : Set K :=
  {i | D.start d ≤ i ∧ #(D.C d i) ≤ tau}

theorem smallIndices_bound [WellFoundedLT K] [IsRegularCardinalOrder K]
    (hk : #K = Order.succ mu) (hk' : ℵ₀ ≤ #K) (hkl : #K < lam)
    {base d : V} (hb : typein LT.lt base = lam.ord) (hd : base < d)
    (hlim : Order.IsSuccLimit d) {tau : Cardinal.{u}} (ht : tau < lam) :
    #(D.smallIndices d tau) ≤ mu := by
  let I := D.smallIndices d tau
  have hnc : ¬IsCofinal I := by
    intro hc
    let U := ⋃ i : I, D.C d i.val
    have small : #U < lam := by
      have hu : #U ≤ max #K tau :=
        many_bound (hk'.trans (le_max_left ..)) ((mk_set_le I).trans (le_max_left ..))
          (fun i => i.property.2.trans (le_max_right ..))
      exact hu.trans_lt (max_lt hkl ht)
    have sub : {x | x < base ∧ Order.IsSuccLimit x} ⊆ U := by
      rintro x ⟨hx, hxl⟩
      obtain ⟨i, _, hi, ha⟩ := D.cover x d (hx.trans hd) hxl hlim
      obtain ⟨j, hj, hij⟩ := hc i
      have hmem := (D.club d i hi).closed x (hx.trans hd) (not_isMin_iff.mp hxl.not_isMin) ha
      refine mem_iUnion.mpr ⟨⟨j, hj⟩, ?_⟩
      rcases hij.eq_or_lt with he | he
      · exact he ▸ hmem
      · exact D.mono d i j hi he hmem
    exact small.not_ge ((many_limits (hk'.trans_lt hkl) hb).trans (mk_le_mk_of_subset sub))
  obtain ⟨j, hj⟩ := not_isCofinal_iff.mp hnc
  have sub : I ⊆ Iio j := fun i hi => hj i hi
  exact (mk_le_mk_of_subset sub).trans
    (Order.lt_succ_iff.mp ((mk_Iio_lt j ord_cardinalMk).trans_eq hk))

/-- Use the first available club at each vertex. -/
def ladder (ho : ∀ t i, D.start t ≤ i → typeLT (D.C t i) ≤ lam.ord) : Ladder V lam where
  C t := D.C t (D.start t)
  down t := (D.club t _ le_rfl).down
  hits t := (D.club t _ le_rfl).hits
  closed t := (D.club t _ le_rfl).closed
  otp t := ho t _ le_rfl

theorem few [WellFoundedLT K] [IsRegularCardinalOrder K]
    (ho : ∀ t i, D.start t ≤ i → typeLT (D.C t i) ≤ lam.ord)
    (hk : #K = Order.succ mu) (hk' : ℵ₀ ≤ #K) (hkl : #K < lam)
    {base d : V} (hb : typein LT.lt base = lam.ord) (hd : base < d)
    (top : V) {tau : Cardinal.{u}} (ht : tau < lam) :
    (D.ladder ho).Few mu tau d top := by
  by_cases hlim : Order.IsSuccLimit d
  · let I := D.smallIndices d tau
    let R := D.C d '' I
    have hr : #R ≤ mu := mk_image_le.trans (D.smallIndices_bound hk hk' hkl hb hd hlim ht)
    refine ⟨R, hr, fun t hdt _ ha hs => ?_⟩
    obtain ⟨hi, he⟩ := D.coherent t (D.start t) le_rfl d hdt ⟨base, hd⟩ ha
    have hsize : #(D.C d (D.start t)) ≤ tau := by
      rw [← he]
      exact hs
    refine ⟨D.C d (D.start t), ⟨D.start t, ⟨hi, hsize⟩, rfl⟩, base, hd, fun x _ hx => ?_⟩
    rw [← he]
    exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  · exact ⟨∅, by simp, fun _ _ _ ha _ => (hlim (limit_of_acc ⟨base, hd⟩ ha)).elim⟩

end Indexed

/-- Lemma 4 with only the type bound ≤ λ on the indexed system. -/
theorem BoundedIndexed.traces (hs : BoundedIndexed lam mu) (hm : mu.IsSingular)
    (hl : lam.IsSingular) (hcf : lam.ord.cof = Order.succ mu) : TraceCondition mu lam := by
  obtain ⟨D, ho⟩ := hs
  obtain ⟨base, hb⟩ := exists_base lam
  have := points_regular hm.aleph0_le
  have hk := points_card mu
  have hk' : ℵ₀ ≤ #(Points mu) := (hm.aleph0_le.trans (Order.le_succ _)).trans_eq hk.symm
  have hkl : #(Points mu) < lam := (hk.trans hcf.symm).trans_lt hl.cof_ord_lt
  refine traces_of_few hm hl hcf hb (D.ladder ho) (fun d hd top tau ht => ?_)
  exact D.few ho hk hk' hkl hb hd top ht

theorem IndexedSquare.traces (hs : IndexedSquare lam mu) (hm : mu.IsSingular)
    (hl : lam.IsSingular) (hcf : lam.ord.cof = Order.succ mu) : TraceCondition mu lam :=
  hs.bounded.traces hm hl hcf

/-- Theorem 1. The local power equality and either square assumption
suffice, without any strong-limit assumption on λ. -/
theorem negative_of_square (hm : mu.IsSingular) (hl : lam.IsSingular)
    (hcf : lam.ord.cof = Order.succ mu) (he : 2 ^ mu = Order.succ mu)
    (hs : SquareWidth lam mu ∨ IndexedSquare lam mu) : Negative lam mu.ord.cof := by
  apply negative_of_traces hm hl hcf he
  exact hs.elim (fun h => h.traces hm hl hcf) (fun h => h.traces hm hl hcf)

end Erdos1218
