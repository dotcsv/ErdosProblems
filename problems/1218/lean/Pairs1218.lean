module

public import Transversal1218

/-!
# The pair lemma at arbitrary singular μ

Formalization by OpenAI Codex. We follow the transversal variant of the
Erdős–Hajnal–Rado pair construction (Theorem 10) used by Svyable and
Ian Qvist. The cofinality of μ is allowed to be countable.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

variable {P K : Type u} {mu : Cardinal.{u}}

theorem position_small {X : Type u} [LinearOrder X] [WellFoundedLT X]
    (c : Cardinal.{u}) : #{x : X | #(Iio x) < c} ≤ c := by
  let A := {x : X | #(Iio x) < c}
  have h : typeLT A ≤ c.ord :=
    part_bound (fun x hx => (mk_le_mk_of_subset inter_subset_right).trans_lt hx)
  simpa only [card_type, card_ord] using card_le_card h

/-- A cofinal family of infinite capacities, with one capacity per color. -/
theorem capacities (hm : mu.IsSingular) (hp : #P = mu.ord.cof) :
    ∃ nu : P → Cardinal.{u}, (∀ p, ℵ₀ ≤ nu p) ∧ (∀ p, nu p < mu) ∧
      ∀ a < mu, ∃ p, a < nu p := by
  let M := mu.ord.ToType
  obtain ⟨A, hA, ha⟩ := Order.exists_cof_eq M
  obtain ⟨e⟩ := Cardinal.eq.mp (hp.trans ((ha.trans (cof_toType _)).symm))
  let f (p : P) : M := (e p).val
  have hm' : ℵ₀ < mu := lt_of_le_of_ne hm.aleph0_le (fun h => not_isSingular_aleph0 (h ▸ hm))
  refine ⟨fun p => max ℵ₀ #(Iio (f p)), fun p => le_max_left ..,
    fun p => max_lt hm' ?_, fun a ha' => ?_⟩
  · simpa only [M, mk_toType, card_ord] using mk_Iio_lt (f p) (by simp [M])
  · have hs : (Order.succ a).ord < typeLT M := by
      rw [type_toType, ord_lt_ord]
      exact hm.isSuccLimit.succ_lt ha'
    obtain ⟨x, hx⟩ := typein_surj LT.lt hs
    obtain ⟨y, hy, hxy⟩ := hA x
    obtain ⟨p, he⟩ := e.surjective ⟨y, hy⟩
    have he' : f p = y := congrArg Subtype.val he
    have hc : #(Iio x) = Order.succ a := by
      have heq := congrArg Ordinal.card hx
      rw [card_typein, card_ord] at heq
      exact heq
    refine ⟨p, lt_of_lt_of_le ?_ (le_max_right ..)⟩
    rw [he']
    exact ((Order.lt_succ a).trans_eq hc.symm).trans_le
      (mk_le_mk_of_subset (fun _ h => lt_of_lt_of_le h hxy))

theorem enumerate (hm : ℵ₀ ≤ mu) (he : 2 ^ mu = #K) :
    ∃ A : K → Set K, ∀ B : Set K, #B = mu → ∃ i, A i = B := by
  have heq : #(mu.out → K) = #K := by
    rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_out, ← he, ← power_mul, mul_eq_self hm]
  obtain ⟨e⟩ := Cardinal.eq.mp heq
  refine ⟨fun i => range (e.symm i), fun B hb => ?_⟩
  obtain ⟨f⟩ := Cardinal.eq.mp ((mk_out mu).trans hb.symm)
  let g (i : mu.out) : K := (f i).val
  refine ⟨e g, ?_⟩
  change range (e.symm (e g)) = B
  rw [e.symm_apply_apply]
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (f i).property
  · intro hx
    obtain ⟨i, hi⟩ := f.surjective ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩

variable [LinearOrder K]

section Allocation
variable [WellFoundedLT K] [IsRegularCardinalOrder K]

/-- The demands already included in b can be assigned to the available
capacities, allowing repeated assignments. -/
theorem allocate (hk : #K = Order.succ mu) {nu : P → Cardinal.{u}}
    (hnu : ∀ a < mu, ∃ p, a < nu p) (A : K → Set K) :
    ∃ I : K → P → Set K, (∀ b p, #(I b p) ≤ nu p) ∧
      (∀ b p x, x ∈ I b p → #(A x) = mu) ∧
      ∀ b x, x < b → #(A x) = mu → A x ⊆ Iio b → ∃ p, x ∈ I b p := by
  let M := mu.ord.ToType
  have emb (b : K) : Nonempty (Iio b ↪ M) := by
    apply (Cardinal.le_def ..).mp
    simpa only [M, mk_toType, card_ord] using
      Order.lt_succ_iff.mp ((mk_Iio_lt b ord_cardinalMk).trans_eq hk)
  let f (b : K) := Classical.choice (emb b)
  let I (b : K) (p : P) := {x | ∃ h : x < b, #(Iio (f b ⟨x, h⟩)) < nu p ∧
    #(A x) = mu ∧ A x ⊆ Iio b}
  refine ⟨I, ?_, ?_, ?_⟩
  · intro b p
    let T := {x : M | #(Iio x) < nu p}
    let g (x : I b p) : T :=
      ⟨f b ⟨x.val, x.property.choose⟩, x.property.choose_spec.1⟩
    have hg : Injective g := by
      intro x y he
      have h : f b ⟨x.val, x.property.choose⟩ = f b ⟨y.val, y.property.choose⟩ :=
        congrArg Subtype.val he
      exact Subtype.ext (congrArg (fun a : Iio b => a.val) ((f b).injective h))
    exact (mk_le_of_injective hg).trans (position_small _)
  · exact fun _ _ _ hx => hx.choose_spec.2.1
  · intro b x hx hs ha
    have h : #(Iio (f b ⟨x, hx⟩)) < mu := by
      simpa only [M, mk_toType, card_ord] using mk_Iio_lt (f b ⟨x, hx⟩) (by simp [M])
    obtain ⟨p, hp⟩ := hnu _ h
    exact ⟨p, hx, hp, hs, ha⟩

end Allocation

/-- Bounded transversals constructed simultaneously by recursion. -/
theorem build_choices (hm : mu.IsSingular) {nu : P → Cardinal.{u}}
    (hi : ∀ p, ℵ₀ ≤ nu p) (hs : ∀ p, nu p < mu)
    (A : K → Set K) (I : K → P → Set K)
    (hI : ∀ b p, #(I b p) ≤ nu p) (hA : ∀ b p x, x ∈ I b p → #(A x) = mu)
    [WellFoundedLT K] :
    ∃ R : K → P → Set K,
      (∀ b p x, x ∈ I b p → ∃ a ∈ A x, a ∈ R b p) ∧
      (∀ b p x y, x < y → y < b → x ∈ R b p → y ∈ R b p → x ∉ R y p) := by
  let W := (p : P) → {U : Set K // #U ≤ nu p}
  have step (b : K) (f : (a : K) → a < b → W) :
      ∃ r : W, (∀ p x, x ∈ I b p → ∃ a ∈ A x, a ∈ (r p).val) ∧
        (∀ p x y, x < y → ∀ h : y < b, x ∈ (r p).val → y ∈ (r p).val → x ∉ (f y h p).val) := by
    let B (p : P) (y : K) := if h : y < b then (f y h p).val else ∅
    have hb (p : P) (y : K) : #(B p y) ≤ nu p := by
      unfold B
      split
      · rename_i h
        exact (f y h p).property
      · simp
    have ha (p : P) (i : I b p) : Order.succ (nu p) < #(A i.val) :=
      (hm.isSuccLimit.succ_lt (hs p)).trans_eq (hA b p i.val i.property).symm
    choose g hg using fun p => transversal (hi p) (hI b p) (fun i => A i.val) (ha p) (B p) (hb p)
    refine ⟨fun p => ⟨range (g p), mk_range_le.trans (hI b p)⟩, ?_, ?_⟩
    · intro p x hx
      exact ⟨g p ⟨x, hx⟩, (hg p).1 ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩
    · rintro p x y hxy hy ⟨i, rfl⟩ ⟨j, rfl⟩
      have hn := (hg p).2 i j (fun h => hxy.ne (congrArg (g p) h))
      unfold B at hn
      rw [dite_eq_left hy] at hn
      exact hn
  let F (b : K) (f : (a : K) → a < b → W) := (step b f).choose
  let r : K → W := wellFounded_lt.fix (C := fun _ => W) F
  have eq (b : K) : r b = F b (fun a _ => r a) := wellFounded_lt.fix_eq F b
  refine ⟨fun b p => (r b p).val, fun b p x hx => ?_, fun b p x y hxy hy => ?_⟩
  · dsimp only
    rw [eq b]
    exact (step b (fun a _ => r a)).choose_spec.1 p x hx
  · dsimp only
    rw [eq b]
    exact (step b (fun a _ => r a)).choose_spec.2 p x y hxy hy


/-- Lemma 2 in relational form. Several colors may witness a pair.
Every individual color is symmetric, loopless and triangle-free. -/
theorem pair_exists [WellFoundedLT K] [IsRegularCardinalOrder K] (hm : mu.IsSingular)
    (hp : #P = mu.ord.cof) (hk : #K = Order.succ mu) (he : 2 ^ mu = #K) :
    Nonempty (Pair K P mu) := by
  obtain ⟨A, hA⟩ := enumerate hm.aleph0_le he
  obtain ⟨nu, hi, hs, hc⟩ := capacities hm hp
  obtain ⟨I, hI, hsize, assign⟩ := allocate hk hc A
  obtain ⟨R, hits, avoid⟩ := build_choices hm hi hs A I hI hsize
  let E (p : P) (x y : K) := (x < y ∧ x ∈ R y p) ∨ (y < x ∧ y ∈ R x p)
  have symm (p : P) (x y : K) (h : E p x y) : E p y x := Or.symm h
  have no (p : P) (x y z : K) (hxy : E p x y) (hx : x < z ∧ x ∈ R z p)
      (hy : y < z ∧ y ∈ R z p) : False := by
    rcases hxy with h|h
    · exact avoid z p x y h.1 hy.1 hx.2 hy.2 h.2
    · exact avoid z p y x h.1 hx.1 hy.2 hx.2 h.2
  refine ⟨⟨E, symm, ?_, ?_⟩⟩
  · intro p x y z hxy hxz hyz
    rcases hxz with h|h <;> rcases hyz with k|k
    · exact no p x y z hxy h k
    · rcases hxy with a|a
      · exact no p x z y (Or.inl h) a k
      · exact (h.1.trans k.1).not_gt a.1
    · rcases hxy with a|a
      · exact (k.1.trans h.1).not_gt a.1
      · exact no p y z x (Or.inl k) a h
    · rcases hxy with a|a
      · exact no p x z y (Or.inr h) a k
      · exact no p y z x (Or.inr k) a h
  · intro B hb
    obtain ⟨x, rfl⟩ := hA B hb
    have hsmall : #(A x) < Order.cof K := by
      rw [Order.cof_eq_cardinalMk, hk, hb]
      exact Order.lt_succ _
    obtain ⟨t, ht⟩ := not_isCofinal_iff.mp
      (show ¬IsCofinal (A x) from fun h => hsmall.not_ge (Order.cof_le h))
    refine ⟨max x t, fun b h => ?_⟩
    obtain ⟨hxb, htb⟩ := max_lt_iff.mp h
    have sub : A x ⊆ Iio b := fun a ha => (ht a ha).trans htb
    obtain ⟨p, hp'⟩ := assign b x hxb hb sub
    obtain ⟨a, ha, ha'⟩ := hits b p x hp'
    exact ⟨a, ha, p, Or.inl ⟨sub ha, ha'⟩⟩

end Erdos1218
