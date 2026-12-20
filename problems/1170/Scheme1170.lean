module

public import Basics1170

/-!
# The test scheme under CH

At stage `t` the codes in the guard depend only on earlier rows. Thus we
may construct the labels and the thresholds simultaneously, taking `f = h`.
Eventual strict growth implies eventual separation.
-/

@[expose] public section

open Set Cardinal Ordinal
noncomputable section
namespace Erdos1170
namespace Scheme

/-! ## Cardinal bounds -/

private theorem card_K : #K = ℵ₁ := by
  rw [K, mk_toType, card_omega]

private theorem card_initial {n : Ordinal.{0}} (x : (omega n).ToType) :
    #(Iio x) < aleph n := by
  have h := (typein_lt_self x).trans_eq (ord_aleph n).symm
  rw [lt_ord, card_typein] at h
  exact h

theorem countable_initial (y : K) : (Iic y).Countable := by
  rw [← Iio_union_right]
  have h := le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (card_initial y))
  exact h.union (countable_singleton y)

private theorem card_previous (t : L) : #(Iio t) ≤ ℵ₁ := by
  have h := card_initial t
  have he : aleph.{0} 2 = Order.succ ℵ₁ := by
    rw [succ_aleph, one_add_one_eq_two]
  rwa [he, Order.lt_succ_iff] at h

theorem upper_bound {α : Type} [Countable α] (a : α → K) :
    ∃ b : K, ∀ i : α, a i < b := by
  have h : ¬ IsCofinal (range a) := by
    intro hc
    have hle := (Order.cof_le hc).trans (mk_range_le.trans mk_le_aleph0)
    rw [cof_toType, cof_omega_one] at hle
    exact aleph0_lt_aleph_one.not_ge hle
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp h
  exact ⟨b, fun i => hb _ (mem_range_self i)⟩

private theorem card_seqs (ch : continuum.{0} = aleph 1) {α : Type} (h : #α ≤ ℵ₁) :
    #(ℕ → α) ≤ ℵ₁ := by
  rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_nat]
  calc
    _ ≤ ℵ₁ ^ ℵ₀ := power_le_power_right h
    _ = ℵ₁ := by rw [← ch, continuum_power_aleph0]

private theorem card_test (ch : continuum.{0} = aleph 1) : #Test ≤ ℵ₁ := by
  have hTag : #Tag = ℵ₁ := by
    simp only [Tag, mk_prod, Cardinal.lift_id, mk_nat, card_K, mul_eq_self aleph0_lt_aleph_one.le,
      aleph0_mul_eq aleph0_lt_aleph_one.le]
  haveI : Infinite Tag := aleph0_le_mk_iff.mp (aleph0_lt_aleph_one.le.trans_eq hTag.symm)
  exact card_seqs ch ((mk_finset_of_infinite Tag).trans hTag).le

private abbrev Requirement (t : L) := Iio t ⊕ ((ℕ → Iio t) × Test)

private theorem requirements_fit (ch : continuum.{0} = aleph 1) (t : L) :
    Nonempty (Requirement t ↪ K) := by
  rw [← le_def, card_K]
  simp only [Requirement, mk_sum, mk_prod, Cardinal.lift_id]
  exact add_le_of_le aleph0_lt_aleph_one.le (card_previous t)
    (mul_le_of_le aleph0_lt_aleph_one.le (card_seqs ch (card_previous t)) (card_test ch))

private abbrev Patterns (y : K) := {p : Pat // ∀ w ∈ p, w.2 ≤ y}

private theorem countable_patterns (y : K) : Countable (Patterns y) := by
  let P : ℕ × K → Prop := fun w => w.2 ≤ y
  have hP : {w | P w}.Countable := by
    apply Set.Countable.mono _ ((countable_univ (α := ℕ)).prod (countable_initial y))
    intro w h
    exact Set.mem_prod.mpr ⟨mem_univ w.1, h⟩
  haveI : Countable (Subtype P) := hP.to_subtype
  let enc : Patterns y → Finset (Subtype P) := fun p => p.1.subtype P
  have left (p : Patterns y) : (enc p).map (Function.Embedding.subtype P) = p.1 :=
    (Finset.subtype_map P).trans (Finset.filter_true_of_mem p.2)
  have h : Function.Injective enc := by
    intro p q hpq
    apply Subtype.ext
    rw [← left p, ← left q, hpq]
  exact h.countable

/-! ## Simultaneous construction of the labels and activation thresholds -/

private def Dominates {α : Type} (v : α → K → Pat → K) (h : K → K) : Prop :=
  ∀ i : α, ∃ b : K, ∀ y ≥ b, ∀ p : Pat, (∀ w ∈ p, w.2 ≤ y) → v i y p < h y

/-- At coordinate `y`, meet all requirements with index at most `y`,
for all finite patterns whose second coordinates are bounded by `y`. -/
private theorem diagonal {α : Type} (he : Nonempty (α ↪ K)) (v : α → K → Pat → K) :
    ∃ h, Dominates v h := by
  obtain ⟨e⟩ := he
  have aux (y : K) : ∃ b : K, ∀ i : α, e i ≤ y → ∀ p : Pat, (∀ w ∈ p, w.2 ≤ y) →
      v i y p < b := by
    haveI := ((countable_initial y).preimage e.injective).to_subtype
    haveI := countable_patterns y
    obtain ⟨b, hb⟩ := upper_bound
      (fun z : (e ⁻¹' Iic y) × Patterns y => v z.1.1 y z.2.1)
    exact ⟨b, fun i hi p hp => hb (⟨i, hi⟩, ⟨p, hp⟩)⟩
  obtain ⟨h, hh⟩ := Classical.axiomOfChoice aux
  exact ⟨h, fun i => ⟨e i, fun y hy => hh y i hy⟩⟩

private def value (code : Test → K) (t : L) (prev : ∀ s : L, s < t → K → K)
    (q : Requirement t) (y : K) (p : Pat) : K :=
  match q with
  | .inl s => prev s.1 s.2 y
  | .inr z => code (fun i =>
      z.2 i ∪ p.image (fun w => (w.1, w.2, prev (z.1 i).1 (z.1 i).2 w.2)))

/-- Growth uses single predecessors, while the guard uses sequences
of predecessors together with the fixed part of each test. -/
private theorem rows (ch : continuum.{0} = aleph 1) (code : Test → K) :
    ∃ h : L → K → K,
    (∀ s t : L, s < t → ∃ b : K, ∀ y ≥ b, h s y < h t y) ∧
    (∀ (t : L) (s : ℕ → L) (B : Test), (∀ i, s i < t) →
      ∃ b : K, ∀ y ≥ b, ∀ p : Pat, (∀ w ∈ p, w.2 ≤ y) →
        code (fun i => B i ∪ marks h (s i) p) < h t y) := by
  let step (t : L) (prev : ∀ s : L, s < t → K → K) : K → K :=
    (diagonal (requirements_fit ch t) (value code t prev)).choose
  let h := wellFounded_lt.fix (C := fun _ : L => K → K) step
  have hh (t : L) : Dominates (value code t (fun s _ => h s)) (h t) := by
    have ht : h t = step t (fun s _ => h s) :=
      WellFounded.fix_eq (C := fun _ : L => K → K) wellFounded_lt step t
    rw [ht]
    exact (diagonal (requirements_fit ch t) (value code t (fun s _ => h s))).choose_spec
  refine ⟨h, ?_, ?_⟩
  · intro s t hst
    obtain ⟨b, hb⟩ := hh t (.inl ⟨s, hst⟩)
    exact ⟨b, fun y hy => hb y hy ∅ (by simp)⟩
  · intro t s B hs
    exact hh t (.inr (fun i => ⟨s i, hs i⟩, B))

/-! ## Splitting countable families of tests -/

/-- Only the bits on the finite domain are committed. -/
private structure Patch where
  dom : Finset Tag
  bit : Tag → ZMod 2

private def Extends (a b : Patch) : Prop :=
  a.dom ⊆ b.dom ∧ ∀ w ∈ a.dom, b.bit w = a.bit w

private def Forces (a : Patch) (B : Test) : Prop :=
  ∀ g : Tag → ZMod 2, (∀ w ∈ a.dom, g w = a.bit w) →
    ∃ i j : ℕ, parity g (B i) ≠ parity g (B j)

/-- Freeze the bits of `B 0`. A later set has a tag outside the frozen
domain. Flip that one bit if necessary, and freeze the new set as well. -/
private theorem force_split (B : Test) (hB : Function.Injective B) (a : Patch) :
    ∃ b : Patch, Extends a b ∧ Forces b B := by
  let D := a.dom ∪ B 0
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ :=
    (infinite_range_of_injective hB).exists_notMem_finset D.powerset
  obtain ⟨w, hw, hwD⟩ := Finset.not_subset.mp (mt Finset.mem_powerset.mpr hi)
  let d : ZMod 2 := if parity a.bit (B 0) = parity a.bit (B i) then 1 else 0
  have hd : parity a.bit (B 0) ≠ parity a.bit (B i) + d := by
    dsimp [d]
    split
    · rename_i he
      rw [he]
      intro h
      exact one_ne_zero (add_left_cancel (h.symm.trans (add_zero _).symm))
    · simpa
  let f : Tag → ZMod 2 := fun z => a.bit z + if z = w then d else 0
  have hf (z : Tag) (hz : z ∈ D) : f z = a.bit z := by
    have hzw : z ≠ w := fun e => hwD (e ▸ hz)
    simp [f, hzw]
  have hpar : parity f (B i) = parity a.bit (B i) + d := by
    simp [parity, f, Finset.sum_add_distrib, hw]
  refine ⟨⟨D ∪ B i, f⟩, ⟨?_, ?_⟩, ?_⟩
  · exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  · exact fun z hz => hf z (Finset.mem_union_left _ hz)
  · intro g hg
    have h₀ : parity g (B 0) = parity a.bit (B 0) := by
      apply Finset.sum_congr rfl
      intro z hz
      have hzD : z ∈ D := Finset.mem_union_right _ hz
      exact (hg z (Finset.mem_union_left _ hzD)).trans (hf z hzD)
    have hᵢ : parity g (B i) = parity f (B i) :=
      Finset.sum_congr rfl (fun z hz => hg z (Finset.mem_union_right _ hz))
    exact ⟨0, i, by rwa [h₀, hᵢ, hpar]⟩

/-- All patches agree on overlaps. A tag never assigned by the chain gets zero. -/
private theorem patch_limit (a : ℕ → Patch) (ha : ∀ i, Extends (a i) (a (i + 1))) :
    ∃ g : Tag → ZMod 2, ∀ i, ∀ w ∈ (a i).dom, g w = (a i).bit w := by
  have hle (i j : ℕ) (hij : i ≤ j) : Extends (a i) (a j) := by
    induction hij with
    | refl => exact ⟨Finset.Subset.refl _, fun _ _ => rfl⟩
    | @step j _ ih =>
      exact ⟨ih.1.trans (ha j).1, fun w hw => ((ha j).2 w (ih.1 hw)).trans (ih.2 w hw)⟩
  have aux (w : Tag) : ∃ d : ZMod 2, ∀ i, w ∈ (a i).dom → d = (a i).bit w := by
    by_cases h : ∃ j, w ∈ (a j).dom
    · obtain ⟨j, hj⟩ := h
      refine ⟨(a j).bit w, fun i hi => ?_⟩
      rcases le_total i j with hij | hji
      · exact (hle i j hij).2 w hi
      · exact ((hle j i hji).2 w hj).symm
    · exact ⟨0, fun i hi => (h ⟨i, hi⟩).elim⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice aux
  exact ⟨g, fun i w hw => hg w i hw⟩

private theorem splitter (code : Test ↪ K) (m : K) :
    ∃ g : Tag → ZMod 2, ∀ B : Test, Function.Injective B → code B ≤ m →
      ∃ i j : ℕ, parity g (B i) ≠ parity g (B j) := by
  let U := {B : Test | Function.Injective B ∧ code B ≤ m}
  have hU : U.Countable := by
    apply Set.Countable.mono _ ((countable_initial m).preimage code.injective)
    intro B hB
    exact hB.2
  by_cases h : U.Nonempty
  · obtain ⟨B, hB⟩ := Set.Countable.exists_surjective h hU
    let step (n : ℕ) (a : Patch) : Patch :=
      (force_split (B n).1 (B n).2.1 a).choose
    let a : ℕ → Patch := Nat.rec (motive := fun _ => Patch) ⟨∅, fun _ => 0⟩ step
    have ha (n : ℕ) : Extends (a n) (a (n + 1)) ∧ Forces (a (n + 1)) (B n).1 :=
      (force_split (B n).1 (B n).2.1 (a n)).choose_spec
    obtain ⟨g, hg⟩ := patch_limit a (fun n => (ha n).1)
    refine ⟨g, fun T hT hTm => ?_⟩
    obtain ⟨n, hn⟩ := hB ⟨T, hT, hTm⟩
    have hs := (ha n).2 g (hg (n + 1))
    rw [hn] at hs
    exact hs
  · exact ⟨fun _ => 0, fun B hB hm => (h ⟨B, hB, hm⟩).elim⟩

end Scheme

/-- CH suffices for a coding of the tests, simultaneous splitting of
bounded families, and a sequence of labels with growing thresholds. -/
theorem scheme_exists (ch : Cardinal.continuum.{0} = Cardinal.aleph 1) : Nonempty Scheme := by
  obtain ⟨code⟩ := (Cardinal.le_def Test K).mp
    ((Scheme.card_test ch).trans_eq Scheme.card_K.symm)
  obtain ⟨h, hgrow, hguard⟩ := Scheme.rows ch code
  obtain ⟨g, hsplit⟩ := Classical.axiomOfChoice (Scheme.splitter code)
  refine ⟨⟨h, h, g, code, ?_, hgrow, hguard, hsplit⟩⟩
  intro s t hst
  obtain ⟨b, hb⟩ := hgrow s t hst
  exact ⟨b, fun y hy => (hb y hy).ne⟩

end Erdos1170
