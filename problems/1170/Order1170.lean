module

public import Interfaces1170
public import Mathlib.Analysis.Real.Cardinality

/-!
# The ordinal obstruction in Erdős problem 1170

The arrow below quantifies over all two-colourings of the unordered pairs of
the initial ordinal of cardinality aleph two. A subset witnesses the arrow
when its inherited well-order has the prescribed ordinal type.

Only the CH rectangle construction is passed as a hypothesis. This file
proves both the extraction of a rectangle and the case of failure of CH.
-/

@[expose] public section

open Set Cardinal Ordinal
noncomputable section

namespace Erdos1170

/-- The ordinal product uses the first factor for the type of a block. -/
def target1170 : Ordinal.{0} :=
  Ordinal.omega 1 * Ordinal.omega 1 + Ordinal.omega0 * Ordinal.omega0

/-- Unordered pairs of distinct ordinals below omega two. -/
abbrev Pair1170 := {p : Finset L // p.card = 2}

/-- The positive partition relation for a single ordinal. -/
def arrow1170 (α : Ordinal.{0}) : Prop :=
  ∀ c : Pair1170 → Fin 2, ∃ X : Set L, typeLT X = α ∧
    ∃ z : Fin 2, ∀ p : Pair1170, (↑p.val : Set L) ⊆ X → c p = z

theorem target1170_card : target1170.card = Cardinal.aleph 1 := by
  have h : Cardinal.aleph0.{0} ≤ Cardinal.aleph 1 := aleph0_le_aleph 1
  rw [target1170, Ordinal.card_add, Ordinal.card_mul, Ordinal.card_mul,
    Ordinal.card_omega, Ordinal.card_omega0, Cardinal.mul_eq_self h,
    Cardinal.mul_eq_self (le_refl _), Cardinal.add_eq_left h h]

theorem target1170_lt : target1170 < Ordinal.omega 2 := by
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord, target1170_card, Cardinal.aleph_lt_aleph]
  exact one_lt_two

private theorem no_injection_K_countable {α : Type} [Countable α]
    {f : K → α} (hf : Function.Injective f) : False := by
  have h : #K ≤ Cardinal.aleph0 := (Cardinal.mk_le_of_injective hf).trans mk_le_aleph0
  rw [K, Cardinal.mk_toType, Ordinal.card_omega] at h
  exact (not_le_of_gt aleph0_lt_aleph_one) h

private theorem univ_K_not_countable : ¬ (Set.univ : Set K).Countable := by
  intro hc
  have h := Cardinal.mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp hc)
  rw [K, Cardinal.mk_toType, Ordinal.card_omega] at h
  exact (not_le_of_gt aleph0_lt_aleph_one) h

/-- A thin set has an uncountable trace on at most one block. -/
private theorem thin_row_exclusive {H : K → K → L}
    (hrow : ∀ i, StrictMono (H i))
    (hsep : ∀ i j, i < j → ∀ p q, H i p < H j q)
    {U : Set L} (hU : Thin U) {i j : K} (hij : i < j)
    (hi : ¬(H i ⁻¹' U).Countable) (hj : ¬(H j ⁻¹' U).Countable) : False := by
  have hn : (H j ⁻¹' U).Nonempty := by
    by_contra hn
    exact hj ((Set.not_nonempty_iff_eq_empty.mp hn).symm ▸ Set.countable_empty)
  obtain ⟨q, hq⟩ := hn
  apply hi
  refine ((hU (H j q) hq).preimage (hrow i).injective).mono ?_
  exact fun p hp => ⟨hp, hsep i j hij p q⟩

/-- A copy of the lexicographic square of omega one is outside the sigma ideal. -/
theorem notSmall_blocks1170 (H : K → K → L)
    (hrow : ∀ i, StrictMono (H i))
    (hsep : ∀ i j, i < j → ∀ p q, H i p < H j q) :
    ¬Small (Set.range fun p : K × K => H p.1 p.2) := by
  rintro ⟨U, hthin, hcov⟩
  have hrows : ∀ i, ∃ n, ¬(H i ⁻¹' U n).Countable := by
    intro i
    by_contra! hc
    apply univ_K_not_countable
    refine (Set.countable_iUnion hc).mono ?_
    intro p _
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcov ⟨(i, p), rfl⟩)
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  choose r hr using hrows
  apply no_injection_K_countable (f := r)
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (thin_row_exclusive hrow hsep (hthin (r j)) h (he ▸ hr i) (hr j)).elim
  · exact h
  · exact (thin_row_exclusive hrow hsep (hthin (r i)) h (he.symm ▸ hr j) (hr i)).elim

/-- An order embedding of the two successive squares gives the desired blocks. -/
structure Blocks1170 (X : Set L) where
  H : K → K → L
  T : ℕ → ℕ → L
  head_mem : ∀ i j, H i j ∈ X
  tail_mem : ∀ i j, T i j ∈ X
  row : ∀ i, StrictMono (H i)
  sep : ∀ i j, i < j → ∀ p q, H i p < H j q
  tower : Tower T
  between : ∀ i j m n, H i j < T m n

theorem blocks1170 {X : Set L} (hx : target1170 ≤ typeLT X) :
    Nonempty (Blocks1170 X) := by
  let r := Prod.Lex (α := K) (β := K) (· < ·) (· < ·)
  let s := Prod.Lex (α := ℕ) (β := ℕ) (· < ·) (· < ·)
  have htype : Ordinal.type (Sum.Lex r s) = target1170 := by
    unfold r s target1170 K
    rw [Ordinal.type_sum_lex, Ordinal.type_prod_lex, Ordinal.type_prod_lex,
      Ordinal.type_toType, Ordinal.type_nat_lt]
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp (htype.trans_le hx)
  refine ⟨{
    H := fun i j => (e (.inl (i, j))).val
    T := fun i j => (e (.inr (i, j))).val
    head_mem := fun _ _ => Subtype.property _
    tail_mem := fun _ _ => Subtype.property _
    row := fun i _ _ h => e.map_rel_iff.mpr (.inl (.right i h))
    sep := fun _ _ h p q => e.map_rel_iff.mpr (.inl (.left p q h))
    tower := ⟨fun i _ _ h => e.map_rel_iff.mpr (.inr (.right i h)),
      fun _ _ h p q => e.map_rel_iff.mpr (.inr (.left p q h))⟩
    between := fun i j m n => e.map_rel_iff.mpr (.sep (i, j) (m, n))
  }⟩

/-- On a two-element set take the colour of the smaller point followed by the larger. -/
private def onPairs1170 (c : L → L → ZMod 2) (p : Pair1170) : Fin 2 :=
  let h : p.val.Nonempty := Finset.card_pos.mp (by rw [p.property]; exact zero_lt_two)
  c (p.val.min' h) (p.val.max' h)

/-- A homogeneous set for the unordered colouring is homogeneous on increasing pairs. -/
theorem arrow1170_increasing {α : Ordinal.{0}} (h : arrow1170 α)
    (c : L → L → ZMod 2) :
    ∃ X : Set L, typeLT X = α ∧
      ∃ z : ZMod 2, ∀ a ∈ X, ∀ b ∈ X, a < b → c a b = z := by
  obtain ⟨X, hx, z, hz⟩ := h (onPairs1170 c)
  refine ⟨X, hx, z, ?_⟩
  intro a ha b hb hab
  have he := hz ⟨{a, b}, Finset.card_pair hab.ne⟩
    (by rw [Finset.coe_pair]; exact Set.pair_subset ha hb)
  simp only [onPairs1170, Finset.min'_pair, Finset.max'_pair,
    min_eq_left hab.le, max_eq_right hab.le] at he
  exact he

/-- The rectangle is obtained by cutting a homogeneous copy at the ordinal sum. -/
theorem noRect_negative1170 {c : L → L → ZMod 2} (hc : NoRect c) :
    ¬ arrow1170 target1170 := by
  intro h
  obtain ⟨X, hx, z, hz⟩ := arrow1170_increasing h c
  obtain ⟨B⟩ := blocks1170 hx.ge
  refine hc B.T B.tower _ (notSmall_blocks1170 B.H B.row B.sep) ?_ z ?_
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    exact B.between i j 0 0
  · rintro _ ⟨⟨i, j⟩, rfl⟩ m n
    exact hz _ (B.head_mem i j) _ (B.tail_mem m n) (B.between i j m n)

/-- Disjoint successive open intervals would give uncountably many distinct rationals. -/
private theorem no_strictMono_K_real1170 (g : K → ℝ) (hg : StrictMono g) : False := by
  letI : NoMaxOrder K := by
    unfold K
    rw [← Cardinal.ord_aleph]
    exact Cardinal.noMaxOrder (aleph0_le_aleph _)
  have hq : ∀ i : K, ∃ q : ℚ, g i < q ∧ (q : ℝ) < g (Order.succ i) :=
    fun i => exists_rat_btwn (hg (Order.lt_succ i))
  choose q hq using hq
  apply no_injection_K_countable (f := q)
  apply StrictMono.injective
  intro i j hij
  have h : (q i : ℝ) < q j :=
    (hq i).2.trans_le (hg.monotone (Order.succ_le_of_lt hij)) |>.trans (hq j).1
  exact_mod_cast h

/-- Failure of CH gives an injection of the ordinals below omega two into the reals. -/
private theorem real_embedding1170 (hn : Cardinal.continuum.{0} ≠ Cardinal.aleph 1) :
    Nonempty (L ↪ ℝ) := by
  apply (Cardinal.le_def L ℝ).mp
  rw [L, Cardinal.mk_toType, Ordinal.card_omega, Cardinal.mk_real,
    ← one_add_one_eq_two, ← Cardinal.succ_aleph]
  exact Order.succ_le_of_lt (lt_of_le_of_ne aleph_one_le_continuum hn.symm)

/-- The real comparison colouring excludes the target when CH fails. -/
theorem nonCH_negative1170 (hn : Cardinal.continuum.{0} ≠ Cardinal.aleph 1) :
    ¬ arrow1170 target1170 := by
  obtain ⟨e⟩ := real_embedding1170 hn
  let c : L → L → ZMod 2 := fun a b => if e a < e b then 0 else 1
  intro h
  obtain ⟨X, hx, z, hz⟩ := arrow1170_increasing h c
  obtain ⟨B⟩ := blocks1170 hx.ge
  obtain ⟨k⟩ : Nonempty K := Ordinal.nonempty_toType_iff.mpr (Ordinal.omega_pos 1).ne'
  have hrow : ∀ i j, i < j → c (B.H k i) (B.H k j) = z :=
    fun i j hij => hz _ (B.head_mem k i) _ (B.head_mem k j) (B.row k hij)
  by_cases hz0 : z = 0
  · apply no_strictMono_K_real1170 (fun i => e (B.H k i))
    intro i j hij
    by_contra hnot
    have hbad : (1 : ZMod 2) = 0 :=
      ((if_neg hnot).symm.trans (hrow i j hij)).trans hz0
    exact one_ne_zero hbad
  · apply no_strictMono_K_real1170 (fun i => -e (B.H k i))
    intro i j hij
    apply neg_lt_neg
    have hnot : ¬e (B.H k i) < e (B.H k j) :=
      fun hlt => hz0 ((hrow i j hij).symm.trans (if_pos hlt))
    exact lt_of_le_of_ne (not_lt.mp hnot)
      (e.injective.ne (B.row k hij).ne.symm)

/-- A single ordinal below omega two witnesses the simultaneous failure. -/
theorem negative1170
    (conditional : Cardinal.continuum.{0} = Cardinal.aleph 1 → ∃ c, NoRect c) :
    ¬ arrow1170 target1170 := by
  by_cases h : Cardinal.continuum.{0} = Cardinal.aleph 1
  · obtain ⟨c, hc⟩ := conditional h
    exact noRect_negative1170 hc
  · exact nonCH_negative1170 h

/-- The negation of the simultaneous positive relations asked for in problem 1170. -/
theorem erdos1170
    (conditional : Cardinal.continuum.{0} = Cardinal.aleph 1 → ∃ c, NoRect c) :
    ¬ ∀ α < Ordinal.omega.{0} 2, arrow1170 α :=
  fun h => negative1170 conditional (h target1170 target1170_lt)

end Erdos1170
