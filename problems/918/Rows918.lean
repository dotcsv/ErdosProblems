module

public import RowsHigh918

/-!
# Completing the low coordinates in the small cofinality case

At each remaining level, take a cut with a countable cofinal sequence
that accommodates all tests involving the existing entries and earlier
levels. Fix one representative sequence per cut. Only finitely many
such choices per row are needed, in descending order of levels.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918
namespace Rows

private theorem entries_small (a : Row.{u}) : #(entries a) ≤ ℵ₀ := by
  let v (x : ℕ × ℕ) : Point := ⟨x.1, a x.1 x.2⟩
  refine le_aleph0_iff_set_countable.mpr ((countable_range v).mono ?_)
  rintro ⟨n, y⟩ ⟨i, hi⟩
  change a n i = y at hi
  exact ⟨(n, i), by rw [← hi]⟩

private theorem changed (a : Row.{u}) (n : ℕ) (c : ℕ → Level n) :
    entries (update a n c) ⊆ entries a ∪ Sigma.mk n '' range c := by
  rintro ⟨m, y⟩ ⟨i, hi⟩
  change update a n c m i = y at hi
  by_cases h : m = n
  · subst m
    rw [update_self] at hi
    exact Or.inr ⟨y, ⟨i, hi⟩, rfl⟩
  · rw [update_of_ne h] at hi
    exact Or.inl ⟨i, hi⟩

/-- The choice depends only on the cut, even when many countable
sequences represent the same cut. -/
private theorem representative {n : ℕ} (t : Level.{u} n) :
    ∃ c, (∃ e, Covers e t) → Covers c t := by
  by_cases h : ∃ e, Covers e t
  · exact ⟨h.choose, fun _ => h.choose_spec⟩
  · exact ⟨fun _ => t, fun h' => (h h').elim⟩

/-- Close one more level without disturbing the estimates above it.
At each step of the orbit we can handle all values up to the current
one, since a closed initial segment has size at most ℵₙ. -/
private theorem lower {n : ℕ} (L : Level.{u} n → ℕ → Level n)
    (hL : ∀ t, (∃ e, Covers e t) → Covers (L t) t)
    (F : Finset Point.{u} → Seq.{u}) (a : Row.{u}) (ha : FitsAbove F a (n + 1)) :
    ∃ t, FitsAbove F (update a n (L t)) n := by
  let U (b : Level n) := entries a ∪ Sigma.mk n '' Iic b
  have hU (b : Level n) : #(U b) ≤ ℵ_ (n : Ordinal) :=
    union_small ((entries_small a).trans (aleph0_le_aleph _)) (mk_image_le.trans (closed_init b))
  choose r hr using fun b => test_bound F n (hU b)
  obtain ⟨t, e, he, hstep⟩ := cut r
  have ht := hL t ⟨e, he⟩
  refine ⟨t, fun m hm s hs => ?_⟩
  rcases hm.eq_or_lt with rfl|hlt
  · let Y (b : Level n) := below n ∪ U b
    have hm : Monotone Y := fun _ _ h =>
      union_subset_union_right _ (union_subset_union_right _ (image_mono (Iic_subset_Iic.mpr h)))
    have hcap : ∀ p ∈ s, ∃ b < t, p ∈ Y b := by
      intro p hp
      rcases hs hp with hl | h
      · exact ⟨_, he.1 0, Or.inl hl⟩
      rcases changed a n (L t) h with ho | ⟨y, ⟨i, rfl⟩, rfl⟩
      · exact ⟨_, he.1 0, Or.inr (Or.inl ho)⟩
      · exact ⟨_, ht.1 i, Or.inr (Or.inr ⟨_, mem_Iic.mpr le_rfl, rfl⟩)⟩
    obtain ⟨j, hj⟩ := capture he Y hm s hcap
    obtain ⟨i, hi⟩ := ht.2 _ (hstep j)
    rw [update_self]
    exact ⟨i, (hr (e j) s hj).trans_le hi⟩
  · have hsub : (s : Set Point) ⊆ below m ∪ entries a := by
      intro p hp
      rcases hs hp with hl | h
      · exact Or.inl hl
      rcases changed a n (L t) h with ho | ⟨y, _, rfl⟩
      · exact Or.inr ho
      · exact Or.inl hlt
    rw [update_of_ne hlt.ne']
    exact ha m hlt s hsub

/-- For a given threshold, finitely many downward extensions preserve
the cardinal bound. Each family here is chosen independently of F. -/
private theorem complete (N : ℕ) (A : Set Row.{u}) (hA : #A ≤ ℵ_ (ω + 1)) :
    ∃ B : Set Row.{u}, #B ≤ ℵ_ (ω + 1) ∧ ∀ F : Finset Point.{u} → Seq.{u},
      (∃ a ∈ A, FitsAbove F a N) → ∃ b ∈ B, Hits b F := by
  induction N generalizing A with
  | zero =>
    refine ⟨A, hA, ?_⟩
    rintro F ⟨a, ha, h⟩
    exact ⟨a, ha, fun s hs n => h n (Nat.zero_le n) s (hs.trans subset_union_right)⟩
  | succ n ih =>
    choose L hL using fun t : Level.{u} n => representative t
    let R (p : A × Level n) : Row := update p.1.val n (L p.2)
    have hc : #(Level.{u} n) ≤ ℵ_ (ω + 1) := by
      rw [level_card, aleph_le_aleph, ← Nat.cast_succ]
      exact ((Ordinal.natCast_lt_omega0 _).trans (lt_add_one _)).le
    obtain ⟨B, hB, h⟩ := ih (range R) (mk_range_le.trans (prod_small hA hc))
    refine ⟨B, hB, ?_⟩
    rintro F ⟨a, ha, hfit⟩
    obtain ⟨t, ht⟩ := lower L hL F a hfit
    exact h F ⟨R (⟨a, ha⟩, t), mem_range_self _, ht⟩

end Rows

/-- A small dominating family and the weak guessing principle yield
a fixed family of at most ℵ_{ω+1} rows meeting all finite tests. -/
theorem rich_of_small (hg : Guessing.{u}) (hd : SmallDom.{u}) : Rich.{u} := by
  obtain ⟨A, hA, h⟩ := Rows.high_rows hg hd
  choose B hB hhit using fun N => Rows.complete N A hA
  refine ⟨⋃ N, B N, ?_, fun F => ?_⟩
  · have hsize := mk_iUnion_le_lift B
    simp only [Cardinal.lift_uzero, mk_nat, Cardinal.lift_aleph0] at hsize
    exact hsize.trans ((mul_le_mul' (aleph0_le_aleph _) (ciSup_le' hB)).trans_eq
      (mul_eq_self (aleph0_le_aleph _)))
  · obtain ⟨a, ha, N, hN⟩ := h F
    obtain ⟨b, hb, hhit⟩ := hhit N F ⟨a, ha, hN⟩
    exact ⟨b, mem_iUnion.mpr ⟨N, hb⟩, hhit⟩

end Erdos918
