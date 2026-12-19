/-
Copyright 2026 Formalization of Erdős Problem 25 Submission 9sdnbe (Unit ANOVA & Maximal Bounds).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Finite-Product Unit Estimates, ANOVA, and Strong Maximal Inequality (`25/9sdnbe`)

Proves unconditionally, using purely elementary finite sums (zero `MeasureTheory`):
1. One-dimensional discrete tree Doob `L²` maximal inequality: `‖M g‖₂² ≤ 4 ‖g‖₂²`,
   proved via the weak-type `(1, 1)` inequality and exact finite-sum telescoping over
   the sorted distinct values of `M g` (plus Cauchy–Schwarz).
2. Finite-product uniform expectation `prodAvg`, conditional box average `condBox`,
   orthogonal ANOVA decomposition `g = ∑_E anova E g` with Parseval's identity
   `prodAvg (g²) = ∑_E prodAvg ((anova E g)²)` and inclusion–exclusion for `condBox`.
3. Strong multi-coordinate maximal inequality `prodAvg ((boxMax E g)²) ≤ 4^|E| prodAvg (g²)`.
4. Instantiation on `unitSet p n = {u < p^n : Nat.Coprime u p}`:
   - `heavy_unit_prob_le`: `Pr(∃ E (|E| ≤ k), ∃ d, condCell E d ω f ≥ η) ≤ 16^k η⁻² E[f]`.
   - `light_unit_sum_le` (equation `(4)`): `∑_{|E| ≤ k} E[Q_E] ≤ 4^{k+1} E[f]`.
-/

@[expose] public section

open scoped BigOperators Classical
open Finset

namespace Erdos25SdnbeUnits

/-! ### 1. Elementary Cauchy–Schwarz and 1D discrete tree Doob `L²` inequality -/

lemma sum_sq_le_four_mul_of_le_two_mul_sum {α : Type*} (s : Finset α) (u v : α → ℝ)
    (hu : ∀ x ∈ s, 0 ≤ u x) (hv : ∀ x ∈ s, 0 ≤ v x)
    (hle : ∑ x ∈ s, u x ^ 2 ≤ 2 * ∑ x ∈ s, u x * v x) :
    ∑ x ∈ s, u x ^ 2 ≤ 4 * ∑ x ∈ s, v x ^ 2 := by
  have hcs : 0 ≤ ∑ x ∈ s, (u x - 2 * v x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, (u x - 2 * v x) ^ 2 =
      ∑ x ∈ s, u x ^ 2 - 4 * ∑ x ∈ s, u x * v x + 4 * ∑ x ∈ s, v x ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have _ := hu; have _ := hv
  linarith

/-- One-coordinate tree filtration: `proj 0` is constant and `proj (d + 1)` refines `proj d`. -/
structure TreeFilt (α : Type*) where
  depth : ℕ
  proj : ℕ → α → ℕ
  nested : ∀ d x y, proj (d + 1) x = proj (d + 1) y → proj d x = proj d y

lemma TreeFilt.nested_le {α : Type*} (F : TreeFilt α) {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    {x y : α} (h : F.proj d₂ x = F.proj d₂ y) : F.proj d₁ x = F.proj d₁ y := by
  induction d₂, hle using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact ih (F.nested m x y h)

/-- Cell containing `x` at level `d`. -/
def TreeFilt.cell {α : Type*} [Fintype α] (F : TreeFilt α) (d : ℕ) (x : α) : Finset α :=
  Finset.univ.filter fun y => F.proj d y = F.proj d x

lemma TreeFilt.mem_cell_self {α : Type*} [Fintype α] (F : TreeFilt α) (d : ℕ) (x : α) :
    x ∈ F.cell d x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

lemma TreeFilt.cell_card_pos {α : Type*} [Fintype α] (F : TreeFilt α) (d : ℕ) (x : α) :
    0 < (F.cell d x).card := Finset.card_pos.mpr ⟨x, F.mem_cell_self d x⟩

lemma TreeFilt.cell_eq_of_proj {α : Type*} [Fintype α] (F : TreeFilt α) (d : ℕ) {x y : α}
    (h : F.proj d y = F.proj d x) : F.cell d y = F.cell d x := by
  ext z; simp only [TreeFilt.cell, Finset.mem_filter, Finset.mem_univ, true_and, h]

/-- Cell average of `g` at level `d`. -/
noncomputable def TreeFilt.cellAvg {α : Type*} [Fintype α] (F : TreeFilt α)
    (d : ℕ) (g : α → ℝ) (x : α) : ℝ :=
  (∑ y ∈ F.cell d x, g y) / ((F.cell d x).card : ℝ)

lemma TreeFilt.cellAvg_nonneg {α : Type*} [Fintype α] (F : TreeFilt α) (d : ℕ) {g : α → ℝ}
    (hg : ∀ x, 0 ≤ g x) (x : α) : 0 ≤ F.cellAvg d g x :=
  div_nonneg (Finset.sum_nonneg fun y _ => hg y) (Nat.cast_nonneg _)

lemma TreeFilt.cellAvg_congr_proj {α : Type*} [Fintype α] (F : TreeFilt α) (d : ℕ) (g : α → ℝ)
    {x y : α} (h : F.proj d y = F.proj d x) : F.cellAvg d g y = F.cellAvg d g x := by
  unfold cellAvg; rw [F.cell_eq_of_proj d h]

/-- One-coordinate maximal function `max_{0 ≤ d ≤ depth} cellAvg d |g| x`. -/
noncomputable def TreeFilt.maxOp {α : Type*} [Fintype α] (F : TreeFilt α) (g : α → ℝ) (x : α) : ℝ :=
  (Finset.range (F.depth + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (fun d => F.cellAvg d (fun y => |g y|) x)

lemma TreeFilt.cellAvg_abs_le_maxOp {α : Type*} [Fintype α] (F : TreeFilt α) {d : ℕ}
    (hd : d ≤ F.depth) (g : α → ℝ) (x : α) :
    F.cellAvg d (fun y => |g y|) x ≤ F.maxOp g x :=
  Finset.le_sup' (fun d => F.cellAvg d (fun y => |g y|) x) (Finset.mem_range.mpr (by omega))

lemma TreeFilt.abs_cellAvg_le_maxOp {α : Type*} [Fintype α] (F : TreeFilt α) {d : ℕ}
    (hd : d ≤ F.depth) (g : α → ℝ) (x : α) :
    |F.cellAvg d g x| ≤ F.maxOp g x := by
  have h1 : |F.cellAvg d g x| ≤ F.cellAvg d (fun y => |g y|) x := by
    unfold cellAvg
    rw [abs_div, abs_of_pos (a := ((F.cell d x).card : ℝ)) (Nat.cast_pos.mpr (F.cell_card_pos d x))]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  exact h1.trans (F.cellAvg_abs_le_maxOp hd g x)

lemma TreeFilt.maxOp_nonneg {α : Type*} [Fintype α] (F : TreeFilt α) (g : α → ℝ) (x : α) :
    0 ≤ F.maxOp g x :=
  (F.cellAvg_nonneg 0 (fun _ => abs_nonneg _) x).trans (F.cellAvg_abs_le_maxOp (Nat.zero_le _) g x)

lemma TreeFilt.maxOp_mono {α : Type*} [Fintype α] (F : TreeFilt α) {g₁ g₂ : α → ℝ}
    (h : ∀ x, |g₁ x| ≤ |g₂ x|) (x : α) : F.maxOp g₁ x ≤ F.maxOp g₂ x := by
  refine Finset.sup'_le _ _ fun d hd => ?_
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => h y) (Nat.cast_nonneg _)).trans ?_
  exact F.cellAvg_abs_le_maxOp (by have := Finset.mem_range.mp hd; omega) g₂ x

/-- Weak-type `(1, 1)` Doob maximal inequality on a finite tree filtration. -/
lemma TreeFilt.weak_maxOp {α : Type*} [Fintype α] (F : TreeFilt α) {g : α → ℝ}
    (hg : ∀ x, 0 ≤ g x) (t : ℝ) :
    t * ((Finset.univ.filter fun x => t < F.maxOp g x).card : ℝ) ≤
      ∑ x ∈ Finset.univ.filter (fun x => t < F.maxOp g x), g x := by
  have hga : ∀ x, |g x| = g x := fun x => abs_of_nonneg (hg x)
  let hit : ℕ → Finset α := fun d => Finset.univ.filter fun x =>
    t < F.cellAvg d g x ∧ ∀ d' < d, F.cellAvg d' g x ≤ t
  have hA_eq : Finset.univ.filter (fun x => t < F.maxOp g x) =
      (Finset.range (F.depth + 1)).biUnion hit := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range, hit]
    constructor
    · intro hlt
      have hex : ∃ d, t < F.cellAvg d g x ∧ d < F.depth + 1 := by
        unfold maxOp at hlt
        have : ∃ d ∈ Finset.range (F.depth + 1), t < F.cellAvg d (fun y => |g y|) x := by
          by_contra hall; push Not at hall
          exact absurd (Finset.sup'_le _ _ hall) (not_le.mpr hlt)
        rcases this with ⟨d, hd, hdg⟩
        simp_rw [hga] at hdg
        exact ⟨d, hdg, Finset.mem_range.mp hd⟩
      let d₀ := Nat.find hex
      have hd₀ := Nat.find_spec hex
      refine ⟨d₀, hd₀.2, hd₀.1, fun d' hd' => ?_⟩
      by_contra hgt
      push Not at hgt
      exact Nat.find_min hex hd' ⟨hgt, hd'.trans hd₀.2⟩
    · rintro ⟨d, hd, hdg, _⟩
      have h1 := F.cellAvg_abs_le_maxOp (by omega : d ≤ F.depth) g x
      simp_rw [hga] at h1
      linarith
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (F.depth + 1)) : Set ℕ) hit := by
    intro d₁ _ d₂ _ hne
    show Disjoint (hit d₁) (hit d₂)
    rw [Finset.disjoint_left]
    intro x h₁ h₂
    simp only [hit, Finset.mem_filter] at h₁ h₂
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [h₂.2.2 d₁ h]
    · linarith [h₁.2.2 d₂ h]
  rw [hA_eq, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.mul_sum, Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum fun d _ => ?_
  -- Partition `hit d` by fiber of `F.proj d`
  let vals := (hit d).image (F.proj d)
  have hfib_eq : ∀ v ∈ vals, (hit d).filter (fun y => F.proj d y = v) =
      Finset.univ.filter (fun y => F.proj d y = v) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hit]
    refine ⟨fun h => h.2, fun hxy => ⟨⟨?_, ?_⟩, hxy⟩⟩
    · rw [F.cellAvg_congr_proj d g hxy]; exact (Finset.mem_filter.mp hx).2.1
    · intro d' hd'
      rw [F.cellAvg_congr_proj d' g (F.nested_le hd'.le hxy)]
      exact (Finset.mem_filter.mp hx).2.2 d' hd'
  have hpart : hit d = vals.biUnion (fun v => (hit d).filter fun y => F.proj d y = v) := by
    ext y; simp only [Finset.mem_biUnion, Finset.mem_filter, vals, Finset.mem_image]
    exact ⟨fun hy => ⟨F.proj d y, ⟨y, hy, rfl⟩, hy, rfl⟩, fun ⟨_, _, hy, _⟩ => hy⟩
  have hvdisj : Set.PairwiseDisjoint (vals : Set ℕ) (fun v => (hit d).filter fun y => F.proj d y = v) := by
    intro v₁ _ v₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro y h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  conv_lhs => rw [hpart]
  conv_rhs => rw [hpart]
  rw [Finset.card_biUnion hvdisj, Nat.cast_sum, Finset.mul_sum, Finset.sum_biUnion hvdisj]
  refine Finset.sum_le_sum fun v hv => ?_
  rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
  rw [hfib_eq (F.proj d x) hv]
  change t * ((F.cell d x).card : ℝ) ≤ ∑ y ∈ F.cell d x, g y
  have hlt := (Finset.mem_filter.mp hx).2.1
  unfold TreeFilt.cellAvg at hlt
  exact ((lt_div_iff₀ (Nat.cast_pos.mpr (F.cell_card_pos d x))).mp hlt).le

/-- Strong `L²` Doob maximal inequality on a finite tree filtration: `∑ (maxOp g)² ≤ 4 ∑ g²`. -/
theorem TreeFilt.strong_maxOp_sq {α : Type*} [Fintype α] (F : TreeFilt α) (g : α → ℝ) :
    ∑ x : α, F.maxOp g x ^ 2 ≤ 4 * ∑ x : α, g x ^ 2 := by
  let gA : α → ℝ := fun x => |g x|
  have hmax_eq : F.maxOp g = F.maxOp gA := by
    funext x; unfold TreeFilt.maxOp; simp [gA]
  have hsq_eq : ∑ x : α, g x ^ 2 = ∑ x : α, gA x ^ 2 :=
    Finset.sum_congr rfl fun x _ => (sq_abs (g x)).symm
  rw [hmax_eq, hsq_eq]
  refine sum_sq_le_four_mul_of_le_two_mul_sum Finset.univ (F.maxOp gA) gA
    (fun x _ => F.maxOp_nonneg gA x) (fun x _ => abs_nonneg _) ?_
  let M : α → ℝ := F.maxOp gA
  let V : Finset ℝ := insert 0 (Finset.univ.image M)
  have hV_ne : V.Nonempty := Finset.insert_nonempty _ _
  let e : Fin V.card ↪o ℝ := V.orderEmbOfFin rfl
  have he_mem : ∀ j : Fin V.card, e j ∈ V := fun j => Finset.orderEmbOfFin_mem V rfl j
  have h0_le_e : ∀ j : Fin V.card, 0 ≤ e j := by
    intro j
    rcases Finset.mem_insert.mp (he_mem j) with h | h
    · linarith
    · rcases Finset.mem_image.mp h with ⟨x, _, hx⟩; rw [← hx]; exact F.maxOp_nonneg gA x
  have he0 : e ⟨0, hV_ne.card_pos⟩ = 0 := by
    have h0V : (0 : ℝ) ∈ V := Finset.mem_insert_self _ _
    have hle : e ⟨0, hV_ne.card_pos⟩ ≤ 0 := by
      have h0r : (0 : ℝ) ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact h0V
      rcases h0r with ⟨k, hk⟩
      rw [← hk]; exact e.monotone (Nat.zero_le k.val)
    linarith [h0_le_e ⟨0, hV_ne.card_pos⟩]
  -- Pad `e` to `ℕ → ℝ` by `t i = if hi : i < V.card then e ⟨i, hi⟩ else 0`
  let tv : ℕ → ℝ := fun i => if hi : i < V.card then e ⟨i, hi⟩ else 0
  have htv0 : tv 0 = 0 := by simp [tv, hV_ne.card_pos, he0]
  have hidx : ∀ x : α, ∃ ix : ℕ, ix < V.card ∧ tv ix = M x := by
    intro x
    have hxV : M x ∈ (V : Set ℝ) := Finset.mem_insert_of_mem (Finset.mem_image_of_mem M (Finset.mem_univ x))
    rw [← Finset.range_orderEmbOfFin V rfl, Set.mem_range] at hxV
    rcases hxV with ⟨j, hj⟩
    exact ⟨j.val, j.isLt, by simp only [tv, dite_eq_left_of_eq_true (eq_true j.isLt)]; exact hj⟩
  have hstep : ∀ j ∈ Finset.range (V.card - 1),
      (tv (j + 1) ^ 2 - tv j ^ 2) * ((Finset.univ.filter fun x => tv (j + 1) ≤ M x).card : ℝ) ≤
      2 * (tv (j + 1) - tv j) * ∑ x ∈ Finset.univ.filter (fun x => tv (j + 1) ≤ M x), gA x := by
    intro j hj
    have hjlt : j + 1 < V.card := by rw [Finset.mem_range] at hj; omega
    have hjlt0 : j < V.card := by omega
    have hlt : tv j < tv (j + 1) := by
      simp only [tv, dite_eq_left_of_eq_true (eq_true hjlt0), dite_eq_left_of_eq_true (eq_true hjlt)]
      exact e.strictMono (by exact Nat.lt_succ_self j)
    let mid := (tv j + tv (j + 1)) / 2
    have hfilt : Finset.univ.filter (fun x => mid < M x) = Finset.univ.filter (fun x => tv (j + 1) ≤ M x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hidx x with ⟨ix, hix, hix_eq⟩; rw [← hix_eq]
      constructor
      · intro hm
        by_contra hnot
        push Not at hnot
        have hix_le : ix ≤ j := by
          by_contra hgt; push Not at hgt
          have : tv (j + 1) ≤ tv ix := by
            simp only [tv, dite_eq_left_of_eq_true (eq_true hjlt), dite_eq_left_of_eq_true (eq_true hix)]
            exact e.monotone (by exact hgt)
          linarith
        have : tv ix ≤ tv j := by
          simp only [tv, dite_eq_left_of_eq_true (eq_true hix), dite_eq_left_of_eq_true (eq_true hjlt0)]
          exact e.monotone hix_le
        dsimp [mid] at hm; linarith
      · intro hge; dsimp [mid]; linarith
    have hwk := F.weak_maxOp (fun x => abs_nonneg (g x)) mid
    change mid * ((Finset.univ.filter fun x => mid < M x).card : ℝ) ≤
      ∑ x ∈ Finset.univ.filter (fun x => mid < M x), gA x at hwk
    rw [hfilt] at hwk
    have hmul := mul_le_mul_of_nonneg_left hwk (show 0 ≤ 2 * (tv (j + 1) - tv j) by linarith)
    have hmid_eq : 2 * (tv (j + 1) - tv j) * mid = tv (j + 1) ^ 2 - tv j ^ 2 := by dsimp [mid]; ring
    rw [← mul_assoc, hmid_eq] at hmul; exact hmul
  have hsum_step := Finset.sum_le_sum hstep
  have htel : ∀ (f : ℕ → ℝ) (hf0 : f 0 = 0) (w : α → ℝ),
      ∑ j ∈ Finset.range (V.card - 1),
        (f (j + 1) - f j) * ∑ x ∈ Finset.univ.filter (fun x => tv (j + 1) ≤ M x), w x =
      ∑ x : α, w x * f (Classical.choose (hidx x)) := by
    intro f hf0 w
    calc _ = ∑ j ∈ Finset.range (V.card - 1), ∑ x : α,
            if tv (j + 1) ≤ M x then w x * (f (j + 1) - f j) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      _ = ∑ x : α, ∑ j ∈ Finset.range (V.card - 1),
            if tv (j + 1) ≤ M x then w x * (f (j + 1) - f j) else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          set ix := Classical.choose (hidx x)
          have hix := Classical.choose_spec (hidx x)
          rw [← Finset.sum_filter]
          have hfeq : (Finset.range (V.card - 1)).filter (fun j => tv (j + 1) ≤ M x) = Finset.range ix := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]
            rw [← hix.2]
            constructor
            · rintro ⟨hj, hle⟩
              simp only [tv, dite_eq_left_of_eq_true (eq_true (by omega : j + 1 < V.card)), dite_eq_left_of_eq_true (eq_true hix.1)] at hle
              have := e.le_iff_le.mp hle; exact this
            · intro hj
              refine ⟨by omega, ?_⟩
              simp only [tv, dite_eq_left_of_eq_true (eq_true (by omega : j + 1 < V.card)), dite_eq_left_of_eq_true (eq_true hix.1)]
              exact e.monotone (by exact hj)
          rw [hfeq, ← Finset.mul_sum, Finset.sum_range_sub f ix, hf0, sub_zero]
  have hlhs := htel (fun i => tv i ^ 2) (by simp [htv0]) (fun _ => 1)
  have hrhs := htel tv htv0 gA
  have hlhs' : ∑ j ∈ Finset.range (V.card - 1),
      (tv (j + 1) ^ 2 - tv j ^ 2) * ((Finset.univ.filter fun x => tv (j + 1) ≤ M x).card : ℝ) =
      ∑ x : α, M x ^ 2 := by
    have : ∑ j ∈ Finset.range (V.card - 1),
        (tv (j + 1) ^ 2 - tv j ^ 2) * ∑ _x ∈ Finset.univ.filter (fun x => tv (j + 1) ≤ M x), (1 : ℝ) =
        ∑ x : α, 1 * tv (Classical.choose (hidx x)) ^ 2 := hlhs
    simpa [fun x => (Classical.choose_spec (hidx x)).2] using this
  have hrhs' : ∑ j ∈ Finset.range (V.card - 1),
      2 * (tv (j + 1) - tv j) * ∑ x ∈ Finset.univ.filter (fun x => tv (j + 1) ≤ M x), gA x =
      2 * ∑ x : α, M x * gA x := by
    have h2 : ∑ j ∈ Finset.range (V.card - 1),
        2 * (tv (j + 1) - tv j) * ∑ x ∈ Finset.univ.filter (fun x => tv (j + 1) ≤ M x), gA x =
        2 * ∑ j ∈ Finset.range (V.card - 1),
          (tv (j + 1) - tv j) * ∑ x ∈ Finset.univ.filter (fun x => tv (j + 1) ≤ M x), gA x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h2, hrhs]; congr 1
    refine Finset.sum_congr rfl fun x _ => by rw [(Classical.choose_spec (hidx x)).2, mul_comm]
  linarith

/-! ### 2. Finite-product uniform averages, ANOVA decomposition, and strong maximal inequality -/

section ProdSpace
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]

/-- Uniform expectation on the finite product `∀ i, α i`. -/
noncomputable def prodAvg (g : (∀ i, α i) → ℝ) : ℝ :=
  (∑ ω : ∀ i, α i, g ω) / ((Fintype.card (∀ i, α i) : ℕ) : ℝ)

lemma prodCard_pos : (0 : ℝ) < (Fintype.card (∀ i, α i) : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma prodAvg_nonneg {g : (∀ i, α i) → ℝ} (hg : ∀ ω, 0 ≤ g ω) : 0 ≤ prodAvg g :=
  div_nonneg (Finset.sum_nonneg fun ω _ => hg ω) prodCard_pos.le

lemma prodAvg_mono {g₁ g₂ : (∀ i, α i) → ℝ} (h : ∀ ω, g₁ ω ≤ g₂ ω) :
    prodAvg g₁ ≤ prodAvg g₂ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) prodCard_pos.le

lemma prodAvg_add (g₁ g₂ : (∀ i, α i) → ℝ) :
    prodAvg (fun ω => g₁ ω + g₂ ω) = prodAvg g₁ + prodAvg g₂ := by
  unfold prodAvg; rw [Finset.sum_add_distrib, add_div]

lemma prodAvg_mul_const (c : ℝ) (g : (∀ i, α i) → ℝ) :
    prodAvg (fun ω => c * g ω) = c * prodAvg g := by
  unfold prodAvg; rw [← Finset.mul_sum, mul_div_assoc]

lemma prodAvg_const (c : ℝ) : prodAvg (fun _ : ∀ i, α i => c) = c := by
  unfold prodAvg; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (prodCard_pos (α := α)).ne']

lemma prodAvg_sum {β : Type*} (s : Finset β) (g : β → (∀ i, α i) → ℝ) :
    prodAvg (fun ω => ∑ b ∈ s, g b ω) = ∑ b ∈ s, prodAvg (g b) := by
  unfold prodAvg; rw [Finset.sum_comm, Finset.sum_div]

/-- Single-coordinate averaging `E_i g`. -/
noncomputable def avgCoord (i : ι) (g : (∀ j, α j) → ℝ) (ω : ∀ j, α j) : ℝ :=
  (∑ u : α i, g (Function.update ω i u)) / (Fintype.card (α i) : ℝ)

lemma avgCoord_update (i : ι) (g : (∀ j, α j) → ℝ) (ω : ∀ j, α j) (u : α i) :
    avgCoord i g (Function.update ω i u) = avgCoord i g ω := by
  unfold avgCoord; simp

/-- Helper: update via `Equiv.piSplitAt`. -/
private lemma update_piSplitAt_symm (i : ι) (x u : α i) (y : ∀ j : {j // j ≠ i}, α j) :
    Function.update ((Equiv.piSplitAt i α).symm (x, y)) i u =
      (Equiv.piSplitAt i α).symm (u, y) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Fubini for `avgCoord`: `prodAvg (avgCoord i g) = prodAvg g`. -/
lemma prodAvg_avgCoord (i : ι) (g : (∀ j, α j) → ℝ) : prodAvg (avgCoord i g) = prodAvg g := by
  unfold prodAvg avgCoord
  have hci : (0 : ℝ) < Fintype.card (α i) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ ω : ∀ j, α j, ∑ u : α i, g (Function.update ω i u) =
      (Fintype.card (α i) : ℝ) * ∑ ω : ∀ j, α j, g ω := by
    let e := Equiv.piSplitAt i α
    calc ∑ ω : ∀ j, α j, ∑ u : α i, g (Function.update ω i u)
        = ∑ p : α i × (∀ j : {j // j ≠ i}, α j), ∑ u : α i, g (Function.update (e.symm p) i u) :=
          (Equiv.sum_comp e.symm _).symm
      _ = ∑ x : α i, ∑ y : (∀ j : {j // j ≠ i}, α j), ∑ u : α i, g (e.symm (u, y)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by rw [update_piSplitAt_symm]
      _ = (Fintype.card (α i) : ℝ) *
            ∑ u : α i, ∑ y : (∀ j : {j // j ≠ i}, α j), g (e.symm (u, y)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm]
      _ = (Fintype.card (α i) : ℝ) * ∑ ω : ∀ j, α j, g ω := by
          congr 1
          rw [← Equiv.sum_comp e.symm g, Fintype.sum_prod_type]
  rw [← Finset.sum_div, hsum, mul_div_cancel_left₀ _ hci.ne']

lemma avgCoord_of_indep (i : ι) {g : (∀ j, α j) → ℝ}
    (hg : ∀ ω u, g (Function.update ω i u) = g ω) (ω : ∀ j, α j) :
    avgCoord i g ω = g ω := by
  unfold avgCoord
  simp_rw [hg]
  have hci : (Fintype.card (α i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hci]

lemma avgCoord_mul_const (i : ι) (c : ℝ) (g : (∀ j, α j) → ℝ) (ω : ∀ j, α j) :
    avgCoord i (fun ω' => c * g ω') ω = c * avgCoord i g ω := by
  unfold avgCoord; rw [← Finset.mul_sum, mul_div_assoc]

lemma avgCoord_sum {β : Type*} (i : ι) (s : Finset β) (g : β → (∀ j, α j) → ℝ) (ω : ∀ j, α j) :
    avgCoord i (fun ω' => ∑ b ∈ s, g b ω') ω = ∑ b ∈ s, avgCoord i (g b) ω := by
  unfold avgCoord; rw [Finset.sum_comm, Finset.sum_div]

lemma avgCoord_mul_right_of_indep (i : ι) (f : (∀ j, α j) → ℝ) {g : (∀ j, α j) → ℝ}
    (hg : ∀ ω u, g (Function.update ω i u) = g ω) (ω : ∀ j, α j) :
    avgCoord i (fun ω' => f ω' * g ω') ω = avgCoord i f ω * g ω := by
  unfold avgCoord
  simp_rw [hg]
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

lemma prodAvg_mul_eq_zero_of_avgCoord_zero (i : ι) {f g : (∀ j, α j) → ℝ}
    (hf : ∀ ω, avgCoord i f ω = 0) (hg : ∀ ω u, g (Function.update ω i u) = g ω) :
    prodAvg (fun ω => f ω * g ω) = 0 := by
  rw [← prodAvg_avgCoord i]
  have hz : ∀ ω, avgCoord i (fun ω' => f ω' * g ω') ω = 0 := fun ω => by
    rw [avgCoord_mul_right_of_indep i f hg, hf, zero_mul]
  have hfun : avgCoord i (fun ω' => f ω' * g ω') = fun _ => 0 := funext hz
  rw [hfun]; exact prodAvg_const 0

/-- Single-coordinate cell average along a tree filtration. -/
noncomputable def cellAvgCoord (i : ι) (Fi : TreeFilt (α i)) (di : ℕ)
    (g : (∀ j, α j) → ℝ) (ω : ∀ j, α j) : ℝ :=
  Fi.cellAvg di (fun u => g (Function.update ω i u)) (ω i)

lemma cellAvgCoord_of_indep (i : ι) (Fi : TreeFilt (α i)) (di : ℕ) {g : (∀ j, α j) → ℝ}
    (hg : ∀ ω u, g (Function.update ω i u) = g ω) (ω : ∀ j, α j) :
    cellAvgCoord i Fi di g ω = g ω := by
  unfold cellAvgCoord TreeFilt.cellAvg
  simp_rw [hg]
  have hc : ((Fi.cell di (ω i)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fi.cell_card_pos di (ω i)).ne'
  simp [hc]

lemma abs_cellAvgCoord_le (i : ι) (Fi : TreeFilt (α i)) (di : ℕ) {g M : (∀ j, α j) → ℝ}
    (h : ∀ ω, |g ω| ≤ M ω) (ω : ∀ j, α j) :
    |cellAvgCoord i Fi di g ω| ≤ cellAvgCoord i Fi di M ω := by
  unfold cellAvgCoord TreeFilt.cellAvg
  rw [abs_div, abs_of_pos (a := ((Fi.cell di (ω i)).card : ℝ)) (Nat.cast_pos.mpr (Fi.cell_card_pos di (ω i)))]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => h _)

/-- Single-coordinate maximal operator along a tree filtration. -/
noncomputable def maxCoord (i : ι) (Fi : TreeFilt (α i))
    (g : (∀ j, α j) → ℝ) (ω : ∀ j, α j) : ℝ :=
  Fi.maxOp (fun u => g (Function.update ω i u)) (ω i)

lemma maxCoord_nonneg (i : ι) (Fi : TreeFilt (α i)) (g : (∀ j, α j) → ℝ) (ω : ∀ j, α j) :
    0 ≤ maxCoord i Fi g ω := Fi.maxOp_nonneg _ _

lemma cellAvgCoord_le_maxCoord (i : ι) (Fi : TreeFilt (α i)) {di : ℕ} (hdi : di ≤ Fi.depth)
    {M : (∀ j, α j) → ℝ} (hM : ∀ ω, 0 ≤ M ω) (ω : ∀ j, α j) :
    cellAvgCoord i Fi di M ω ≤ maxCoord i Fi M ω := by
  have h1 := Fi.cellAvg_abs_le_maxOp hdi (fun u => M (Function.update ω i u)) (ω i)
  simpa [cellAvgCoord, maxCoord, fun u => abs_of_nonneg (hM (Function.update ω i u))] using h1

lemma prodAvg_maxCoord_sq_le (i : ι) (Fi : TreeFilt (α i)) (g : (∀ j, α j) → ℝ) :
    prodAvg (fun ω => maxCoord i Fi g ω ^ 2) ≤ 4 * prodAvg (fun ω => g ω ^ 2) := by
  unfold prodAvg
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ prodCard_pos.le
  let e := Equiv.piSplitAt i α
  rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have h1 := Fi.strong_maxOp_sq (fun u => g (e.symm (u, y)))
  convert h1 using 2
  · simp [maxCoord, update_piSplitAt_symm, e]

/-- Fiber varying coordinates in `S`, keeping coordinates outside `S` fixed. -/
noncomputable def fiberOff (S : Finset ι) (ω : ∀ i, α i) : Finset (∀ i, α i) :=
  Finset.univ.filter fun ω' => ∀ i ∉ S, ω' i = ω i

noncomputable def avgSet (S : Finset ι) (g : (∀ i, α i) → ℝ) (ω : ∀ i, α i) : ℝ :=
  (∑ ω' ∈ fiberOff S ω, g ω') / ((fiberOff S ω).card : ℝ)

lemma avgSet_empty (g : (∀ i, α i) → ℝ) (ω : ∀ i, α i) : avgSet ∅ g ω = g ω := by
  have hf : fiberOff (∅ : Finset ι) ω = {ω} := by
    ext ω'; simp only [fiberOff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, not_false_eq_true, forall_const, Finset.mem_singleton, funext_iff]
  simp [avgSet, hf]

lemma avgSet_univ (g : (∀ i, α i) → ℝ) (ω : ∀ i, α i) : avgSet Finset.univ g ω = prodAvg g := by
  have hf : fiberOff (Finset.univ : Finset ι) ω = Finset.univ := by ext ω'; simp [fiberOff]
  simp [avgSet, prodAvg, hf]

lemma avgSet_update_of_mem {S : Finset ι} {i : ι} (hi : i ∈ S)
    (g : (∀ j, α j) → ℝ) (ω : ∀ j, α j) (u : α i) :
    avgSet S g (Function.update ω i u) = avgSet S g ω := by
  have hf : fiberOff S (Function.update ω i u) = fiberOff S ω := by
    ext ω'; simp only [fiberOff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall₂_congr fun j hj => by rw [Function.update_of_ne (fun (h : j = i) => hj (h ▸ hi))]
  simp [avgSet, hf]

/-- Generalized box: for `i ∈ E`, match `(F i).proj (d i)`; for `i ∈ S`, vary freely;
for `i ∉ E ∪ S`, keep fixed at `ω i`. -/
noncomputable def genBox (F : ∀ i, TreeFilt (α i)) (E S : Finset ι) (d : ι → ℕ) (ω : ∀ i, α i) :
    Finset (∀ i, α i) :=
  Finset.univ.filter fun ω' =>
    (∀ i ∈ E, (F i).proj (d i) (ω' i) = (F i).proj (d i) (ω i)) ∧
    (∀ i, i ∉ E → i ∉ S → ω' i = ω i)

lemma mem_genBox_self (F : ∀ i, TreeFilt (α i)) (E S : Finset ι) (d : ι → ℕ) (ω : ∀ i, α i) :
    ω ∈ genBox F E S d ω :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl, fun _ _ _ => rfl⟩

lemma genBox_card_pos (F : ∀ i, TreeFilt (α i)) (E S : Finset ι) (d : ι → ℕ) (ω : ∀ i, α i) :
    0 < (genBox F E S d ω).card := Finset.card_pos.mpr ⟨ω, mem_genBox_self F E S d ω⟩

noncomputable def genBoxAvg (F : ∀ i, TreeFilt (α i)) (E S : Finset ι) (d : ι → ℕ)
    (g : (∀ i, α i) → ℝ) (ω : ∀ i, α i) : ℝ :=
  (∑ ω' ∈ genBox F E S d ω, g ω') / ((genBox F E S d ω).card : ℝ)

private lemma avg_filter_split (i : ι) (A : Finset (α i))
    (B : Finset (∀ j : {j // j ≠ i}, α j)) (C : Finset (∀ j, α j))
    (hC : ∀ ω', ω' ∈ C ↔ (Equiv.piSplitAt i α ω').1 ∈ A ∧ (Equiv.piSplitAt i α ω').2 ∈ B)
    (g : (∀ j, α j) → ℝ) :
    (∑ ω' ∈ C, g ω') = ∑ u ∈ A, ∑ y ∈ B, g ((Equiv.piSplitAt i α).symm (u, y)) ∧
      C.card = A.card * B.card := by
  let e := Equiv.piSplitAt i α
  have hbij : ∑ ω' ∈ C, g ω' = ∑ p ∈ A ×ˢ B, g (e.symm p) := by
    refine Finset.sum_bij (fun ω' _ => e ω') ?_ ?_ ?_ ?_
    · intro ω' hω'; exact Finset.mem_product.mpr ((hC ω').mp hω')
    · intro ω₁ _ ω₂ _ h; exact e.injective h
    · intro p hp
      exact ⟨e.symm p, (hC _).mpr (by rw [e.apply_symm_apply]; exact Finset.mem_product.mp hp),
        e.apply_symm_apply p⟩
    · intro ω' _; simp
  have hcard : C.card = (A ×ˢ B).card := by
    refine Finset.card_bij (fun ω' _ => e ω') ?_ ?_ ?_
    · intro ω' hω'; exact Finset.mem_product.mpr ((hC ω').mp hω')
    · intro ω₁ _ ω₂ _ h; exact e.injective h
    · intro p hp
      exact ⟨e.symm p, (hC _).mpr (by rw [e.apply_symm_apply]; exact Finset.mem_product.mp hp),
        e.apply_symm_apply p⟩
  exact ⟨hbij.trans (Finset.sum_product _ _ _), hcard.trans (Finset.card_product _ _)⟩

lemma avgSet_insert {S : Finset ι} {i : ι} (hi : i ∉ S)
    (g : (∀ j, α j) → ℝ) (ω : ∀ j, α j) :
    avgSet (insert i S) g ω = avgCoord i (avgSet S g) ω := by
  let e := Equiv.piSplitAt i α
  let B := Finset.univ.filter fun y : (∀ j : {j // j ≠ i}, α j) =>
    ∀ j : {j // j ≠ i}, j.val ∉ S → y j = ω j.val
  have hsp1 := avg_filter_split i Finset.univ B (fiberOff (insert i S) ω) (fun ω' => by
    simp only [fiberOff, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h j hj; exact h j.val (by push Not; exact ⟨j.property, hj⟩)
    · intro h j hj; push Not at hj; exact h ⟨j, hj.1⟩ hj.2) g
  have hfib_u : ∀ u : α i,
      avgSet S g (Function.update ω i u) = (∑ y ∈ B, g (e.symm (u, y))) / (B.card : ℝ) := by
    intro u
    have hsp := avg_filter_split i {u} B (fiberOff S (Function.update ω i u)) (fun ω' => by
      simp only [fiberOff, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        exact ⟨by simpa using h i hi,
          fun j hj => by simpa [Function.update_of_ne j.property] using h j.val hj⟩
      · rintro ⟨hu, hy⟩ j hj
        by_cases hji : j = i
        · subst hji; simpa using hu
        · simpa [Function.update_of_ne hji] using hy ⟨j, hji⟩ hj) g
    have hsp1' := hsp.1; rw [Finset.sum_singleton] at hsp1'
    have hsp2' := hsp.2; rw [Finset.card_singleton, one_mul] at hsp2'
    unfold avgSet; rw [hsp1', hsp2']
  unfold avgCoord
  simp_rw [hfib_u]
  unfold avgSet
  rw [hsp1.1, hsp1.2]
  rw [← Finset.sum_div, div_div, Nat.cast_mul, Finset.card_univ, mul_comm]

lemma genBoxAvg_insert_left (F : ∀ i, TreeFilt (α i)) {E S : Finset ι} {i : ι}
    (hiE : i ∉ E) (hiS : i ∉ S) (d : ι → ℕ) (g : (∀ j, α j) → ℝ) (ω : ∀ j, α j) :
    genBoxAvg F (insert i E) S d g ω = cellAvgCoord i (F i) (d i) (genBoxAvg F E S d g) ω := by
  let e := Equiv.piSplitAt i α
  let A := (F i).cell (d i) (ω i)
  let B := Finset.univ.filter fun y : (∀ j : {j // j ≠ i}, α j) =>
    (∀ j : {j // j ≠ i}, j.val ∈ E → (F j.val).proj (d j.val) (y j) = (F j.val).proj (d j.val) (ω j.val)) ∧
    (∀ j : {j // j ≠ i}, j.val ∉ E → j.val ∉ S → y j = ω j.val)
  have hsp1 := avg_filter_split i A B (genBox F (insert i E) S d ω) (fun ω' => by
    simp only [genBox, A, TreeFilt.cell, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1 i (Or.inl rfl), fun j hj => h1 j.val (Or.inr hj),
        fun j hj1 hj2 => h2 j.val (by push Not; exact ⟨j.property, hj1⟩) hj2⟩
    · rintro ⟨hp, hq1, hq2⟩
      refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
      · rcases hj with rfl | hj
        · exact hp
        · exact hq1 ⟨j, fun h => hiE (h ▸ hj)⟩ hj
      · push Not at hj1; exact hq2 ⟨j, hj1.1⟩ hj1.2 hj2) g
  have hgb_u : ∀ u : α i,
      genBoxAvg F E S d g (Function.update ω i u) = (∑ y ∈ B, g (e.symm (u, y))) / (B.card : ℝ) := by
    intro u
    have hsp := avg_filter_split i {u} B (genBox F E S d (Function.update ω i u)) (fun ω' => by
      simp only [genBox, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by simpa using h2 i hiE hiS,
          fun j hj => by simpa [Function.update_of_ne j.property] using h1 j.val hj,
          fun j hj1 hj2 => by simpa [Function.update_of_ne j.property] using h2 j.val hj1 hj2⟩
      · rintro ⟨hu, hq1, hq2⟩
        refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
        · simpa [Function.update_of_ne (fun (h : j = i) => hiE (h ▸ hj))] using
            hq1 ⟨j, fun h => hiE (h ▸ hj)⟩ hj
        · by_cases hji : j = i
          · subst hji; simpa using hu
          · simpa [Function.update_of_ne hji] using hq2 ⟨j, hji⟩ hj1 hj2) g
    have hsp1' := hsp.1; rw [Finset.sum_singleton] at hsp1'
    have hsp2' := hsp.2; rw [Finset.card_singleton, one_mul] at hsp2'
    unfold genBoxAvg; rw [hsp1', hsp2']
  unfold cellAvgCoord TreeFilt.cellAvg
  simp_rw [hgb_u]
  unfold genBoxAvg
  rw [hsp1.1, hsp1.2]
  change (∑ u ∈ A, ∑ y ∈ B, g (e.symm (u, y))) / (((A.card * B.card : ℕ) : ℝ)) =
    (∑ u ∈ A, (∑ y ∈ B, g (e.symm (u, y))) / (B.card : ℝ)) / (A.card : ℝ)
  rw [← Finset.sum_div, div_div, Nat.cast_mul, mul_comm]

lemma genBoxAvg_empty_left (F : ∀ i, TreeFilt (α i)) (S : Finset ι) (d : ι → ℕ)
    (g : (∀ i, α i) → ℝ) (ω : ∀ i, α i) :
    genBoxAvg F ∅ S d g ω = avgSet S g ω := by
  have heq : genBox F ∅ S d ω = fiberOff S ω := by ext ω'; simp [genBox, fiberOff]
  simp [genBoxAvg, avgSet, heq]

/-- Box average restricting `i ∈ E` to its level-`d i` cell and fixing `i ∉ E`. -/
noncomputable def cellBoxAvg (F : ∀ i, TreeFilt (α i)) (E : Finset ι) (d : ι → ℕ)
    (g : (∀ i, α i) → ℝ) (ω : ∀ i, α i) : ℝ :=
  genBoxAvg F E ∅ d g ω

/-- Unit box `∀ i ∈ E, (F i).proj (d i) (ω' i) = (F i).proj (d i) (ω i)`. -/
noncomputable def boxSet (F : ∀ i, TreeFilt (α i)) (E : Finset ι) (d : ι → ℕ) (ω : ∀ i, α i) :
    Finset (∀ i, α i) :=
  genBox F E Eᶜ d ω

lemma mem_boxSet_iff (F : ∀ i, TreeFilt (α i)) (E : Finset ι) (d : ι → ℕ) (ω ω' : ∀ i, α i) :
    ω' ∈ boxSet F E d ω ↔ ∀ i ∈ E, (F i).proj (d i) (ω' i) = (F i).proj (d i) (ω i) := by
  simp only [boxSet, genBox, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ h1 h2 => absurd h2 h1⟩⟩

lemma boxSet_card_pos (F : ∀ i, TreeFilt (α i)) (E : Finset ι) (d : ι → ℕ) (ω : ∀ i, α i) :
    0 < (boxSet F E d ω).card := genBox_card_pos F E Eᶜ d ω

/-- Conditional expectation of `g` on the box `boxSet F E d ω`. -/
noncomputable def condBox (F : ∀ i, TreeFilt (α i)) (E : Finset ι) (d : ι → ℕ)
    (g : (∀ i, α i) → ℝ) (ω : ∀ i, α i) : ℝ :=
  genBoxAvg F E Eᶜ d g ω

lemma condBox_nonneg (F : ∀ i, TreeFilt (α i)) (E : Finset ι) (d : ι → ℕ)
    {g : (∀ i, α i) → ℝ} (hg : ∀ ω, 0 ≤ g ω) (ω : ∀ i, α i) : 0 ≤ condBox F E d g ω :=
  div_nonneg (Finset.sum_nonneg fun _ _ => hg _) (Nat.cast_nonneg _)

lemma cellBoxAvg_empty (F : ∀ i, TreeFilt (α i)) (d : ι → ℕ) (g : (∀ i, α i) → ℝ) (ω : ∀ i, α i) :
    cellBoxAvg F ∅ d g ω = g ω := by
  rw [cellBoxAvg, genBoxAvg_empty_left, avgSet_empty]

lemma cellBoxAvg_insert (F : ∀ i, TreeFilt (α i)) {E : Finset ι} {i : ι} (hi : i ∉ E)
    (d : ι → ℕ) (g : (∀ j, α j) → ℝ) (ω : ∀ j, α j) :
    cellBoxAvg F (insert i E) d g ω = cellAvgCoord i (F i) (d i) (cellBoxAvg F E d g) ω :=
  genBoxAvg_insert_left F hi (Finset.notMem_empty i) d g ω

lemma cellBoxAvg_update_of_notMem (F : ∀ i, TreeFilt (α i)) {E : Finset ι} {i : ι} (hiE : i ∉ E)
    (d : ι → ℕ) {g : (∀ j, α j) → ℝ} (hg : ∀ ω u, g (Function.update ω i u) = g ω)
    (ω : ∀ j, α j) (u : α i) :
    cellBoxAvg F E d g (Function.update ω i u) = cellBoxAvg F E d g ω := by
  have hbox : genBox F E ∅ d (Function.update ω i u) =
      (genBox F E ∅ d ω).image (fun ω'' => Function.update ω'' i u) := by
    ext ω''
    simp only [genBox, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      not_false_eq_true, forall_const, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Function.update ω'' i (ω i), ⟨?_, ?_⟩, ?_⟩
      · intro j hj; simpa [Function.update_of_ne (fun (h : j = i) => hiE (h ▸ hj))] using h1 j hj
      · intro j hj
        by_cases hji : j = i
        · subst hji; simp
        · simpa [Function.update_of_ne hji] using h2 j hj
      · funext j; by_cases hji : j = i
        · subst hji; simpa using (h2 j hiE).symm
        · simp [Function.update_of_ne hji]
    · rintro ⟨ω₂, ⟨h1, h2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · intro j hj; simpa [Function.update_of_ne (fun (h : j = i) => hiE (h ▸ hj))] using h1 j hj
      · intro j hj
        by_cases hji : j = i
        · subst hji; simp
        · simpa [Function.update_of_ne hji] using h2 j hj
  have hinj : Set.InjOn (fun ω'' => Function.update ω'' i u) (genBox F E ∅ d ω) := by
    intro ω₁ h₁ ω₂ h₂ heq
    funext j; by_cases hji : j = i
    · subst hji
      exact ((Finset.mem_filter.mp h₁).2.2 j hiE (Finset.notMem_empty j)).trans
        ((Finset.mem_filter.mp h₂).2.2 j hiE (Finset.notMem_empty j)).symm
    · have := congrFun heq j; simpa [Function.update_of_ne hji] using this
  unfold cellBoxAvg genBoxAvg
  rw [hbox, Finset.sum_image hinj, Finset.card_image_of_injOn hinj]
  congr 1; exact Finset.sum_congr rfl fun ω'' _ => hg ω'' u

lemma cellBoxAvg_of_subset_indep (F : ∀ i, TreeFilt (α i)) {E E₀ : Finset ι} (hEE : E ⊆ E₀)
    (d : ι → ℕ) {g : (∀ i, α i) → ℝ}
    (hg : ∀ i ∉ E, ∀ ω u, g (Function.update ω i u) = g ω) (ω : ∀ i, α i) :
    cellBoxAvg F E₀ d g ω = cellBoxAvg F E d g ω := by
  have hind : ∀ T : Finset ι, Disjoint E T → ∀ ω', cellBoxAvg F (E ∪ T) d g ω' = cellBoxAvg F E d g ω' := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ _; simp
    | insert i T hiT ih =>
      intro hdisj ω'
      have hiE : i ∉ E := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self i T)
      have hdisj' : Disjoint E T := hdisj.mono_right (Finset.subset_insert i T)
      rw [Finset.union_insert, cellBoxAvg_insert F (by simp [hiE, hiT])]
      rw [cellAvgCoord_of_indep i (F i) (d i) (fun ω'' u => by
        rw [ih hdisj', ih hdisj']
        exact cellBoxAvg_update_of_notMem F hiE d (hg i hiE) ω'' u)]
      exact ih hdisj' ω'
  rw [← Finset.union_sdiff_of_subset hEE]
  exact hind (E₀ \ E) disjoint_sdiff_self_right ω

lemma condBox_eq_cellBoxAvg_avgSet (F : ∀ i, TreeFilt (α i)) (E : Finset ι) (d : ι → ℕ)
    (g : (∀ i, α i) → ℝ) (ω : ∀ i, α i) :
    condBox F E d g ω = cellBoxAvg F E d (avgSet Eᶜ g) ω := by
  have hgen : ∀ S : Finset ι, Disjoint E S → ∀ ω',
      genBoxAvg F E S d g ω' = cellBoxAvg F E d (avgSet S g) ω' := by
    induction E using Finset.induction_on with
    | empty => intro S _ ω'; rw [genBoxAvg_empty_left, cellBoxAvg_empty]
    | insert i E hi ih =>
      intro S hES ω'
      have hiS : i ∉ S := Finset.disjoint_left.mp hES (Finset.mem_insert_self i E)
      have hES' : Disjoint E S := hES.mono_left (Finset.subset_insert i E)
      rw [genBoxAvg_insert_left F hi hiS, cellBoxAvg_insert F hi]
      unfold cellAvgCoord TreeFilt.cellAvg
      congr 1; exact Finset.sum_congr rfl fun u _ => ih S hES' _
  exact hgen Eᶜ disjoint_compl_right ω

lemma cellBoxAvg_sum {β : Type*} (F : ∀ i, TreeFilt (α i)) (E : Finset ι) (d : ι → ℕ)
    (s : Finset β) (g : β → (∀ i, α i) → ℝ) (ω : ∀ i, α i) :
    cellBoxAvg F E d (fun ω' => ∑ b ∈ s, g b ω') ω = ∑ b ∈ s, cellBoxAvg F E d (g b) ω := by
  unfold cellBoxAvg genBoxAvg; rw [Finset.sum_comm, Finset.sum_div]

/-! ### 3. Strong multi-coordinate maximal inequality and ANOVA decomposition -/

/-- Strong maximal inequality on `E`: there exists a nonnegative `M` dominating
`|cellBoxAvg F E d g|` simultaneously for all `d` (`d i ≤ (F i).depth`) with
`prodAvg (M²) ≤ 4^|E| * prodAvg (g²)`. -/
theorem exists_strong_maximal (F : ∀ i, TreeFilt (α i)) (E : Finset ι) (g : (∀ i, α i) → ℝ) :
    ∃ M : (∀ i, α i) → ℝ,
      (∀ ω, 0 ≤ M ω) ∧
      (∀ d ω, (∀ i ∈ E, d i ≤ (F i).depth) → |cellBoxAvg F E d g ω| ≤ M ω) ∧
      prodAvg (fun ω => M ω ^ 2) ≤ (4 : ℝ) ^ E.card * prodAvg (fun ω => g ω ^ 2) := by
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨fun ω => |g ω|, fun _ => abs_nonneg _, ?_, ?_⟩
    · intro d ω _; rw [cellBoxAvg_empty]
    · simp only [Finset.card_empty, pow_zero, one_mul, sq_abs, le_rfl]
  | insert i E hi ih =>
    rcases ih with ⟨ME, hME_nn, hME_dom, hME_l2⟩
    refine ⟨maxCoord i (F i) ME, fun ω => maxCoord_nonneg i (F i) ME ω, ?_, ?_⟩
    · intro d ω hd
      rw [cellBoxAvg_insert F hi]
      calc |cellAvgCoord i (F i) (d i) (cellBoxAvg F E d g) ω|
          ≤ cellAvgCoord i (F i) (d i) ME ω :=
            abs_cellAvgCoord_le i (F i) (d i)
              (fun ω' => hME_dom d ω' (fun j hj => hd j (Finset.mem_insert_of_mem hj))) ω
        _ ≤ maxCoord i (F i) ME ω :=
            cellAvgCoord_le_maxCoord i (F i) (hd i (Finset.mem_insert_self i E)) hME_nn ω
    · rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
      exact (prodAvg_maxCoord_sq_le i (F i) ME).trans
        (mul_le_mul_of_nonneg_left hME_l2 (by norm_num))

/-- Alternating sum over a powerset: `∑ T ⊆ A, (-1)^|T| = if A = ∅ then 1 else 0`. -/
private lemma sum_powerset_neg_one_pow (A : Finset ι) :
    ∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card = if A = ∅ then 1 else 0 := by
  by_cases hA : A = ∅
  · subst hA; simp
  · rw [ite_eq_right hA]
    have h := Finset.prod_one_add (s := A) (f := fun _ : ι => (-1 : ℝ))
    simp only [Finset.prod_const, add_neg_cancel, zero_pow (Finset.ne_empty_iff_nonempty.mp hA).card_pos.ne'] at h
    exact h.symm

/-- ANOVA (Efron–Stein) component `g_E = ∏_{i ∈ E} (I - E_i) ∏_{j ∉ E} E_j g`. -/
noncomputable def anova (E : Finset ι) (g : (∀ i, α i) → ℝ) (ω : ∀ i, α i) : ℝ :=
  ∑ S ∈ E.powerset, (-1 : ℝ) ^ (E.card - S.card) * avgSet Sᶜ g ω

/-- Möbius inversion on `E₀.powerset`: `∑_{E ⊆ E₀} h(E) = H(E₀) ↔ h(E₀) = ∑_{D ⊆ E₀} (-1)^{|E₀|-|D|} H(D)`. -/
private lemma powerset_mobius_sum (h : Finset ι → ℝ) (E₀ : Finset ι) :
    ∑ E ∈ E₀.powerset, ∑ S ∈ E.powerset, (-1 : ℝ) ^ (E.card - S.card) * h S = h E₀ := by
  calc _ = ∑ E ∈ E₀.powerset, ∑ S ∈ E₀.powerset,
          if S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * h S else 0 := by
        refine Finset.sum_congr rfl fun E hE => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun hS => ⟨hS.trans (Finset.mem_powerset.mp hE), hS⟩, fun hS => hS.2⟩
    _ = ∑ S ∈ E₀.powerset, h S *
          ∑ E ∈ E₀.powerset with S ⊆ E, (-1 : ℝ) ^ (E.card - S.card) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun E _ => mul_comm _ _
    _ = ∑ S ∈ E₀.powerset, h S * (if E₀ \ S = ∅ then 1 else 0) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        congr 1
        rw [← sum_powerset_neg_one_pow (E₀ \ S)]
        refine Finset.sum_bij (fun E _ => E \ S) ?_ ?_ ?_ ?_
        · intro E hE; rw [Finset.mem_powerset]; exact Finset.sdiff_subset_sdiff
            (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1) Subset.rfl
        · intro E₁ h₁ E₂ h₂ heq
          rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₁).2,
              ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₂).2, heq]
        · intro T hT
          have hT' := Finset.mem_powerset.mp hT
          refine ⟨T ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.union_subset (hT'.trans Finset.sdiff_subset) (Finset.mem_powerset.mp hS)),
            Finset.subset_union_right⟩, ?_⟩
          exact Finset.union_sdiff_cancel_right (disjoint_sdiff_self_left.mono_left hT')
        · intro E hE; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hE).2]
    _ = h E₀ := by
        have : ∀ S ∈ E₀.powerset, h S * (if E₀ \ S = ∅ then 1 else 0) = if S = E₀ then h E₀ else 0 := by
          intro S hS
          by_cases hSE : S = E₀
          · subst hSE; simp
          · have hne : E₀ \ S ≠ ∅ := by
              intro hemp; exact hSE (Subset.antisymm (Finset.mem_powerset.mp hS) (Finset.sdiff_eq_empty_iff_subset.mp hemp))
            simp [hSE, hne]
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        simp

private lemma powerset_mobius_inv (f : Finset ι → ℝ) (E₀ : Finset ι) :
    ∑ D ∈ E₀.powerset, (-1 : ℝ) ^ (E₀.card - D.card) * (∑ S ∈ D.powerset, f S) = f E₀ := by
  calc _ = ∑ D ∈ E₀.powerset, ∑ S ∈ E₀.powerset,
          if S ⊆ D then (-1 : ℝ) ^ (E₀.card - D.card) * f S else 0 := by
        refine Finset.sum_congr rfl fun D hD => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun hS => ⟨hS.trans (Finset.mem_powerset.mp hD), hS⟩, fun hS => hS.2⟩
    _ = ∑ S ∈ E₀.powerset, f S *
          ∑ D ∈ E₀.powerset with S ⊆ D, (-1 : ℝ) ^ (E₀.card - D.card) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun D _ => mul_comm _ _
    _ = ∑ S ∈ E₀.powerset, f S * (if E₀ \ S = ∅ then 1 else 0) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        congr 1
        rw [← sum_powerset_neg_one_pow (E₀ \ S)]
        refine Finset.sum_bij (fun D _ => E₀ \ D) ?_ ?_ ?_ ?_
        · intro D hD; rw [Finset.mem_powerset]; exact Finset.sdiff_subset_sdiff Subset.rfl
            (Finset.mem_filter.mp hD).2
        · intro D₁ h₁ D₂ h₂ heq
          have d1 := Finset.mem_powerset.mp (Finset.mem_filter.mp h₁).1
          have d2 := Finset.mem_powerset.mp (Finset.mem_filter.mp h₂).1
          rw [← Finset.sdiff_sdiff_eq_self d1, ← Finset.sdiff_sdiff_eq_self d2, heq]
        · intro T hT
          have hT' := Finset.mem_powerset.mp hT
          have hTE : T ⊆ E₀ := hT'.trans Finset.sdiff_subset
          have hSD : S ⊆ E₀ \ T := fun x hx => Finset.mem_sdiff.mpr
            ⟨Finset.mem_powerset.mp hS hx, fun hxT => (Finset.mem_sdiff.mp (hT' hxT)).2 hx⟩
          exact ⟨E₀ \ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, hSD⟩,
            Finset.sdiff_sdiff_eq_self hTE⟩
        · intro D hD; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1)]
    _ = f E₀ := by
        have : ∀ S ∈ E₀.powerset, f S * (if E₀ \ S = ∅ then 1 else 0) = if S = E₀ then f E₀ else 0 := by
          intro S hS
          by_cases hSE : S = E₀
          · subst hSE; simp
          · have hne : E₀ \ S ≠ ∅ := fun hemp =>
              hSE (Subset.antisymm (Finset.mem_powerset.mp hS) (Finset.sdiff_eq_empty_iff_subset.mp hemp))
            simp [hSE, hne]
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        simp

lemma sum_anova_powerset (E₀ : Finset ι) (g : (∀ i, α i) → ℝ) (ω : ∀ i, α i) :
    ∑ E ∈ E₀.powerset, anova E g ω = avgSet E₀ᶜ g ω :=
  powerset_mobius_sum (fun S => avgSet Sᶜ g ω) E₀

lemma sum_anova_eq (g : (∀ i, α i) → ℝ) (ω : ∀ i, α i) :
    ∑ E : Finset ι, anova E g ω = g ω := by
  have h := sum_anova_powerset (Finset.univ : Finset ι) g ω
  rwa [Finset.powerset_univ, compl_univ, avgSet_empty] at h

lemma anova_update_of_notMem {E : Finset ι} {i : ι} (hi : i ∉ E)
    (g : (∀ j, α j) → ℝ) (ω : ∀ j, α j) (u : α i) :
    anova E g (Function.update ω i u) = anova E g ω := by
  unfold anova
  refine Finset.sum_congr rfl fun S hS => ?_
  have hiS : i ∈ Sᶜ := Finset.mem_compl.mpr fun h => hi (Finset.mem_powerset.mp hS h)
  rw [avgSet_update_of_mem hiS]

lemma avgCoord_anova_of_mem {E : Finset ι} {i : ι} (hi : i ∈ E)
    (g : (∀ j, α j) → ℝ) (ω : ∀ j, α j) :
    avgCoord i (anova E g) ω = 0 := by
  unfold anova
  rw [avgCoord_sum]
  let P₀ := (E.erase i).powerset
  have hsplit : E.powerset = P₀.filter (fun _ => True) ∪ P₀.image (insert i) := by
    ext S; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_filter, and_true,
      Finset.mem_image, P₀]
    constructor
    · intro hSE
      by_cases hiS : i ∈ S
      · exact Or.inr ⟨S.erase i, Finset.erase_subset_erase i hSE, Finset.insert_erase hiS⟩
      · exact Or.inl (Finset.subset_erase.mpr ⟨hSE, hiS⟩)
    · rintro (h | ⟨T, hT, rfl⟩)
      · exact h.trans (Finset.erase_subset i E)
      · exact Finset.insert_subset hi (hT.trans (Finset.erase_subset i E))
  have hdisj : Disjoint P₀ (P₀.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rcases Finset.mem_image.mp hS₂ with ⟨T, _, rfl⟩
    exact (Finset.notMem_erase i E) (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self i T))
  have hinj : Set.InjOn (insert i) (P₀ : Set (Finset ι)) := by
    intro T₁ h₁ T₂ h₂ heq
    have n1 : i ∉ T₁ := fun h => Finset.notMem_erase i E (Finset.mem_powerset.mp h₁ h)
    have n2 : i ∉ T₂ := fun h => Finset.notMem_erase i E (Finset.mem_powerset.mp h₂ h)
    rw [← Finset.erase_insert n1, ← Finset.erase_insert n2, heq]
  rw [Finset.filter_true] at hsplit
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T hT => ?_
  have nT : i ∉ T := fun h => Finset.notMem_erase i E (Finset.mem_powerset.mp hT h)
  have hTE : insert i T ⊆ E := Finset.insert_subset hi ((Finset.mem_powerset.mp hT).trans (Finset.erase_subset i E))
  have hcard_le : T.card + 1 ≤ E.card := by
    simpa [Finset.card_insert_of_notMem nT] using Finset.card_le_card hTE
  rw [avgCoord_mul_const, avgCoord_mul_const]
  have h1 : avgCoord i (avgSet Tᶜ g) ω = avgSet Tᶜ g ω :=
    avgCoord_of_indep i (fun ω' u => avgSet_update_of_mem (Finset.mem_compl.mpr nT) g ω' u) ω
  have hcompl : insert i (insert i T)ᶜ = Tᶜ := by
    ext j; simp only [Finset.mem_insert, Finset.mem_compl]; by_cases hji : j = i <;> simp [hji, nT]
  have h2 : avgCoord i (avgSet (insert i T)ᶜ g) ω = avgSet Tᶜ g ω := by
    rw [← avgSet_insert (by simp), hcompl]
  rw [h1, h2, Finset.card_insert_of_notMem nT]
  have hsub : E.card - T.card = (E.card - (T.card + 1)) + 1 := by omega
  rw [hsub, pow_succ]; ring

/-- Parseval identity for the ANOVA decomposition. -/
theorem prodAvg_sq_eq_sum_anova (g : (∀ i, α i) → ℝ) :
    prodAvg (fun ω => g ω ^ 2) = ∑ E : Finset ι, prodAvg (fun ω => anova E g ω ^ 2) := by
  have hexp : ∀ ω, g ω ^ 2 = ∑ E₁ : Finset ι, ∑ E₂ : Finset ι, anova E₁ g ω * anova E₂ g ω := by
    intro ω; rw [sq, ← sum_anova_eq g ω, Finset.sum_mul]
    exact Finset.sum_congr rfl fun E₁ _ => Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [prodAvg_sum]
  refine Finset.sum_congr rfl fun E₁ _ => ?_
  rw [prodAvg_sum]
  have hterm : ∀ E₂ : Finset ι, prodAvg (fun ω => anova E₁ g ω * anova E₂ g ω) =
      if E₂ = E₁ then prodAvg (fun ω => anova E₁ g ω ^ 2) else 0 := by
    intro E₂
    by_cases heq : E₂ = E₁
    · subst heq; simp [sq]
    · rw [ite_eq_right heq]
      have hdiff : (∃ i ∈ E₁, i ∉ E₂) ∨ (∃ i ∈ E₂, i ∉ E₁) := by
        by_contra hall; push Not at hall
        exact heq (Subset.antisymm hall.2 hall.1)
      rcases hdiff with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
      · exact prodAvg_mul_eq_zero_of_avgCoord_zero i
          (avgCoord_anova_of_mem h1 g) (anova_update_of_notMem h2 g)
      · have := prodAvg_mul_eq_zero_of_avgCoord_zero i
          (avgCoord_anova_of_mem h1 g) (anova_update_of_notMem h2 g)
        simpa [mul_comm] using this
  simp [hterm]

/-- Conditional expectation on `boxSet F E₀ d ω` decomposed into ANOVA pieces. -/
lemma condBox_eq_sum_anova (F : ∀ i, TreeFilt (α i)) (E₀ : Finset ι) (d : ι → ℕ)
    (g : (∀ i, α i) → ℝ) (ω : ∀ i, α i) :
    condBox F E₀ d g ω = ∑ E ∈ E₀.powerset, cellBoxAvg F E d (anova E g) ω := by
  rw [condBox_eq_cellBoxAvg_avgSet]
  have hsum : avgSet E₀ᶜ g = fun ω' => ∑ E ∈ E₀.powerset, anova E g ω' :=
    funext fun ω' => (sum_anova_powerset E₀ g ω').symm
  rw [hsum, cellBoxAvg_sum]
  exact Finset.sum_congr rfl fun E hE => cellBoxAvg_of_subset_indep F (Finset.mem_powerset.mp hE) d
    (fun i hi => anova_update_of_notMem hi g) ω

/-- Möbius inversion for ANOVA conditional box means: recovers the top component. -/
lemma cellBoxAvg_anova_eq_mobius (F : ∀ i, TreeFilt (α i)) (E₀ : Finset ι) (d : ι → ℕ)
    (g : (∀ i, α i) → ℝ) (ω : ∀ i, α i) :
    cellBoxAvg F E₀ d (anova E₀ g) ω =
      ∑ D ∈ E₀.powerset, (-1 : ℝ) ^ (E₀.card - D.card) * condBox F D d g ω := by
  simp_rw [condBox_eq_sum_anova F _ d g ω]
  exact (powerset_mobius_inv (fun S => cellBoxAvg F S d (anova S g) ω) E₀).symm

/-- Heavy-projection probability bound (Section 2 of `25/9sdnbe`):
for `{0, 1}`-valued `f`, `k : ℕ`, and `η > 0`, the fraction of `ω` admitting a subset `D`
of size `≤ k` and levels `d i ≤ (F i).depth` with `condBox F D d f ω ≥ η` is at most
`16^k / η² * prodAvg f`. -/
theorem heavy_unit_prob_le_gen (F : ∀ i, TreeFilt (α i)) {f : (∀ i, α i) → ℝ}
    (hf01 : ∀ ω, f ω = 0 ∨ f ω = 1) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    let heavy (ω : ∀ i, α i) : Prop :=
      ∃ D : Finset ι, D.card ≤ k ∧
        ∃ d : ι → ℕ, (∀ i ∈ D, d i ≤ (F i).depth) ∧ η ≤ condBox F D d f ω
    prodAvg (fun ω => if heavy ω then (1 : ℝ) else 0) ≤
      (16 : ℝ) ^ k / η ^ 2 * prodAvg f := by
  intro heavy
  let M : Finset ι → (∀ i, α i) → ℝ := fun E => Classical.choose (exists_strong_maximal F E (anova E f))
  have hM_nn : ∀ E ω, 0 ≤ M E ω := fun E => (Classical.choose_spec (exists_strong_maximal F E (anova E f))).1
  have hM_dom : ∀ E d ω, (∀ i ∈ E, d i ≤ (F i).depth) → |cellBoxAvg F E d (anova E f) ω| ≤ M E ω :=
    fun E => (Classical.choose_spec (exists_strong_maximal F E (anova E f))).2.1
  have hM_l2 : ∀ E, prodAvg (fun ω => M E ω ^ 2) ≤ (4 : ℝ) ^ E.card * prodAvg (fun ω => anova E f ω ^ 2) :=
    fun E => (Classical.choose_spec (exists_strong_maximal F E (anova E f))).2.2
  have hpt : ∀ ω, (if heavy ω then (1 : ℝ) else 0) ≤
      ∑ E : Finset ι, if E.card ≤ k then (4 : ℝ) ^ k / η ^ 2 * M E ω ^ 2 else 0 := by
    intro ω
    by_cases hw : heavy ω
    · rw [ite_eq_left hw]
      rcases hw with ⟨D, hDk, d, hd, hηD⟩
      rw [condBox_eq_sum_anova] at hηD
      have hex : ∃ E ∈ D.powerset, η / (2 : ℝ) ^ k ≤ |cellBoxAvg F E d (anova E f) ω| := by
        by_contra hall; push Not at hall
        have hsum_lt : ∑ E ∈ D.powerset, cellBoxAvg F E d (anova E f) ω < η := by
          calc _ ≤ ∑ E ∈ D.powerset, |cellBoxAvg F E d (anova E f) ω| :=
                Finset.sum_le_sum fun _ _ => le_abs_self _
            _ < ∑ _E ∈ D.powerset, η / (2 : ℝ) ^ k :=
                Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.empty_mem_powerset D⟩ hall
            _ = (D.powerset.card : ℝ) * (η / (2 : ℝ) ^ k) := by simp
            _ ≤ (2 : ℝ) ^ k * (η / (2 : ℝ) ^ k) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
                exact pow_le_pow_right₀ (by norm_num) hDk
            _ = η := mul_div_cancel₀ η (by positivity)
        linarith
      rcases hex with ⟨E, hED, hE⟩
      have hsub := Finset.mem_powerset.mp hED
      have hEk : E.card ≤ k := (Finset.card_le_card hsub).trans hDk
      have hME : η / (2 : ℝ) ^ k ≤ M E ω := hE.trans (hM_dom E d ω fun i hi => hd i (hsub hi))
      have hsq : (η / (2 : ℝ) ^ k) ^ 2 ≤ M E ω ^ 2 := sq_le_sq' (by linarith [show 0 < η / (2 : ℝ) ^ k by positivity, hM_nn E ω]) hME
      have hone : (1 : ℝ) ≤ (4 : ℝ) ^ k / η ^ 2 * M E ω ^ 2 := by
        calc (1 : ℝ) = (4 : ℝ) ^ k / η ^ 2 * (η / (2 : ℝ) ^ k) ^ 2 := by
              rw [div_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; field_simp [hη.ne']
          _ ≤ (4 : ℝ) ^ k / η ^ 2 * M E ω ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      calc (1 : ℝ) ≤ (4 : ℝ) ^ k / η ^ 2 * M E ω ^ 2 := hone
        _ ≤ ∑ E' : Finset ι, if E'.card ≤ k then (4 : ℝ) ^ k / η ^ 2 * M E' ω ^ 2 else 0 := by
            have := Finset.single_le_sum (s := (Finset.univ : Finset (Finset ι)))
              (f := fun E' => if E'.card ≤ k then (4 : ℝ) ^ k / η ^ 2 * M E' ω ^ 2 else 0)
              (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ E)
            simpa [hEk] using this
    · rw [ite_eq_right hw]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hf_sq : prodAvg (fun ω => f ω ^ 2) = prodAvg f := by
    congr 1; funext ω; rcases hf01 ω with h | h <;> simp [h]
  calc prodAvg (fun ω => if heavy ω then (1 : ℝ) else 0)
      ≤ ∑ E : Finset ι, prodAvg (fun ω => if E.card ≤ k then (4 : ℝ) ^ k / η ^ 2 * M E ω ^ 2 else 0) :=
        (prodAvg_mono hpt).trans (prodAvg_sum _ _).le
    _ ≤ ∑ E : Finset ι, (16 : ℝ) ^ k / η ^ 2 * prodAvg (fun ω => anova E f ω ^ 2) := by
        refine Finset.sum_le_sum fun E _ => ?_
        by_cases hEk : E.card ≤ k
        · simp only [hEk, ↓reduceIte, prodAvg_mul_const]
          calc (4 : ℝ) ^ k / η ^ 2 * prodAvg (fun ω => M E ω ^ 2)
              ≤ (4 : ℝ) ^ k / η ^ 2 * ((4 : ℝ) ^ E.card * prodAvg (fun ω => anova E f ω ^ 2)) :=
                mul_le_mul_of_nonneg_left (hM_l2 E) (by positivity)
            _ ≤ (4 : ℝ) ^ k / η ^ 2 * ((4 : ℝ) ^ k * prodAvg (fun ω => anova E f ω ^ 2)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (by norm_num) hEk) (prodAvg_nonneg fun _ => sq_nonneg _)) (by positivity)
            _ = (16 : ℝ) ^ k / η ^ 2 * prodAvg (fun ω => anova E f ω ^ 2) := by
                rw [show (16 : ℝ) ^ k = (4 : ℝ) ^ k * (4 : ℝ) ^ k by rw [← mul_pow]; norm_num]; ring
        · simp only [hEk, ↓reduceIte, prodAvg_const]
          exact mul_nonneg (by positivity) (prodAvg_nonneg fun _ => sq_nonneg _)
    _ = (16 : ℝ) ^ k / η ^ 2 * prodAvg f := by
        rw [← Finset.mul_sum, ← prodAvg_sq_eq_sum_anova, hf_sq]

/-- Equation `(4)` (Section 2 of `25/9sdnbe`): for `{0, 1}`-valued `f`, `k : ℕ`, and
`0 < η ≤ 2^{-(k+1)}`, letting `Q_E(ω)` indicate existence of a light witness on `E`,
we have `∑_{|E| ≤ k} prodAvg (Q_E) ≤ 4^{k+1} * prodAvg f`. -/
theorem light_unit_sum_le_gen (F : ∀ i, TreeFilt (α i)) {f : (∀ i, α i) → ℝ}
    (hf01 : ∀ ω, f ω = 0 ∨ f ω = 1) (k : ℕ) {η : ℝ} (hη_le : η ≤ ((2 : ℝ) ^ (k + 1))⁻¹) :
    let Q (E : Finset ι) (ω : ∀ i, α i) : Prop :=
      ∃ d : ι → ℕ, (∀ i ∈ E, d i ≤ (F i).depth) ∧
        condBox F E d f ω = 1 ∧ ∀ D ∈ E.ssubsets, condBox F D d f ω < η
    ∑ E ∈ (Finset.univ : Finset (Finset ι)).filter (fun E => E.card ≤ k),
      prodAvg (fun ω => if Q E ω then (1 : ℝ) else 0) ≤
      (4 : ℝ) ^ (k + 1) * prodAvg f := by
  intro Q
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω => by rcases hf01 ω with h | h <;> linarith
  let M : Finset ι → (∀ i, α i) → ℝ := fun E => Classical.choose (exists_strong_maximal F E (anova E f))
  have hM_dom : ∀ E d ω, (∀ i ∈ E, d i ≤ (F i).depth) → |cellBoxAvg F E d (anova E f) ω| ≤ M E ω :=
    fun E => (Classical.choose_spec (exists_strong_maximal F E (anova E f))).2.1
  have hM_l2 : ∀ E, prodAvg (fun ω => M E ω ^ 2) ≤ (4 : ℝ) ^ E.card * prodAvg (fun ω => anova E f ω ^ 2) :=
    fun E => (Classical.choose_spec (exists_strong_maximal F E (anova E f))).2.2
  have hE_bd : ∀ E : Finset ι, E.card ≤ k →
      prodAvg (fun ω => if Q E ω then (1 : ℝ) else 0) ≤
        (4 : ℝ) ^ (k + 1) * prodAvg (fun ω => anova E f ω ^ 2) := by
    intro E hEk
    have hpt : ∀ ω, (if Q E ω then (1 : ℝ) else 0) ≤ 4 * M E ω ^ 2 := by
      intro ω
      by_cases hq : Q E ω
      · rw [ite_eq_left hq]
        rcases hq with ⟨d, hd, htop, hsub⟩
        have hmob := cellBoxAvg_anova_eq_mobius F E d f ω
        have hps_eq : E.powerset = insert E E.ssubsets := by
          ext D; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_ssubsets, ssubset_iff_subset_ne]; by_cases h : D = E <;> simp [h]
        have hE_not : E ∉ E.ssubsets := by simp
        rw [hps_eq, Finset.sum_insert hE_not, Nat.sub_self, pow_zero, one_mul, htop] at hmob
        have hrest_ge : -((E.ssubsets.card : ℝ) * η) ≤
            ∑ D ∈ E.ssubsets, (-1 : ℝ) ^ (E.card - D.card) * condBox F D d f ω := by
          have hneg : -((E.ssubsets.card : ℝ) * η) = ∑ _D ∈ E.ssubsets, (-η) := by simp
          rw [hneg]
          refine Finset.sum_le_sum fun D hD => ?_
          have hc_nn := condBox_nonneg F D d hf_nn ω
          have hc_lt := (hsub D hD).le
          have hs_ge : (-1 : ℝ) ≤ (-1 : ℝ) ^ (E.card - D.card) := by
            rcases neg_one_pow_eq_or ℝ (E.card - D.card) with h | h <;> linarith
          nlinarith
        have hcard_ss : (E.ssubsets.card : ℝ) ≤ (2 : ℝ) ^ k := by
          have : E.ssubsets.card ≤ E.powerset.card := Finset.card_le_card (fun D hD =>
            Finset.mem_powerset.mpr (Finset.mem_ssubsets.mp hD).subset)
          rw [Finset.card_powerset] at this
          exact (Nat.cast_le.mpr this).trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hEk)
        have hhalf : (1 / 2 : ℝ) ≤ cellBoxAvg F E d (anova E f) ω := by
          by_cases hss : E.ssubsets.Nonempty
          · rcases hss with ⟨D₀, hD₀⟩
            have hη0 : 0 ≤ η := (condBox_nonneg F D₀ d hf_nn ω).trans (hsub D₀ hD₀).le
            have hprod : (E.ssubsets.card : ℝ) * η ≤ 1 / 2 := by
              calc _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (k + 1))⁻¹ := mul_le_mul hcard_ss hη_le hη0 (by positivity)
                _ = 1 / 2 := by rw [pow_succ]; field_simp
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hss] at hmob; simp at hmob; linarith
        have hME : (1 / 2 : ℝ) ≤ M E ω := hhalf.trans ((le_abs_self _).trans (hM_dom E d ω hd))
        nlinarith
      · rw [ite_eq_right hq]; positivity
    calc prodAvg (fun ω => if Q E ω then (1 : ℝ) else 0)
        ≤ prodAvg (fun ω => 4 * M E ω ^ 2) := prodAvg_mono hpt
      _ = 4 * prodAvg (fun ω => M E ω ^ 2) := prodAvg_mul_const 4 _
      _ ≤ 4 * ((4 : ℝ) ^ E.card * prodAvg (fun ω => anova E f ω ^ 2)) :=
          mul_le_mul_of_nonneg_left (hM_l2 E) (by norm_num)
      _ ≤ 4 * ((4 : ℝ) ^ k * prodAvg (fun ω => anova E f ω ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hEk) (prodAvg_nonneg fun _ => sq_nonneg _)) (by norm_num)
      _ = (4 : ℝ) ^ (k + 1) * prodAvg (fun ω => anova E f ω ^ 2) := by rw [pow_succ']; ring
  have hf_sq : prodAvg (fun ω => f ω ^ 2) = prodAvg f := by
    congr 1; funext ω; rcases hf01 ω with h | h <;> simp [h]
  calc _ ≤ ∑ E ∈ (Finset.univ : Finset (Finset ι)).filter (fun E => E.card ≤ k),
          (4 : ℝ) ^ (k + 1) * prodAvg (fun ω => anova E f ω ^ 2) :=
        Finset.sum_le_sum fun E hE => hE_bd E (Finset.mem_filter.mp hE).2
    _ ≤ ∑ E : Finset ι, (4 : ℝ) ^ (k + 1) * prodAvg (fun ω => anova E f ω ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          mul_nonneg (by positivity) (prodAvg_nonneg fun _ => sq_nonneg _)
    _ = (4 : ℝ) ^ (k + 1) * prodAvg f := by
        rw [← Finset.mul_sum, ← prodAvg_sq_eq_sum_anova, hf_sq]

end ProdSpace

/-! ### 4. Instantiation on finite unit groups `(ℤ / p^N ℤ)ˣ` -/

/-- The units modulo `p^n` represented as `{u < p^n : Nat.Coprime u p}`. -/
def unitSet (p n : ℕ) : Finset ℕ :=
  (Finset.range (p ^ n)).filter fun u => Nat.Coprime u p

/-- Tree filtration on `unitSet p N` by reducing modulo `p^d` (`0 ≤ d ≤ N`). -/
def unitFilt (p N : ℕ) : TreeFilt {u // u ∈ unitSet p N} where
  depth := N
  proj d u := u.val % p ^ d
  nested d x y h := by
    have hd : p ^ d ∣ p ^ (d + 1) := pow_dvd_pow p (Nat.le_succ d)
    rw [← Nat.mod_mod_of_dvd x.val hd, ← Nat.mod_mod_of_dvd y.val hd, h]

lemma card_unitSet {p n : ℕ} (_hp : Nat.Prime p) (hn : 1 ≤ n) :
    (unitSet p n).card = Nat.totient (p ^ n) := by
  rw [Nat.totient_eq_card_coprime, unitSet]
  congr 1; ext u
  have : Nat.Coprime (p ^ n) u ↔ Nat.Coprime u p := by
    rw [Nat.coprime_comm]
    constructor
    · intro h; exact h.coprime_dvd_right (dvd_pow_self p (by omega))
    · intro h; exact h.pow_right n
  simp [this]

lemma unitSet_nonempty {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n) :
    Nonempty {u // u ∈ unitSet p n} := by
  have hc : 0 < (unitSet p n).card := by
    rw [card_unitSet hp hn]; exact Nat.totient_pos.mpr (pow_pos hp.pos n)
  rcases Finset.card_pos.mp hc with ⟨u, hu⟩
  exact ⟨⟨u, hu⟩⟩

lemma unitFilt_cell_card {p N d : ℕ} (hp : Nat.Prime p) (hd1 : 1 ≤ d) (hdN : d ≤ N)
    (u : {v // v ∈ unitSet p N}) :
    ((unitFilt p N).cell d u).card = p ^ (N - d) := by
  let r := u.val % p ^ d
  have hu_cop : Nat.Coprime u.val p := (Finset.mem_filter.mp u.property).2
  have hpd_pos : 0 < p ^ d := pow_pos hp.pos d
  have hr_lt : r < p ^ d := Nat.mod_lt u.val hpd_pos
  have hr_cop : Nat.Coprime r p := by
    have hp_dvd : p ∣ p ^ d := dvd_pow_self p (by omega)
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp] at hu_cop ⊢
    intro h
    have : p ∣ u.val % p ^ d := h
    have hdiv := Nat.div_add_mod u.val (p ^ d)
    have hp_left : p ∣ p ^ d * (u.val / p ^ d) := hp_dvd.mul_right _
    exact hu_cop (by rw [← hdiv]; exact dvd_add hp_left this)
  have hmul : p ^ d * p ^ (N - d) = p ^ N := by rw [← pow_add, Nat.add_sub_cancel' hdN]
  have heq : ((unitFilt p N).cell d u).card = (Finset.range (p ^ (N - d))).card := by
    symm
    refine Finset.card_bij (fun t ht =>
      ⟨r + p ^ d * t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩) ?_ ?_ ?_
    · have ht_lt : t < p ^ (N - d) := Finset.mem_range.mp ht
      have : r + p ^ d * t < p ^ d * (t + 1) := by rw [mul_add, mul_one]; omega
      exact this.trans_le (by rw [← hmul]; exact Nat.mul_le_mul_left _ ht_lt)
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      have hp_right : p ∣ p ^ d * t := (dvd_pow_self p (by omega)).mul_right t
      have := (Nat.dvd_add_left hp_right).mp h
      exact (Nat.Prime.coprime_iff_not_dvd hp).mp hr_cop.symm this
    · intro t _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (r + p ^ d * t) % p ^ d = r
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
    · intro t₁ _ t₂ _ h
      have hv : r + p ^ d * t₁ = r + p ^ d * t₂ := congrArg Subtype.val h
      exact Nat.eq_of_mul_eq_mul_left hpd_pos (by omega)
    · rintro ⟨v, hv⟩ hvc
      have hv_lt : v < p ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hv_mod : v % p ^ d = r := (Finset.mem_filter.mp hvc).2
      have ht_lt : v / p ^ d < p ^ (N - d) := by
        rw [Nat.div_lt_iff_lt_mul hpd_pos, mul_comm, hmul]; exact hv_lt
      refine ⟨v / p ^ d, Finset.mem_range.mpr ht_lt, Subtype.ext ?_⟩
      dsimp only; rw [← hv_mod, add_comm, Nat.div_add_mod]
  simpa using heq

lemma card_boxSet_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] (F : ∀ i, TreeFilt (α i))
    (E : Finset ι) (d : ι → ℕ) (ω : ∀ i, α i) :
    (boxSet F E d ω).card =
      (∏ i ∈ E, ((F i).cell (d i) (ω i)).card) * (∏ i ∈ Eᶜ, Fintype.card (α i)) := by
  have hbij : (boxSet F E d ω).card =
      (Fintype.piFinset fun i : ι => if i ∈ E then (F i).cell (d i) (ω i) else Finset.univ).card := by
    congr 1; ext ω'
    rw [mem_boxSet_iff, Fintype.mem_piFinset]
    constructor
    · intro h i; split_ifs with hi
      · simp only [TreeFilt.cell]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi⟩
      · exact Finset.mem_univ _
    · intro h i hi; have := h i; simp only [hi, ↓reduceIte, TreeFilt.cell, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
  rw [hbij, Fintype.card_piFinset, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ E)]
  congr 1
  · rw [show Finset.univ.filter (fun i => i ∈ E) = E by ext; simp]
    exact Finset.prod_congr rfl fun i hi => by simp [hi]
  · rw [show Finset.univ.filter (fun i => i ∉ E) = Eᶜ by ext; simp]
    exact Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi]

/-- Probability of a congruence-specified unit box in `∏_{i} (ℤ / p_i^{N_i} ℤ)ˣ`
equals `∏_{i ∈ E} φ(p_i^{d_i})⁻¹`. -/
lemma unitBox_prob_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pr prec : ι → ℕ) (hpr : ∀ i, Nat.Prime (pr i)) (hprec : ∀ i, 1 ≤ prec i)
    (E : Finset ι) (d : ι → ℕ) (hd : ∀ i ∈ E, 1 ≤ d i ∧ d i ≤ prec i)
    (ω : ∀ i, {u // u ∈ unitSet (pr i) (prec i)}) :
    let F := fun i => unitFilt (pr i) (prec i)
    let _ : ∀ i, Nonempty {u // u ∈ unitSet (pr i) (prec i)} :=
      fun i => unitSet_nonempty (hpr i) (hprec i)
    ((boxSet F E d ω).card : ℝ) /
        (Fintype.card (∀ i, {u // u ∈ unitSet (pr i) (prec i)}) : ℝ) =
      ∏ i ∈ E, (Nat.totient (pr i ^ d i) : ℝ)⁻¹ := by
  intro F _
  rw [card_boxSet_eq_prod, Fintype.card_pi,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ E)]
  rw [show Finset.univ.filter (fun i => i ∈ E) = E by ext; simp,
      show Finset.univ.filter (fun i => i ∉ E) = Eᶜ by ext; simp]
  push_cast
  have hcomp_ne : (∏ i ∈ Eᶜ, (Fintype.card {u // u ∈ unitSet (pr i) (prec i)} : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_div_mul_right _ _ hcomp_ne, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Fintype.card_coe, card_unitSet (hpr i) (hprec i),
    unitFilt_cell_card (hpr i) (hd i hi).1 (hd i hi).2 (ω i),
    Nat.totient_prime_pow (hpr i) (hprec i),
    Nat.totient_prime_pow (hpr i) (hd i hi).1]
  have hp_ne : (pr i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpr i).ne_zero
  have hpm_ne : ((pr i - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (hpr i).two_le; omega)
  have hexp : prec i - d i + (d i - 1) = prec i - 1 := by have := hd i hi; omega
  push_cast
  rw [div_eq_iff (by positivity)]
  calc (pr i : ℝ) ^ (prec i - d i)
      = (pr i : ℝ) ^ (prec i - d i) * 1 := (mul_one _).symm
    _ = _ := by
        rw [← inv_mul_cancel₀ (show (pr i : ℝ) ^ (d i - 1) * ((pr i - 1 : ℕ) : ℝ) ≠ 0 by positivity)]
        rw [show (pr i : ℝ) ^ (prec i - 1) = (pr i : ℝ) ^ (prec i - d i) * (pr i : ℝ) ^ (d i - 1) by
          rw [← pow_add, hexp]]
        ring


/-- Lift a family of residues `c : ι → ℕ` coprime to `pr i` (on `E`) to a point in the full
product `∀ i, {u // u ∈ unitSet (pr i) (prec i)}` matching `c i mod pr i ^ d i`. -/
lemma exists_lift_unit {ι : Type*} (pr prec : ι → ℕ)
    (hpr : ∀ i, Nat.Prime (pr i)) (hprec : ∀ i, 1 ≤ prec i)
    (E : Finset ι) (d c : ι → ℕ)
    (hd : ∀ i ∈ E, 1 ≤ d i ∧ d i ≤ prec i)
    (hc : ∀ i ∈ E, Nat.Coprime (c i) (pr i)) :
    ∃ ω : ∀ i, {u // u ∈ unitSet (pr i) (prec i)},
      ∀ i ∈ E, (ω i).val % pr i ^ d i = c i % pr i ^ d i := by
  classical
  have hone : ∀ i, (1 : ℕ) ∈ unitSet (pr i) (prec i) := fun i =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (one_lt_pow₀ (hpr i).one_lt (by have := hprec i; omega)),
      Nat.coprime_one_left _⟩
  refine ⟨fun i => if hi : i ∈ E then
      ⟨c i % pr i ^ d i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
    else ⟨1, hone i⟩, fun i hi => ?_⟩
  · exact (Nat.mod_lt _ (pow_pos (hpr i).pos _)).trans_le (Nat.pow_le_pow_right (hpr i).pos (hd i hi).2)
  · have hpd : pr i ∣ pr i ^ d i := dvd_pow_self (pr i) (by have := (hd i hi).1; omega)
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hpr i)]
    intro h
    have hdiv := Nat.div_add_mod (c i) (pr i ^ d i)
    exact (Nat.Prime.coprime_iff_not_dvd (hpr i)).mp (hc i hi).symm
      (by rw [← hdiv]; exact dvd_add (hpd.mul_right _) h)
  · simp [hi]

end Erdos25SdnbeUnits
