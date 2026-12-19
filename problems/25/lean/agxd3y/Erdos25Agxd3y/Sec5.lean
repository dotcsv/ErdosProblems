/-
Copyright 2026 Formalization of Erdős Problem 25 Submission agxd3y.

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

public import Erdos25Agxd3y.Sec7
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 5: When Both Digits Occur High Up

This module formalizes Section 5 of `25/agxd3y` and bridges it to Sections 6–7:
1. `highPivotIndex`: the index `r = ⌈log(log P_* / log w)⌉` (or `0` for empty/constant words).
2. `support_exception_le`: transfers any `π`-measure support exception to arithmetic weight
   at cost `12 * cMert3 * C * (1 + M)` via `direct_sum_fixed_res_pi` (valid at all comparisons,
   including the terminal mark).
3. Case 1 / Case 2 parameters `(T, Z, H, z, P1, P2, R0, S)` with `A_* = 10000`.
4. Exclusions `(3)` (including the Case 2 balance exclusion `≪ j^{-174}`) and `(4)`.
5. Bridge from good `n` passing `(3)`, `(4)`, and square exclusion to `sec7Sum`.
6. `sec567_comparison_bound`: total weight over all `r ≥ j^{1/10}` bounded by `C5 * C / j^2`.
-/

@[expose] public section

open scoped BigOperators Classical
open Finset Erdos25Arith Erdos25Agxd3y.Mertens Erdos25Agxd3y.Sec2
  Erdos25Agxd3y.Sec6 Erdos25Agxd3y.Sec7

namespace Erdos25Agxd3y.Sec5

/-! ### 1. Elementary growth helpers, pivot index, and support-exception transfer -/

/-- Symbolic polynomial-vs-exponential domination using `exp_neg_le_factorial_div`. -/
lemma pow_div_fact_le_exp {y : ℝ} (hy : 0 < y) (k : ℕ) :
    y ^ k / (k.factorial : ℝ) ≤ Real.exp y := by
  have h := exp_neg_le_factorial_div hy k
  rw [Real.exp_neg] at h
  have hfact : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpow : 0 < y ^ k := pow_pos hy k
  have hinv := inv_anti₀ (inv_pos.mpr (Real.exp_pos y)) h
  rw [inv_inv, inv_div] at hinv
  exact hinv

/-- For any `c > 0`, `k : ℕ`, `K : ℝ`, eventually `K * x ^ k ≤ exp (c * x)`. -/
lemma exists_pow_le_exp_mul (c : ℝ) (hc : 0 < c) (k : ℕ) (K : ℝ) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ x : ℝ, J ≤ x → K * x ^ k ≤ Real.exp (c * x) := by
  let J := max 1 (((k + 1).factorial : ℝ) * max 1 K / c ^ (k + 1))
  refine ⟨J, le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxJ : ((k + 1).factorial : ℝ) * max 1 K / c ^ (k + 1) ≤ x := (le_max_right _ _).trans hx
  have hcx : 0 < c * x := by positivity
  have hbase := pow_div_fact_le_exp hcx (k + 1)
  have hfact : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hc_pow : 0 < c ^ (k + 1) := pow_pos hc _
  have h1 : ((k + 1).factorial : ℝ) * max 1 K ≤ c ^ (k + 1) * x := by
    rwa [div_le_iff₀ hc_pow, mul_comm x] at hxJ
  have h2 : max 1 K ≤ c ^ (k + 1) * x / ((k + 1).factorial : ℝ) := (le_div_iff₀ hfact).mpr (by linarith only [h1])
  have h3 : K ≤ c ^ (k + 1) * x / ((k + 1).factorial : ℝ) := (le_max_right 1 K).trans h2
  have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith only [hx1]) k)
  have heq : c ^ (k + 1) * x / ((k + 1).factorial : ℝ) * x ^ k = (c * x) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    rw [mul_pow, pow_succ x k]; ring
  linarith only [h4, heq, hbase]

/-- Elementary `log x ≤ (1 / δ) * x ^ δ` for `x > 0` and `δ > 0`. -/
lemma log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hδ]
  linarith only [h1]

/-- For `t > 0`, `exp t ≥ 1 + t + t^2 / 2`. -/
lemma one_add_sq_div_two_le_exp {t : ℝ} (ht : 0 < t) :
    t ^ 2 / 2 ≤ Real.exp t := by
  have h := pow_div_fact_le_exp ht 2
  simpa [Nat.factorial] using h

/-- For `y ≥ 24`, `2000 ≤ exp y`. -/
lemma two_thousand_le_exp_24 {y : ℝ} (hy : 24 ≤ y) : (2000 : ℝ) ≤ Real.exp y := by
  have h1 := pow_div_fact_le_exp (by linarith only [hy] : 0 < y) 3
  have h2 : (24 : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy 3
  have h3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at h1
  linarith only [h1, h2]

/-- High-pivot index `r = ⌈log(log P_* / log w)⌉`, where `P_* = min (max S0) (max S1)`
(and `0` if either `S0` or `S1` is empty). -/
noncomputable def highPivotIndex (w : ℝ) (S0 S1 : Finset ℕ) : ℕ :=
  if h0 : S0.Nonempty then
    if h1 : S1.Nonempty then
      Nat.ceil (Real.log (Real.log ((min (S0.max' h0) (S1.max' h1) : ℕ) : ℝ) / Real.log w))
    else 0
  else 0

lemma highPivotIndex_zero_of_empty_left (w : ℝ) (S1 : Finset ℕ) :
    highPivotIndex w ∅ S1 = 0 := by simp [highPivotIndex]

lemma highPivotIndex_zero_of_empty_right (w : ℝ) (S0 : Finset ℕ) :
    highPivotIndex w S0 ∅ = 0 := by simp [highPivotIndex]

lemma highPivotIndex_bounds {w X : ℝ} (hw : 2 ≤ w) (_hwX : w ≤ X)
    {S0 S1 : Finset ℕ} (h0 : S0 ⊆ primesIoc w X) (h1 : S1 ⊆ primesIoc w X)
    (hne0 : S0.Nonempty) (hne1 : S1.Nonempty) :
    let m0 := S0.max' hne0
    let m1 := S1.max' hne1
    let r := highPivotIndex w S0 S1
    w ^ Real.exp ((r : ℝ) - 1) < ((min m0 m1 : ℕ) : ℝ) ∧
    ((min m0 m1 : ℕ) : ℝ) ≤ w ^ Real.exp (r : ℝ) ∧
    r ≤ Nat.ceil (Real.log (Real.log X / Real.log w)) := by
  intro m0 m1 r
  have hlw : 0 < Real.log w := Real.log_pos (by linarith only [hw])
  have hw0 : 0 < w := by linarith only [hw]
  let P := min m0 m1
  have hP_mem : P ∈ primesIoc w X := by
    dsimp only [P]; rcases min_cases m0 m1 with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he]
    · exact h0 (Finset.max'_mem S0 hne0)
    · exact h1 (Finset.max'_mem S1 hne1)
  have hP_gt : w < (P : ℝ) := (mem_primesIoc.mp hP_mem).2.1
  have hP_le : (P : ℝ) ≤ X := (mem_primesIoc.mp hP_mem).2.2
  have hlP_gt : Real.log w < Real.log (P : ℝ) := Real.log_lt_log hw0 hP_gt
  have hrat_gt1 : 1 < Real.log (P : ℝ) / Real.log w := (one_lt_div hlw).mpr hlP_gt
  have hrat_pos : 0 < Real.log (P : ℝ) / Real.log w := by linarith only [hrat_gt1]
  have hL_nn : 0 ≤ Real.log (Real.log (P : ℝ) / Real.log w) := Real.log_nonneg hrat_gt1.le
  have hr_eq : r = Nat.ceil (Real.log (Real.log (P : ℝ) / Real.log w)) := by
    simp only [r, highPivotIndex, hne0, hne1, ↓reduceDIte, P, m0, m1]
  have hr_ge : Real.log (Real.log (P : ℝ) / Real.log w) ≤ (r : ℝ) := by
    rw [hr_eq]; exact Nat.le_ceil _
  have hr_lt : (r : ℝ) - 1 < Real.log (Real.log (P : ℝ) / Real.log w) := by
    rw [hr_eq]; linarith only [Nat.ceil_lt_add_one hL_nn]
  refine ⟨?_, ?_, ?_⟩
  · have he := Real.exp_lt_exp.mpr hr_lt
    rw [Real.exp_log hrat_pos, lt_div_iff₀ hlw] at he
    rw [Real.rpow_def_of_pos hw0]
    calc Real.exp (Real.log w * Real.exp ((r : ℝ) - 1))
        < Real.exp (Real.log (P : ℝ)) := Real.exp_lt_exp.mpr (by linarith only [he])
      _ = (P : ℝ) := Real.exp_log (by linarith only [hw0, hP_gt])
  · have he := Real.exp_le_exp.mpr hr_ge
    rw [Real.exp_log hrat_pos, div_le_iff₀ hlw] at he
    rw [Real.rpow_def_of_pos hw0]
    calc (P : ℝ) = Real.exp (Real.log (P : ℝ)) := (Real.exp_log (by linarith only [hw0, hP_gt])).symm
      _ ≤ Real.exp (Real.log w * Real.exp (r : ℝ)) := Real.exp_le_exp.mpr (by linarith only [he])
  · rw [hr_eq]
    refine Nat.ceil_mono (Real.log_le_log hrat_pos (div_le_div_of_nonneg_right ?_ hlw.le))
    exact Real.log_le_log (by linarith only [hw0, hP_gt]) hP_le

/-- Transfer a `π`-measure bound on a bad family of high prime supports `S_d ⊆ primesIoc w X`
to logarithmic arithmetic weight (valid at all comparisons, including the terminal mark). -/
lemma support_exception_le {C X : ℕ} (hC : 1 ≤ C) {Q : Set ℕ} {a : ℕ → ℤ}
    (hQsf : IsSquarefreeSystem Q) (hbdd : HasBoundedHighTuples C Q a)
    {w M : ℝ} (hw : 2 ≤ w) (hwX : w ≤ (X : ℝ)) (hM : 0 ≤ M)
    (bad : Finset ℕ → Prop) :
    (Real.log (X : ℝ))⁻¹ *
        ∑ n ∈ (Icc 1 X).filter (fun n : ℕ =>
            ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
              (n : ℝ) ≤ (highPart (Nat.floor w) q : ℝ) * w ^ M ∧
              bad (q.primeFactors.filter (fun p => Nat.floor w < p))),
          (n : ℝ)⁻¹ ≤
      (12 * cMert3) * (C : ℝ) * (1 + M) *
        ∑ S_d ∈ (primesIoc w (X : ℝ)).powerset.filter bad, piWeight (primesIoc w (X : ℝ)) S_d := by
  have hwf : 2 ≤ Nat.floor w := Nat.le_floor (by norm_cast)
  obtain ⟨r_fn, hr_fn⟩ := exists_indexed_high_tuples hC hbdd (Nat.floor w) hwf
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith only [hw, hwX])
  let P := primesIoc w (X : ℝ)
  let B := P.powerset.filter bad
  let piece : Fin C → Finset ℕ → Finset ℕ := fun idx S_d =>
    let d := ∏ p ∈ S_d, p
    (Icc 1 X).filter (fun n : ℕ =>
      d ≤ n ∧ (n : ℝ) ≤ (d : ℝ) * w ^ M ∧ (n : ℤ) ≡ r_fn idx S_d [ZMOD (d : ℤ)])
  have hcov : (Icc 1 X).filter (fun n : ℕ =>
        ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
          (n : ℝ) ≤ (highPart (Nat.floor w) q : ℝ) * w ^ M ∧
          bad (q.primeFactors.filter (fun p => Nat.floor w < p))) ⊆
      (univ : Finset (Fin C)).biUnion (fun idx => B.biUnion (fun S_d => piece idx S_d)) := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnI, q, hq, hqn, hmod, hnw, hbad⟩
    obtain ⟨idx, hidx⟩ := hr_fn q hq
    let S_d := q.primeFactors.filter (fun p => Nat.floor w < p)
    have hSd_sub : S_d ⊆ P := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpq, hpw⟩
      have hpr := Nat.prime_of_mem_primeFactors hpq
      have hqpos : 0 < q := (hQsf q hq).1
      have hpX : p ≤ X := (Nat.le_of_dvd hqpos (Nat.dvd_of_mem_primeFactors hpq)).trans
        (hqn.trans (mem_Icc.mp hnI).2)
      exact mem_primesIoc.mpr ⟨hpr, (Nat.floor_lt (by linarith only [hw])).mp hpw, by exact_mod_cast hpX⟩
    have hd_eq : highPart (Nat.floor w) q = ∏ p ∈ S_d, p := rfl
    have hd_dvd : highPart (Nat.floor w) q ∣ q := highPart_dvd (hQsf q hq).2
    have hdn : highPart (Nat.floor w) q ≤ n :=
      (Nat.le_of_dvd (hQsf q hq).1 hd_dvd).trans hqn
    have hmod_d : (n : ℤ) ≡ r_fn idx S_d [ZMOD (highPart (Nat.floor w) q : ℤ)] :=
      (hmod.of_dvd (Int.natCast_dvd_natCast.mpr hd_dvd)).trans hidx
    refine mem_biUnion.mpr ⟨idx, mem_univ _, mem_biUnion.mpr ⟨S_d, mem_filter.mpr
      ⟨mem_powerset.mpr hSd_sub, hbad⟩, mem_filter.mpr ⟨hnI, hd_eq ▸ hdn, hd_eq ▸ hnw, hd_eq ▸ hmod_d⟩⟩⟩
  have hsum_le : ∑ n ∈ (Icc 1 X).filter (fun n : ℕ =>
        ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
          (n : ℝ) ≤ (highPart (Nat.floor w) q : ℝ) * w ^ M ∧
          bad (q.primeFactors.filter (fun p => Nat.floor w < p))), (n : ℝ)⁻¹ ≤
      ∑ idx : Fin C, ∑ S_d ∈ B, ∑ n ∈ piece idx S_d, (n : ℝ)⁻¹ := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)).trans ?_
    refine (sum_biUnion_le_of_nonneg (fun _ => by positivity)).trans ?_
    exact Finset.sum_le_sum fun _ _ => sum_biUnion_le_of_nonneg (fun _ => by positivity)
  calc (Real.log (X : ℝ))⁻¹ * _
      ≤ ∑ idx : Fin C, ∑ S_d ∈ B, (Real.log (X : ℝ))⁻¹ * ∑ n ∈ piece idx S_d, (n : ℝ)⁻¹ := by
        have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hL_pos.le)
        refine hmul.trans_eq ?_
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ _idx : Fin C, ∑ S_d ∈ B, (12 * cMert3) * (1 + M) * piWeight P S_d := by
        refine Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun S_d hSd => ?_
        exact direct_sum_fixed_res_pi hw hwX hM (mem_powerset.mp (mem_filter.mp hSd).1) (r_fn idx S_d)
    _ = _ := by
        simp_rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### 2. Section 5 parameters and scale inequalities -/

/-- Case 1 vs Case 2 indicator for Section 5 (`A_* = 10000`, `A_*/4 = 2500`). -/
def isCase1 (j : ℝ) (r : ℕ) : Prop := (r : ℝ) ≤ j - 2500 * Real.log j

noncomputable def T5 (j : ℝ) (r : ℕ) : ℝ :=
  if isCase1 j r then (r : ℝ) else j

noncomputable def Z5 (w X j : ℝ) (r : ℕ) : ℝ :=
  if isCase1 j r then w ^ Real.exp (r : ℝ) else X

noncomputable def H14_5 (w X j : ℝ) (r : ℕ) : ℝ :=
  Z5 w X j r ^ (4 * j ^ 5000)⁻¹

noncomputable def H5 (w X j : ℝ) (r : ℕ) : ℝ := H14_5 w X j r ^ 4
noncomputable def H12_5 (w X j : ℝ) (r : ℕ) : ℝ := H14_5 w X j r ^ 2
noncomputable def H34_5 (w X j : ℝ) (r : ℕ) : ℝ := H14_5 w X j r ^ 3

noncomputable def z5 (w X j : ℝ) (r : ℕ) : ℝ := Z5 w X j r ^ (j ^ 10000)⁻¹

noncomputable def P1_5 (w j : ℝ) (r : ℕ) : ℝ := w ^ Real.exp ((1 / 100 : ℝ) * T5 j r)
noncomputable def P2_5 (w j : ℝ) (r : ℕ) : ℝ := w ^ Real.exp ((2 / 100 : ℝ) * T5 j r)
noncomputable def R0_5 (w j : ℝ) (r : ℕ) : ℝ := w ^ Real.exp ((5 / 100 : ℝ) * T5 j r)

noncomputable def S5 (w X j : ℝ) (r : ℕ) : ℝ :=
  Real.log (Real.log (z5 w X j r) / Real.log (R0_5 w j r))

/-- Bundle of Section 5 scale identities and inequalities for a fixed `(j, r)`. -/
structure Sec5Scales (α w X j M : ℝ) (r : ℕ) : Prop where
  hT_lo : j ^ ((1 : ℝ) / 10) ≤ T5 j r
  hT_hi : T5 j r ≤ j
  hT_ge : 1 ≤ T5 j r
  hlogZ : Real.log (Z5 w X j r) = Real.exp (T5 j r) * Real.log w
  hlogH : Real.log (H5 w X j r) = (j ^ 5000)⁻¹ * Real.log (Z5 w X j r)
  hlogz : Real.log (z5 w X j r) = (j ^ 10000)⁻¹ * Real.log (Z5 w X j r)
  hlogZz : Real.log (Z5 w X j r) / Real.log (z5 w X j r) = j ^ 10000
  hS_eq : S5 w X j r = (95 / 100 : ℝ) * T5 j r - 10000 * Real.log j
  hS_lo : (9 / 10 : ℝ) * T5 j r ≤ S5 w X j r
  hS_ge : 2 / α + 1 ≤ S5 w X j r
  hw_P1 : w ≤ P1_5 w j r
  hP1_P2 : P1_5 w j r ≤ P2_5 w j r
  hP2N_R0 : P2_5 w j r * w ^ M < R0_5 w j r
  hR0_z : R0_5 w j r ≤ z5 w X j r
  hz_Z : z5 w X j r ≤ Z5 w X j r
  hZ_X : Z5 w X j r ≤ X
  hP1_4 : 4 ≤ P1_5 w j r
  hR0_2000 : 2000 ≤ R0_5 w j r
  h2T_R0 : 2 * T5 j r ≤ R0_5 w j r
  hP1_big : Real.log (z5 w X j r) * Real.exp (32 * S5 w X j r) ≤ P1_5 w j r
  hP12_mert : Real.log (Real.log (P2_5 w j r) / Real.log (P1_5 w j r)) ≤ T5 j r
  hzB7 : z5 w X j r ^ B7 ≤ H12_5 w X j r
  hH12_1 : 1 ≤ H12_5 w X j r
  hH34_z : 2 * z5 w X j r ^ Nat.floor (2 * T5 j r) * z5 w X j r ^ B7 ≤ H34_5 w X j r
  hH34_4 : 4 ≤ H34_5 w X j r
  hz_H14 : z5 w X j r ^ (Nat.floor (2 * T5 j r) + 1) ≤ H14_5 w X j r
  hH_24 : 24 ≤ Real.log (H5 w X j r)
  hpiv_H : H5 w X j r ≤ w ^ Real.exp ((r : ℝ) - 1)
  hwM_X : w ^ M ≤ X ^ (α / 2)
  hH_X : H5 w X j r ≤ X ^ (α / 4)
  hcase1_Z : isCase1 j r → Z5 w X j r ^ ((21 / 10 : ℝ) * j) ≤ X ^ (α / 8)
  hcase2_H' : 2 ≤ X ^ (j ^ 625)⁻¹ ∧ (21 / 10 : ℝ) * j < (α / 2) * j ^ 625

/-- All Section 5 scale bounds hold once `j ≥ J0(α, θ)` and `0 ≤ M ≤ j`. -/
lemma exists_sec5_scales {α θ : ℝ} (hα : 0 < α) (_hθ : 0 < θ) :
    ∃ J0 : ℝ, 100 ≤ J0 ∧
      ∀ {w X M : ℝ} {r : ℕ},
        Real.exp 24 ≤ w → w ≤ X →
        let j := Real.log (Real.log X / Real.log w)
        J0 ≤ j → 0 ≤ M → M ≤ j →
        j ^ ((1 : ℝ) / 10) ≤ (r : ℝ) → (r : ℝ) ≤ j + 1 →
        (4 : ℝ) / θ ≤ j ^ ((1 : ℝ) / 10) →
        Sec5Scales α w X j M r := by
  obtain ⟨Je1, _hJe1, hE1⟩ := exists_pow_le_exp_mul (2 / 100 : ℝ) (by norm_num) 20 100
  obtain ⟨Je2, _hJe2, hE2⟩ := exists_pow_le_exp_mul (1 : ℝ) (by norm_num) 1 (2 / α)
  obtain ⟨Je3, _hJe3, hE3⟩ := exists_pow_le_exp_mul (1 : ℝ) (by norm_num) 625 24
  let B := max (max (max 100 Je1) (max Je2 Je3))
    (max (max (10 ^ 8 : ℝ) (4 * (B7 : ℝ) + 20)) (max (100 / α) (100 / θ)))
  refine ⟨B ^ 20, ?_, ?_⟩
  · have hB : (100 : ℝ) ≤ B :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have h1 : B ^ 1 ≤ B ^ 20 := pow_le_pow_right₀ (by linarith only [hB]) (by norm_num)
    linarith only [hB, h1]
  intro w X M r hw hwX j hjB hM0 hM_ub hr_lo _hr_hi _hθ_r
  have hB_ge : (100 : ℝ) ≤ B :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hB_Je1 : Je1 ≤ B :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hB1 : 1 ≤ B := by linarith only [hB_ge]
  have hB_pos : 0 < B := by linarith only [hB1]
  have hj_B : B ≤ j := (show B ≤ B ^ 20 by simpa using pow_le_pow_right₀ hB1 (show 1 ≤ 20 by norm_num)).trans hjB
  have hj100 : 100 ≤ j := by linarith only [hB_ge, hj_B]
  have hj1 : 1 ≤ j := by linarith only [hj100]
  have hj_pos : 0 < j := by linarith only [hj1]
  have hw0 : 0 < w := (Real.exp_pos 24).trans_le hw
  have hw_2000 : 2000 ≤ w := (two_thousand_le_exp_24 le_rfl).trans hw
  have hX_pos : 0 < X := by linarith only [hw0, hwX]
  have hlw24 : 24 ≤ Real.log w := by
    have := Real.log_le_log (Real.exp_pos 24) hw; rwa [Real.log_exp] at this
  have hlw_pos : 0 < Real.log w := by linarith only [hlw24]
  have hL_pos : 0 < Real.log X := Real.log_pos (by linarith only [hw_2000, hwX])
  have hL_eq : Real.log X = Real.exp j * Real.log w := by
    dsimp only [j]
    rw [Real.exp_log (div_pos hL_pos hlw_pos), div_mul_cancel₀ _ hlw_pos.ne']
  have hj120_ge : B ≤ j ^ ((1 : ℝ) / 20) := by
    have h1 := Real.rpow_le_rpow (by positivity) hjB (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le] at h1
    simpa using h1
  let u := j ^ ((1 : ℝ) / 20)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hj_pos _
  have hu_B : B ≤ u := hj120_ge
  have hu_sq : u ^ 2 = j ^ ((1 : ℝ) / 10) := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hj_pos.le]; norm_num
  have hB_e8 : (10 ^ 8 : ℝ) ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hB_B7 : 4 * (B7 : ℝ) + 20 ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hB_α : 100 / α ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hlogj_u : Real.log j ≤ 20 * u := by
    have := log_le_rpow_div hj_pos (by norm_num : (0 : ℝ) < 1 / 20)
    dsimp only [u]; linarith only [this]
  have hlogj_nn : 0 ≤ Real.log j := Real.log_nonneg hj1
  have hT_lo : j ^ ((1 : ℝ) / 10) ≤ T5 j r := by
    unfold T5; split_ifs with hc
    · exact hr_lo
    · have : (1 : ℝ) / 10 ≤ 1 := by norm_num
      simpa using Real.rpow_le_rpow_of_exponent_le hj1 this
  have hT_hi : T5 j r ≤ j := by
    unfold T5 isCase1; split_ifs with hc
    · linarith only [hc, hlogj_nn]
    · exact le_rfl
  have hT_usq : u ^ 2 ≤ T5 j r := hu_sq.le.trans hT_lo
  have hT_e8 : (10 ^ 8 : ℝ) ≤ T5 j r := by nlinarith only [hu_B, hB_e8, hT_usq]
  have hT_ge : 1 ≤ T5 j r := by linarith only [hT_e8]
  have hT_nn : 0 ≤ T5 j r := by linarith only [hT_ge]
  have hlogZ : Real.log (Z5 w X j r) = Real.exp (T5 j r) * Real.log w := by
    unfold Z5 T5; split_ifs with hc
    · rw [Real.log_rpow hw0]
    · exact hL_eq
  have hZ_pos : 0 < Z5 w X j r := by
    unfold Z5; split_ifs
    · exact Real.rpow_pos_of_pos hw0 _
    · exact hX_pos
  have hj5k_pos : 0 < j ^ 5000 := pow_pos hj_pos 5000
  have hj10k_pos : 0 < j ^ 10000 := pow_pos hj_pos 10000
  have hlogH14 : Real.log (H14_5 w X j r) = (4 * j ^ 5000)⁻¹ * Real.log (Z5 w X j r) := by
    unfold H14_5; exact Real.log_rpow hZ_pos _
  have hlogH : Real.log (H5 w X j r) = (j ^ 5000)⁻¹ * Real.log (Z5 w X j r) := by
    unfold H5; rw [Real.log_pow, hlogH14]; push_cast; ring
  have hlogz : Real.log (z5 w X j r) = (j ^ 10000)⁻¹ * Real.log (Z5 w X j r) := by
    unfold z5; exact Real.log_rpow hZ_pos _
  have hlogZ_pos : 0 < Real.log (Z5 w X j r) := by rw [hlogZ]; positivity
  have hlogZz : Real.log (Z5 w X j r) / Real.log (z5 w X j r) = j ^ 10000 := by
    rw [hlogz]; field_simp [hlogZ_pos.ne', hj10k_pos.ne']
  have hlogP1 : Real.log (P1_5 w j r) = Real.exp ((1 / 100 : ℝ) * T5 j r) * Real.log w := by
    unfold P1_5; rw [Real.log_rpow hw0]
  have hlogP2 : Real.log (P2_5 w j r) = Real.exp ((2 / 100 : ℝ) * T5 j r) * Real.log w := by
    unfold P2_5; rw [Real.log_rpow hw0]
  have hlogR0 : Real.log (R0_5 w j r) = Real.exp ((5 / 100 : ℝ) * T5 j r) * Real.log w := by
    unfold R0_5; rw [Real.log_rpow hw0]
  have hS_eq : S5 w X j r = (95 / 100 : ℝ) * T5 j r - 10000 * Real.log j := by
    unfold S5
    rw [hlogz, hlogZ, hlogR0]
    have hdiv : (j ^ 10000)⁻¹ * (Real.exp (T5 j r) * Real.log w) /
        (Real.exp ((5 / 100 : ℝ) * T5 j r) * Real.log w) =
        Real.exp ((95 / 100 : ℝ) * T5 j r) / j ^ 10000 := by
      have he : Real.exp (T5 j r) = Real.exp ((95 / 100 : ℝ) * T5 j r) *
          Real.exp ((5 / 100 : ℝ) * T5 j r) := by rw [← Real.exp_add]; congr 1; ring
      rw [he]; field_simp [hlw_pos.ne', (Real.exp_pos _).ne', hj10k_pos.ne']
    rw [hdiv, Real.log_div (Real.exp_pos _).ne' hj10k_pos.ne', Real.log_exp, Real.log_pow]
    push_cast; rfl
  have h10k_logj : 10000 * Real.log j ≤ (5 / 100 : ℝ) * T5 j r := by
    have : (200000 : ℝ) * u ≤ (5 / 100 : ℝ) * u ^ 2 := by nlinarith only [hu_B, hB_e8]
    linarith only [hlogj_u, this, hT_usq]
  have hS_lo : (9 / 10 : ℝ) * T5 j r ≤ S5 w X j r := by linarith only [hS_eq, h10k_logj]
  have hS_ge : 2 / α + 1 ≤ S5 w X j r := by
    have h1 : 2 / α ≤ (1 / 10 : ℝ) * B := by
      have h20 : (20 : ℝ) / α ≤ 100 / α := div_le_div_of_nonneg_right (by norm_num) hα.le
      have heq : (20 : ℝ) / α = 10 * (2 / α) := by ring
      linarith only [h20, heq, hB_α]
    have h2 : B ≤ T5 j r := by nlinarith only [hu_B, hB1, hT_usq]
    linarith only [hS_lo, h1, h2, hB_ge]
  have hR0_z_log : Real.log (R0_5 w j r) ≤ Real.log (z5 w X j r) := by
    have hlogz_pos : 0 < Real.log (z5 w X j r) := by rw [hlogz]; positivity
    have hlogR0_pos : 0 < Real.log (R0_5 w j r) := by rw [hlogR0]; positivity
    have h1 : 0 ≤ S5 w X j r := by linarith only [hS_lo, hT_nn]
    unfold S5 at h1
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_zero, Real.exp_log (div_pos hlogz_pos hlogR0_pos), one_le_div hlogR0_pos] at h2
    exact h2
  have hP1_pos : 0 < P1_5 w j r := Real.rpow_pos_of_pos hw0 _
  have hP2_pos : 0 < P2_5 w j r := Real.rpow_pos_of_pos hw0 _
  have hR0_pos : 0 < R0_5 w j r := Real.rpow_pos_of_pos hw0 _
  have hz_pos : 0 < z5 w X j r := Real.rpow_pos_of_pos hZ_pos _
  have hH14_pos : 0 < H14_5 w X j r := Real.rpow_pos_of_pos hZ_pos _
  have hH_pos : 0 < H5 w X j r := pow_pos hH14_pos 4
  have hlog_le : ∀ {a b : ℝ}, 0 < a → 0 < b → Real.log a ≤ Real.log b → a ≤ b := fun ha hb h => by
    have := Real.exp_le_exp.mpr h; rwa [Real.exp_log ha, Real.exp_log hb] at this
  have hw_P1 : w ≤ P1_5 w j r := by
    refine hlog_le hw0 hP1_pos ?_; rw [hlogP1]
    have : 1 ≤ Real.exp ((1 / 100 : ℝ) * T5 j r) := Real.one_le_exp (by linarith only [hT_nn])
    nlinarith only [this, hlw_pos]
  have hP1_P2 : P1_5 w j r ≤ P2_5 w j r := by
    refine hlog_le hP1_pos hP2_pos ?_; rw [hlogP1, hlogP2]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hT_nn])) hlw_pos.le
  have hP2N_R0 : P2_5 w j r * w ^ M < R0_5 w j r := by
    have h1 : Real.exp ((2 / 100 : ℝ) * T5 j r) + M < Real.exp ((5 / 100 : ℝ) * T5 j r) := by
      have he : Real.exp ((5 / 100 : ℝ) * T5 j r) = Real.exp ((2 / 100 : ℝ) * T5 j r) *
          Real.exp ((3 / 100 : ℝ) * T5 j r) := by rw [← Real.exp_add]; congr 1; ring
      have h3 := Real.add_one_le_exp ((3 / 100 : ℝ) * T5 j r)
      have hu20 : u ^ 20 = j := by
        dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hj_pos.le]; norm_num
      have hu_T : u ≤ T5 j r := by nlinarith only [hu_B, hB1, hT_usq]
      have h2 : 100 * j ≤ Real.exp ((2 / 100 : ℝ) * T5 j r) := by
        have := hE1 u (hB_Je1.trans hu_B); rw [hu20] at this
        exact this.trans (Real.exp_le_exp.mpr (by linarith only [hu_T]))
      nlinarith only [he, h3, h2, hM_ub, hT_ge, hj_pos]
    have hlog_lt : Real.log (P2_5 w j r * w ^ M) < Real.log (R0_5 w j r) := by
      rw [Real.log_mul hP2_pos.ne' (Real.rpow_pos_of_pos hw0 M).ne', hlogP2, Real.log_rpow hw0, hlogR0]
      nlinarith only [h1, hlw_pos]
    have := Real.exp_lt_exp.mpr hlog_lt
    rwa [Real.exp_log (mul_pos hP2_pos (Real.rpow_pos_of_pos hw0 M)), Real.exp_log hR0_pos] at this
  have hR0_z : R0_5 w j r ≤ z5 w X j r := hlog_le hR0_pos hz_pos hR0_z_log
  have hz_Z : z5 w X j r ≤ Z5 w X j r := by
    refine hlog_le hz_pos hZ_pos ?_; rw [hlogz]
    have : (j ^ 10000)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hj1)
    nlinarith only [this, hlogZ_pos]
  have hZ_X : Z5 w X j r ≤ X := by
    refine hlog_le hZ_pos hX_pos ?_; rw [hlogZ, hL_eq]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hT_hi) hlw_pos.le
  have hP1_4 : 4 ≤ P1_5 w j r := by linarith only [hw_2000, hw_P1]
  have hP2_R0 : P2_5 w j r ≤ R0_5 w j r := by
    have : 1 ≤ w ^ M := Real.one_le_rpow (by linarith only [hw_2000]) hM0
    nlinarith only [hP2N_R0, hP2_pos, this]
  have hR0_2000 : 2000 ≤ R0_5 w j r := by linarith only [hw_2000, hw_P1, hP1_P2, hP2_R0]
  have hexp01 : ((1 / 100 : ℝ) * T5 j r) ^ 2 / 2 ≤ Real.exp ((1 / 100 : ℝ) * T5 j r) :=
    one_add_sq_div_two_le_exp (by linarith only [hT_ge])
  have h2T_R0 : 2 * T5 j r ≤ R0_5 w j r := by
    have h1 := Real.add_one_le_exp (Real.log (R0_5 w j r))
    rw [Real.exp_log hR0_pos, hlogR0] at h1
    have h2 : Real.exp ((1 / 100 : ℝ) * T5 j r) ≤ Real.exp ((5 / 100 : ℝ) * T5 j r) :=
      Real.exp_le_exp.mpr (by linarith only [hT_nn])
    have h3 : 2 * T5 j r ≤ ((1 / 100 : ℝ) * T5 j r) ^ 2 / 2 := by nlinarith only [hT_e8]
    nlinarith only [h1, h2, h3, hexp01, hlw24]
  have hP1_big : Real.log (z5 w X j r) * Real.exp (32 * S5 w X j r) ≤ P1_5 w j r := by
    have hlogz_pos : 0 < Real.log (z5 w X j r) := by rw [hlogz]; positivity
    refine hlog_le (mul_pos hlogz_pos (Real.exp_pos _)) hP1_pos ?_
    rw [Real.log_mul hlogz_pos.ne' (Real.exp_pos _).ne', Real.log_exp, hlogP1]
    have hllz : Real.log (Real.log (z5 w X j r)) ≤ T5 j r + Real.log w := by
      have hzZ' : Real.log (z5 w X j r) ≤ Real.exp (T5 j r) * Real.log w := by
        rw [hlogz, ← hlogZ]; have : (j ^ 10000)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hj1)
        nlinarith only [this, hlogZ_pos]
      have h1 := Real.log_le_log hlogz_pos hzZ'
      rw [Real.log_mul (Real.exp_pos _).ne' hlw_pos.ne', Real.log_exp] at h1
      linarith only [h1, Real.log_le_sub_one_of_pos hlw_pos]
    have h34 : 33 * T5 j r + 1 ≤ Real.exp ((1 / 100 : ℝ) * T5 j r) := by
      nlinarith only [hexp01, hT_e8]
    have hS_ub : S5 w X j r ≤ T5 j r := by linarith only [hS_eq, hlogj_nn, hT_nn]
    nlinarith only [hllz, h34, hS_ub, hlw24, hT_nn]
  have hP12_mert : Real.log (Real.log (P2_5 w j r) / Real.log (P1_5 w j r)) ≤ T5 j r := by
    rw [hlogP1, hlogP2]
    have hdiv : Real.exp ((2 / 100 : ℝ) * T5 j r) * Real.log w /
        (Real.exp ((1 / 100 : ℝ) * T5 j r) * Real.log w) = Real.exp ((1 / 100 : ℝ) * T5 j r) := by
      have he : Real.exp ((2 / 100 : ℝ) * T5 j r) = Real.exp ((1 / 100 : ℝ) * T5 j r) *
          Real.exp ((1 / 100 : ℝ) * T5 j r) := by rw [← Real.exp_add]; congr 1; ring
      rw [he]; field_simp [hlw_pos.ne', (Real.exp_pos _).ne']
    rw [hdiv, Real.log_exp]; linarith only [hT_nn]
  have hlogz_pos : 0 < Real.log (z5 w X j r) := by rw [hlogz]; positivity
  have hH14_z_ratio : Real.log (H14_5 w X j r) = (1 / 4 : ℝ) * j ^ 5000 * Real.log (z5 w X j r) := by
    rw [hlogH14, hlogz]
    have hpow : j ^ 10000 = j ^ 5000 * j ^ 5000 := by rw [← pow_add]
    rw [hpow]; field_simp [hj5k_pos.ne']
  have hj2_5k : j ^ 2 ≤ j ^ 5000 := pow_le_pow_right₀ hj1 (by norm_num)
  have hfl_le : (Nat.floor (2 * T5 j r) : ℝ) ≤ 2 * T5 j r := Nat.floor_le (by linarith only [hT_nn])
  have hrat_big : (Nat.floor (2 * T5 j r) : ℝ) + (B7 : ℝ) + 1 ≤ (1 / 4 : ℝ) * j ^ 5000 := by
    have : 2 * j + (B7 : ℝ) + 1 ≤ (1 / 4 : ℝ) * j ^ 2 := by nlinarith only [hj_B, hB_ge, hB_B7]
    linarith only [hfl_le, hT_hi, this, hj2_5k]
  have hz_H14 : z5 w X j r ^ (Nat.floor (2 * T5 j r) + 1) ≤ H14_5 w X j r := by
    refine hlog_le (pow_pos hz_pos _) hH14_pos ?_
    rw [Real.log_pow, hH14_z_ratio]; push_cast
    have : (Nat.floor (2 * T5 j r) : ℝ) + 1 ≤ (1 / 4 : ℝ) * j ^ 5000 := by
      linarith only [hrat_big, Nat.cast_nonneg (α := ℝ) B7]
    nlinarith only [this, hlogz_pos]
  have hz_H14_B7 : 2 * z5 w X j r ^ Nat.floor (2 * T5 j r) * z5 w X j r ^ B7 ≤ H14_5 w X j r := by
    have hz2 : (2 : ℝ) ≤ z5 w X j r := by linarith only [hR0_2000, hR0_z]
    refine hlog_le (by positivity) hH14_pos ?_
    rw [hH14_z_ratio]
    have h1 : 2 * z5 w X j r ^ Nat.floor (2 * T5 j r) * z5 w X j r ^ B7 ≤
        z5 w X j r ^ (Nat.floor (2 * T5 j r) + B7 + 1) := by
      rw [pow_succ, pow_add]
      have : 0 ≤ z5 w X j r ^ Nat.floor (2 * T5 j r) * z5 w X j r ^ B7 := by positivity
      nlinarith only [hz2, this]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2; push_cast at h2
    nlinarith only [h2, hrat_big, hlogz_pos]
  have hH14_ge2 : 2 ≤ H14_5 w X j r := by
    have h1 : (2 : ℝ) ≤ z5 w X j r ^ (Nat.floor (2 * T5 j r) + 1) :=
      (by linarith only [hR0_2000, hR0_z] : (2 : ℝ) ≤ z5 w X j r).trans
        (le_self_pow₀ (by linarith only [hR0_2000, hR0_z]) (by omega))
    exact h1.trans hz_H14
  have hzB7 : z5 w X j r ^ B7 ≤ H12_5 w X j r := by
    have h1 : z5 w X j r ^ B7 ≤ H14_5 w X j r := by
      have : (1 : ℝ) ≤ 2 * z5 w X j r ^ Nat.floor (2 * T5 j r) := by
        have : (1 : ℝ) ≤ z5 w X j r ^ Nat.floor (2 * T5 j r) := one_le_pow₀ (by linarith only [hR0_2000, hR0_z])
        linarith only [this]
      nlinarith only [this, hz_H14_B7, pow_nonneg hz_pos.le B7]
    unfold H12_5; nlinarith only [h1, hH14_ge2, pow_nonneg hz_pos.le B7]
  have hH12_1 : 1 ≤ H12_5 w X j r := by unfold H12_5; nlinarith only [hH14_ge2]
  have hH34_z : 2 * z5 w X j r ^ Nat.floor (2 * T5 j r) * z5 w X j r ^ B7 ≤ H34_5 w X j r := by
    unfold H34_5; have : H14_5 w X j r ≤ H14_5 w X j r ^ 3 :=
      le_self_pow₀ (by linarith only [hH14_ge2]) (by norm_num)
    exact hz_H14_B7.trans this
  have hH34_4 : 4 ≤ H34_5 w X j r := by unfold H34_5; exact (by norm_num : (4 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hH14_ge2 3)
  have hH_24 : 24 ≤ Real.log (H5 w X j r) := by
    have h1 : (24 : ℝ) ≤ Real.log (z5 w X j r) := by
      have := Real.log_le_log hw0 (hw_P1.trans (hP1_P2.trans (hP2_R0.trans hR0_z)))
      linarith only [hlw24, this]
    rw [show Real.log (H5 w X j r) = 4 * Real.log (H14_5 w X j r) by
      unfold H5; rw [Real.log_pow]; push_cast; rfl, hH14_z_ratio]
    have : 1 ≤ j ^ 5000 := one_le_pow₀ hj1
    nlinarith only [h1, this]
  have hpiv_H : H5 w X j r ≤ w ^ Real.exp ((r : ℝ) - 1) := by
    refine hlog_le hH_pos (Real.rpow_pos_of_pos hw0 _) ?_
    rw [hlogH, hlogZ, Real.log_rpow hw0]
    have hgoal : (j ^ 5000)⁻¹ * Real.exp (T5 j r) ≤ Real.exp ((r : ℝ) - 1) := by
      have h1 : (j ^ 5000)⁻¹ = Real.exp (-5000 * Real.log j) := by
        rw [show (-5000 : ℝ) * Real.log j = -(((5000 : ℕ) : ℝ) * Real.log j) by push_cast; ring,
          Real.exp_neg, ← Real.log_pow, Real.exp_log hj5k_pos]
      rw [h1, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlj : (1 : ℝ) ≤ Real.log j := by
        have := Real.log_le_log (Real.exp_pos 1) (by
          linarith only [hj100, Real.exp_one_lt_d9] : Real.exp 1 ≤ j)
        rwa [Real.log_exp] at this
      unfold T5 isCase1; split_ifs with hc
      · linarith only [hlj]
      · push Not at hc; linarith only [hc, hlj]
    nlinarith only [hgoal, hlw_pos]
  have hJe2_j : Je2 ≤ j := ((le_max_left Je2 Je3).trans ((le_max_right (max 100 Je1) _).trans (le_max_left _ _))).trans hj_B
  have hE2_j : (2 / α) * j ≤ Real.exp j := by simpa using hE2 j hJe2_j
  have hwM_X : w ^ M ≤ X ^ (α / 2) := by
    refine hlog_le (Real.rpow_pos_of_pos hw0 _) (Real.rpow_pos_of_pos hX_pos _) ?_
    rw [Real.log_rpow hw0, Real.log_rpow hX_pos, hL_eq]
    have hM_j : M ≤ j := hM_ub
    have h1 : M ≤ (α / 2) * Real.exp j := by
      have : j ≤ (α / 2) * Real.exp j := by
        have := mul_le_mul_of_nonneg_left hE2_j (show 0 ≤ α / 2 by positivity)
        have hEq : α / 2 * (2 / α * j) = j := by field_simp [hα.ne']
        linarith only [this, hEq]
      linarith only [hM_j, this]
    nlinarith only [h1, hlw_pos]
  have hH_X : H5 w X j r ≤ X ^ (α / 4) := by
    refine hlog_le hH_pos (Real.rpow_pos_of_pos hX_pos _) ?_
    rw [hlogH, Real.log_rpow hX_pos]
    have h1 : (j ^ 5000)⁻¹ ≤ α / 4 := by
      have hjα : 4 / α ≤ j := (div_le_div_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 100) hα.le).trans (hB_α.trans hj_B)
      have h2 : j ≤ j ^ 5000 := le_self_pow₀ hj1 (by norm_num)
      rw [inv_eq_one_div, div_le_div_iff₀ hj5k_pos (by norm_num)]
      have : 4 ≤ α * j := by have := mul_le_mul_of_nonneg_left hjα hα.le; rwa [mul_div_cancel₀ _ hα.ne'] at this
      nlinarith only [this, h2, hα]
    have h2 : Real.log (Z5 w X j r) ≤ Real.log X := Real.log_le_log hZ_pos hZ_X
    nlinarith only [h1, h2, hlogZ_pos, hα]
  have hcase1_Z : isCase1 j r → Z5 w X j r ^ ((21 / 10 : ℝ) * j) ≤ X ^ (α / 8) := by
    intro hc
    refine hlog_le (Real.rpow_pos_of_pos hZ_pos _) (Real.rpow_pos_of_pos hX_pos _) ?_
    rw [Real.log_rpow hZ_pos, Real.log_rpow hX_pos, hlogZ, hL_eq]
    have hTr : T5 j r = (r : ℝ) := by simp [T5, hc]
    rw [hTr]
    have her : Real.exp (r : ℝ) ≤ (j ^ 2500)⁻¹ * Real.exp j := by
      have h1 : (j ^ 2500)⁻¹ * Real.exp j = Real.exp (j - 2500 * Real.log j) := by
        rw [Real.exp_sub, show (2500 : ℝ) * Real.log j = ((2500 : ℕ) : ℝ) * Real.log j by push_cast; ring,
          ← Real.log_pow, Real.exp_log (pow_pos hj_pos 2500), div_eq_inv_mul]
      rw [h1]; exact Real.exp_le_exp.mpr hc
    have hj_rat : (21 / 10 : ℝ) * j * (j ^ 2500)⁻¹ ≤ α / 8 := by
      have hj2 : j ^ 2 ≤ j ^ 2500 := pow_le_pow_right₀ hj1 (by norm_num)
      have hjα : 100 / α ≤ j := hB_α.trans hj_B
      have hαj : 100 ≤ α * j := by
        have := mul_le_mul_of_nonneg_left hjα hα.le; rwa [mul_div_cancel₀ _ hα.ne'] at this
      rw [show (21 / 10 : ℝ) * j * (j ^ 2500)⁻¹ = (21 / 10 * j) / j ^ 2500 by ring,
        div_le_div_iff₀ (pow_pos hj_pos 2500) (by norm_num)]
      nlinarith only [hj2, hαj, hj_pos, hα]
    have hmul : (21 / 10 : ℝ) * j * Real.exp (r : ℝ) ≤ α / 8 * Real.exp j := by
      calc (21 / 10 : ℝ) * j * Real.exp (r : ℝ)
          ≤ (21 / 10 : ℝ) * j * ((j ^ 2500)⁻¹ * Real.exp j) :=
            mul_le_mul_of_nonneg_left her (by linarith only [hj_pos])
        _ = ((21 / 10 : ℝ) * j * (j ^ 2500)⁻¹) * Real.exp j := by ring
        _ ≤ α / 8 * Real.exp j := mul_le_mul_of_nonneg_right hj_rat (Real.exp_pos j).le
    nlinarith only [hmul, hlw_pos]
  have hcase2_H' : 2 ≤ X ^ (j ^ 625)⁻¹ ∧ (21 / 10 : ℝ) * j < (α / 2) * j ^ 625 := by
    have hJe3_j : Je3 ≤ j := ((le_max_right Je2 Je3).trans ((le_max_right (max 100 Je1) _).trans (le_max_left _ _))).trans hj_B
    have hE3_j : 24 * j ^ 625 ≤ Real.exp j := by simpa using hE3 j hJe3_j
    constructor
    · refine hlog_le (by norm_num) (Real.rpow_pos_of_pos hX_pos _) ?_
      rw [Real.log_rpow hX_pos, hL_eq]
      have h1 : 24 ≤ (j ^ 625)⁻¹ * Real.exp j := by
        rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hj_pos 625)]; exact hE3_j
      have hl2 := log_two_le_one
      nlinarith only [h1, hlw24, hl2]
    · have hj2 : j ^ 2 ≤ j ^ 625 := pow_le_pow_right₀ hj1 (by norm_num)
      have hjα : 100 / α ≤ j := hB_α.trans hj_B
      have hαj : 100 ≤ α * j := by
        have := mul_le_mul_of_nonneg_left hjα hα.le; rwa [mul_div_cancel₀ _ hα.ne'] at this
      nlinarith only [hj2, hαj, hj_pos, hα]
  exact ⟨hT_lo, hT_hi, hT_ge, hlogZ, hlogH, hlogz, hlogZz, hS_eq, hS_lo, hS_ge,
    hw_P1, hP1_P2, hP2N_R0, hR0_z, hz_Z, hZ_X, hP1_4, hR0_2000, h2T_R0, hP1_big, hP12_mert,
    hzB7, hH12_1, hH34_z, hH34_4, hz_H14, hH_24, hpiv_H, hwM_X, hH_X, hcase1_Z, hcase2_H'⟩

/-! ### 3. Section 5 exclusions `(3)` and `(4)` -/

/-- A squarefree support `S_d` is `H`-balanced if some binary partition has `|log u - log v| ≤ log H`. -/
def isHBalanced (H : ℝ) (S_d : Finset ℕ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ S_d ∧
    |(∑ p ∈ A, Real.log (p : ℝ)) - ∑ p ∈ S_d \ A, Real.log (p : ℝ)| ≤ Real.log H

/-- Inserting a fresh prime `p ∈ P \ S'` multiplies `piWeight P` by `(p - 1)⁻¹`. -/
lemma piWeight_insert_eq {P S' : Finset ℕ} {p : ℕ}
    (hpP : p ∈ P) (hpS : p ∉ S') (hp2 : 2 ≤ p) :
    piWeight P (insert p S') = piWeight P S' * ((p : ℝ) - 1)⁻¹ := by
  unfold piWeight indepWeight
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hsd : P \ S' = insert p (P \ insert p S') := by
    ext q; simp only [mem_sdiff, mem_insert, not_or]
    by_cases h : q = p
    · subst h; simp [hpP, hpS]
    · simp [h]
  rw [Finset.prod_insert hpS, hsd, Finset.prod_insert (by simp)]
  have h1 : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [show (p : ℝ) ≠ 0 by linarith only [hp_r]]
  rw [h1]
  field_simp [show (p : ℝ) ≠ 0 by linarith only [hp_r], show (p : ℝ) - 1 ≠ 0 by linarith only [hp_r]]

/-- Case 2 balance exclusion: `π`-measure of balanced supports with `|S_d| ≤ 2.1 j`,
`|S_d ∩ (H, X]| ≤ 6000 log j`, and `∃ p ∈ S_d, p > H'` is `≤ 10 * j^{-174}`. -/
lemma case2_balance_pi_le {w H H' X j : ℝ}
    (hH'2 : 2 ≤ H')
    (hH24 : 24 ≤ Real.log H) (hj : 10 ≤ j)
    (hlog_rat : Real.log H / Real.log H' = (j ^ 4375)⁻¹) :
    let P := primesIoc w X
    ∑ S ∈ P.powerset.filter (fun S : Finset ℕ =>
        (S.card : ℝ) ≤ (21 / 10 : ℝ) * j ∧
        ((S ∩ primesIoc H X).card : ℝ) ≤ 6000 * Real.log j ∧
        (∃ p ∈ S, H' < (p : ℝ)) ∧ isHBalanced H S),
      piWeight P S ≤ 10 * (j ^ 174)⁻¹ := by
  intro P
  have hP_pr : ∀ p ∈ P, Nat.Prime p := fun p hp => primesIoc_prime hp
  have hlogH'_pos : 0 < Real.log H' := Real.log_pos (by linarith only [hH'2])
  have hlogH_pos : 0 < Real.log H := by linarith only [hH24]
  have hj_pos : 0 < j := by linarith only [hj]
  have hlogj_nn : 0 ≤ Real.log j := Real.log_nonneg (by linarith only [hj])
  let Δ : ℝ := (1 + (21 / 10 : ℝ) * j) * Real.log H
  let P_hi := primesIoc H X
  let goodS' := P.powerset.filter (fun S' : Finset ℕ =>
    ((S' ∩ P_hi).card : ℝ) ≤ 6000 * Real.log j)
  let cVal : Finset ℕ → Finset ℕ → ℝ := fun S' B =>
    (∑ q ∈ B, Real.log (q : ℝ)) - ∑ q ∈ (S' ∩ P_hi) \ B, Real.log (q : ℝ)
  let pRange : ℝ → Finset ℕ := fun c =>
    primesIoc (max H' (Real.exp (c - Δ - 1))) (Real.exp (c + Δ))
  have hcov : P.powerset.filter (fun S : Finset ℕ =>
        (S.card : ℝ) ≤ (21 / 10 : ℝ) * j ∧
        ((S ∩ P_hi).card : ℝ) ≤ 6000 * Real.log j ∧
        (∃ p ∈ S, H' < (p : ℝ)) ∧ isHBalanced H S) ⊆
      goodS'.biUnion (fun S' => (S' ∩ P_hi).powerset.biUnion (fun B =>
        ((pRange (cVal S' B) ∩ P) \ S').image (fun p => insert p S'))) := by
    intro S hS
    rcases mem_filter.mp hS with ⟨hSp, hSc, hShi_c, ⟨p, hpS, hpH'⟩, ⟨A0, hA0S, hbal0⟩⟩
    have hSP := mem_powerset.mp hSp
    -- Symmetrize so `p ∈ A`.
    have hA_ex : ∃ A : Finset ℕ, A ⊆ S ∧ p ∈ A ∧
        |(∑ q ∈ A, Real.log (q : ℝ)) - ∑ q ∈ S \ A, Real.log (q : ℝ)| ≤ Real.log H := by
      by_cases hpA : p ∈ A0
      · exact ⟨A0, hA0S, hpA, hbal0⟩
      · refine ⟨S \ A0, sdiff_subset, mem_sdiff.mpr ⟨hpS, hpA⟩, ?_⟩
        rw [Finset.sdiff_sdiff_eq_self hA0S, abs_sub_comm]; exact hbal0
    obtain ⟨A, hAS, hpA, hbal⟩ := hA_ex
    let S' := S.erase p
    have hS'_sub : S' ⊆ P := (erase_subset p S).trans hSP
    have hS'_hi_c : ((S' ∩ P_hi).card : ℝ) ≤ 6000 * Real.log j := by
      have hsub : S' ∩ P_hi ⊆ S ∩ P_hi := Finset.inter_subset_inter_right (erase_subset p S)
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hShi_c
    let A1 := A.erase p
    have hA1_sub : A1 ⊆ S' := Finset.erase_subset_erase p hAS
    have hSA_eq : S \ A = S' \ A1 := by
      ext q; simp only [S', A1, mem_sdiff, mem_erase]
      by_cases h : q = p
      · subst h; simp [hpA]
      · simp [h]
    let B0 := (S' \ A1) ∩ P_hi
    have hB0_sub : B0 ⊆ S' ∩ P_hi := Finset.inter_subset_inter_right sdiff_subset
    have hB0_comp : (S' ∩ P_hi) \ B0 = A1 ∩ P_hi := by
      ext q; simp only [B0, mem_sdiff, mem_inter]
      constructor
      · rintro ⟨⟨hqS', hqP⟩, hnot⟩
        exact ⟨by by_contra hna; exact hnot ⟨⟨hqS', hna⟩, hqP⟩, hqP⟩
      · rintro ⟨hqA1, hqP⟩
        exact ⟨⟨hA1_sub hqA1, hqP⟩, fun h => h.1.2 hqA1⟩
    have hA_eq : ∑ q ∈ A, Real.log (q : ℝ) = Real.log (p : ℝ) +
        ∑ q ∈ A1 ∩ P_hi, Real.log (q : ℝ) + ∑ q ∈ A1 \ P_hi, Real.log (q : ℝ) := by
      rw [← Finset.add_sum_erase A (fun q => Real.log (q : ℝ)) hpA,
        ← Finset.sum_inter_add_sum_sdiff A1 P_hi (fun q => Real.log (q : ℝ)), add_assoc]
    have hSA_split : ∑ q ∈ S \ A, Real.log (q : ℝ) =
        ∑ q ∈ B0, Real.log (q : ℝ) + ∑ q ∈ (S' \ A1) \ P_hi, Real.log (q : ℝ) := by
      rw [hSA_eq, ← Finset.sum_inter_add_sum_sdiff (S' \ A1) P_hi (fun q => Real.log (q : ℝ))]
    have hlo_nn : ∀ q ∈ S', 0 ≤ Real.log (q : ℝ) := fun q hq =>
      Real.log_nonneg (by exact_mod_cast (hP_pr q (hS'_sub hq)).one_le)
    have hlo_ub : ∀ T : Finset ℕ, T ⊆ S' \ P_hi →
        0 ≤ ∑ q ∈ T, Real.log (q : ℝ) ∧ ∑ q ∈ T, Real.log (q : ℝ) ≤ (21 / 10 : ℝ) * j * Real.log H := by
      intro T hT
      refine ⟨Finset.sum_nonneg fun q hq => hlo_nn q (mem_sdiff.mp (hT hq)).1, ?_⟩
      have hle : ∑ q ∈ T, Real.log (q : ℝ) ≤ ∑ _q ∈ T, Real.log H := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqP := hS'_sub (mem_sdiff.mp (hT hq)).1
        have hq_not := (mem_sdiff.mp (hT hq)).2
        rcases mem_primesIoc.mp hqP with ⟨hpr, _, hqX⟩
        have hqH : (q : ℝ) ≤ H := by
          by_contra hgt; push Not at hgt
          exact hq_not (mem_primesIoc.mpr ⟨hpr, hgt, hqX⟩)
        exact Real.log_le_log (by exact_mod_cast hpr.pos) hqH
      rw [Finset.sum_const, nsmul_eq_mul] at hle
      have hTc : (T.card : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (hT.trans (sdiff_subset.trans (erase_subset p S)))
      nlinarith only [hle, hTc, hSc, hlogH_pos]
    have h1 := hlo_ub (A1 \ P_hi) (Finset.sdiff_subset_sdiff hA1_sub Subset.rfl)
    have h2 := hlo_ub ((S' \ A1) \ P_hi) (Finset.sdiff_subset_sdiff sdiff_subset Subset.rfl)
    have hbal_p := abs_le.mp hbal
    have hc_eq : cVal S' B0 = (∑ q ∈ B0, Real.log (q : ℝ)) - ∑ q ∈ A1 ∩ P_hi, Real.log (q : ℝ) := by
      simp only [cVal, hB0_comp]
    have hlp_lo : cVal S' B0 - Δ ≤ Real.log (p : ℝ) := by
      dsimp only [Δ]; linarith only [hbal_p.1, hA_eq, hSA_split, hc_eq, h1.2, h2.1]
    have hlp_hi : Real.log (p : ℝ) ≤ cVal S' B0 + Δ := by
      dsimp only [Δ]; linarith only [hbal_p.2, hA_eq, hSA_split, hc_eq, h1.1, h2.2]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hP_pr p (hSP hpS)).pos
    have hp_lo : max H' (Real.exp (cVal S' B0 - Δ - 1)) < (p : ℝ) := by
      refine max_lt hpH' ?_
      rw [← Real.exp_log hp_pos]
      exact Real.exp_lt_exp.mpr (by linarith only [hlp_lo])
    have hp_hi : (p : ℝ) ≤ Real.exp (cVal S' B0 + Δ) := by
      rw [← Real.exp_log hp_pos]; exact Real.exp_le_exp.mpr hlp_hi
    refine mem_biUnion.mpr ⟨S', mem_filter.mpr ⟨mem_powerset.mpr hS'_sub, hS'_hi_c⟩,
      mem_biUnion.mpr ⟨B0, mem_powerset.mpr hB0_sub, mem_image.mpr ⟨p, ?_, insert_erase hpS⟩⟩⟩
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_primesIoc.mpr ⟨hP_pr p (hSP hpS), hp_lo, hp_hi⟩,
      hSP hpS⟩, notMem_erase p S⟩
  have hpi_nn : ∀ S : Finset ℕ, 0 ≤ (if S ∈ P.powerset then piWeight P S else 0) := fun S => by
    split_ifs with h; exact piWeight_nonneg hP_pr (mem_powerset.mp h); exact le_rfl
  have hinner_c : ∀ c : ℝ, ∑ p ∈ pRange c, ((p : ℝ) - 1)⁻¹ ≤ 10 * (j ^ 4374)⁻¹ := by
    intro c
    let a0 := max H' (Real.exp (c - Δ - 1))
    let b0 := Real.exp (c + Δ)
    by_cases hab : a0 ≤ b0
    · have ha1 : 1 ≤ a0 := (by linarith only [hH'2] : (1 : ℝ) ≤ H').trans (le_max_left _ _)
      have ha_pos : 0 < a0 := by linarith only [ha1]
      have hm := mertens1_interval ha1 hab
      have hdiv : b0 / a0 ≤ Real.exp (2 * Δ + 1) := by
        have h1 : Real.exp (c - Δ - 1) ≤ a0 := le_max_right _ _
        calc b0 / a0 ≤ b0 / Real.exp (c - Δ - 1) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) h1
          _ = Real.exp (2 * Δ + 1) := by dsimp only [b0]; rw [← Real.exp_sub]; congr 1; ring
      have hlog_ba : Real.log (b0 / a0) ≤ 2 * Δ + 1 := by
        have := Real.log_le_log (div_pos (Real.exp_pos _) ha_pos) hdiv
        rwa [Real.log_exp] at this
      have hsum_le : ∑ p ∈ primesIoc a0 b0, ((p : ℝ) - 1)⁻¹ ≤
          (2 / Real.log H') * ∑ p ∈ primesIoc a0 b0, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        rcases mem_primesIoc.mp hp with ⟨hpr, hpa, _⟩
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have hpH' : H' < (p : ℝ) := (le_max_left _ _).trans_lt hpa
        have h1 : ((p : ℝ) - 1)⁻¹ ≤ 2 / (p : ℝ) := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by linarith only [hp2]) (by linarith only [hp2])]
          linarith only [hp2]
        have h2 : Real.log H' ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith only [hH'2]) hpH'.le
        exact h1.trans (by
          rw [div_mul_div_comm, div_le_div_iff₀ (by linarith only [hp2]) (mul_pos hlogH'_pos (by linarith only [hp2]))]
          nlinarith only [h2, hp2])
      have hnum : 2 * (2 * Δ + 1 + 12) ≤ 10 * j * Real.log H := by
        dsimp only [Δ]; nlinarith only [hH24, hj]
      calc ∑ p ∈ primesIoc a0 b0, ((p : ℝ) - 1)⁻¹
          ≤ (2 / Real.log H') * (2 * Δ + 1 + 12) :=
            hsum_le.trans (mul_le_mul_of_nonneg_left (by linarith only [hm, hlog_ba]) (by positivity))
        _ = (2 * (2 * Δ + 1 + 12)) / Real.log H' := by ring
        _ ≤ (10 * j * Real.log H) / Real.log H' := div_le_div_of_nonneg_right hnum hlogH'_pos.le
        _ = 10 * j * (Real.log H / Real.log H') := by ring
        _ = 10 * j * (j ^ 4375)⁻¹ := by rw [hlog_rat]
        _ = 10 * (j ^ 4374)⁻¹ := by
            rw [show j ^ 4375 = j ^ 4374 * j by rw [pow_succ]]
            field_simp [(pow_pos hj_pos 4374).ne', hj_pos.ne']
    · push Not at hab
      have hemp : primesIoc a0 b0 = ∅ := by
        ext p; simp only [mem_primesIoc, notMem_empty, iff_false, not_and, not_le]
        intro _ h; linarith only [h, hab]
      change ∑ p ∈ primesIoc a0 b0, ((p : ℝ) - 1)⁻¹ ≤ _
      rw [hemp, Finset.sum_empty]; positivity
  -- Bound the filtered sum using `hcov` and nonnegativity on `P.powerset`.
  have hB_sum : ∀ S' ∈ goodS',
      ∑ B ∈ (S' ∩ P_hi).powerset,
        ∑ S ∈ ((pRange (cVal S' B) ∩ P) \ S').image (fun p => insert p S'), piWeight P S ≤
      piWeight P S' * (10 * (j ^ 174)⁻¹) := by
    intro S' hS'
    have hS'p := (mem_filter.mp hS').1
    have hS'sub := mem_powerset.mp hS'p
    have hS'hi := (mem_filter.mp hS').2
    have hpiS'_nn : 0 ≤ piWeight P S' := piWeight_nonneg hP_pr hS'sub
    have heach_B : ∀ B ∈ (S' ∩ P_hi).powerset,
        ∑ S ∈ ((pRange (cVal S' B) ∩ P) \ S').image (fun p => insert p S'), piWeight P S ≤
          piWeight P S' * (10 * (j ^ 4374)⁻¹) := by
      intro B _
      have hinj : Set.InjOn (fun p => insert p S') ↑((pRange (cVal S' B) ∩ P) \ S') := by
        intro p₁ h1 p₂ h2 heq
        have hp1n : p₁ ∉ S' := (mem_sdiff.mp h1).2
        dsimp only at heq
        have hmem : p₁ ∈ insert p₂ S' := heq ▸ mem_insert_self p₁ S'
        rcases mem_insert.mp hmem with rfl | h'
        · rfl
        · exact absurd h' hp1n
      rw [Finset.sum_image hinj]
      have hterm : ∑ p ∈ (pRange (cVal S' B) ∩ P) \ S', piWeight P (insert p S') =
          piWeight P S' * ∑ p ∈ (pRange (cVal S' B) ∩ P) \ S', ((p : ℝ) - 1)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpP := (mem_inter.mp (mem_sdiff.mp hp).1).2
        exact piWeight_insert_eq hpP (mem_sdiff.mp hp).2 (hP_pr p hpP).two_le
      rw [hterm]
      refine mul_le_mul_of_nonneg_left ?_ hpiS'_nn
      exact (Finset.sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans inter_subset_left) fun p hp _ => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (primesIoc_prime hp).two_le
        exact inv_nonneg.mpr (by linarith only [hp2])).trans (hinner_c (cVal S' B))
    have hcard_B : ((S' ∩ P_hi).powerset.card : ℝ) ≤ j ^ 4200 := by
      rw [Finset.card_powerset]; push_cast
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 := Real.log_two_lt_d9
      have hexp : Real.log 2 * ((S' ∩ P_hi).card : ℝ) ≤ ((4200 : ℕ) : ℝ) * Real.log j := by
        push_cast; nlinarith only [hS'hi, h2, hlogj_nn, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      exact (Real.exp_le_exp.mpr hexp).trans_eq (by rw [← Real.log_pow, Real.exp_log (pow_pos hj_pos 4200)])
    refine (Finset.sum_le_sum heach_B).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((S' ∩ P_hi).powerset.card : ℝ) * (piWeight P S' * (10 * (j ^ 4374)⁻¹))
        ≤ j ^ 4200 * (piWeight P S' * (10 * (j ^ 4374)⁻¹)) :=
          mul_le_mul_of_nonneg_right hcard_B (by positivity)
      _ = piWeight P S' * (10 * (j ^ 174)⁻¹) := by
          rw [show j ^ 4374 = j ^ 4200 * j ^ 174 by rw [← pow_add]]
          field_simp [(pow_pos hj_pos 4200).ne', (pow_pos hj_pos 174).ne']
  have h1 : ∑ S ∈ P.powerset.filter (fun S : Finset ℕ =>
        (S.card : ℝ) ≤ (21 / 10 : ℝ) * j ∧
        ((S ∩ P_hi).card : ℝ) ≤ 6000 * Real.log j ∧
        (∃ p ∈ S, H' < (p : ℝ)) ∧ isHBalanced H S),
      (if S ∈ P.powerset then piWeight P S else 0) ≤ 10 * (j ^ 174)⁻¹ := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun S _ _ => hpi_nn S)).trans ?_
    refine (sum_biUnion_le_of_nonneg hpi_nn).trans ?_
    calc ∑ S' ∈ goodS', ∑ S ∈ (S' ∩ P_hi).powerset.biUnion (fun B =>
            ((pRange (cVal S' B) ∩ P) \ S').image (fun p => insert p S')),
            (if S ∈ P.powerset then piWeight P S else 0)
        ≤ ∑ S' ∈ goodS', ∑ B ∈ (S' ∩ P_hi).powerset,
            ∑ S ∈ ((pRange (cVal S' B) ∩ P) \ S').image (fun p => insert p S'),
              (if S ∈ P.powerset then piWeight P S else 0) :=
          Finset.sum_le_sum fun _ _ => sum_biUnion_le_of_nonneg hpi_nn
      _ = ∑ S' ∈ goodS', ∑ B ∈ (S' ∩ P_hi).powerset,
            ∑ S ∈ ((pRange (cVal S' B) ∩ P) \ S').image (fun p => insert p S'), piWeight P S := by
          refine Finset.sum_congr rfl fun S' hS' => Finset.sum_congr rfl fun B _ =>
            Finset.sum_congr rfl fun S hS => ?_
          rcases mem_image.mp hS with ⟨p, hp, rfl⟩
          have hmem : insert p S' ∈ P.powerset := mem_powerset.mpr
            (insert_subset (mem_inter.mp (mem_sdiff.mp hp).1).2 (mem_powerset.mp (mem_filter.mp hS').1))
          simp [hmem]
      _ ≤ ∑ S' ∈ goodS', piWeight P S' * (10 * (j ^ 174)⁻¹) := Finset.sum_le_sum hB_sum
      _ = (∑ S' ∈ goodS', piWeight P S') * (10 * (j ^ 174)⁻¹) := (Finset.sum_mul ..).symm
      _ ≤ 1 * (10 * (j ^ 174)⁻¹) := mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun S' hS' _ => piWeight_nonneg hP_pr (mem_powerset.mp hS'))).trans_eq (sum_piWeight P))
            (by positivity)
      _ = 10 * (j ^ 174)⁻¹ := one_mul _
  refine (Finset.sum_congr rfl fun S hS => ?_).trans_le h1
  simp [(mem_filter.mp hS).1]

/-- Elementary `log(6/5) ≥ 0.18`, `log(26/25) ≥ 0.0392`, `log(10/9) ≤ 26/243`. -/
private lemma sec5_log_consts :
    (18 / 100 : ℝ) ≤ Real.log (6 / 5 : ℝ) ∧
    (392 / 10000 : ℝ) ≤ Real.log (26 / 25 : ℝ) ∧
    Real.log (10 / 9 : ℝ) ≤ (26 / 243 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · have := sub_sq_div_two_le_log_one_add (x := (1 / 5 : ℝ)) (by norm_num)
    norm_num at this; linarith only [this]
  · have := sub_sq_div_two_le_log_one_add (x := (1 / 25 : ℝ)) (by norm_num)
    norm_num at this; linarith only [this]
  · have := log_one_add_le_sub_sq_div_three (x := (1 / 9 : ℝ)) (by norm_num) (by norm_num)
    norm_num at this; linarith only [this]

/-- Exclusion `(4e)`: `ω_{(R0, z]}(n(n-1)) > 2.1 S` costs `≤ 2 * cDom2 * exp(0.08 * cMert2 - T / 1200)`. -/
lemma sec5_excl_4e {Y X : ℕ} (hY : 3 ≤ Y) {θ R0 z S T : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hY_y0 : (Y : ℝ) ≤ (X : ℝ) ^ θ) (hX2 : 2 ≤ X)
    (hYR0 : (Y : ℝ) ≤ R0) (hR0z : R0 ≤ z)
    (hS_lo : (9 / 10 : ℝ) * T ≤ S) (hT0 : 0 ≤ T)
    (hS_mert : Real.log (Real.log z / Real.log R0) = S)
    (h2θ : 2 / θ ≤ (2 / 100 : ℝ) * S) :
    let y0 : ℝ := (X : ℝ) ^ θ
    let F := ∏ p ∈ Nat.primesLE Y, p
    (Real.log (X : ℝ))⁻¹ *
        ∑ n ∈ (Icc 1 X).filter (fun n : ℕ =>
            2 ≤ n ∧ y0 ^ B1 ≤ (n : ℝ) ∧
            (F : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ) *
              ((F : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ)) ≤ (n : ℝ) ∧
            (21 / 10 : ℝ) * S < (((n * (n - 1)).primeFactors ∩ primesIoc R0 z).card : ℝ)),
          (n : ℝ)⁻¹ ≤
      2 * cDom2 * Real.exp ((8 / 100 : ℝ) * cMert2 - T / 1200) := by
  intro y0 F
  have hX_r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX_r]
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith only [hX_r])
  have hy0_X : y0 ≤ (X : ℝ) := by
    simpa [y0] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hX_r]) hθ1
  have hF_pos : 0 < F := prod_primes_pos _ fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hF_cast : (F : ℝ) = ∏ p ∈ Nat.primesLE Y, (p : ℝ) := by dsimp [F]; push_cast; rfl
  let Py := primesIoc (Y : ℝ) y0
  let Alo := primesIoc R0 z ∩ Py
  have hPy_pr : ∀ p ∈ Py, Nat.Prime p ∧ 3 ≤ p := fun p hp => by
    rcases mem_primesIoc.mp hp with ⟨hpr, hYp, _⟩
    have : Y < p := by exact_mod_cast hYp
    exact ⟨hpr, by omega⟩
  have hhi_card : ∀ n ∈ Icc 1 X, 2 ≤ n →
      (((n * (n - 1)).primeFactors ∩ (primesIoc R0 z \ Py)).card : ℝ) ≤ 2 / θ := by
    intro n hnI hn2
    let K := (n * (n - 1)).primeFactors ∩ (primesIoc R0 z \ Py)
    have hK_prod : y0 ^ K.card ≤ ((n * (n - 1) : ℕ) : ℝ) := by
      have h1 : ∏ _p ∈ K, y0 ≤ ∏ p ∈ K, (p : ℝ) := by
        refine prod_le_prod_real (fun _ _ => by dsimp [y0]; positivity) fun p hp => ?_
        have hpm := (mem_sdiff.mp (mem_inter.mp hp).2).1
        have hpnot := (mem_sdiff.mp (mem_inter.mp hp).2).2
        rcases mem_primesIoc.mp hpm with ⟨hpr, hpR0, _⟩
        by_contra hle; push Not at hle
        exact hpnot (mem_primesIoc.mpr ⟨hpr, hYR0.trans_lt hpR0, hle.le⟩)
      rw [Finset.prod_const] at h1
      have h2 : ∏ p ∈ K, p ∣ n * (n - 1) := by
        have hpos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
        exact (Finset.prod_dvd_prod_of_subset _ _ id inter_subset_left).trans
          (Nat.prod_primeFactors_dvd (n * (n - 1)))
      have h3 : (∏ p ∈ K, p : ℕ) ≤ n * (n - 1) :=
        Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) h2
      have h4 : ∏ p ∈ K, (p : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by rw [← Nat.cast_prod]; exact_mod_cast h3
      exact h1.trans h4
    have hnn_le : ((n * (n - 1) : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
      have hnX : n ≤ X := (mem_Icc.mp hnI).2
      have : n * (n - 1) ≤ X * X := Nat.mul_le_mul hnX (by omega)
      rw [sq]; exact_mod_cast this
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _ |> fun h => pow_pos h _) (hK_prod.trans hnn_le)
    rw [Real.log_pow, Real.log_rpow hX_pos, Real.log_pow] at hlog
    push_cast at hlog
    rw [le_div_iff₀ hθ]
    nlinarith only [hlog, hL_pos, hθ]
  let badU := (patSpace Py).filter (fun u => (208 / 100 : ℝ) * S ≤ (((u.1 ∪ u.2) ∩ Alo).card : ℝ))
  let cell : ℕ → Finset ℕ × Finset ℕ → Finset ℕ := fun rF u =>
    (Icc 1 X).filter (fun n : ℕ =>
      n % F = rF ∧ natPat Py n = u ∧ y0 ^ B1 ≤ (n : ℝ) ∧
      (F : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ)) * ((F : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ))) ≤ (n : ℝ))
  have hcov : (Icc 1 X).filter (fun n : ℕ =>
        2 ≤ n ∧ y0 ^ B1 ≤ (n : ℝ) ∧
        (F : ℝ) * (Sprod Py n : ℝ) * ((F : ℝ) * (Sprod Py n : ℝ)) ≤ (n : ℝ) ∧
        (21 / 10 : ℝ) * S < (((n * (n - 1)).primeFactors ∩ primesIoc R0 z).card : ℝ)) ⊆
      (range F).biUnion (fun rF => badU.biUnion (fun u => cell rF u)) := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnI, hn2, hyB, hSp, hbig⟩
    have hu_mem : natPat Py n ∈ patSpace Py := natPat_mem (fun p hp => (hPy_pr p hp).1) n
    have hSp_eq : (Sprod Py n : ℝ) = ∏ p ∈ (natPat Py n).1 ∪ (natPat Py n).2, (p : ℝ) := by
      unfold Sprod; push_cast; rfl
    have hsplit_eq : (n * (n - 1)).primeFactors ∩ primesIoc R0 z =
        ((n * (n - 1)).primeFactors ∩ Alo) ∪ ((n * (n - 1)).primeFactors ∩ (primesIoc R0 z \ Py)) := by
      ext p; simp only [Alo, mem_inter, mem_union, mem_sdiff]; tauto
    have hlo_eq : (n * (n - 1)).primeFactors ∩ Alo = ((natPat Py n).1 ∪ (natPat Py n).2) ∩ Alo := by
      ext p; simp only [mem_inter]
      by_cases hpA : p ∈ Alo
      · have hpPy : p ∈ Py := (mem_inter.mp hpA).2
        simp only [hpA, and_true, Nat.mem_primeFactors, natPat_nonblank_iff (fun q hq => (hPy_pr q hq).1) n p (by omega)]
        exact ⟨fun ⟨_, hd, _⟩ => ⟨hpPy, hd⟩, fun ⟨_, hd⟩ => ⟨(hPy_pr p hpPy).1, hd, Nat.mul_ne_zero (by omega) (by omega)⟩⟩
      · simp [hpA]
    have hcu := Finset.card_union_le ((n * (n - 1)).primeFactors ∩ Alo)
      ((n * (n - 1)).primeFactors ∩ (primesIoc R0 z \ Py))
    rw [← hsplit_eq, hlo_eq] at hcu
    have hcu_r : (((n * (n - 1)).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤
        ((((natPat Py n).1 ∪ (natPat Py n).2) ∩ Alo).card : ℝ) +
        (((n * (n - 1)).primeFactors ∩ (primesIoc R0 z \ Py)).card : ℝ) := by exact_mod_cast hcu
    have hcard_u : (208 / 100 : ℝ) * S ≤ ((((natPat Py n).1 ∪ (natPat Py n).2) ∩ Alo).card : ℝ) := by
      linarith only [hbig, hcu_r, hhi_card n hnI hn2, h2θ]
    refine mem_biUnion.mpr ⟨n % F, mem_range.mpr (Nat.mod_lt n hF_pos),
      mem_biUnion.mpr ⟨natPat Py n, mem_filter.mpr ⟨hu_mem, hcard_u⟩,
        mem_filter.mpr ⟨hnI, rfl, rfl, hyB, hSp_eq ▸ hSp⟩⟩⟩
  have hsum_le : ∑ n ∈ (Icc 1 X).filter (fun n : ℕ =>
        2 ≤ n ∧ y0 ^ B1 ≤ (n : ℝ) ∧
        (F : ℝ) * (Sprod Py n : ℝ) * ((F : ℝ) * (Sprod Py n : ℝ)) ≤ (n : ℝ) ∧
        (21 / 10 : ℝ) * S < (((n * (n - 1)).primeFactors ∩ primesIoc R0 z).card : ℝ)), (n : ℝ)⁻¹ ≤
      ∑ rF ∈ range F, ∑ u ∈ badU, ∑ n ∈ cell rF u, (n : ℝ)⁻¹ := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)).trans ?_
    refine (sum_biUnion_le_of_nonneg (fun _ => by positivity)).trans ?_
    exact Finset.sum_le_sum fun _ _ => sum_biUnion_le_of_nonneg (fun _ => by positivity)
  have hAlo_sum : ∑ p ∈ Alo, (p : ℝ)⁻¹ ≤ S + cMert2 := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹)
      (inter_subset_left : Alo ⊆ primesIoc R0 z) (fun _ _ _ => by positivity)
    have hR0_2 : 2 ≤ R0 := (by exact_mod_cast (show 2 ≤ Y by omega) : (2 : ℝ) ≤ Y).trans hYR0
    have h2 := (sum_inv_primes_Ioc_bounds hR0_2 hR0z).2
    rw [hS_mert] at h2
    exact h1.trans h2
  have hch := nuWeight_chernoff_upper_sub hPy_pr (inter_subset_right : Alo ⊆ Py)
    (t := Real.log (26 / 25 : ℝ)) (k := (208 / 100 : ℝ) * S) (Real.log_nonneg (by norm_num))
  have hexp_le : 2 * (Real.exp (Real.log (26 / 25 : ℝ)) - 1) * (∑ p ∈ Alo, (p : ℝ)⁻¹) -
      Real.log (26 / 25 : ℝ) * ((208 / 100 : ℝ) * S) ≤ (8 / 100 : ℝ) * cMert2 - T / 1200 := by
    rw [Real.exp_log (by norm_num)]
    have hlc := sec5_log_consts.2.1
    have hS0 : 0 ≤ S := by linarith only [hS_lo, hT0]
    nlinarith only [hAlo_sum, hlc, hS_lo, hS0]
  calc (Real.log (X : ℝ))⁻¹ * _
      ≤ ∑ rF ∈ range F, ∑ u ∈ badU, (Real.log (X : ℝ))⁻¹ * ∑ n ∈ cell rF u, (n : ℝ)⁻¹ := by
        refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hL_pos.le)).trans_eq ?_
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ _rF ∈ range F, ∑ u ∈ badU, 2 * cDom2 * (F : ℝ)⁻¹ * nuWeight Py u := by
        refine Finset.sum_le_sum fun rF _ => Finset.sum_le_sum fun u hu => ?_
        rw [hF_cast]; exact low_domination_y0 hY hY_y0 hy0_X rF u (mem_filter.mp hu).1
    _ = 2 * cDom2 * ∑ u ∈ badU, nuWeight Py u := by
        simp_rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [(Nat.cast_pos.mpr hF_pos : (0 : ℝ) < (F : ℝ)).ne']
    _ ≤ 2 * cDom2 * Real.exp ((8 / 100 : ℝ) * cMert2 - T / 1200) := by
        have hc := cDom2_pos
        exact mul_le_mul_of_nonneg_left (hch.trans (Real.exp_le_exp.mpr hexp_le)) (by linarith only [hc])

/-! ### 4. Bridge from good `n` (passing `(3)`, `(4)`, squarefree) to `sec7Sum` -/

/-- For a fixed comparison `(w, M)` and index `r`, decompose `n` passing `(3)`, `(4)`,
and square exclusion into `sec7Sum` up to a factor of `C`. -/
lemma sec5_good_to_sec7 {C Ystar X : ℕ} (hC : 1 ≤ C)
    {Q : Set ℕ} {a : ℕ → ℤ} (hQsf : IsSquarefreeSystem Q)
    (hQbin : IsBinaryResidues Q a) (hbdd : HasBoundedHighTuples C Q a)
    {w P1 P2 R0 z Z S T H14 M : ℝ}
    (hw : 2 ≤ w) (hYs_R0 : (Ystar : ℝ) ≤ R0)
    (hw_P1 : w ≤ P1) (hP1_4 : 4 ≤ P1) (hP12 : P1 ≤ P2) (hP2_R0 : P2 < R0)
    (hR0z : R0 ≤ z) (hzZ : z ≤ Z)
    (hH14_ge1 : 1 ≤ H14) (hz_H14 : z ^ (Nat.floor (2 * T) + 1) ≤ H14)
    (_hM0 : 0 ≤ M) (_hT0 : 0 ≤ T) (hS0 : 0 ≤ S) :
    let N := w ^ M
    let H := H14 ^ 4
    let H12 := H14 ^ 2
    let H34 := H14 ^ 3
    let P_w := primesIoc w (X : ℝ)
    ∑ n ∈ (Icc 1 X).filter (fun n : ℕ =>
        (∀ p : ℕ, Nat.Prime p → Ystar < p → ¬ p ^ 2 ∣ n * (n - 1)) ∧
        (((n * (n - 1)).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (21 / 10 : ℝ) * S ∧
        ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
          (n : ℝ) ≤ (highPart (Nat.floor w) q : ℝ) * N ∧
          let S_d := q.primeFactors.filter (fun p => Nat.floor w < p)
          let S0 := S_d.filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)])
          let S1 := S_d.filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])
          (∃ ag : Bool,
            let Su := if ag then S1 else S0
            let Sv := if ag then S0 else S1
            H ≤ ∏ p ∈ Sv, (p : ℝ) ∧
            H * (∏ p ∈ Sv, (p : ℝ)) ≤ ∏ p ∈ Su, (p : ℝ) ∧
            Sv ⊆ primesIoc w Z) ∧
          (S_d ∩ primesIoc P1 P2).Nonempty ∧
          ((S_d ∩ primesIoc w P2).card : ℝ) ≤ (4 / 100 : ℝ) * T ∧
          ((S_d ∩ primesIoc w z).card : ℝ) ≤ 2 * T ∧
          (9 / 10 : ℝ) * S ≤ ((S_d ∩ primesIoc R0 z).card : ℝ)),
      (n : ℝ)⁻¹ ≤
      (C : ℝ) * ∑ ag : Bool, sec7Sum w P1 P2 R0 z Z N S T H12 H34 X ag := by
  intro N H H12 H34 P_w
  have hP2_f : 2 ≤ Nat.floor P2 := Nat.le_floor (by norm_cast; linarith only [hP1_4, hP12])
  obtain ⟨r_hi, hr_hi⟩ := exists_indexed_high_tuples hC hbdd (Nat.floor P2) hP2_f
  let ShiOf : Finset ℕ → Finset ℕ → Bool → ℕ → Fin C → Finset ℕ :=
    fun E_set V_set ag x idx =>
      (E_set \ primesIoc w P2).filter (fun t =>
        r_hi idx ((E_set \ primesIoc w P2) ∪ V_set ∪ x.primeFactors) ≡ (aNat ag : ℤ) [ZMOD (t : ℤ)])
  let goodE := (primesIoc w z).powerset.filter (fun E : Finset ℕ =>
    ((E ∩ primesIoc w P2).card : ℝ) ≤ (4 / 100 : ℝ) * T ∧ (E.card : ℝ) ≤ 2 * T)
  let goodV := (primesIoc z Z).powerset.filter (fun V : Finset ℕ => H12 ≤ ∏ p ∈ V, (p : ℝ))
  let goodX : Finset ℕ → Finset ℕ := fun V =>
    (Icc 1 X).filter (fun x => isZFree z x ∧ H34 * (∏ p ∈ V, (p : ℝ)) ≤ (x : ℝ))
  let bucket : Bool → Finset ℕ → Finset ℕ → Finset ℕ → ℕ → Fin C → Finset ℕ :=
    fun ag E_set V_set S_lo x idx =>
      let S_hi := ShiOf E_set V_set ag x idx
      let A := ∏ p ∈ S_lo ∪ S_hi, p
      let B := ∏ p ∈ (E_set \ (S_lo ∪ S_hi)) ∪ V_set, p
      let c := cOf A B x (eOf ag)
      (Icc 1 X).filter (fun n : ℕ =>
        Nat.Coprime x B ∧
        ∃ p ∈ primesIoc P1 P2 \ E_set, ∃ h ∈ Icc (p - 1) (Nat.floor ((p : ℝ) * N)),
          n = aNat ag + A * x * Dof c B h ∧
          p ∣ Dof c B h * Lof A B x c h (eOf ag) ∧
          (((Dof c B h * Lof A B x c h (eOf ag)).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S)
  -- Helper: each bucket sums to `≤ (∏ E)⁻¹ * (∏ V)⁻¹ * x⁻¹ * Gfun ...`.
  have hbucket_le : ∀ ag, ∀ E_set ∈ goodE, ∀ V_set ∈ goodV,
      ∀ S_lo ∈ (E_set ∩ primesIoc w P2).powerset, ∀ x ∈ goodX V_set, ∀ idx : Fin C,
      ∑ n ∈ bucket ag E_set V_set S_lo x idx, (n : ℝ)⁻¹ ≤
        (∏ p ∈ E_set, (p : ℝ))⁻¹ * (∏ p ∈ V_set, (p : ℝ))⁻¹ * (x : ℝ)⁻¹ *
          maxGhi E_set V_set S_lo (eOf ag) P1 P2 R0 z N S w x := by
    intro ag E_set hEm V_set hVm S_lo hSlom x hxm idx
    have hE := mem_powerset.mp (mem_filter.mp hEm).1
    have hV := mem_powerset.mp (mem_filter.mp hVm).1
    have hSlo := mem_powerset.mp hSlom
    let S_hi := ShiOf E_set V_set ag x idx
    have hShi_sub : S_hi ⊆ E_set \ primesIoc w P2 := filter_subset _ _
    have hSa : S_lo ∪ S_hi ⊆ E_set :=
      union_subset (hSlo.trans inter_subset_left) (hShi_sub.trans sdiff_subset)
    let A := ∏ p ∈ S_lo ∪ S_hi, p
    let B := ∏ p ∈ (E_set \ (S_lo ∪ S_hi)) ∪ V_set, p
    have hAB_eq : A * B = (∏ p ∈ E_set, p) * (∏ p ∈ V_set, p) := by
      have hEV : Disjoint (E_set \ (S_lo ∪ S_hi)) V_set :=
        (primesIoc_disjoint le_rfl).mono (sdiff_subset.trans hE) hV
      dsimp only [A, B]
      rw [Finset.prod_union hEV, ← mul_assoc]
      have hsd := Finset.prod_sdiff hSa (f := id)
      dsimp only [id] at hsd; rw [mul_comm (∏ p ∈ S_lo ∪ S_hi, p), hsd]
    have hE_pos : 1 ≤ ∏ p ∈ E_set, p := prod_primes_pos _ fun p hp => primesIoc_prime (hE hp)
    have hV_pos : 1 ≤ ∏ p ∈ V_set, p := prod_primes_pos _ fun p hp => primesIoc_prime (hV hp)
    have hx_pos : 1 ≤ x := (mem_Icc.mp (mem_filter.mp hxm).1).1
    by_cases hcop : Nat.Coprime x B
    · let c := cOf A B x (eOf ag)
      let pred : ℕ → ℕ → Prop := fun p h =>
        p ∣ Dof c B h * Lof A B x c h (eOf ag) ∧
        (((Dof c B h * Lof A B x c h (eOf ag)).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S
      have hchoose : ∀ n ∈ bucket ag E_set V_set S_lo x idx,
          ∃ ph : ℕ × ℕ, ph.1 ∈ primesIoc P1 P2 \ E_set ∧
            ph.2 ∈ Icc (ph.1 - 1) (Nat.floor ((ph.1 : ℝ) * N)) ∧
            n = aNat ag + A * x * Dof c B ph.2 ∧ pred ph.1 ph.2 := by
        intro n hn
        rcases (mem_filter.mp hn).2.2 with ⟨p, hp, h, hh, heq, hpr1, hpr2⟩
        exact ⟨(p, h), hp, hh, heq, hpr1, hpr2⟩
      -- Map via `n ↦ (p_n, h_n)` on the filtered bucket.
      have hG_le : ∑ n ∈ bucket ag E_set V_set S_lo x idx, (n : ℝ)⁻¹ ≤
          (∏ p ∈ E_set, (p : ℝ))⁻¹ * (∏ p ∈ V_set, (p : ℝ))⁻¹ * (x : ℝ)⁻¹ *
            Gfun A B (eOf ag) P1 P2 R0 z N S E_set x := by
        let P12 := primesIoc P1 P2 \ E_set
        have hG_eq : Gfun A B (eOf ag) P1 P2 R0 z N S E_set x =
            ∑ p ∈ P12, ∑ h ∈ (Icc (p - 1) (Nat.floor ((p : ℝ) * N))).filter (pred p), (h : ℝ)⁻¹ := by
          unfold Gfun
          rw [ite_eq_left_iff.mpr fun h => absurd hcop h]
          refine Finset.sum_congr rfl fun p _ => ?_
          unfold gPrime
          exact (Finset.sum_filter (fun h => pred p h) (fun h : ℕ => (h : ℝ)⁻¹)).symm
        have hG_sig : ∑ p ∈ P12, ∑ h ∈ (Icc (p - 1) (Nat.floor ((p : ℝ) * N))).filter (pred p), (h : ℝ)⁻¹ =
            ∑ ph ∈ P12.sigma (fun p => (Icc (p - 1) (Nat.floor ((p : ℝ) * N))).filter (pred p)), (ph.2 : ℝ)⁻¹ :=
          (Finset.sum_sigma P12 (fun p => (Icc (p - 1) (Nat.floor ((p : ℝ) * N))).filter (pred p))
            (fun ph : Sigma (fun _ : ℕ => ℕ) => (ph.2 : ℝ)⁻¹)).symm
        rw [hG_eq, hG_sig]
        let fph : (n : ℕ) → Sigma (fun _ : ℕ => ℕ) := fun n =>
          if hn : n ∈ bucket ag E_set V_set S_lo x idx then
            ⟨(Classical.choose (hchoose n hn)).1, (Classical.choose (hchoose n hn)).2⟩
          else ⟨0, 0⟩
        have hinj : Set.InjOn fph ↑(bucket ag E_set V_set S_lo x idx) := by
          intro n₁ h1 n₂ h2 heq
          have h1' : n₁ ∈ bucket ag E_set V_set S_lo x idx := h1
          have h2' : n₂ ∈ bucket ag E_set V_set S_lo x idx := h2
          simp only [fph, h1', h2', ↓reduceDIte] at heq
          have hs1 := Classical.choose_spec (hchoose n₁ h1')
          have hs2 := Classical.choose_spec (hchoose n₂ h2')
          have hh_eq : (Classical.choose (hchoose n₁ h1')).2 = (Classical.choose (hchoose n₂ h2')).2 :=
            eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          rw [hs1.2.2.1, hs2.2.2.1, hh_eq]
        have hterm : ∑ n ∈ bucket ag E_set V_set S_lo x idx, (n : ℝ)⁻¹ ≤
            ∑ n ∈ bucket ag E_set V_set S_lo x idx,
              ((∏ p ∈ E_set, (p : ℝ))⁻¹ * (∏ p ∈ V_set, (p : ℝ))⁻¹ * (x : ℝ)⁻¹ * ((fph n).2 : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hs := Classical.choose_spec (hchoose n hn)
          simp only [fph, hn, ↓reduceDIte]
          set p := (Classical.choose (hchoose n hn)).1
          set h := (Classical.choose (hchoose n hn)).2
          have hp_pr := primesIoc_prime (mem_sdiff.mp hs.1).1
          have hh1 : 1 ≤ h := by have := (mem_Icc.mp hs.2.1).1; have := hp_pr.two_le; omega
          have hden_pos : (0 : ℝ) < (∏ p ∈ E_set, (p : ℝ)) * (∏ p ∈ V_set, (p : ℝ)) * (x : ℝ) * (h : ℝ) := by
            have : (1 : ℝ) ≤ ∏ p ∈ E_set, (p : ℝ) := by rw [← Nat.cast_prod]; exact_mod_cast hE_pos
            have : (1 : ℝ) ≤ ∏ p ∈ V_set, (p : ℝ) := by rw [← Nat.cast_prod]; exact_mod_cast hV_pos
            have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_pos
            have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
            positivity
          have hden_le : (∏ p ∈ E_set, p) * (∏ p ∈ V_set, p) * x * h ≤ n := by
            rw [hs.2.2.1, ← hAB_eq]
            unfold Dof
            have h1 : A * x * (B * h) ≤ A * x * (c + B * h) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
            calc A * B * x * h = A * x * (B * h) := by ring
              _ ≤ A * x * (c + B * h) := h1
              _ ≤ aNat ag + A * x * (c + B * h) := Nat.le_add_left _ _
          have hden_le_r : (∏ p ∈ E_set, (p : ℝ)) * (∏ p ∈ V_set, (p : ℝ)) * (x : ℝ) * (h : ℝ) ≤ (n : ℝ) := by
            have := Nat.cast_le (α := ℝ).mpr hden_le; simpa [Nat.cast_prod] using this
          exact (inv_anti₀ hden_pos hden_le_r).trans_eq (by
            simp only [mul_inv_rev]; ring)
        refine hterm.trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by
          have : (0 : ℝ) ≤ ∏ p ∈ E_set, (p : ℝ) := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
          have : (0 : ℝ) ≤ ∏ p ∈ V_set, (p : ℝ) := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
          positivity)
        rw [← Finset.sum_image (f := fun z : Sigma (fun _ : ℕ => ℕ) => (z.2 : ℝ)⁻¹) hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro z hz
        rcases mem_image.mp hz with ⟨n, hn, rfl⟩
        have hs := Classical.choose_spec (hchoose n hn)
        simp only [fph, hn, ↓reduceDIte]
        exact mem_sigma.mpr ⟨hs.1, mem_filter.mpr ⟨hs.2.1, hs.2.2.2⟩⟩
      exact hG_le.trans (mul_le_mul_of_nonneg_left (Gfun_le_maxGhi hShi_sub (eOf ag) P1 R0 z N S x) (by
        have : (0 : ℝ) ≤ ∏ p ∈ E_set, (p : ℝ) := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
        have : (0 : ℝ) ≤ ∏ p ∈ V_set, (p : ℝ) := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
        positivity))
    · have hemp : bucket ag E_set V_set S_lo x idx = ∅ := by
        ext n; simp only [bucket, mem_filter, notMem_empty, iff_false]; rintro ⟨_, h, _⟩; exact hcop h
      rw [hemp, Finset.sum_empty]
      have : (0 : ℝ) ≤ ∏ p ∈ E_set, (p : ℝ) := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
      have : (0 : ℝ) ≤ ∏ p ∈ V_set, (p : ℝ) := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
      exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr ‹_›) (inv_nonneg.mpr ‹_›))
        (by positivity)) (maxGhi_nonneg ..)
  -- Cover every good `n` by one bucket.
  let bigUnion : Finset ℕ := (univ : Finset (Fin C)).biUnion fun idx =>
    (univ : Finset Bool).biUnion fun ag =>
      goodE.biUnion fun E_set =>
        goodV.biUnion fun V_set =>
          (E_set ∩ primesIoc w P2).powerset.biUnion fun S_lo =>
            (goodX V_set).biUnion fun x => bucket ag E_set V_set S_lo x idx
  have hcov : (Icc 1 X).filter (fun n : ℕ =>
        (∀ p : ℕ, Nat.Prime p → Ystar < p → ¬ p ^ 2 ∣ n * (n - 1)) ∧
        (((n * (n - 1)).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (21 / 10 : ℝ) * S ∧
        ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
          (n : ℝ) ≤ (highPart (Nat.floor w) q : ℝ) * N ∧
          let S_d := q.primeFactors.filter (fun p => Nat.floor w < p)
          let S0 := S_d.filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)])
          let S1 := S_d.filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])
          (∃ ag : Bool,
            let Su := if ag then S1 else S0
            let Sv := if ag then S0 else S1
            H ≤ ∏ p ∈ Sv, (p : ℝ) ∧
            H * (∏ p ∈ Sv, (p : ℝ)) ≤ ∏ p ∈ Su, (p : ℝ) ∧
            Sv ⊆ primesIoc w Z) ∧
          (S_d ∩ primesIoc P1 P2).Nonempty ∧
          ((S_d ∩ primesIoc w P2).card : ℝ) ≤ (4 / 100 : ℝ) * T ∧
          ((S_d ∩ primesIoc w z).card : ℝ) ≤ 2 * T ∧
          (9 / 10 : ℝ) * S ≤ ((S_d ∩ primesIoc R0 z).card : ℝ)) ⊆ bigUnion := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnI, hsqf, hnn_c, q, hq, hqn, hmod, hnw,
      ⟨ag, hvH, huHv, hSvZ⟩, ⟨p, hp_mem⟩, hlo_c, hz_c, hR0_c⟩
    set S_d := q.primeFactors.filter (fun t => Nat.floor w < t)
    set S0 := S_d.filter (fun t : ℕ => a q ≡ 0 [ZMOD (t : ℤ)])
    set S1 := S_d.filter (fun t : ℕ => a q ≡ 1 [ZMOD (t : ℤ)])
    set Su := if ag then S1 else S0
    set Sv := if ag then S0 else S1
    have hSd_pr : ∀ t ∈ S_d, Nat.Prime t := fun t ht => Nat.prime_of_mem_primeFactors (mem_filter.mp ht).1
    have hSd_Pw : S_d ⊆ P_w := fun t ht => by
      rcases mem_filter.mp ht with ⟨htq, htw⟩
      exact mem_primesIoc.mpr ⟨Nat.prime_of_mem_primeFactors htq,
        (Nat.floor_lt (by linarith only [hw])).mp htw,
        Nat.cast_le.mpr ((Nat.le_of_dvd (hQsf q hq).1 (Nat.dvd_of_mem_primeFactors htq)).trans
          (hqn.trans (mem_Icc.mp hnI).2))⟩
    have hS01_disj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun t h0 h1 => by
      have hd : (t : ℤ) ∣ (1 : ℤ) - 0 := Int.modEq_iff_dvd.mp
        ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h1).2)
      have hle : t ≤ 1 := Nat.le_of_dvd (by omega) (by exact_mod_cast (by simpa using hd : (t : ℤ) ∣ (1 : ℕ)))
      have := (hSd_pr t (mem_filter.mp h0).1).two_le; omega
    have hS01_un : S0 ∪ S1 = S_d := by
      ext t; simp only [S0, S1, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases hQbin q hq t (mem_filter.mp h).1 with h0 | h1
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, h1⟩
    have hSuv_disj : Disjoint Su Sv := by cases ag <;> [exact hS01_disj; exact hS01_disj.symm]
    have hSuv_un : Su ∪ Sv = S_d := by cases ag <;> [exact hS01_un; exact (union_comm S1 S0).trans hS01_un]
    have hSu_sub : Su ⊆ S_d := hSuv_un ▸ subset_union_left
    have hSv_sub : Sv ⊆ S_d := hSuv_un ▸ subset_union_right
    have hp_Sd : p ∈ S_d := (mem_inter.mp hp_mem).1
    have hp_P12 : p ∈ primesIoc P1 P2 := (mem_inter.mp hp_mem).2
    have hp_wz : p ∈ primesIoc w z := primesIoc_mono hw_P1 (hP2_R0.le.trans hR0z) hp_P12
    have hp_pr := primesIoc_prime hp_P12
    let E_set := (S_d ∩ primesIoc w z).erase p
    let S_lo := E_set ∩ primesIoc w P2 ∩ Su
    let S_hi := (E_set \ primesIoc w P2) ∩ Su
    let x_set := Su \ primesIoc w z
    let V_set := Sv \ primesIoc w z
    let x := ∏ t ∈ x_set, t
    have hE_sub : E_set ⊆ primesIoc w z := (erase_subset ..).trans inter_subset_right
    have hE_Sd : E_set ⊆ S_d := (erase_subset ..).trans inter_subset_left
    have hE_mem : E_set ∈ goodE := mem_filter.mpr ⟨mem_powerset.mpr hE_sub,
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right hE_Sd))).trans hlo_c,
      (Nat.cast_le.mpr (Finset.card_le_card (erase_subset ..))).trans hz_c⟩
    have hV_sub : V_set ⊆ primesIoc z Z := fun t ht => by
      rcases mem_sdiff.mp ht with ⟨htv, htnz⟩
      rcases mem_primesIoc.mp (hSvZ htv) with ⟨hpr, htw, htZ⟩
      exact mem_primesIoc.mpr ⟨hpr, by by_contra h; push Not at h; exact htnz (mem_primesIoc.mpr ⟨hpr, htw, h⟩), htZ⟩
    have hdz_le_H14 : ∏ t ∈ S_d ∩ primesIoc w z, (t : ℝ) ≤ H14 := by
      have hz2 : (2 : ℝ) ≤ z := by linarith only [hw, hw_P1, hP12, hP2_R0, hR0z]
      have h1 : ∏ t ∈ S_d ∩ primesIoc w z, (t : ℝ) ≤ ∏ _t ∈ S_d ∩ primesIoc w z, z :=
        prod_le_prod_real (fun _ _ => Nat.cast_nonneg _) (fun t ht => (mem_primesIoc.mp (mem_inter.mp ht).2).2.2)
      rw [Finset.prod_const] at h1
      exact h1.trans ((pow_le_pow_right₀ (by linarith only [hz2])
        ((Nat.le_floor hz_c).trans (Nat.le_succ _))).trans hz_H14)
    have hSv_split : (∏ t ∈ Sv, (t : ℝ)) = (∏ t ∈ Sv ∩ primesIoc w z, (t : ℝ)) * (∏ t ∈ V_set, (t : ℝ)) :=
      (Finset.prod_inter_mul_prod_sdiff Sv (primesIoc w z) (fun t => (t : ℝ))).symm
    have hSu_split : (∏ t ∈ Su, (t : ℝ)) = (∏ t ∈ Su ∩ primesIoc w z, (t : ℝ)) * (∏ t ∈ x_set, (t : ℝ)) :=
      (Finset.prod_inter_mul_prod_sdiff Su (primesIoc w z) (fun t => (t : ℝ))).symm
    have hSv_lo_le : ∏ t ∈ Sv ∩ primesIoc w z, (t : ℝ) ≤ H14 :=
      (prod_le_prod_subset_real (f := fun t : ℕ => (t : ℝ)) (Finset.inter_subset_inter_right hSv_sub)
        (fun t ht => Nat.one_le_cast.mpr (hSd_pr t (mem_inter.mp ht).1).one_le)).trans hdz_le_H14
    have hSu_lo_le : ∏ t ∈ Su ∩ primesIoc w z, (t : ℝ) ≤ H14 :=
      (prod_le_prod_subset_real (f := fun t : ℕ => (t : ℝ)) (Finset.inter_subset_inter_right hSu_sub)
        (fun t ht => Nat.one_le_cast.mpr (hSd_pr t (mem_inter.mp ht).1).one_le)).trans hdz_le_H14
    have hV_lb : H12 ≤ ∏ t ∈ V_set, (t : ℝ) := by
      have hV_nn : 0 ≤ ∏ t ∈ V_set, (t : ℝ) := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
      have h1 : H14 ^ 4 ≤ H14 * ∏ t ∈ V_set, (t : ℝ) := by
        dsimp only [H] at hvH; nlinarith only [hvH, hSv_split, hSv_lo_le, hV_nn]
      have h2 : H14 * H14 ^ 3 = H14 ^ 4 := by ring
      have h3 : H14 ^ 3 ≤ ∏ t ∈ V_set, (t : ℝ) := by nlinarith only [h1, h2, hH14_ge1]
      dsimp only [H12]; nlinarith only [h3, hH14_ge1]
    have hV_mem : V_set ∈ goodV := mem_filter.mpr ⟨mem_powerset.mpr hV_sub, hV_lb⟩
    have hx_cast : (x : ℝ) = ∏ t ∈ x_set, (t : ℝ) := by dsimp [x]; push_cast; rfl
    have hx_lb : H34 * (∏ t ∈ V_set, (t : ℝ)) ≤ (x : ℝ) := by
      rw [hx_cast]
      have hx_nn : 0 ≤ ∏ t ∈ x_set, (t : ℝ) := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
      have hV_le_v : ∏ t ∈ V_set, (t : ℝ) ≤ ∏ t ∈ Sv, (t : ℝ) :=
        prod_le_prod_subset_real sdiff_subset (fun t ht => by exact_mod_cast (hSd_pr t (hSv_sub ht)).one_le)
      have h1 : H14 ^ 4 * (∏ t ∈ V_set, (t : ℝ)) ≤ H14 * (∏ t ∈ x_set, (t : ℝ)) := by
        have hH4 : 0 ≤ H14 ^ 4 := by positivity
        dsimp only [H] at huHv; nlinarith only [huHv, hSu_split, hSu_lo_le, hx_nn, hV_le_v, hH4]
      dsimp only [H34]; nlinarith only [h1, hH14_ge1]
    have hx_pr : ∀ t ∈ x_set, Nat.Prime t := fun t ht => hSd_pr t (hSu_sub (mem_sdiff.mp ht).1)
    have hx_pos : 1 ≤ x := prod_primes_pos _ hx_pr
    have hx_X : x ≤ X := by
      have hd1 : x ∣ highPart (Nat.floor w) q :=
        Finset.prod_dvd_prod_of_subset _ _ id (sdiff_subset.trans hSu_sub)
      exact (Nat.le_of_dvd (hQsf q hq).1 (hd1.trans (highPart_dvd (hQsf q hq).2))).trans
        (hqn.trans (mem_Icc.mp hnI).2)
    have hx_zf : isZFree z x := fun t ht htx => by
      have hpr := (Nat.mem_primesLE.mp ht).2
      have htm := (prime_dvd_prod_primes hx_pr hpr).mp htx
      have htw : w < (t : ℝ) := (mem_primesIoc.mp (hSd_Pw (hSu_sub (mem_sdiff.mp htm).1))).2.1
      have htz : (t : ℝ) ≤ z := (by exact_mod_cast (Nat.mem_primesLE.mp ht).1 : (t : ℝ) ≤ Nat.floor z).trans
        (Nat.floor_le (by linarith only [hw, hw_P1, hP12, hP2_R0, hR0z]))
      exact (mem_sdiff.mp htm).2 (mem_primesIoc.mpr ⟨hpr, htw, htz⟩)
    have hx_mem : x ∈ goodX V_set := mem_filter.mpr ⟨mem_Icc.mpr ⟨hx_pos, hx_X⟩, hx_zf, hx_lb⟩
    -- Identify `S_hi = ShiOf E_set V_set ag x idx`.
    obtain ⟨idx, hidx⟩ := hr_hi q hq
    have hhi_set_eq : q.primeFactors.filter (fun t => Nat.floor P2 < t) =
        (E_set \ primesIoc w P2) ∪ V_set ∪ x.primeFactors := by
      rw [primeFactors_prod_primes x_set hx_pr]
      ext t
      simp only [E_set, V_set, x_set, mem_filter, mem_union, mem_sdiff, mem_erase, mem_inter]
      have hP2_nn : 0 ≤ P2 := by linarith only [hP1_4, hP12]
      constructor
      · rintro ⟨htq, htP2⟩
        have hpr := Nat.prime_of_mem_primeFactors htq
        have htP2r : P2 < (t : ℝ) := (Nat.floor_lt hP2_nn).mp htP2
        have htwr : w < (t : ℝ) := by linarith only [hw_P1, hP12, htP2r]
        have htSd : t ∈ S_d := mem_filter.mpr ⟨htq, (Nat.floor_lt (by linarith only [hw])).mpr htwr⟩
        have htnp2 : t ∉ primesIoc w P2 := fun h => by linarith only [htP2r, (mem_primesIoc.mp h).2.2]
        have hne_p : t ≠ p := fun h => by subst h; exact htnp2 (primesIoc_mono hw_P1 le_rfl hp_P12)
        by_cases htz : t ∈ primesIoc w z
        · exact Or.inl (Or.inl ⟨⟨hne_p, htSd, htz⟩, htnp2⟩)
        · rcases mem_union.mp (hSuv_un.symm ▸ htSd) with htu | htv
          · exact Or.inr ⟨htu, htz⟩
          · exact Or.inl (Or.inr ⟨htv, htz⟩)
      · rintro ((⟨⟨_, htSd, _⟩, htnp2⟩ | ⟨htv, htnz⟩) | ⟨htu, htnz⟩)
        · have htq := (mem_filter.mp htSd).1
          have hpr := Nat.prime_of_mem_primeFactors htq
          have htwr : w < (t : ℝ) := (mem_primesIoc.mp (hSd_Pw htSd)).2.1
          have htP2r : P2 < (t : ℝ) := by
            by_contra h; push Not at h; exact htnp2 (mem_primesIoc.mpr ⟨hpr, htwr, h⟩)
          exact ⟨htq, (Nat.floor_lt hP2_nn).mpr htP2r⟩
        · have htSd := hSv_sub htv
          have htq := (mem_filter.mp htSd).1
          have hpr := Nat.prime_of_mem_primeFactors htq
          have htwr : w < (t : ℝ) := (mem_primesIoc.mp (hSd_Pw htSd)).2.1
          have htzr : z < (t : ℝ) := by
            by_contra h; push Not at h; exact htnz (mem_primesIoc.mpr ⟨hpr, htwr, h⟩)
          exact ⟨htq, (Nat.floor_lt hP2_nn).mpr (by linarith only [hP2_R0, hR0z, htzr])⟩
        · have htSd := hSu_sub htu
          have htq := (mem_filter.mp htSd).1
          have hpr := Nat.prime_of_mem_primeFactors htq
          have htwr : w < (t : ℝ) := (mem_primesIoc.mp (hSd_Pw htSd)).2.1
          have htzr : z < (t : ℝ) := by
            by_contra h; push Not at h; exact htnz (mem_primesIoc.mpr ⟨hpr, htwr, h⟩)
          exact ⟨htq, (Nat.floor_lt hP2_nn).mpr (by linarith only [hP2_R0, hR0z, htzr])⟩
    have haNat_iff : ∀ t ∈ S_d, t ∈ Su ↔ a q ≡ (aNat ag : ℤ) [ZMOD (t : ℤ)] := fun t ht => by
      cases ag <;> simp [Su, S0, S1, aNat, ht]
    have haNat_opp_iff : ∀ t ∈ S_d, t ∈ Sv ↔ a q ≡ (aNat (!ag) : ℤ) [ZMOD (t : ℤ)] := fun t ht => by
      cases ag <;> simp [Sv, S0, S1, aNat, ht]
    have hShi_eq : S_hi = ShiOf E_set V_set ag x idx := by
      ext t; simp only [S_hi, ShiOf, mem_inter, mem_filter]
      refine and_congr_right fun ht => ?_
      have htSd : t ∈ S_d := hE_Sd (mem_sdiff.mp ht).1
      have ht_hi : t ∈ q.primeFactors.filter (fun u => Nat.floor P2 < u) := by
        rw [hhi_set_eq]; exact mem_union_left _ (mem_union_left _ ht)
      have ht_dvd : t ∣ highPart (Nat.floor P2) q := Finset.dvd_prod_of_mem id ht_hi
      have hmt : a q ≡ r_hi idx ((E_set \ primesIoc w P2) ∪ V_set ∪ x.primeFactors) [ZMOD (t : ℤ)] := by
        rw [← hhi_set_eq]; exact hidx.of_dvd (Int.natCast_dvd_natCast.mpr ht_dvd)
      rw [haNat_iff t htSd]
      exact ⟨fun h => hmt.symm.trans h, fun h => hmt.trans h⟩
    have hSa_eq : S_lo ∪ S_hi = E_set ∩ Su := by
      ext t; simp only [S_lo, S_hi, mem_union, mem_inter, mem_sdiff]; tauto
    have hSb_eq : (E_set \ (S_lo ∪ S_hi)) ∪ V_set = Sv.erase p := by
      rw [hSa_eq]
      ext t; simp only [E_set, V_set, mem_union, mem_sdiff, mem_inter, mem_erase]
      constructor
      · rintro (⟨⟨hne, htSd, _⟩, hnot⟩ | ⟨htv, htnz⟩)
        · exact ⟨hne, by rcases mem_union.mp (hSuv_un.symm ▸ htSd) with h | h; exact absurd ⟨⟨hne, htSd, ‹_›⟩, h⟩ hnot; exact h⟩
        · exact ⟨fun h => htnz (h ▸ hp_wz), htv⟩
      · rintro ⟨hne, htv⟩
        by_cases htz : t ∈ primesIoc w z
        · exact Or.inl ⟨⟨hne, hSv_sub htv, htz⟩, fun h => Finset.disjoint_left.mp hSuv_disj h.2 htv⟩
        · exact Or.inr ⟨htv, htz⟩
    set A := ∏ t ∈ S_lo ∪ S_hi, t
    set B := ∏ t ∈ (E_set \ (S_lo ∪ S_hi)) ∪ V_set, t
    have hAx_set : (E_set ∩ Su) ∪ x_set = Su.erase p := by
      ext t; simp only [E_set, x_set, mem_union, mem_inter, mem_erase, mem_sdiff]
      constructor
      · rintro (⟨⟨hne, _, _⟩, htu⟩ | ⟨htu, htnz⟩)
        · exact ⟨hne, htu⟩
        · exact ⟨fun h => htnz (h ▸ hp_wz), htu⟩
      · rintro ⟨hne, htu⟩
        by_cases htz : t ∈ primesIoc w z
        · exact Or.inl ⟨⟨hne, hSu_sub htu, htz⟩, htu⟩
        · exact Or.inr ⟨htu, htz⟩
    have hAx_eq : A * x = ∏ t ∈ Su.erase p, t := by
      dsimp only [A, x]; rw [hSa_eq, ← hAx_set, Finset.prod_union]
      exact Finset.disjoint_left.mpr fun t h1 h2 => (mem_sdiff.mp h2).2 (hE_sub (mem_inter.mp h1).1)
    have hB_eq : B = ∏ t ∈ Sv.erase p, t := by dsimp only [B]; rw [hSb_eq]
    have hcop_AxB : Nat.Coprime (A * x) B := by
      rw [hAx_eq, hB_eq]
      exact coprime_prod_primes_of_disjoint
        (fun t ht => hSd_pr t (hSu_sub (mem_of_mem_erase ht)))
        (fun t ht => hSd_pr t (hSv_sub (mem_of_mem_erase ht)))
        (hSuv_disj.mono (erase_subset ..) (erase_subset ..))
    have hcop_xB : Nat.Coprime x B := (Nat.coprime_mul_iff_left.mp hcop_AxB).2
    have hd_eq : highPart (Nat.floor w) q = A * x * B * p := by
      have h1 : highPart (Nat.floor w) q = (∏ t ∈ S_d.erase p, t) * p := by
        change ∏ t ∈ S_d, t = _; rw [mul_comm, Finset.mul_prod_erase S_d (fun t => t) hp_Sd]
      have h2 : S_d.erase p = Su.erase p ∪ Sv.erase p := by
        rw [← hSuv_un, Finset.erase_union_distrib]
      rw [h1, h2, Finset.prod_union (hSuv_disj.mono (erase_subset ..) (erase_subset ..)), ← hAx_eq, ← hB_eq]
    have hA_pos : 1 ≤ A := prod_primes_pos _ fun t ht => hSd_pr t (hE_Sd (by rw [hSa_eq] at ht; exact (mem_inter.mp ht).1))
    have hB_pos : 1 ≤ B := prod_primes_pos _ fun t ht => hSd_pr t (hSv_sub (mem_of_mem_erase (by rwa [hSb_eq] at ht)))
    have hAx_ge2 : 2 ≤ A * x := by
      have hx2 : (2 : ℝ) ≤ (x : ℝ) := by
        have hV1 : 1 ≤ ∏ t ∈ V_set, (t : ℝ) := (by dsimp [H12]; nlinarith only [hH14_ge1] : 1 ≤ H12).trans hV_lb
        have : (2 : ℝ) ≤ z ^ (Nat.floor (2 * T) + 1) :=
          (by linarith only [hw, hw_P1, hP12, hP2_R0, hR0z] : (2 : ℝ) ≤ z).trans
            (le_self_pow₀ (by linarith only [hw, hw_P1, hP12, hP2_R0, hR0z]) (by omega))
        have hH14_2 : 2 ≤ H14 := this.trans hz_H14
        have : 2 ≤ H34 := by dsimp [H34]; exact (by norm_num : (2 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hH14_2 3)
        nlinarith only [this, hV1, hx_lb]
      have : 2 ≤ x := by exact_mod_cast hx2
      nlinarith only [hA_pos, this]
    have hd_le_n : A * x * B * p ≤ n := by
      rw [← hd_eq]; exact (Nat.le_of_dvd (hQsf q hq).1 (highPart_dvd (hQsf q hq).2)).trans hqn
    have hn_ge2 : 2 ≤ n := by
      have h1 : 1 ≤ B * p := Nat.mul_pos hB_pos hp_pr.pos; nlinarith only [hd_le_n, hAx_ge2, h1, mul_assoc (A * x) B p]
    -- Divisibility of `n - aNat ag` by `A * x` and `n - aNat (!ag)` by `B`.
    have hmod_Ax : (n : ℤ) ≡ (aNat ag : ℤ) [ZMOD ((A * x : ℕ) : ℤ)] := by
      rw [hAx_eq, int_modEq_prod_primes (fun t ht => hSd_pr t (hSu_sub (mem_of_mem_erase ht)))]
      intro t ht
      have htu := mem_of_mem_erase ht
      have ht_dvd := Nat.dvd_of_mem_primeFactors (mem_filter.mp (hSu_sub htu)).1
      exact (hmod.of_dvd (Int.natCast_dvd_natCast.mpr ht_dvd)).trans ((haNat_iff t (hSu_sub htu)).mp htu)
    have hmod_B : (n : ℤ) ≡ (aNat (!ag) : ℤ) [ZMOD (B : ℤ)] := by
      rw [hB_eq, int_modEq_prod_primes (fun t ht => hSd_pr t (hSv_sub (mem_of_mem_erase ht)))]
      intro t ht
      have htv := mem_of_mem_erase ht
      have ht_dvd := Nat.dvd_of_mem_primeFactors (mem_filter.mp (hSv_sub htv)).1
      exact (hmod.of_dvd (Int.natCast_dvd_natCast.mpr ht_dvd)).trans ((haNat_opp_iff t (hSv_sub htv)).mp htv)
    have hAx_dvd : A * x ∣ n - aNat ag := by
      have hd : ((A * x : ℕ) : ℤ) ∣ (n : ℤ) - (aNat ag : ℤ) := Int.modEq_iff_dvd.mp hmod_Ax.symm
      have ha1 : aNat ag ≤ n := by cases ag <;> simp [aNat] <;> omega
      rw [show (n : ℤ) - (aNat ag : ℤ) = ((n - aNat ag : ℕ) : ℤ) by omega] at hd
      exact Int.natCast_dvd_natCast.mp hd
    obtain ⟨D, hD_eq⟩ := hAx_dvd
    have hn_eq_D : n = aNat ag + A * x * D := by
      have : aNat ag ≤ n := by cases ag <;> simp [aNat] <;> omega
      omega
    have hD_ge : B * p ≤ D := by
      by_contra hlt; push Not at hlt
      have : D + 1 ≤ B * p := hlt
      have ha_le1 : aNat ag ≤ 1 := by cases ag <;> simp [aNat]
      have h1 : A * x * (D + 1) ≤ A * x * (B * p) := Nat.mul_le_mul_left _ this
      nlinarith only [h1, hAx_ge2, ha_le1, hn_eq_D, hd_le_n]
    have hD_le : (D : ℝ) ≤ (B : ℝ) * (p : ℝ) * N := by
      rw [hd_eq] at hnw
      have h1 : ((A * x * D : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show A * x * D ≤ n by omega)
      have h2 := h1.trans hnw
      push_cast at h2
      have hAx_pos : (0 : ℝ) < (A : ℝ) * (x : ℝ) := by positivity
      nlinarith only [h2, hAx_pos]
    let c := cOf A B x (eOf ag)
    obtain ⟨hc1, hcB, hc_mod⟩ := cOf_spec hB_pos hcop_AxB (eOf ag)
    have hD_mod_c : (D : ℤ) ≡ (c : ℤ) [ZMOD (B : ℤ)] := by
      have hae : (aNat ag : ℤ) + eOf ag = (aNat (!ag) : ℤ) := by cases ag <;> simp [aNat, eOf]
      have h1 : ((A * x : ℕ) : ℤ) * (D : ℤ) ≡ eOf ag [ZMOD (B : ℤ)] := by
        have hm := hmod_B
        rw [hn_eq_D] at hm; push_cast at hm
        exact Int.ModEq.add_left_cancel' (aNat ag : ℤ) (hm.trans (by rw [hae]))
      have h2 : ((A * x : ℕ) : ℤ) * (D : ℤ) ≡ ((A * x : ℕ) : ℤ) * (c : ℤ) [ZMOD (B : ℤ)] :=
        h1.trans hc_mod.symm
      exact int_modEq_cancel_left_of_coprime (Nat.isCoprime_iff_coprime.mpr hcop_AxB) h2
    have hB_dvd_Dc : B ∣ D - c := by
      have hcD : c ≤ D := hcB.trans ((Nat.le_mul_of_pos_right B hp_pr.pos).trans hD_ge)
      have hd := Int.modEq_iff_dvd.mp hD_mod_c.symm
      rw [show (D : ℤ) - (c : ℤ) = ((D - c : ℕ) : ℤ) by omega] at hd
      exact Int.natCast_dvd_natCast.mp hd
    obtain ⟨h, hh_eq⟩ := hB_dvd_Dc
    have hD_Dof : D = Dof c B h := by
      unfold Dof; have hcD : c ≤ D := hcB.trans ((Nat.le_mul_of_pos_right B hp_pr.pos).trans hD_ge); omega
    have hh_lo : p - 1 ≤ h := by
      have h1 : B * (p - 1) + B = B * p := by
        calc B * (p - 1) + B = B * (p - 1 + 1) := by ring
          _ = B * p := by rw [Nat.sub_add_cancel hp_pr.one_le]
      have hD' : D = c + B * h := hD_Dof
      nlinarith only [hD_ge, hD', hcB, h1, hB_pos]
    have hh_hi : h ≤ Nat.floor ((p : ℝ) * N) := by
      refine Nat.le_floor ?_
      have h1 : ((B * h : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show B * h ≤ D by rw [hD_Dof]; unfold Dof; omega)
      push_cast at h1
      have hB_r : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
      nlinarith only [h1, hD_le, hB_r]
    have hx_ge2_nat : 2 ≤ x := by
      have hV1 : 1 ≤ ∏ t ∈ V_set, (t : ℝ) := (by dsimp [H12]; nlinarith only [hH14_ge1] : 1 ≤ H12).trans hV_lb
      have : (2 : ℝ) ≤ z ^ (Nat.floor (2 * T) + 1) :=
        (by linarith only [hw, hw_P1, hP12, hP2_R0, hR0z] : (2 : ℝ) ≤ z).trans
          (le_self_pow₀ (by linarith only [hw, hw_P1, hP12, hP2_R0, hR0z]) (by omega))
      have hH14_2 : 2 ≤ H14 := this.trans hz_H14
      have : 2 ≤ H34 := by dsimp [H34]; exact (by norm_num : (2 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hH14_2 3)
      exact_mod_cast (show (2 : ℝ) ≤ (x : ℝ) by nlinarith only [this, hV1, hx_lb])
    have hBL_eq : B * Lof A B x c h (eOf ag) = n - aNat (!ag) := by
      have hz := B_mul_Lof_eq hB_pos hA_pos hx_ge2_nat (h := h) hcop_AxB (eOf_pm_one ag)
      have hae : (aNat ag : ℤ) + eOf ag = (aNat (!ag) : ℤ) := by cases ag <;> simp [aNat, eOf]
      have h1 : ((A * x * Dof c B h : ℕ) : ℤ) - eOf ag = ((n - aNat (!ag) : ℕ) : ℤ) := by
        rw [← hD_Dof]
        have : aNat (!ag) ≤ n := by cases ag <;> simp [aNat] <;> omega
        omega
      push_cast at h1
      have hz' : ((B * Lof A B x c h (eOf ag) : ℕ) : ℤ) = (A : ℤ) * (x : ℤ) * (Dof c B h : ℤ) - eOf ag := by
        push_cast; exact hz
      rw [h1] at hz'; exact Int.ofNat.inj hz'
    have hprod_nn : (A * x * B) * (Dof c B h * Lof A B x c h (eOf ag)) = n * (n - 1) := by
      have h1 : (n - aNat ag) * (n - aNat (!ag)) = n * (n - 1) := by
        cases ag <;> simp [aNat] <;> ring
      rw [← h1, hD_eq, hD_Dof, ← hBL_eq]; ring
    have hp_dvd_nn : p ∣ n * (n - 1) := by
      have hmp : (n : ℤ) ≡ a q [ZMOD (p : ℤ)] :=
        hmod.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp_Sd).1))
      rcases hQbin q hq p (mem_filter.mp hp_Sd).1 with h0 | h1
      · exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp (hmp.trans h0))) _
      · refine dvd_mul_of_dvd_right ?_ _
        have hd := Int.modEq_iff_dvd.mp (hmp.trans h1).symm
        rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega] at hd
        exact Int.natCast_dvd_natCast.mp hd
    have hp_dvd_DL : p ∣ Dof c B h * Lof A B x c h (eOf ag) := by
      rw [← hprod_nn] at hp_dvd_nn
      rcases hp_pr.dvd_mul.mp hp_dvd_nn with h1 | h2
      · exfalso
        rcases hp_pr.dvd_mul.mp h1 with hAxp | hBp
        · rw [hAx_eq] at hAxp
          exact notMem_erase p Su ((prime_dvd_prod_primes
            (fun t ht => hSd_pr t (hSu_sub (mem_of_mem_erase ht))) hp_pr).mp hAxp)
        · rw [hB_eq] at hBp
          exact notMem_erase p Sv ((prime_dvd_prod_primes
            (fun t ht => hSd_pr t (hSv_sub (mem_of_mem_erase ht))) hp_pr).mp hBp)
      · exact h2
    have hDL_card : (((Dof c B h * Lof A B x c h (eOf ag)).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤
        (6 / 5 : ℝ) * S := by
      have hsub1 : (Dof c B h * Lof A B x c h (eOf ag)).primeFactors ∩ primesIoc R0 z ⊆
          (n * (n - 1)).primeFactors ∩ primesIoc R0 z := by
        refine Finset.inter_subset_inter_right (Nat.primeFactors_mono ?_ (Nat.mul_ne_zero (by omega) (by omega)))
        rw [← hprod_nn]; exact dvd_mul_left _ _
      have hsub2 : S_d ∩ primesIoc R0 z ⊆ (n * (n - 1)).primeFactors ∩ primesIoc R0 z := by
        refine Finset.inter_subset_inter_right fun t ht => ?_
        have hpr := hSd_pr t ht
        refine Nat.mem_primeFactors.mpr ⟨hpr, ?_, Nat.mul_ne_zero (by omega) (by omega)⟩
        have hmt : (n : ℤ) ≡ a q [ZMOD (t : ℤ)] :=
          hmod.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors (mem_filter.mp ht).1))
        rcases hQbin q hq t (mem_filter.mp ht).1 with h0 | h1
        · exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp (hmt.trans h0))) _
        · refine dvd_mul_of_dvd_right ?_ _
          have hd := Int.modEq_iff_dvd.mp (hmt.trans h1).symm
          rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega] at hd
          exact Int.natCast_dvd_natCast.mp hd
      have hdisj : Disjoint ((Dof c B h * Lof A B x c h (eOf ag)).primeFactors ∩ primesIoc R0 z)
          (S_d ∩ primesIoc R0 z) := by
        refine Finset.disjoint_left.mpr fun t h1 h2 => ?_
        have hpr := primesIoc_prime (mem_inter.mp h2).2
        have htR0 : R0 < (t : ℝ) := (mem_primesIoc.mp (mem_inter.mp h2).2).2.1
        have htYs : Ystar < t := by exact_mod_cast (hYs_R0.trans_lt htR0)
        have ht_ne_p : t ≠ p := fun he => by subst he; linarith only [htR0, hP2_R0, (mem_primesIoc.mp hp_P12).2.2]
        have ht_AxB : t ∣ A * x * B := by
          rcases mem_union.mp (hSuv_un.symm ▸ (mem_inter.mp h2).1) with htu | htv
          · exact dvd_mul_of_dvd_left (by rw [hAx_eq]; exact Finset.dvd_prod_of_mem id (mem_erase.mpr ⟨ht_ne_p, htu⟩)) _
          · exact dvd_mul_of_dvd_right (by rw [hB_eq]; exact Finset.dvd_prod_of_mem id (mem_erase.mpr ⟨ht_ne_p, htv⟩)) _
        have ht_DL : t ∣ Dof c B h * Lof A B x c h (eOf ag) :=
          Nat.dvd_of_mem_primeFactors (mem_inter.mp h1).1
        have ht_sq : t ^ 2 ∣ n * (n - 1) := by
          rw [sq, ← hprod_nn]; exact mul_dvd_mul ht_AxB ht_DL
        exact hsqf t hpr htYs ht_sq
      have hc := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      rw [Finset.card_union_of_disjoint hdisj] at hc
      have hc_r : (((Dof c B h * Lof A B x c h (eOf ag)).primeFactors ∩ primesIoc R0 z).card : ℝ) +
          ((S_d ∩ primesIoc R0 z).card : ℝ) ≤ (((n * (n - 1)).primeFactors ∩ primesIoc R0 z).card : ℝ) := by
        exact_mod_cast hc
      linarith only [hc_r, hnn_c, hR0_c, hS0]
    refine mem_biUnion.mpr ⟨idx, mem_univ _, mem_biUnion.mpr ⟨ag, mem_univ _,
      mem_biUnion.mpr ⟨E_set, hE_mem, mem_biUnion.mpr ⟨V_set, hV_mem,
        mem_biUnion.mpr ⟨S_lo, mem_powerset.mpr inter_subset_left,
          mem_biUnion.mpr ⟨x, hx_mem, ?_⟩⟩⟩⟩⟩⟩
    dsimp only [bucket]
    rw [← hShi_eq]
    exact mem_filter.mpr ⟨hnI, hcop_xB, p, mem_sdiff.mpr ⟨hp_P12, Finset.notMem_erase p _⟩,
      h, mem_Icc.mpr ⟨hh_lo, hh_hi⟩, by rwa [← hD_Dof], hp_dvd_DL, hDL_card⟩
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ)⁻¹ := fun _ => by positivity
  calc _ ≤ ∑ n ∈ bigUnion, (n : ℝ)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
    _ ≤ ∑ idx : Fin C, ∑ ag : Bool, ∑ E_set ∈ goodE, ∑ V_set ∈ goodV,
          ∑ S_lo ∈ (E_set ∩ primesIoc w P2).powerset, ∑ x ∈ goodX V_set,
            ∑ n ∈ bucket ag E_set V_set S_lo x idx, (n : ℝ)⁻¹ := by
        refine (sum_biUnion_le_of_nonneg hnn).trans (Finset.sum_le_sum fun _ _ =>
          (sum_biUnion_le_of_nonneg hnn).trans (Finset.sum_le_sum fun _ _ =>
            (sum_biUnion_le_of_nonneg hnn).trans (Finset.sum_le_sum fun _ _ =>
              (sum_biUnion_le_of_nonneg hnn).trans (Finset.sum_le_sum fun _ _ =>
                (sum_biUnion_le_of_nonneg hnn).trans (Finset.sum_le_sum fun _ _ =>
                  sum_biUnion_le_of_nonneg hnn)))))
    _ ≤ ∑ _idx : Fin C, ∑ ag : Bool, sec7Sum w P1 P2 R0 z Z N S T H12 H34 X ag := by
        refine Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun ag _ => ?_
        unfold sec7Sum
        refine Finset.sum_le_sum fun E_set hE => ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun V_set hV => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun S_lo hSlo => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun x hx => ?_
        exact (hbucket_le ag E_set hE V_set hV S_lo hSlo x hx idx).trans_eq (by ring)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### 5. Main Section 5–7 comparison bound -/

/-- Support exclusions `(3)` and `(4a–d)` under `π` for a fixed index `r ≥ j^{1/10}`. -/
private lemma sec5_pi_exclusions {α w X M : ℝ} {r : ℕ}
    (hw : 2 ≤ w) (hwX : w ≤ X)
    (hj10 : 10 ≤ Real.log (Real.log X / Real.log w))
    (hsc : Sec5Scales α w X (Real.log (Real.log X / Real.log w)) M r) :
    let j := Real.log (Real.log X / Real.log w)
    let P := primesIoc w X
    let H := H5 w X j r
    let H' := X ^ (j ^ 625)⁻¹
    let T := T5 j r
    let S := S5 w X j r
    let P1 := P1_5 w j r
    let P2 := P2_5 w j r
    let R0 := R0_5 w j r
    let z := z5 w X j r
    let bad : Finset ℕ → Prop := fun S_d =>
      (21 / 10 : ℝ) * j < (S_d.card : ℝ) ∨
      ((¬ isCase1 j r) ∧ 6000 * Real.log j < ((S_d ∩ primesIoc H X).card : ℝ)) ∨
      ((¬ isCase1 j r) ∧ (S_d.card : ℝ) ≤ (21 / 10 : ℝ) * j ∧
        ((S_d ∩ primesIoc H X).card : ℝ) ≤ 6000 * Real.log j ∧
        (∃ p ∈ S_d, H' < (p : ℝ)) ∧ isHBalanced H S_d) ∨
      S_d ∩ primesIoc P1 P2 = ∅ ∨
      (4 / 100 : ℝ) * T < ((S_d ∩ primesIoc w P2).card : ℝ) ∨
      2 * T < ((S_d ∩ primesIoc w z).card : ℝ) ∨
      ((S_d ∩ primesIoc R0 z).card : ℝ) < (9 / 10 : ℝ) * S
    ∑ S_d ∈ P.powerset.filter bad, piWeight P S_d ≤
      Real.exp cMert2 * (Real.exp (-(4 / 10 : ℝ) * j) + (j ^ 80)⁻¹ +
        4 * Real.exp (-T / 300)) + 10 * (j ^ 174)⁻¹ := by
  intro j P H H' T S P1 P2 R0 z bad
  have hP_pr : ∀ p ∈ P, Nat.Prime p := fun p hp => primesIoc_prime hp
  have hnn : ∀ S_d ∈ P.powerset, 0 ≤ piWeight P S_d := fun S_d h => piWeight_nonneg hP_pr (mem_powerset.mp h)
  have hlw : 0 < Real.log w := Real.log_pos (by linarith only [hw])
  have hw0 : 0 < w := by linarith only [hw]
  have hX_pos : 0 < X := by linarith only [hw, hwX]
  have hL_pos : 0 < Real.log X := Real.log_pos (by linarith only [hw, hwX])
  have hL_eq : Real.log X = Real.exp j * Real.log w := by
    dsimp only [j]; rw [Real.exp_log (div_pos hL_pos hlw), div_mul_cancel₀ _ hlw.ne']
  have hj_pos : 0 < j := by linarith only [hj10]
  have hcm_nn : 0 ≤ cMert2 := cMert2_pos.le
  have hl2_lo : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hT_nn : 0 ≤ T := by linarith only [hsc.hT_ge]
  have hS_nn : 0 ≤ S := by linarith only [hsc.hS_lo, hT_nn]
  have hmono : ∀ (p q : Finset ℕ → Prop), (∀ s ∈ P.powerset, p s → q s) →
      ∑ S_d ∈ P.powerset.filter p, piWeight P S_d ≤ ∑ S_d ∈ P.powerset.filter q, piWeight P S_d := by
    intro p q h
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => mem_filter.mpr
      ⟨(mem_filter.mp hs).1, h s (mem_filter.mp hs).1 (mem_filter.mp hs).2⟩)
      (fun s hs _ => hnn s (mem_filter.mp hs).1)
  have hP2_R0 : P2 ≤ R0 :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hw]) (Real.exp_le_exp.mpr (by linarith only [hT_nn]))
  -- 1. ω(d) > 2.1 j
  have hb1 : ∑ S_d ∈ P.powerset.filter (fun S_d => (21 / 10 : ℝ) * j < (S_d.card : ℝ)), piWeight P S_d ≤
      Real.exp cMert2 * Real.exp (-(4 / 10 : ℝ) * j) := by
    refine (hmono _ (fun S_d => (21 / 10 : ℝ) * j ≤ ((S_d ∩ P).card : ℝ)) fun s hs h => ?_).trans ?_
    · rw [Finset.inter_eq_left.mpr (mem_powerset.mp hs)]; exact h.le
    · have hc := piWeight_chernoff_upper_sub hP_pr Subset.rfl (t := Real.log 2) (k := (21 / 10 : ℝ) * j)
        (Real.log_nonneg (by norm_num))
      have hm := (sum_inv_primes_Ioc_bounds hw hwX).2
      rw [← Real.exp_add]
      refine hc.trans (Real.exp_le_exp.mpr ?_)
      rw [Real.exp_log (by norm_num)]
      nlinarith only [hm, hl2_lo, hj_pos]
  -- 2. Case 2: ω_{(H, X]}(d) > 6000 log j
  have hb2 : ∑ S_d ∈ P.powerset.filter (fun S_d => (¬ isCase1 j r) ∧ 6000 * Real.log j < ((S_d ∩ primesIoc H X).card : ℝ)),
        piWeight P S_d ≤ Real.exp cMert2 * (j ^ 80)⁻¹ := by
    by_cases hc1 : isCase1 j r
    · have : P.powerset.filter (fun S_d => (¬ isCase1 j r) ∧ 6000 * Real.log j < ((S_d ∩ primesIoc H X).card : ℝ)) = ∅ := by
        ext s; simp [hc1]
      rw [this, Finset.sum_empty]; positivity
    · have hZX : Z5 w X j r = X := by simp [Z5, hc1]
      have hH2 : 2 ≤ H := by
        have hpos : 0 < H := by unfold H H5 H14_5; rw [hZX]; exact pow_pos (Real.rpow_pos_of_pos hX_pos _) 4
        rw [← Real.exp_log hpos]; exact (by norm_num : (2 : ℝ) ≤ 2000).trans (two_thousand_le_exp_24 hsc.hH_24)
      have hHX : H ≤ X := by
        have hpos : 0 < H := by linarith only [hH2]
        rw [← Real.exp_log hpos, ← Real.exp_log hX_pos]
        refine Real.exp_le_exp.mpr ?_
        have hl := hsc.hlogH; rw [hZX] at hl; rw [hl]
        have : (j ^ 5000)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hj10]))
        nlinarith only [this, hL_pos]
      have hwH : w ≤ H := by
        exact hsc.hw_P1.trans (hsc.hP1_P2.trans (hP2_R0.trans (hsc.hR0_z.trans (by
          have h14 := hsc.hz_H14
          have hz1 : 1 ≤ z := by linarith only [hsc.hR0_2000, hsc.hR0_z]
          have hz_le : z ≤ H14_5 w X j r := (le_self_pow₀ hz1 (by omega)).trans h14
          exact hz_le.trans (le_self_pow₀ (hz1.trans hz_le) (by norm_num : 4 ≠ 0))))))
      have hsub : primesIoc H X ⊆ P := primesIoc_mono hwH le_rfl
      have hch := piWeight_chernoff_upper_sub hP_pr hsub (t := Real.log (6 / 5 : ℝ))
        (k := 6000 * Real.log j) (Real.log_nonneg (by norm_num))
      have hm := (sum_inv_primes_Ioc_bounds hH2 hHX).2
      have hlog_eq : Real.log (Real.log X / Real.log H) = 5000 * Real.log j := by
        have hl : Real.log H = (j ^ 5000)⁻¹ * Real.log X := by
          have := hsc.hlogH; rwa [hZX] at this
        rw [hl, show Real.log X / ((j ^ 5000)⁻¹ * Real.log X) = j ^ 5000 by
          field_simp [hL_pos.ne', (pow_pos hj_pos 5000).ne'], Real.log_pow]
        push_cast; rfl
      rw [hlog_eq] at hm
      refine le_trans ?_ (hch.trans ?_)
      · exact Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.2.le⟩) (fun s hs _ => hnn s (Finset.filter_subset _ P.powerset hs))
      have hj80 : (j ^ 80)⁻¹ = Real.exp (-80 * Real.log j) := by
        rw [show (-80 : ℝ) * Real.log j = -(((80 : ℕ) : ℝ) * Real.log j) by push_cast; ring,
          Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hj_pos 80)]
      rw [hj80, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.exp_log (by norm_num)]
      have hlc := sec5_log_consts.1
      have hlj_nn : 0 ≤ Real.log j := Real.log_nonneg (by linarith only [hj10])
      nlinarith only [hm, hlc, hlj_nn, hcm_nn]
  -- 3. Case 2 balance exclusion
  have hb3 : ∑ S_d ∈ P.powerset.filter (fun S_d => (¬ isCase1 j r) ∧ (S_d.card : ℝ) ≤ (21 / 10 : ℝ) * j ∧
        ((S_d ∩ primesIoc H X).card : ℝ) ≤ 6000 * Real.log j ∧
        (∃ p ∈ S_d, H' < (p : ℝ)) ∧ isHBalanced H S_d), piWeight P S_d ≤ 10 * (j ^ 174)⁻¹ := by
    by_cases hc1 : isCase1 j r
    · have : P.powerset.filter (fun S_d => (¬ isCase1 j r) ∧ (S_d.card : ℝ) ≤ (21 / 10 : ℝ) * j ∧
          ((S_d ∩ primesIoc H X).card : ℝ) ≤ 6000 * Real.log j ∧
          (∃ p ∈ S_d, H' < (p : ℝ)) ∧ isHBalanced H S_d) = ∅ := by ext s; simp [hc1]
      rw [this, Finset.sum_empty]; positivity
    · have hZX : Z5 w X j r = X := by simp [Z5, hc1]
      have hrat : Real.log H / Real.log H' = (j ^ 4375)⁻¹ := by
        have hlH : Real.log H = (j ^ 5000)⁻¹ * Real.log X := by have := hsc.hlogH; rwa [hZX] at this
        have hlH' : Real.log H' = (j ^ 625)⁻¹ * Real.log X := Real.log_rpow hX_pos _
        rw [hlH, hlH', show j ^ 5000 = j ^ 625 * j ^ 4375 by rw [← pow_add]]
        field_simp [hL_pos.ne', (pow_pos hj_pos 625).ne', (pow_pos hj_pos 4375).ne']
      refine le_trans ?_ (case2_balance_pi_le (w := w) (X := X) hsc.hcase2_H'.1 hsc.hH_24 hj10 hrat)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun s hs => mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.2⟩)
        (fun s hs _ => hnn s (Finset.filter_subset _ P.powerset hs))
  -- 4a. S_d ∩ (P1, P2] = ∅
  have hb4a : ∑ S_d ∈ P.powerset.filter (fun S_d => S_d ∩ primesIoc P1 P2 = ∅), piWeight P S_d ≤
      Real.exp cMert2 * Real.exp (-T / 300) := by
    have hsub : primesIoc P1 P2 ⊆ P := primesIoc_mono hsc.hw_P1 (hP2_R0.trans (hsc.hR0_z.trans (hsc.hz_Z.trans hsc.hZ_X)))
    have hch := piWeight_chernoff_lower_sub hP_pr hsub (t := Real.log 2) (k := 0) (Real.log_nonneg (by norm_num))
    have hm := (sum_inv_primes_Ioc_bounds (by linarith only [hsc.hP1_4]) hsc.hP1_P2).1
    have hlog_eq : Real.log (Real.log P2 / Real.log P1) = (1 / 100 : ℝ) * T := by
      dsimp only [P1, P2, P1_5, P2_5]; rw [Real.log_rpow hw0, Real.log_rpow hw0]
      have he : Real.exp ((2 / 100 : ℝ) * T) = Real.exp ((1 / 100 : ℝ) * T) * Real.exp ((1 / 100 : ℝ) * T) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he, show Real.exp ((1 / 100 : ℝ) * T) * Real.exp ((1 / 100 : ℝ) * T) * Real.log w /
        (Real.exp ((1 / 100 : ℝ) * T) * Real.log w) = Real.exp ((1 / 100 : ℝ) * T) by
        field_simp [hlw.ne', (Real.exp_pos _).ne'], Real.log_exp]
    rw [hlog_eq] at hm
    refine le_trans ?_ (hch.trans ?_)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => mem_filter.mpr ⟨(mem_filter.mp hs).1, by simp [(mem_filter.mp hs).2]⟩) (fun s hs _ => hnn s (Finset.filter_subset _ P.powerset hs))
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    nlinarith only [hm, hT_nn, hcm_nn]
  -- 4b. ω_{(w, P2]}(d) > 0.04 T
  have hb4b : ∑ S_d ∈ P.powerset.filter (fun S_d => (4 / 100 : ℝ) * T < ((S_d ∩ primesIoc w P2).card : ℝ)),
        piWeight P S_d ≤ Real.exp cMert2 * Real.exp (-T / 300) := by
    have hsub : primesIoc w P2 ⊆ P := primesIoc_mono le_rfl (hP2_R0.trans (hsc.hR0_z.trans (hsc.hz_Z.trans hsc.hZ_X)))
    have hch := piWeight_chernoff_upper_sub hP_pr hsub (t := Real.log 2) (k := (4 / 100 : ℝ) * T)
      (Real.log_nonneg (by norm_num))
    have hm := (sum_inv_primes_Ioc_bounds hw (hsc.hw_P1.trans hsc.hP1_P2)).2
    have hlog_eq : Real.log (Real.log P2 / Real.log w) = (2 / 100 : ℝ) * T := by
      dsimp only [P2, P2_5]; rw [Real.log_rpow hw0, mul_div_cancel_right₀ _ hlw.ne', Real.log_exp]
    rw [hlog_eq] at hm
    refine le_trans ?_ (hch.trans ?_)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.le⟩) (fun s hs _ => hnn s (Finset.filter_subset _ P.powerset hs))
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [Real.exp_log (by norm_num)]; nlinarith only [hm, hl2_lo, hT_nn]
  -- 4c. ω_{(w, z]}(d) > 2 T
  have hb4c : ∑ S_d ∈ P.powerset.filter (fun S_d => 2 * T < ((S_d ∩ primesIoc w z).card : ℝ)),
        piWeight P S_d ≤ Real.exp cMert2 * Real.exp (-T / 300) := by
    have hsub : primesIoc w z ⊆ P := primesIoc_mono le_rfl (hsc.hz_Z.trans hsc.hZ_X)
    have hch := piWeight_chernoff_upper_sub hP_pr hsub (t := Real.log 2) (k := 2 * T)
      (Real.log_nonneg (by norm_num))
    have hwz : w ≤ z := hsc.hw_P1.trans (hsc.hP1_P2.trans (hP2_R0.trans hsc.hR0_z))
    have hm := (sum_inv_primes_Ioc_bounds hw hwz).2
    have hlog_le : Real.log (Real.log z / Real.log w) ≤ T := by
      rw [hsc.hlogz, hsc.hlogZ]
      have hle : (j ^ 10000)⁻¹ * (Real.exp T * Real.log w) / Real.log w ≤ Real.exp T := by
        rw [mul_div_assoc, mul_div_cancel_right₀ _ hlw.ne']
        have : (j ^ 10000)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hj10]))
        nlinarith only [this, Real.exp_pos T]
      have hpos : 0 < (j ^ 10000)⁻¹ * (Real.exp T * Real.log w) / Real.log w := by positivity
      exact (Real.log_le_log hpos hle).trans_eq (Real.log_exp T)
    refine le_trans ?_ (hch.trans ?_)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.le⟩) (fun s hs _ => hnn s (Finset.filter_subset _ P.powerset hs))
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [Real.exp_log (by norm_num)]; nlinarith only [hm, hlog_le, hl2_lo, hT_nn]
  -- 4d. ω_{(R0, z]}(d) < 0.9 S
  have hb4d : ∑ S_d ∈ P.powerset.filter (fun S_d => ((S_d ∩ primesIoc R0 z).card : ℝ) < (9 / 10 : ℝ) * S),
        piWeight P S_d ≤ Real.exp cMert2 * Real.exp (-T / 300) := by
    have hwR0 : w ≤ R0 := hsc.hw_P1.trans (hsc.hP1_P2.trans hP2_R0)
    have hsub : primesIoc R0 z ⊆ P := primesIoc_mono hwR0 (hsc.hz_Z.trans hsc.hZ_X)
    have hch := piWeight_chernoff_lower_sub hP_pr hsub (t := Real.log (10 / 9 : ℝ))
      (k := (9 / 10 : ℝ) * S) (Real.log_nonneg (by norm_num))
    have hm := (sum_inv_primes_Ioc_bounds (by linarith only [hsc.hR0_2000]) hsc.hR0_z).1
    refine le_trans ?_ (hch.trans ?_)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.le⟩) (fun s hs _ => hnn s (Finset.filter_subset _ P.powerset hs))
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    have hlc := sec5_log_consts.2.2
    have hSe : Real.log (Real.log z / Real.log R0) = S := rfl
    rw [hSe] at hm
    nlinarith only [hm, hlc, hsc.hS_lo, hS_nn, hcm_nn]
  let F1 := P.powerset.filter (fun S_d => (21 / 10 : ℝ) * j < (S_d.card : ℝ))
  let F2 := P.powerset.filter (fun S_d => (¬ isCase1 j r) ∧ 6000 * Real.log j < ((S_d ∩ primesIoc H X).card : ℝ))
  let F3 := P.powerset.filter (fun S_d => (¬ isCase1 j r) ∧ (S_d.card : ℝ) ≤ (21 / 10 : ℝ) * j ∧
      ((S_d ∩ primesIoc H X).card : ℝ) ≤ 6000 * Real.log j ∧
      (∃ p ∈ S_d, H' < (p : ℝ)) ∧ isHBalanced H S_d)
  let F4 := P.powerset.filter (fun S_d => S_d ∩ primesIoc P1 P2 = ∅)
  let F5 := P.powerset.filter (fun S_d => (4 / 100 : ℝ) * T < ((S_d ∩ primesIoc w P2).card : ℝ))
  let F6 := P.powerset.filter (fun S_d => 2 * T < ((S_d ∩ primesIoc w z).card : ℝ))
  let F7 := P.powerset.filter (fun S_d => ((S_d ∩ primesIoc R0 z).card : ℝ) < (9 / 10 : ℝ) * S)
  have hcov : P.powerset.filter bad ⊆ F1 ∪ (F2 ∪ (F3 ∪ (F4 ∪ (F5 ∪ (F6 ∪ F7))))) := by
    intro s hs; simp only [bad, F1, F2, F3, F4, F5, F6, F7, mem_filter, mem_union] at hs ⊢
    rcases hs with ⟨hsP, h | h | h | h | h | h | h⟩
    · exact Or.inl ⟨hsP, h⟩
    · exact Or.inr (Or.inl ⟨hsP, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hsP, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hsP, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsP, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsP, h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsP, h⟩)))))
  have hun : ∀ (A B : Finset (Finset ℕ)), A ⊆ P.powerset →
      ∑ s ∈ A ∪ B, piWeight P s ≤ (∑ s ∈ A, piWeight P s) + ∑ s ∈ B, piWeight P s :=
    fun _ _ hA => sum_union_le_of_nonneg fun s hs => hnn s (hA (mem_inter.mp hs).1)
  have h0 := Finset.sum_le_sum_of_subset_of_nonneg hcov fun s hs _ => by
    simp only [F1, F2, F3, F4, F5, F6, F7, mem_union, mem_filter] at hs
    rcases hs with h | h | h | h | h | h | h <;> exact hnn s h.1
  have h1 := hun F1 (F2 ∪ (F3 ∪ (F4 ∪ (F5 ∪ (F6 ∪ F7))))) (Finset.filter_subset _ _)
  have h2 := hun F2 (F3 ∪ (F4 ∪ (F5 ∪ (F6 ∪ F7)))) (Finset.filter_subset _ _)
  have h3 := hun F3 (F4 ∪ (F5 ∪ (F6 ∪ F7))) (Finset.filter_subset _ _)
  have h4 := hun F4 (F5 ∪ (F6 ∪ F7)) (Finset.filter_subset _ _)
  have h5 := hun F5 (F6 ∪ F7) (Finset.filter_subset _ _)
  have h6 := hun F6 F7 (Finset.filter_subset _ _)
  have hf1 : ∑ s ∈ F1, piWeight P s ≤ Real.exp cMert2 * Real.exp (-(4 / 10 : ℝ) * j) := hb1
  have hf2 : ∑ s ∈ F2, piWeight P s ≤ Real.exp cMert2 * (j ^ 80)⁻¹ := hb2
  have hf3 : ∑ s ∈ F3, piWeight P s ≤ 10 * (j ^ 174)⁻¹ := hb3
  have hf4 : ∑ s ∈ F4, piWeight P s ≤ Real.exp cMert2 * Real.exp (-T / 300) := hb4a
  have hf5 : ∑ s ∈ F5, piWeight P s ≤ Real.exp cMert2 * Real.exp (-T / 300) := hb4b
  have hf6 : ∑ s ∈ F6, piWeight P s ≤ Real.exp cMert2 * Real.exp (-T / 300) := hb4c
  have hf7 : ∑ s ∈ F7, piWeight P s ≤ Real.exp cMert2 * Real.exp (-T / 300) := hb4d
  linarith only [h0, h1, h2, h3, h4, h5, h6, hf1, hf2, hf3, hf4, hf5, hf6, hf7]

/-- Main Section 5–7 bound: for any comparison `(w, M)` with `j = log(log X / log w) ≥ J5(α, θ)`
and `0 ≤ M ≤ j`, the logarithmic weight of all pre-filtered, squarefree `n` with
high pivot index `r ≥ j^{1/10}` is `≤ C5 * C / j^2` (uniform in `Q, a, Y, Y_*`). -/
theorem sec567_comparison_bound {α θ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ α / 2) :
    ∃ (C5 J5 : ℝ), 0 < C5 ∧ 100 ≤ J5 ∧
      ∀ {C Y Ystar X : ℕ} {Q : Set ℕ} {a : ℕ → ℤ} {w M : ℝ},
        1 ≤ C → 3 ≤ Y → Y ≤ Ystar → Real.exp 24 ≤ (Ystar : ℝ) →
        (Ystar : ℝ) ≤ w → w ≤ (X : ℝ) ^ θ →
        IsSquarefreeSystem Q → IsBinaryResidues Q a → HasBoundedHighTuples C Q a →
        let y0 : ℝ := (X : ℝ) ^ θ
        let j : ℝ := Real.log (Real.log (X : ℝ) / Real.log w)
        J5 ≤ j → 0 ≤ M → M ≤ j →
        (Real.log (X : ℝ))⁻¹ *
            ∑ n ∈ (Icc 1 X).filter (fun n : ℕ =>
                (X : ℝ) ^ α ≤ (n : ℝ) ∧
                y0 ^ B1 ≤ (n : ℝ) ∧
                ((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ) *
                  (((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ)) ≤ (n : ℝ) ∧
                (∀ p : ℕ, Nat.Prime p → Ystar < p → ¬ p ^ 2 ∣ n * (n - 1)) ∧
                ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
                  (n : ℝ) ≤ (highPart (Nat.floor w) q : ℝ) * w ^ M ∧
                  let S_d := q.primeFactors.filter (fun p => Nat.floor w < p)
                  j ^ ((1 : ℝ) / 10) ≤ (highPivotIndex w
                    (S_d.filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)]))
                    (S_d.filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])) : ℝ)),
              (n : ℝ)⁻¹ ≤
          C5 * (C : ℝ) / j ^ 2 := by
  obtain ⟨C7, hC7_pos, hsec7⟩ := sec7_sum_bound
  obtain ⟨J0, hJ0, hsc0⟩ := exists_sec5_scales hα hθ
  obtain ⟨Ja, _, hEa⟩ := exists_pow_le_exp_mul (1 / 1200 : ℝ) (by norm_num) 100060 1
  obtain ⟨Jb, _, hEb⟩ := exists_pow_le_exp_mul (4 / 10 : ℝ) (by norm_num) 80 1
  let B := max (max 100 (max Ja Jb)) (200 / θ + 10)
  let J5 := max J0 (B ^ 10)
  let C5 := 4 * (12 * cMert3 * (6 * Real.exp cMert2 + 10) + 2 * cDom2 * Real.exp cMert2 + 4 * C7)
  refine ⟨C5, J5, by have := cMert3_pos; have := cDom2_pos; dsimp [C5]; positivity,
    hJ0.trans (le_max_left _ _), ?_⟩
  intro C Y Ystar X Q a w M hC hY hYY hYs24 hYsw hwy0 hQsf hQbin hbdd y0 j hj5 hM0 hM_ub
  have hj0 : J0 ≤ j := (le_max_left _ _).trans hj5
  have hj100 : 100 ≤ j := hJ0.trans hj0
  have hj10 : 10 ≤ j := by linarith only [hj100]
  have hj1 : 1 ≤ j := by linarith only [hj100]
  have hj_pos : 0 < j := by linarith only [hj1]
  have hB1 : 1 ≤ B := by
    have : (100 : ℝ) ≤ B := (le_max_left _ _).trans (le_max_left _ _)
    linarith only [this]
  have hj110_ge : B ≤ j ^ ((1 : ℝ) / 10) := by
    have h1 := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hj5) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hB1])] at h1
    simpa using h1
  have hθ_ge : 200 / θ ≤ j ^ ((1 : ℝ) / 10) := by
    have : 200 / θ + 10 ≤ B := le_max_right _ _
    linarith only [this, hj110_ge]
  have hw24 : Real.exp 24 ≤ w := hYs24.trans hYsw
  have hw2 : 2 ≤ w := (by norm_num : (2 : ℝ) ≤ 2000).trans ((two_thousand_le_exp_24 le_rfl).trans hw24)
  have hX1 : 1 ≤ X := by
    by_contra h; push Not at h
    have hX0 : X = 0 := by omega
    rw [hX0, Nat.cast_zero, Real.zero_rpow hθ.ne'] at hwy0
    linarith only [hw2, hwy0]
  have hX_r1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hy0_X : y0 ≤ (X : ℝ) := by
    simpa [y0] using Real.rpow_le_rpow_of_exponent_le hX_r1 (by linarith only [hα1, hθ1] : θ ≤ 1)
  have hwX : w ≤ (X : ℝ) := hwy0.trans hy0_X
  have hX2 : 2 ≤ X := by exact_mod_cast (hw2.trans hwX)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith only [hw2, hwX])
  have hC_pos : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hM_j : M ≤ j := hM_ub
  have h1M_le : 1 + M ≤ 2 * j := by linarith only [hM_j, hj1]
  have hexp_T_bd : ∀ T : ℝ, j ^ ((1 : ℝ) / 10) ≤ T → Real.exp (-T / 1200) ≤ (j ^ 10006)⁻¹ := by
    intro T hT
    have hJa_T : Ja ≤ j ^ ((1 : ℝ) / 10) :=
      ((le_max_left Ja Jb).trans ((le_max_right 100 _).trans (le_max_left _ _))).trans hj110_ge
    have h1 := hEa (j ^ ((1 : ℝ) / 10)) hJa_T
    rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hj_pos.le] at h1
    have h2 : (1 : ℝ) / 10 * ((100060 : ℕ) : ℝ) = ((10006 : ℕ) : ℝ) := by norm_num
    rw [h2, Real.rpow_natCast] at h1
    have h3 : j ^ 10006 ≤ Real.exp (T / 1200) :=
      h1.trans (Real.exp_le_exp.mpr (by linarith only [hT]))
    rw [show -T / 1200 = -(T / 1200) by ring, Real.exp_neg]
    exact inv_anti₀ (pow_pos hj_pos 10006) h3
  have hexp_j_bd : Real.exp (-(4 / 10 : ℝ) * j) ≤ (j ^ 80)⁻¹ := by
    have hJb_j : Jb ≤ j :=
      (((le_max_right Ja Jb).trans ((le_max_right 100 _).trans (le_max_left _ _))).trans hj110_ge).trans
        (by simpa using Real.rpow_le_rpow_of_exponent_le hj1 (by norm_num : (1 : ℝ) / 10 ≤ 1))
    have h1 := hEb j hJb_j; rw [one_mul] at h1
    rw [show -(4 / 10 : ℝ) * j = -((4 / 10 : ℝ) * j) by ring, Real.exp_neg]
    exact inv_anti₀ (pow_pos hj_pos 80) h1
  let F := ∏ p ∈ Nat.primesLE Y, p
  let pre : ℕ → Prop := fun n =>
    (X : ℝ) ^ α ≤ (n : ℝ) ∧ y0 ^ B1 ≤ (n : ℝ) ∧
    (F : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ) *
      ((F : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ)) ≤ (n : ℝ) ∧
    (∀ p : ℕ, Nat.Prime p → Ystar < p → ¬ p ^ 2 ∣ n * (n - 1))
  let rRange := Icc (Nat.ceil (j ^ ((1 : ℝ) / 10))) (Nat.ceil j)
  let forR : ℕ → Finset ℕ := fun r => (Icc 1 X).filter (fun n => pre n ∧
    ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
      (n : ℝ) ≤ (highPart (Nat.floor w) q : ℝ) * w ^ M ∧
      let S_d := q.primeFactors.filter (fun p => Nat.floor w < p)
      highPivotIndex w (S_d.filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)]))
        (S_d.filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])) = r)
  -- Bound each `r ∈ rRange`.
  have hforR : ∀ r ∈ rRange, (Real.log (X : ℝ))⁻¹ * ∑ n ∈ forR r, (n : ℝ)⁻¹ ≤
      (C5 / 2) * (C : ℝ) / j ^ 3 := by
    intro r hr
    rcases mem_Icc.mp hr with ⟨hr_lo_n, hr_hi_n⟩
    have hr_lo : j ^ ((1 : ℝ) / 10) ≤ (r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hr_lo_n)
    have hr_hi : (r : ℝ) ≤ j + 1 :=
      (by exact_mod_cast hr_hi_n : (r : ℝ) ≤ Nat.ceil j).trans (Nat.ceil_lt_add_one hj_pos.le).le
    have hsc := hsc0 hw24 hwX hj0 hM0 hM_ub hr_lo hr_hi (by have : (4 : ℝ) / θ ≤ 200 / θ := div_le_div_of_nonneg_right (by norm_num) hθ.le; exact this.trans hθ_ge)
    set T := T5 j r
    set Z := Z5 w (X : ℝ) j r
    set H := H5 w (X : ℝ) j r
    set H14 := H14_5 w (X : ℝ) j r
    set H12 := H12_5 w (X : ℝ) j r
    set H34 := H34_5 w (X : ℝ) j r
    set z := z5 w (X : ℝ) j r
    set P1 := P1_5 w j r
    set P2 := P2_5 w j r
    set R0 := R0_5 w j r
    set S := S5 w (X : ℝ) j r
    set H' := (X : ℝ) ^ (j ^ 625)⁻¹
    let bad : Finset ℕ → Prop := fun S_d =>
      (21 / 10 : ℝ) * j < (S_d.card : ℝ) ∨
      ((¬ isCase1 j r) ∧ 6000 * Real.log j < ((S_d ∩ primesIoc H (X : ℝ)).card : ℝ)) ∨
      ((¬ isCase1 j r) ∧ (S_d.card : ℝ) ≤ (21 / 10 : ℝ) * j ∧
        ((S_d ∩ primesIoc H (X : ℝ)).card : ℝ) ≤ 6000 * Real.log j ∧
        (∃ p ∈ S_d, H' < (p : ℝ)) ∧ isHBalanced H S_d) ∨
      S_d ∩ primesIoc P1 P2 = ∅ ∨
      (4 / 100 : ℝ) * T < ((S_d ∩ primesIoc w P2).card : ℝ) ∨
      2 * T < ((S_d ∩ primesIoc w z).card : ℝ) ∨
      ((S_d ∩ primesIoc R0 z).card : ℝ) < (9 / 10 : ℝ) * S
    have hP2_R0 : P2 < R0 := by
      have : 1 ≤ w ^ M := Real.one_le_rpow (by linarith only [hw2]) hM0
      nlinarith only [hsc.hP2N_R0, hsc.hP1_4, hsc.hP1_P2, this]
    -- Part A: support exclusions
    let setA := (Icc 1 X).filter (fun n : ℕ =>
      ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
        (n : ℝ) ≤ (highPart (Nat.floor w) q : ℝ) * w ^ M ∧
        bad (q.primeFactors.filter (fun p => Nat.floor w < p)))
    -- Part B: `(4e)`
    let setB := (Icc 1 X).filter (fun n : ℕ =>
      2 ≤ n ∧ y0 ^ B1 ≤ (n : ℝ) ∧
      (F : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ) *
        ((F : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ)) ≤ (n : ℝ) ∧
      (21 / 10 : ℝ) * S < (((n * (n - 1)).primeFactors ∩ primesIoc R0 z).card : ℝ))
    -- Part C: good `n`
    let setC := (Icc 1 X).filter (fun n : ℕ =>
      (∀ p : ℕ, Nat.Prime p → Ystar < p → ¬ p ^ 2 ∣ n * (n - 1)) ∧
      (((n * (n - 1)).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (21 / 10 : ℝ) * S ∧
      ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
        (n : ℝ) ≤ (highPart (Nat.floor w) q : ℝ) * w ^ M ∧
        let S_d := q.primeFactors.filter (fun p => Nat.floor w < p)
        let S0 := S_d.filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)])
        let S1 := S_d.filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])
        (∃ ag : Bool,
          let Su := if ag then S1 else S0
          let Sv := if ag then S0 else S1
          H ≤ ∏ p ∈ Sv, (p : ℝ) ∧
          H * (∏ p ∈ Sv, (p : ℝ)) ≤ ∏ p ∈ Su, (p : ℝ) ∧
          Sv ⊆ primesIoc w Z) ∧
        (S_d ∩ primesIoc P1 P2).Nonempty ∧
        ((S_d ∩ primesIoc w P2).card : ℝ) ≤ (4 / 100 : ℝ) * T ∧
        ((S_d ∩ primesIoc w z).card : ℝ) ≤ 2 * T ∧
        (9 / 10 : ℝ) * S ≤ ((S_d ∩ primesIoc R0 z).card : ℝ))
    have hsplit : forR r ⊆ setA ∪ (setB ∪ setC) := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hnI, ⟨hnXα, hnyB, hnSp, hsqf⟩, q, hq, hqn, hmod, hnw, hpiv⟩
      set S_d := q.primeFactors.filter (fun p => Nat.floor w < p)
      by_cases hbad : bad S_d
      · exact mem_union_left _ (mem_filter.mpr ⟨hnI, q, hq, hqn, hmod, hnw, hbad⟩)
      by_cases h4e : (21 / 10 : ℝ) * S < (((n * (n - 1)).primeFactors ∩ primesIoc R0 z).card : ℝ)
      · have hn2 : 2 ≤ n := by
          have : (2 : ℝ) ≤ (X : ℝ) ^ α :=
            (hw2.trans hwy0).trans (Real.rpow_le_rpow_of_exponent_le hX_r1 (by linarith only [hθ1, hα]))
          exact_mod_cast (this.trans hnXα)
        exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hnI, hn2, hnyB, hnSp, h4e⟩))
      refine mem_union_right _ (mem_union_right _ ?_)
      dsimp only [bad] at hbad; push Not at hbad h4e
      rcases hbad with ⟨hSc, hc2_hi, hc2_bal, hne12, hlo_c, hz_c, hR0_c⟩
      have hSd_Pw : S_d ⊆ primesIoc w (X : ℝ) := fun t ht => by
        rcases mem_filter.mp ht with ⟨htq, htw⟩
        exact mem_primesIoc.mpr ⟨Nat.prime_of_mem_primeFactors htq,
          (Nat.floor_lt (by linarith only [hw2])).mp htw,
          Nat.cast_le.mpr ((Nat.le_of_dvd (hQsf q hq).1 (Nat.dvd_of_mem_primeFactors htq)).trans
            (hqn.trans (mem_Icc.mp hnI).2))⟩
      set S0 := S_d.filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)])
      set S1 := S_d.filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])
      have hS01_disj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun t h0 h1 => by
        have hd := Int.modEq_iff_dvd.mp ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h1).2)
        have hle : t ≤ 1 := Nat.le_of_dvd (by omega) (by exact_mod_cast (by simpa using hd : (t : ℤ) ∣ (1 : ℕ)))
        have := (primesIoc_prime (hSd_Pw (mem_filter.mp h0).1)).two_le; omega
      have hS01_un : S0 ∪ S1 = S_d := by
        ext t; simp only [S0, S1, mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases hQbin q hq t (mem_filter.mp h).1 with h0 | h1
          · exact Or.inl ⟨h, h0⟩
          · exact Or.inr ⟨h, h1⟩
      have hr_pos : 0 < r := by
        have : (1 : ℝ) ≤ (r : ℝ) := (Real.one_le_rpow hj1 (by norm_num)).trans hr_lo
        exact_mod_cast this
      have hne0 : S0.Nonempty := by
        by_contra he; rw [not_nonempty_iff_eq_empty] at he
        change highPivotIndex w S0 S1 = r at hpiv; rw [he, highPivotIndex_zero_of_empty_left] at hpiv; omega
      have hne1 : S1.Nonempty := by
        by_contra he; rw [not_nonempty_iff_eq_empty] at he
        change highPivotIndex w S0 S1 = r at hpiv; rw [he, highPivotIndex_zero_of_empty_right] at hpiv; omega
      have hpb := highPivotIndex_bounds hw2 hwX (filter_subset .. |>.trans hSd_Pw)
        (filter_subset .. |>.trans hSd_Pw) hne0 hne1
      rw [hpiv] at hpb
      have hboth_H : H ≤ ∏ p ∈ S0, (p : ℝ) ∧ H ≤ ∏ p ∈ S1, (p : ℝ) := by
        have h0 : ((S0.max' hne0 : ℕ) : ℝ) ≤ ∏ p ∈ S0, (p : ℝ) := by
          rw [← Nat.cast_prod]
          exact Nat.cast_le.mpr (Nat.le_of_dvd (Finset.prod_pos fun p hp => (primesIoc_prime (hSd_Pw (mem_filter.mp hp).1)).pos)
            (Finset.dvd_prod_of_mem id (Finset.max'_mem S0 hne0)))
        have h1 : ((S1.max' hne1 : ℕ) : ℝ) ≤ ∏ p ∈ S1, (p : ℝ) := by
          rw [← Nat.cast_prod]
          exact Nat.cast_le.mpr (Nat.le_of_dvd (Finset.prod_pos fun p hp => (primesIoc_prime (hSd_Pw (mem_filter.mp hp).1)).pos)
            (Finset.dvd_prod_of_mem id (Finset.max'_mem S1 hne1)))
        have hm0 : ((min (S0.max' hne0) (S1.max' hne1) : ℕ) : ℝ) ≤ (S0.max' hne0 : ℝ) := by
          exact_mod_cast min_le_left _ _
        have hm1 : ((min (S0.max' hne0) (S1.max' hne1) : ℕ) : ℝ) ≤ (S1.max' hne1 : ℝ) := by
          exact_mod_cast min_le_right _ _
        exact ⟨hsc.hpiv_H.trans (hpb.1.le.trans (hm0.trans h0)),
          hsc.hpiv_H.trans (hpb.1.le.trans (hm1.trans h1))⟩
      have hd_cast : (highPart (Nat.floor w) q : ℝ) = (∏ p ∈ S0, (p : ℝ)) * (∏ p ∈ S1, (p : ℝ)) := by
        have : highPart (Nat.floor w) q = (∏ p ∈ S0, p) * (∏ p ∈ S1, p) := by
          change ∏ p ∈ S_d, p = _; rw [← hS01_un, Finset.prod_union hS01_disj]
        simpa [Nat.cast_prod] using congrArg (Nat.cast (R := ℝ)) this
      have hd_Xα2 : (X : ℝ) ^ (α / 2) ≤ (highPart (Nat.floor w) q : ℝ) := by
        have h1 : (X : ℝ) ^ (α / 2) * (X : ℝ) ^ (α / 2) = (X : ℝ) ^ α := by
          rw [← Real.rpow_add hX_pos]; congr 1; ring
        nlinarith only [hnXα, hnw, hsc.hwM_X, h1, Real.rpow_pos_of_pos hX_pos (α / 2),
          Nat.cast_nonneg (α := ℝ) (highPart (Nat.floor w) q)]
      have hag_ex : ∃ ag : Bool,
          let Su := if ag then S1 else S0
          let Sv := if ag then S0 else S1
          H ≤ ∏ p ∈ Sv, (p : ℝ) ∧ H * (∏ p ∈ Sv, (p : ℝ)) ≤ ∏ p ∈ Su, (p : ℝ) ∧ Sv ⊆ primesIoc w Z := by
        by_cases hc1 : isCase1 j r
        · have hZ_eq : Z = w ^ Real.exp (r : ℝ) := by simp [Z, Z5, hc1]
          have hZ_ge1 : 1 ≤ Z := Real.one_le_rpow (by linarith only [hw2]) (Real.exp_pos _).le |> fun h => hZ_eq.symm ▸ h
          have hsub_le_X8 : ∀ A : Finset ℕ, A ⊆ S_d → (∀ p ∈ A, (p : ℝ) ≤ Z) →
              ∏ p ∈ A, (p : ℝ) ≤ (X : ℝ) ^ (α / 8) := by
            intro A hAS hAZ
            have h1 : ∏ p ∈ A, (p : ℝ) ≤ Z ^ A.card :=
              (prod_le_prod_real (fun _ _ => Nat.cast_nonneg _) hAZ).trans_eq (Finset.prod_const Z)
            rw [← Real.rpow_natCast] at h1
            have hAc : (A.card : ℝ) ≤ (21 / 10 : ℝ) * j :=
              (Nat.cast_le.mpr (Finset.card_le_card hAS)).trans hSc
            exact h1.trans ((Real.rpow_le_rpow_of_exponent_le hZ_ge1 hAc).trans (hsc.hcase1_Z hc1))
          have hrat_of : ∀ {u v : ℝ}, 1 ≤ v → v ≤ (X : ℝ) ^ (α / 8) →
              (X : ℝ) ^ (α / 2) ≤ u * v → H * v ≤ u := by
            intro u v hv1 hv8 huv
            have hX8 : 0 < (X : ℝ) ^ (α / 8) := Real.rpow_pos_of_pos hX_pos _
            have hsq : v ^ 2 ≤ (X : ℝ) ^ (α / 4) := by
              have h1 := pow_le_pow_left₀ (by linarith only [hv1]) hv8 2
              have h2 : ((X : ℝ) ^ (α / 8)) ^ (2 : ℕ) = (X : ℝ) ^ (α / 4) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; ring
              linarith only [h1, h2]
            have h4 : (X : ℝ) ^ (α / 4) * (X : ℝ) ^ (α / 4) = (X : ℝ) ^ (α / 2) := by
              rw [← Real.rpow_add hX_pos]; congr 1; ring
            have hu_ge : (X : ℝ) ^ (α / 4) * v ≤ u * v := by nlinarith only [huv, hv8, hX8, hsq, h4, hv1, Real.rpow_pos_of_pos hX_pos (α / 4)]
            have h1 : (X : ℝ) ^ (α / 4) ≤ u := by nlinarith only [hu_ge, hv1]
            have h2 : H * (X : ℝ) ^ (α / 8) ≤ (X : ℝ) ^ (3 * α / 8) := by
              rw [show (X : ℝ) ^ (3 * α / 8) = (X : ℝ) ^ (α / 4) * (X : ℝ) ^ (α / 8) by
                rw [← Real.rpow_add hX_pos]; congr 1; ring]
              exact mul_le_mul_of_nonneg_right hsc.hH_X hX8.le
            have h3 : (X : ℝ) ^ (3 * α / 8) * (X : ℝ) ^ (α / 8) = (X : ℝ) ^ (α / 2) := by
              rw [← Real.rpow_add hX_pos]; congr 1; ring
            have hv_pos : 0 < v := by linarith only [hv1]
            have hu_nn : 0 ≤ u := by nlinarith only [huv, hv_pos, Real.rpow_pos_of_pos hX_pos (α / 2)]
            have hH_nn : 0 ≤ H := by unfold H H5; positivity
            have hHv_le : H * v * v ≤ (X : ℝ) ^ (3 * α / 8) * (X : ℝ) ^ (α / 8) :=
              mul_le_mul (by nlinarith only [h2, hv8, hH_nn]) hv8 hv_pos.le (Real.rpow_pos_of_pos hX_pos _).le
            nlinarith only [hHv_le, h3, huv, hv_pos]
          by_cases hm : S0.max' hne0 ≤ S1.max' hne1
          · refine ⟨true, hboth_H.1, ?_, fun p hp => mem_primesIoc.mpr
              ⟨primesIoc_prime (hSd_Pw (mem_filter.mp hp).1), (mem_primesIoc.mp (hSd_Pw (mem_filter.mp hp).1)).2.1, ?_⟩⟩
            · refine hrat_of (one_le_prod_real fun p hp => by exact_mod_cast (primesIoc_prime (hSd_Pw (mem_filter.mp hp).1)).one_le)
                (hsub_le_X8 S0 (filter_subset ..) fun p hp => by
                  have := Finset.le_max' S0 p hp
                  rw [hZ_eq]; exact (Nat.cast_le.mpr (this.trans (le_min le_rfl hm))).trans hpb.2.1)
                (by simp only [↓reduceIte]; linarith only [hd_Xα2, hd_cast, mul_comm (∏ p ∈ S0, (p : ℝ)) (∏ p ∈ S1, (p : ℝ))])
            · rw [hZ_eq]; exact (Nat.cast_le.mpr ((Finset.le_max' S0 p hp).trans (le_min le_rfl hm))).trans hpb.2.1
          · push Not at hm
            refine ⟨false, hboth_H.2, ?_, fun p hp => mem_primesIoc.mpr
              ⟨primesIoc_prime (hSd_Pw (mem_filter.mp hp).1), (mem_primesIoc.mp (hSd_Pw (mem_filter.mp hp).1)).2.1, ?_⟩⟩
            · refine hrat_of (one_le_prod_real fun p hp => by exact_mod_cast (primesIoc_prime (hSd_Pw (mem_filter.mp hp).1)).one_le)
                (hsub_le_X8 S1 (filter_subset ..) fun p hp => by
                  have := Finset.le_max' S1 p hp
                  rw [hZ_eq]; exact (Nat.cast_le.mpr (this.trans (le_min hm.le le_rfl))).trans hpb.2.1)
                (by change (X : ℝ) ^ (α / 2) ≤ (∏ p ∈ S0, (p : ℝ)) * (∏ p ∈ S1, (p : ℝ)); linarith only [hd_Xα2, hd_cast])
            · rw [hZ_eq]; exact (Nat.cast_le.mpr ((Finset.le_max' S1 p hp).trans (le_min hm.le le_rfl))).trans hpb.2.1
        · have hZ_eq : Z = (X : ℝ) := by simp [Z, Z5, hc1]
          have hhi_le := hc2_hi hc1
          have hex_p : ∃ p ∈ S_d, H' < (p : ℝ) := by
            by_contra hall; push Not at hall
            have h1 : (highPart (Nat.floor w) q : ℝ) ≤ H' ^ S_d.card := by
              have : (highPart (Nat.floor w) q : ℝ) = ∏ p ∈ S_d, (p : ℝ) := by unfold highPart; push_cast; rfl
              rw [this]; exact (prod_le_prod_real (fun _ _ => Nat.cast_nonneg _) hall).trans_eq (Finset.prod_const H')
            have h2 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) (hd_Xα2.trans h1)
            rw [Real.log_rpow hX_pos, Real.log_pow, Real.log_rpow hX_pos] at h2
            have h3 := hsc.hcase2_H'.2
            have hj625 : 0 < j ^ 625 := pow_pos hj_pos 625
            have h4 : (S_d.card : ℝ) * (j ^ 625)⁻¹ < α / 2 := by
              rw [mul_inv_lt_iff₀ hj625]; linarith only [hSc, h3]
            nlinarith only [h2, h4, hL_pos]
          have hnbal : ¬ isHBalanced H S_d := hc2_bal hc1 hSc hhi_le hex_p
          have hS1_eq : S_d \ S0 = S1 := by rw [← hS01_un, Finset.union_sdiff_cancel_left hS01_disj]
          have hlt : Real.log H < |(∑ p ∈ S0, Real.log (p : ℝ)) - ∑ p ∈ S1, Real.log (p : ℝ)| := by
            by_contra hle; push Not at hle
            exact hnbal ⟨S0, filter_subset .., by rwa [hS1_eq]⟩
          have hl0 : ∑ p ∈ S0, Real.log (p : ℝ) = Real.log (∏ p ∈ S0, (p : ℝ)) :=
            (Real.log_prod fun p hp => (Nat.cast_pos.mpr (primesIoc_prime (hSd_Pw (mem_filter.mp hp).1)).pos).ne').symm
          have hl1 : ∑ p ∈ S1, Real.log (p : ℝ) = Real.log (∏ p ∈ S1, (p : ℝ)) :=
            (Real.log_prod fun p hp => (Nat.cast_pos.mpr (primesIoc_prime (hSd_Pw (mem_filter.mp hp).1)).pos).ne').symm
          have hp0 : 0 < ∏ p ∈ S0, (p : ℝ) := Finset.prod_pos fun p hp => Nat.cast_pos.mpr (primesIoc_prime (hSd_Pw (mem_filter.mp hp).1)).pos
          have hp1 : 0 < ∏ p ∈ S1, (p : ℝ) := Finset.prod_pos fun p hp => Nat.cast_pos.mpr (primesIoc_prime (hSd_Pw (mem_filter.mp hp).1)).pos
          have hH_pos : 0 < H := by change 0 < (Z ^ (4 * j ^ 5000)⁻¹) ^ 4; rw [hZ_eq]; exact pow_pos (Real.rpow_pos_of_pos hX_pos _) 4
          rcases lt_abs.mp hlt with hpos | hneg
          · refine ⟨false, hboth_H.2, ?_, (filter_subset ..).trans (hZ_eq.symm ▸ hSd_Pw)⟩
            have he := Real.exp_le_exp.mpr (by linarith only [hpos] : Real.log H + ∑ p ∈ S1, Real.log (p : ℝ) ≤ ∑ p ∈ S0, Real.log (p : ℝ))
            rwa [Real.exp_add, hl0, hl1, Real.exp_log hH_pos, Real.exp_log hp0, Real.exp_log hp1] at he
          · refine ⟨true, hboth_H.1, ?_, (filter_subset ..).trans (hZ_eq.symm ▸ hSd_Pw)⟩
            have he := Real.exp_le_exp.mpr (by linarith only [hneg] : Real.log H + ∑ p ∈ S0, Real.log (p : ℝ) ≤ ∑ p ∈ S1, Real.log (p : ℝ))
            rwa [Real.exp_add, hl0, hl1, Real.exp_log hH_pos, Real.exp_log hp0, Real.exp_log hp1] at he
      exact mem_filter.mpr ⟨hnI, hsqf, h4e, q, hq, hqn, hmod, hnw, hag_ex,
        hne12, hlo_c, hz_c, hR0_c⟩
    have hpi_ex : ∑ S_d ∈ (primesIoc w (X : ℝ)).powerset.filter bad, piWeight (primesIoc w (X : ℝ)) S_d ≤
        Real.exp cMert2 * (Real.exp (-(4 / 10 : ℝ) * j) + (j ^ 80)⁻¹ +
          4 * Real.exp (-T / 300)) + 10 * (j ^ 174)⁻¹ := by
      have hraw := sec5_pi_exclusions hw2 hwX hj10 hsc
      exact hraw
    have hA_bd : (Real.log (X : ℝ))⁻¹ * ∑ n ∈ setA, (n : ℝ)⁻¹ ≤
        12 * cMert3 * (C : ℝ) * (1 + M) *
          (Real.exp cMert2 * (Real.exp (-(4 / 10 : ℝ) * j) + (j ^ 80)⁻¹ +
            4 * Real.exp (-T / 300)) + 10 * (j ^ 174)⁻¹) :=
      (support_exception_le hC hQsf hbdd hw2 hwX hM0 bad).trans
        (mul_le_mul_of_nonneg_left (by convert hpi_ex using 2; ext; simp) (by have := cMert3_pos; positivity))
    have hB_bd : (Real.log (X : ℝ))⁻¹ * ∑ n ∈ setB, (n : ℝ)⁻¹ ≤
        2 * cDom2 * Real.exp ((8 / 100 : ℝ) * cMert2 - T / 1200) := by
      have hY_y0 : (Y : ℝ) ≤ y0 := (by exact_mod_cast hYY : (Y : ℝ) ≤ Ystar).trans (hYsw.trans hwy0)
      have hYR0 : (Y : ℝ) ≤ R0 := (by exact_mod_cast hYY : (Y : ℝ) ≤ Ystar).trans
        (hYsw.trans (hsc.hw_P1.trans (hsc.hP1_P2.trans hP2_R0.le)))
      have h2θ : 2 / θ ≤ (2 / 100 : ℝ) * S := by
        have h1 : (200 / θ) ≤ T := hθ_ge.trans hsc.hT_lo
        have h36 : (200 : ℝ) / θ = 100 * (2 / θ) := by ring
        have h2p : 0 ≤ 2 / θ := by positivity
        nlinarith only [h1, hsc.hS_lo, h36, h2p]
      exact sec5_excl_4e hY hθ (by linarith only [hα1, hθ1]) hY_y0 hX2 hYR0 hsc.hR0_z
        hsc.hS_lo (by linarith only [hsc.hT_ge]) rfl h2θ
    have hC_bd : (Real.log (X : ℝ))⁻¹ * ∑ n ∈ setC, (n : ℝ)⁻¹ ≤
        (C : ℝ) * (C7 * (1 + M) * j ^ 10000 * (1 + T) ^ 2 * Real.exp (-(6 / 100 : ℝ) * T)) := by
      have hYs_R0 : (Ystar : ℝ) ≤ R0 := hYsw.trans (hsc.hw_P1.trans (hsc.hP1_P2.trans hP2_R0.le))
      have hz_ge1 : 1 ≤ z := by linarith only [hsc.hR0_2000, hsc.hR0_z]
      have hH14_1 : 1 ≤ H14 := (one_le_pow₀ hz_ge1).trans hsc.hz_H14
      have hg7 := sec5_good_to_sec7 (X := X) (S := S) (T := T) hC hQsf hQbin hbdd hw2 hYs_R0 hsc.hw_P1 hsc.hP1_4 hsc.hP1_P2
        hP2_R0 hsc.hR0_z hsc.hz_Z hH14_1 hsc.hz_H14 hM0 (by linarith only [hsc.hT_ge])
        (by linarith only [hsc.hS_lo, hsc.hT_ge])
      have hs7 := hsec7 hX2 hw2 (hsc.hw_P1.trans (hsc.hP1_P2.trans (hP2_R0.le.trans hsc.hR0_z)))
        hsc.hz_Z hsc.hP1_4 hsc.hP1_P2 hsc.hP2N_R0 hsc.hR0_2000 hsc.hR0_z hM0
        (Real.one_le_rpow (by linarith only [hw2]) hM0) (by rw [Real.log_rpow (by linarith only [hw2])])
        hsc.hS_lo hsc.hT_ge hsc.h2T_R0 hsc.hP1_big le_rfl hsc.hP12_mert
        hsc.hzB7 hsc.hH12_1 hsc.hH34_z hsc.hH34_4
      rw [hsc.hlogZz] at hs7
      calc (Real.log (X : ℝ))⁻¹ * ∑ n ∈ setC, (n : ℝ)⁻¹
          ≤ (Real.log (X : ℝ))⁻¹ * ((C : ℝ) * ∑ ag : Bool, sec7Sum w P1 P2 R0 z Z (w ^ M) S T H12 H34 X ag) :=
            mul_le_mul_of_nonneg_left hg7 (inv_nonneg.mpr hL_pos.le)
        _ = (C : ℝ) * ((Real.log (X : ℝ))⁻¹ * ∑ ag : Bool, sec7Sum w P1 P2 R0 z Z (w ^ M) S T H12 H34 X ag) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs7 (by linarith only [hC_pos])
    have heT := hexp_T_bd T hsc.hT_lo
    have hj4 : j ^ 4 ≤ j ^ 80 := pow_le_pow_right₀ hj1 (by norm_num)
    have hj80_inv : (j ^ 80)⁻¹ ≤ (j ^ 4)⁻¹ := inv_anti₀ (pow_pos hj_pos 4) hj4
    have hj174_inv : (j ^ 174)⁻¹ ≤ (j ^ 4)⁻¹ := inv_anti₀ (pow_pos hj_pos 4) (pow_le_pow_right₀ hj1 (by norm_num))
    have hj10k_inv : (j ^ 10006)⁻¹ ≤ (j ^ 4)⁻¹ := inv_anti₀ (pow_pos hj_pos 4) (pow_le_pow_right₀ hj1 (by norm_num))
    have he300 : Real.exp (-T / 300) ≤ (j ^ 10006)⁻¹ :=
      (Real.exp_le_exp.mpr (by linarith only [hsc.hT_ge])).trans heT
    have he06 : Real.exp (-(6 / 100 : ℝ) * T) ≤ (j ^ 10006)⁻¹ :=
      (Real.exp_le_exp.mpr (by linarith only [hsc.hT_ge])).trans heT
    have hA_simp : (Real.log (X : ℝ))⁻¹ * ∑ n ∈ setA, (n : ℝ)⁻¹ ≤
        12 * cMert3 * (6 * Real.exp cMert2 + 10) * (C : ℝ) * (2 * j) * (j ^ 4)⁻¹ := by
      have h1 : Real.exp cMert2 * (Real.exp (-(4 / 10 : ℝ) * j) + (j ^ 80)⁻¹ +
          4 * Real.exp (-T / 300)) + 10 * (j ^ 174)⁻¹ ≤ (6 * Real.exp cMert2 + 10) * (j ^ 4)⁻¹ := by
        nlinarith only [hexp_j_bd, hj80_inv, he300, hj10k_inv, hj174_inv, Real.exp_pos cMert2]
      refine hA_bd.trans ?_
      have hc := cMert3_pos
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * cMert3 * (C : ℝ) * (1 + M) by positivity)
      have h3 : 12 * cMert3 * (C : ℝ) * (1 + M) ≤ 12 * cMert3 * (C : ℝ) * (2 * j) :=
        mul_le_mul_of_nonneg_left h1M_le (by positivity)
      exact h2.trans ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq (by ring))
    have hB_simp : (Real.log (X : ℝ))⁻¹ * ∑ n ∈ setB, (n : ℝ)⁻¹ ≤
        2 * cDom2 * Real.exp cMert2 * (C : ℝ) * (2 * j) * (j ^ 4)⁻¹ := by
      have h1 : Real.exp ((8 / 100 : ℝ) * cMert2 - T / 1200) ≤ Real.exp cMert2 * (j ^ 4)⁻¹ := by
        rw [sub_eq_add_neg, Real.exp_add]
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [cMert2_pos]))
          (by simpa [neg_div] using heT.trans hj10k_inv) (Real.exp_pos _).le (Real.exp_pos _).le
      have hc := cDom2_pos
      have h2 : 1 ≤ (C : ℝ) * (2 * j) := by nlinarith only [hC_pos, hj1]
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * cDom2 by linarith only [hc])
      refine hB_bd.trans (h3.trans ?_)
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * cDom2 * Real.exp cMert2 * (j ^ 4)⁻¹ by positivity)
      linarith only [h4]
    have hC_simp : (Real.log (X : ℝ))⁻¹ * ∑ n ∈ setC, (n : ℝ)⁻¹ ≤
        4 * C7 * (C : ℝ) * (2 * j) * (j ^ 4)⁻¹ := by
      have h1T : (1 + T) ^ 2 ≤ 4 * j ^ 2 := by nlinarith only [hsc.hT_hi, hj1, hsc.hT_ge]
      have hprod : j ^ 10000 * (1 + T) ^ 2 * Real.exp (-(6 / 100 : ℝ) * T) ≤ 4 * (j ^ 4)⁻¹ := by
        have h1 : j ^ 10000 * (1 + T) ^ 2 ≤ 4 * j ^ 10002 := by
          rw [show j ^ 10002 = j ^ 10000 * j ^ 2 by rw [← pow_add]]
          nlinarith only [h1T, pow_pos hj_pos 10000]
        have h2 : 4 * j ^ 10002 * (j ^ 10006)⁻¹ = 4 * (j ^ 4)⁻¹ := by
          rw [show j ^ 10006 = j ^ 10002 * j ^ 4 by rw [← pow_add]]
          field_simp [(pow_pos hj_pos 10002).ne', (pow_pos hj_pos 4).ne']
        have h3 := mul_le_mul h1 he06 (Real.exp_pos _).le (by positivity)
        linarith only [h2, h3]
      have h4 : (C : ℝ) * (C7 * (1 + M)) ≤ (C : ℝ) * (C7 * (2 * j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1M_le hC7_pos.le) (by positivity)
      have h5 := mul_le_mul h4 hprod (by positivity) (by positivity)
      linarith only [hC_bd, h5]
    have htot_sum : ∑ n ∈ forR r, (n : ℝ)⁻¹ ≤
        (∑ n ∈ setA, (n : ℝ)⁻¹) + (∑ n ∈ setB, (n : ℝ)⁻¹) + ∑ n ∈ setC, (n : ℝ)⁻¹ := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => by positivity)).trans ?_
      have h1 := sum_union_le_of_nonneg (s := setA) (t := setB ∪ setC) (f := fun n : ℕ => (n : ℝ)⁻¹) (fun _ _ => by positivity)
      have h2 := sum_union_le_of_nonneg (s := setB) (t := setC) (f := fun n : ℕ => (n : ℝ)⁻¹) (fun _ _ => by positivity)
      linarith only [h1, h2]
    have htot_mul := mul_le_mul_of_nonneg_left htot_sum (inv_nonneg.mpr hL_pos.le)
    have hj_simp : (2 * j) * (j ^ 4)⁻¹ = 2 / j ^ 3 := by
      rw [show j ^ 4 = j ^ 3 * j by rw [pow_succ]]
      field_simp [(pow_pos hj_pos 3).ne', hj_pos.ne']
    have hcomb : (Real.log (X : ℝ))⁻¹ * ∑ n ∈ forR r, (n : ℝ)⁻¹ ≤
        (12 * cMert3 * (6 * Real.exp cMert2 + 10) + 2 * cDom2 * Real.exp cMert2 + 4 * C7) *
          (C : ℝ) * ((2 * j) * (j ^ 4)⁻¹) := by
      linarith only [htot_mul, hA_simp, hB_simp, hC_simp]
    rw [hj_simp] at hcomb
    dsimp only [C5]; exact hcomb.trans_eq (by ring)
  have hcov_r : (Icc 1 X).filter (fun n : ℕ => pre n ∧
        ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
          (n : ℝ) ≤ (highPart (Nat.floor w) q : ℝ) * w ^ M ∧
          let S_d := q.primeFactors.filter (fun p => Nat.floor w < p)
          j ^ ((1 : ℝ) / 10) ≤ (highPivotIndex w
            (S_d.filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)]))
            (S_d.filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])) : ℝ)) ⊆
      rRange.biUnion forR := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnI, hpre, q, hq, hqn, hmod, hnw, hpiv_ge⟩
    set S_d := q.primeFactors.filter (fun p => Nat.floor w < p)
    set S0 := S_d.filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)])
    set S1 := S_d.filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])
    set r := highPivotIndex w S0 S1
    have hr_pos : 0 < r := by
      have : (1 : ℝ) ≤ (r : ℝ) := (Real.one_le_rpow hj1 (by norm_num)).trans hpiv_ge
      exact_mod_cast this
    have hne0 : S0.Nonempty := by
      by_contra he; rw [not_nonempty_iff_eq_empty] at he
      simp [r, he, highPivotIndex_zero_of_empty_left] at hr_pos
    have hne1 : S1.Nonempty := by
      by_contra he; rw [not_nonempty_iff_eq_empty] at he
      simp [r, he, highPivotIndex_zero_of_empty_right] at hr_pos
    have hSd_Pw : S_d ⊆ primesIoc w (X : ℝ) := fun t ht => by
      rcases mem_filter.mp ht with ⟨htq, htw⟩
      exact mem_primesIoc.mpr ⟨Nat.prime_of_mem_primeFactors htq,
        (Nat.floor_lt (by linarith only [hw2])).mp htw,
        Nat.cast_le.mpr ((Nat.le_of_dvd (hQsf q hq).1 (Nat.dvd_of_mem_primeFactors htq)).trans
          (hqn.trans (mem_Icc.mp hnI).2))⟩
    have hr_ub := (highPivotIndex_bounds hw2 hwX (filter_subset .. |>.trans hSd_Pw)
      (filter_subset .. |>.trans hSd_Pw) hne0 hne1).2.2
    exact mem_biUnion.mpr ⟨r, mem_Icc.mpr ⟨Nat.ceil_le.mpr hpiv_ge, hr_ub⟩,
      mem_filter.mpr ⟨hnI, hpre, q, hq, hqn, hmod, hnw, rfl⟩⟩
  have hrcard : (rRange.card : ℝ) ≤ 2 * j := by
    dsimp only [rRange]; rw [Nat.card_Icc]; push_cast
    have h1 : (Nat.ceil j : ℝ) ≤ j + 1 := (Nat.ceil_lt_add_one hj_pos.le).le
    have h2 : 1 ≤ Nat.ceil (j ^ ((1 : ℝ) / 10)) := Nat.le_ceil _ |> fun h => by
      exact_mod_cast ((Real.one_le_rpow hj1 (by norm_num)).trans h)
    have h3 : Nat.ceil j + 1 - Nat.ceil (j ^ ((1 : ℝ) / 10)) ≤ Nat.ceil j := by omega
    have h4 : ((Nat.ceil j + 1 - Nat.ceil (j ^ ((1 : ℝ) / 10)) : ℕ) : ℝ) ≤ (Nat.ceil j : ℝ) := by exact_mod_cast h3
    linarith only [h1, h4, hj1]
  have hsum_all : (Real.log (X : ℝ))⁻¹ *
      ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => pre n ∧
        ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
          (n : ℝ) ≤ (highPart (Nat.floor w) q : ℝ) * w ^ M ∧
          let S_d := q.primeFactors.filter (fun p => Nat.floor w < p)
          j ^ ((1 : ℝ) / 10) ≤ (highPivotIndex w
            (S_d.filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)]))
            (S_d.filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])) : ℝ)), (n : ℝ)⁻¹ ≤
      ∑ r ∈ rRange, (C5 / 2) * (C : ℝ) / j ^ 3 := by
    have h1 : ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => pre n ∧
        ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
          (n : ℝ) ≤ (highPart (Nat.floor w) q : ℝ) * w ^ M ∧
          let S_d := q.primeFactors.filter (fun p => Nat.floor w < p)
          j ^ ((1 : ℝ) / 10) ≤ (highPivotIndex w
            (S_d.filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)]))
            (S_d.filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])) : ℝ)), (n : ℝ)⁻¹ ≤
        ∑ r ∈ rRange, ∑ n ∈ forR r, (n : ℝ)⁻¹ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcov_r (fun _ _ _ => by positivity)).trans
        (sum_biUnion_le_of_nonneg (fun _ => by positivity))
    have h2 := (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL_pos.le)).trans_eq (Finset.mul_sum ..)
    exact h2.trans (Finset.sum_le_sum hforR)
  have hflt_eq : (Icc 1 X).filter (fun n : ℕ =>
        (X : ℝ) ^ α ≤ (n : ℝ) ∧
        y0 ^ B1 ≤ (n : ℝ) ∧
        ((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ) *
          (((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ)) ≤ (n : ℝ) ∧
        (∀ p : ℕ, Nat.Prime p → Ystar < p → ¬ p ^ 2 ∣ n * (n - 1)) ∧
        ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
          (n : ℝ) ≤ (highPart (Nat.floor w) q : ℝ) * w ^ M ∧
          let S_d := q.primeFactors.filter (fun p => Nat.floor w < p)
          j ^ ((1 : ℝ) / 10) ≤ (highPivotIndex w
            (S_d.filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)]))
            (S_d.filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])) : ℝ)) =
      (Icc 1 X).filter (fun n : ℕ => pre n ∧
        ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
          (n : ℝ) ≤ (highPart (Nat.floor w) q : ℝ) * w ^ M ∧
          let S_d := q.primeFactors.filter (fun p => Nat.floor w < p)
          j ^ ((1 : ℝ) / 10) ≤ (highPivotIndex w
            (S_d.filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)]))
            (S_d.filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])) : ℝ)) := by
    ext n; simp only [pre, F, mem_filter, and_assoc]
  rw [hflt_eq]
  refine hsum_all.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hC5_pos : 0 < C5 := by have := cMert3_pos; have := cDom2_pos; dsimp [C5]; positivity
  calc (rRange.card : ℝ) * ((C5 / 2) * (C : ℝ) / j ^ 3)
      ≤ (2 * j) * ((C5 / 2) * (C : ℝ) / j ^ 3) := mul_le_mul_of_nonneg_right hrcard (by positivity)
    _ = C5 * (C : ℝ) / j ^ 2 := by
        rw [show j ^ 3 = j ^ 2 * j by rw [pow_succ]]
        field_simp [(pow_pos hj_pos 2).ne', hj_pos.ne']

end Erdos25Agxd3y.Sec5
