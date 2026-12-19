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

public import Erdos25Agxd3y.Arith
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mertens Estimates, Harmonic Bounds, CRT, and Squarefree Helpers

Builds on `Erdos25Arith` to provide:
1. Elementary `log(1 + x)` Taylor bounds, harmonic and inverse-square tail sums.
2. Mertens' first asymptotic `|∑_{p ≤ n} log p / p - log n| ≤ 9` (`n ≥ 1`) via Legendre's formula,
   plus interval bound `∑_{u < p ≤ v} log p / p ≤ log(v/u) + 12`.
3. Mertens' third product bounds on `primesIoc u v` and Mertens' second bounds for `1/p`
   and `1/(p - 1)`.
4. Skipped-prime Euler product bound by cardinality and squarefree reciprocal sum bound.
5. Arithmetic progression counting in `[a, a + H)` (real and integer), CRT over finite sets of
   primes, modular inverse helper, and prime-subset / squarefree bijection helpers.
-/

@[expose] public section

open scoped BigOperators Classical
open Finset Erdos25Arith

namespace Erdos25Agxd3y.Mertens

/-! ### 1. Basic `log`, `exp`, and `Finset` inequalities -/

lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
lemma log_two_le_one : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]

/-- Lower bound `x - x^2 / 2 ≤ log (1 + x)` for `0 ≤ x`. -/
lemma sub_sq_div_two_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - t + t ^ 2 / 2
  have hf_diff : ∀ t ∈ Set.Icc 0 x, HasDerivAt f (t ^ 2 / (1 + t)) t := by
    intro t ht
    have h1 : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using (hasDerivAt_id t |>.const_add 1).log h1
    have hd2 : HasDerivAt (fun s => s ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2)
    have hadd := (hd1.sub (hasDerivAt_id t)).add hd2
    have heq : 1 / (1 + t) - 1 + t = t ^ 2 / (1 + t) := by field_simp [h1]; ring
    rw [heq] at hadd
    exact hadd
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht => (hf_diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf_diff t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(hf_diff t ht').deriv]
    exact div_nonneg (sq_nonneg t) (by linarith [ht'.1])
  have h0x : f 0 ≤ f x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [f, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0x
  linarith

/-- Upper bound `log (1 + x) ≤ x - x^2 / 3` for `0 ≤ x ≤ 1 / 2`. -/
lemma log_one_add_le_sub_sq_div_three {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.log (1 + x) ≤ x - x ^ 2 / 3 := by
  let f : ℝ → ℝ := fun t => t - t ^ 2 / 3 - Real.log (1 + t)
  have hf_diff : ∀ t ∈ Set.Icc 0 x, HasDerivAt f (t * (1 - 2 * t) / (3 * (1 + t))) t := by
    intro t ht
    have h1 : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using (hasDerivAt_id t |>.const_add 1).log h1
    have hd2 : HasDerivAt (fun s => s ^ 2 / 3) (2 * t / 3) t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 3)
    have hadd := ((hasDerivAt_id t).sub hd2).sub hd1
    have heq : 1 - 2 * t / 3 - 1 / (1 + t) = t * (1 - 2 * t) / (3 * (1 + t)) := by field_simp [h1]; ring
    rw [heq] at hadd
    exact hadd
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht => (hf_diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf_diff t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(hf_diff t ht').deriv]
    exact div_nonneg (mul_nonneg ht'.1 (by linarith [ht'.2])) (by linarith [ht'.1])
  have h0x : f 0 ≤ f x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.log_one] at h0x
  linarith

lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

lemma exp_neg_le_factorial_div {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-x) ≤ (Nat.factorial k : ℝ) / x ^ k := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx k)]
  have h := Real.pow_div_factorial_le_exp x hx.le k
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at h
  linarith

/-- For `0 ≤ t ≤ 1`, `exp t - 1 ≤ 2 * t`. -/
lemma exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 ≤ 2 * t := by
  -- Use convexity of exp: exp t ≤ 1 + (e - 1) * t ≤ 1 + 2 * t
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - t by linarith) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  nlinarith

lemma half_log_le_log_floor {x : ℝ} (hx : 2 ≤ x) :
    Real.log x / 2 ≤ Real.log (Nat.floor x : ℝ) := by
  have hf : 2 ≤ Nat.floor x := Nat.le_floor (by norm_cast)
  have hfr : (2 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hf
  have hle : x ≤ (Nat.floor x : ℝ) ^ 2 := by
    have hlt := Nat.lt_floor_add_one x
    nlinarith
  have hlog := Real.log_le_log (by linarith) hle
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s ∩ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  linarith [Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f), Finset.sum_nonneg hf]

lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι} {t : ι → Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg (fun x _ => hf x)).trans (by linarith)


lemma prod_le_prod_real {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self _ _))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))
      ((hf a (mem_insert_self _ _)).trans (hfg a (mem_insert_self _ _)))

lemma one_le_prod_real {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod_real (f := fun _ => (1 : ℝ)) (fun _ _ => by norm_num) hf1

lemma prod_le_prod_subset_real {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) {f : ι → ℝ}
    (hf1 : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => by linarith [hf1 i (hst hi)]
  have h2 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_real (fun i hi => hf1 i (mem_sdiff.mp hi).1)
  nlinarith

/-! ### 2. Harmonic and inverse-square sums -/

lemma inv_succ_le_log_div {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
  have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1p : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_div hn1p.ne' hnp.ne']
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hn1p hnp)
  have heq : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = ((n + 1 : ℕ) : ℝ)⁻¹ := by
    push_cast; field_simp; ring
  linarith

lemma sum_inv_Icc_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Icc a b, (n : ℝ)⁻¹ ≤ (a : ℝ)⁻¹ + Real.log ((b : ℝ) / (a : ℝ)) := by
  have hap : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases h : a = k + 1
    · subst h; simp
    · have hak : a ≤ k := by omega
      have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1p : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [Finset.sum_Icc_succ_top (by omega : a ≤ k + 1)]
      have h1 := ih hak
      have h2 := inv_succ_le_log_div (by omega : 1 ≤ k)
      rw [Real.log_div hkp.ne' hap.ne'] at h1
      rw [Real.log_div hk1p.ne' hap.ne']
      linarith

lemma sum_inv_Icc_one_le (b : ℕ) (hb : 1 ≤ b) :
    ∑ n ∈ Icc 1 b, (n : ℝ)⁻¹ ≤ 1 + Real.log (b : ℝ) := by
  simpa using sum_inv_Icc_le le_rfl hb

lemma sum_inv_Icc_one_le_of_nonneg (b : ℕ) {x : ℝ} (hx : 1 ≤ x) (hbx : (b : ℝ) ≤ x) :
    ∑ n ∈ Icc 1 b, (n : ℝ)⁻¹ ≤ 1 + Real.log x := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp; linarith [Real.log_nonneg hx]
  · exact (sum_inv_Icc_one_le b hb).trans (by
      linarith [Real.log_le_log (Nat.cast_pos.mpr hb) hbx])

private lemma sum_tele_inv (a m : ℕ) (ha : 1 ≤ a) (ham : a ≤ m) :
    ∑ n ∈ Icc a m, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) = ((a - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹ := by
  induction m with
  | zero => omega
  | succ r ih =>
    by_cases h : a = r + 1
    · subst h; simp
    · rw [Finset.sum_Icc_succ_top ham, ih (by omega)]
      simp only [Nat.add_sub_cancel]; ring

lemma sum_inv_sq_Icc_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ n ∈ Icc a b, ((n : ℝ) ^ 2)⁻¹ ≤ ((a - 1 : ℕ) : ℝ)⁻¹ := by
  have hstep : ∑ n ∈ Icc a b, ((n : ℝ) ^ 2)⁻¹ ≤
      ∑ n ∈ Icc a b, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn2 : 2 ≤ n := le_trans ha (mem_Icc.mp hn).1
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hnm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
    rw [hnm, inv_sub_inv (by linarith) (by linarith), inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  refine hstep.trans ?_
  by_cases hab : a ≤ b
  · rw [sum_tele_inv a b (by omega) hab]
    linarith [inv_nonneg.mpr (Nat.cast_nonneg b : (0 : ℝ) ≤ (b : ℕ))]
  · rw [Icc_eq_empty hab, sum_empty]; positivity

lemma sum_inv_sq_Icc_le_two_div {a b : ℕ} (ha : 2 ≤ a) :
    ∑ n ∈ Icc a b, ((n : ℝ) ^ 2)⁻¹ ≤ 2 / (a : ℝ) := by
  refine (sum_inv_sq_Icc_le ha).trans ?_
  have hnm : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ a)
  have har : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  rw [hnm, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma sum_inv_mul_pred_Icc_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ n ∈ Icc a b, ((n : ℝ) * ((n : ℝ) - 1))⁻¹ ≤ ((a - 1 : ℕ) : ℝ)⁻¹ := by
  have hstep : ∑ n ∈ Icc a b, ((n : ℝ) * ((n : ℝ) - 1))⁻¹ =
      ∑ n ∈ Icc a b, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := le_trans ha (mem_Icc.mp hn).1
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hnm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
    rw [hnm, inv_sub_inv (by linarith) (by linarith)]
    ring
  rw [hstep]
  by_cases hab : a ≤ b
  · rw [sum_tele_inv a b (by omega) hab]
    linarith [inv_nonneg.mpr (Nat.cast_nonneg b : (0 : ℝ) ≤ (b : ℕ))]
  · rw [Icc_eq_empty hab, sum_empty]; positivity

lemma sum_inv_sq_Icc_one_le (b : ℕ) :
    ∑ n ∈ Icc 1 b, ((n : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have hsplit : Icc 1 b = insert 1 (Icc 2 b) := by
      ext n; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h2 := sum_inv_sq_Icc_le (a := 2) (b := b) le_rfl
    norm_num at h2 ⊢
    linarith

lemma sum_inv_rpow_four_thirds_le (b : ℕ) :
    ∑ n ∈ Icc 1 b, (n : ℝ) ^ (-(4 / 3 : ℝ)) ≤ 5 := by
  -- Use n^{-4/3} ≤ 4 * ((n-1)^{-1/3} - n^{-1/3}) for n ≥ 2
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have hsplit : Icc 1 b = insert 1 (Icc 2 b) := by
      ext n; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 : ((1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) = 1 := by simp
    rw [h1]
    suffices h2 : ∑ n ∈ Icc 2 b, (n : ℝ) ^ (-(4 / 3 : ℝ)) ≤ 4 by linarith
    have hstep : ∀ n ∈ Icc 2 b, (n : ℝ) ^ (-(4 / 3 : ℝ)) ≤
        4 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) - (n : ℝ) ^ (-(1 / 3 : ℝ))) := by
      intro n hn
      have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
      have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hnm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
      rw [hnm]
      let u : ℝ := (n : ℝ) ^ (-(1 / 3 : ℝ))
      let v : ℝ := ((n : ℝ) - 1) ^ (-(1 / 3 : ℝ))
      have hu : 0 < u := Real.rpow_pos_of_pos (by linarith) _
      have hv : 0 < v := Real.rpow_pos_of_pos (by linarith) _
      have hu3 : u ^ 3 = (n : ℝ)⁻¹ := by
        dsimp [u]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), show -(1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num,
          Real.rpow_neg_one]
      have hv3 : v ^ 3 = ((n : ℝ) - 1)⁻¹ := by
        dsimp [v]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), show -(1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num,
          Real.rpow_neg_one]
      have huv : u ≤ v := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      have hv_le : v ^ 3 ≤ 2 * u ^ 3 := by
        rw [hu3, hv3, inv_eq_one_div, inv_eq_one_div, mul_one_div,
          div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      have hfac : v ^ 3 - u ^ 3 = (v - u) * (v ^ 2 + v * u + u ^ 2) := by ring
      have hdiff3 : ((n : ℝ) * ((n : ℝ) - 1))⁻¹ = v ^ 3 - u ^ 3 := by
        rw [hv3, hu3, inv_sub_inv (by linarith) (by linarith)]; ring
      have hquad : v ^ 2 + v * u + u ^ 2 ≤ 3 * v ^ 2 := by nlinarith
      have hn43 : (n : ℝ) ^ (-(4 / 3 : ℝ)) = u ^ 4 := by
        dsimp [u]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        congr 1; norm_num
      have hdiff_nn : 0 ≤ v - u := by linarith
      have hu3_pos : 0 < u ^ 3 := pow_pos hu 3
      rw [hn43]
      by_cases hn3 : 3 ≤ n
      · have hnr3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        have hv3' : v ^ 3 ≤ (3 / 2 : ℝ) * u ^ 3 := by
          rw [hu3, hv3, inv_eq_one_div, inv_eq_one_div, mul_one_div,
            div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
        have hv_65 : v ≤ (6 / 5 : ℝ) * u := by
          by_contra hgt; push Not at hgt
          have h1 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
          have h2 : ((6 / 5 : ℝ) * u) ^ 3 = (216 / 125 : ℝ) * u ^ 3 := by ring
          nlinarith
        have hq : v ^ 2 + v * u + u ^ 2 ≤ 4 * u ^ 2 := by nlinarith
        have h1 : ((n : ℝ) * (n : ℝ))⁻¹ ≤ v ^ 3 - u ^ 3 := by
          rw [← hdiff3, inv_eq_one_div, inv_eq_one_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
          nlinarith
        have hu6 : u ^ 6 ≤ v ^ 3 - u ^ 3 := by
          calc u ^ 6 = (u ^ 3) ^ 2 := by ring
            _ = ((n : ℝ) * (n : ℝ))⁻¹ := by rw [hu3]; field_simp
            _ ≤ v ^ 3 - u ^ 3 := h1
        have hmul : u ^ 6 ≤ (v - u) * (4 * u ^ 2) := by
          calc u ^ 6 ≤ v ^ 3 - u ^ 3 := hu6
            _ = (v - u) * (v ^ 2 + v * u + u ^ 2) := hfac
            _ ≤ (v - u) * (4 * u ^ 2) := mul_le_mul_of_nonneg_left hq hdiff_nn
        have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu
        change u ^ 4 ≤ 4 * (v - u)
        nlinarith [show u ^ 6 = u ^ 4 * u ^ 2 by ring]
      · have hn_eq : n = 2 := by omega
        subst hn_eq
        have hv_eq : v = 1 := by
          dsimp [v]; norm_num
        have hu3' : u ^ 3 = 1 / 2 := by simpa using hu3
        have hu_le : u ≤ (4 / 5 : ℝ) := by
          by_contra hgt; push Not at hgt
          have h1 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 3 ≠ 0)
          rw [hu3'] at h1; norm_num at h1
        have hu4 : u ^ 4 ≤ (1 / 2 : ℝ) := by
          calc u ^ 4 = u ^ 3 * u := by ring
            _ ≤ (1 / 2) * (4 / 5) := by rw [hu3']; nlinarith
            _ ≤ 1 / 2 := by norm_num
        change u ^ 4 ≤ 4 * (v - u)
        linarith
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [← Finset.mul_sum]
    have htele : ∀ m, 2 ≤ m →
        ∑ n ∈ Icc 2 m, (((n - 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) - (n : ℝ) ^ (-(1 / 3 : ℝ))) =
          1 - (m : ℝ) ^ (-(1 / 3 : ℝ)) := by
      intro m
      induction m with
      | zero => omega
      | succ r ih =>
        intro hr
        by_cases h : r = 1
        · subst h; simp
        · rw [Finset.sum_Icc_succ_top hr, ih (by omega)]
          simp only [Nat.add_sub_cancel]; ring
    by_cases hb2 : 2 ≤ b
    · rw [htele b hb2]
      linarith [Real.rpow_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ (b : ℕ)) (-(1 / 3 : ℝ))]
    · rw [Icc_eq_empty hb2, sum_empty]; norm_num

private lemma sum_log_div_mul_pred_le (b : ℕ) :
    ∑ n ∈ Icc 2 b, Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 8 := by
  have hstep : ∀ n ∈ Icc 2 b,
      Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
        8 * ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (n : ℝ))⁻¹) := by
    intro n hn
    have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hnm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
    rw [hnm]
    have hs1 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hs0 : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
        (Real.log_le_sub_one_of_pos hs1).trans (by linarith)
      rw [Real.log_sqrt (by linarith)] at h1
      linarith
    have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by linarith)
    have hdiff : (Real.sqrt ((n : ℝ) - 1))⁻¹ - (Real.sqrt (n : ℝ))⁻¹ =
        1 / (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1))) := by
      have hsq : Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n : ℝ) - 1) ^ 2 = 1 := by
        rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
      field_simp [hs0.ne', hs1.ne', (show Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) ≠ 0 by linarith)]
      nlinarith
    rw [hdiff]
    have hden1 : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hden2 : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) ≤ 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by
      calc Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1))
          ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ)) := by
            gcongr
        _ = 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by rw [hsqn]; ring
    have hpos_d : 0 < Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) := by positivity
    calc Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))
        ≤ 2 * Real.sqrt (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
          div_le_div_of_nonneg_right hlog_le (by nlinarith)
      _ ≤ 4 / (Real.sqrt (n : ℝ) * (n : ℝ)) := by
          rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
          nlinarith
      _ ≤ 8 * (1 / (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)))) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hpos_d]
          nlinarith
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum]
  have htele : ∀ m, 2 ≤ m →
      ∑ n ∈ Icc 2 m, ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (n : ℝ))⁻¹) =
        1 - (Real.sqrt (m : ℝ))⁻¹ := by
    intro m
    induction m with
    | zero => omega
    | succ r ih =>
      intro hr
      by_cases h : r = 1
      · subst h; simp
      · rw [Finset.sum_Icc_succ_top hr, ih (by omega)]
        simp only [Nat.add_sub_cancel]; ring
  by_cases hb2 : 2 ≤ b
  · rw [htele b hb2]
    linarith [inv_nonneg.mpr (Real.sqrt_nonneg (b : ℝ))]
  · rw [Icc_eq_empty hb2, sum_empty]; norm_num

/-! ### 3. Prime intervals and Mertens' 1st, 2nd, and 3rd bounds -/

/-- Primes `p` satisfying `u < p ≤ v` (for real `u, v`). -/
noncomputable def primesIoc (u v : ℝ) : Finset ℕ :=
  (Nat.primesLE (Nat.floor v)).filter (fun p => u < (p : ℝ))

lemma mem_primesIoc {u v : ℝ} {p : ℕ} :
    p ∈ primesIoc u v ↔ Nat.Prime p ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v := by
  simp only [primesIoc, mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpv, hpr⟩, hup⟩
    have hv0 : 0 ≤ v := by
      by_contra hlt
      rw [Nat.floor_of_nonpos (not_le.mp hlt).le] at hpv
      exact absurd hpr.pos (by omega)
    exact ⟨hpr, hup, (Nat.le_floor_iff hv0).mp hpv⟩
  · rintro ⟨hpr, hup, hpv⟩
    exact ⟨⟨Nat.le_floor hpv, hpr⟩, hup⟩

lemma primesIoc_prime {u v : ℝ} {p : ℕ} (hp : p ∈ primesIoc u v) : Nat.Prime p :=
  (mem_primesIoc.mp hp).1

lemma primesIoc_eq_sdiff {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    primesIoc u v = Nat.primesLE (Nat.floor v) \ Nat.primesLE (Nat.floor u) := by
  ext p
  simp only [mem_primesIoc, mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨hpr, hup, hpv⟩
    refine ⟨⟨Nat.le_floor hpv, hpr⟩, fun ⟨hpu, _⟩ => ?_⟩
    exact not_le_of_gt hup ((Nat.le_floor_iff hu).mp hpu)
  · rintro ⟨⟨hpv, hpr⟩, hnu⟩
    refine ⟨hpr, ?_, (Nat.le_floor_iff (hu.trans huv)).mp hpv⟩
    by_contra hle
    exact hnu ⟨Nat.le_floor (not_lt.mp hle), hpr⟩

lemma primesLE_subset_mono {a b : ℕ} (hab : a ≤ b) : Nat.primesLE a ⊆ Nat.primesLE b := by
  intro p hp
  rcases Nat.mem_primesLE.mp hp with ⟨hpa, hpr⟩
  exact Nat.mem_primesLE.mpr ⟨hpa.trans hab, hpr⟩

lemma primesIoc_mono {u₁ v₁ u₂ v₂ : ℝ} (hu : u₂ ≤ u₁) (hv : v₁ ≤ v₂) :
    primesIoc u₁ v₁ ⊆ primesIoc u₂ v₂ := by
  intro p hp
  rcases mem_primesIoc.mp hp with ⟨hpr, h1, h2⟩
  exact mem_primesIoc.mpr ⟨hpr, hu.trans_lt h1, h2.trans hv⟩

lemma primesIoc_union {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    primesIoc u w = primesIoc u v ∪ primesIoc v w := by
  ext p; simp only [mem_primesIoc, mem_union]
  constructor
  · rintro ⟨hp, hup, hpw⟩
    by_cases hpv : (p : ℝ) ≤ v
    · exact Or.inl ⟨hp, hup, hpv⟩
    · exact Or.inr ⟨hp, not_le.mp hpv, hpw⟩
  · rintro (⟨hp, hup, hpv⟩ | ⟨hp, hvp, hpw⟩)
    · exact ⟨hp, hup, hpv.trans hvw⟩
    · exact ⟨hp, huv.trans_lt hvp, hpw⟩

lemma primesIoc_disjoint {u₁ v₁ u₂ v₂ : ℝ} (h : v₁ ≤ u₂) :
    Disjoint (primesIoc u₁ v₁) (primesIoc u₂ v₂) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  linarith [(mem_primesIoc.mp hp1).2.2, (mem_primesIoc.mp hp2).2.1]

/-- Mertens' first asymptotic via Legendre's formula:
`log n - 9 ≤ ∑_{p ≤ n} log p / p ≤ log n + log 4` for all `n ≥ 1`. -/
theorem mertens1_bounds (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 9 ≤ ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) ∧
    ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (n : ℝ) + Real.log 4 := by
  have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
  have hlog_fac : Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have hprod : n.factorial =
        ∏ p ∈ Nat.primesLE n, p ^ n.factorial.factorization p := by
      have hfac_eq := Nat.prod_factorization_pow_eq_self hfac_pos.ne'
      conv_lhs => rw [← hfac_eq]
      rw [Finsupp.prod]
      refine Finset.prod_subset (fun p hp => ?_) (fun p _ hnp' => ?_)
      · have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        refine Nat.mem_primesLE.mpr ⟨?_, hpr⟩
        by_contra hgt
        exact Finsupp.mem_support_iff.mp hp (Nat.factorization_factorial_eq_zero_of_lt (not_le.mp hgt))
      · rw [Finsupp.notMem_support_iff.mp hnp', pow_zero]
    conv_lhs => rw [hprod]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      rw [Nat.cast_pow]; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp hp).2.ne_zero)
  have hfac_upper : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    calc Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) :=
          Real.log_le_log (Nat.cast_pos.mpr hfac_pos) h1
      _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow _ _
  have hfac_lower : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    have h1 : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
      Real.pow_div_factorial_le_exp (n : ℝ) hnp.le n
    have h2 : Real.log ((n : ℝ) ^ n / (n.factorial : ℝ)) ≤ (n : ℝ) := by
      have := Real.log_le_log (div_pos (pow_pos hnp n) (Nat.cast_pos.mpr hfac_pos)) h1
      rwa [Real.log_exp] at this
    rw [Real.log_div (pow_pos hnp n).ne' (Nat.cast_pos.mpr hfac_pos).ne', Real.log_pow] at h2
    linarith
  constructor
  · have h1 : Real.log (n.factorial : ℝ) ≤
        (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
      rw [hlog_fac, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (Nat.mem_primesLE.mp hp).2
      have hvp : n.factorial.factorization p ≤ n / (p - 1) :=
        Nat.factorization_factorial_le_div_pred hpr n
      have hdiv : ((n / (p - 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
        have hnm : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hpr.one_le
        rw [← hnm]; exact Nat.cast_div_le
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      calc ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
          ≤ ((n / (p - 1) : ℕ) : ℝ) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hvp) hlogp
        _ ≤ ((n : ℝ) / ((p : ℝ) - 1)) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv hlogp
        _ = (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by ring
    have hdiff : ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) - 1) -
        ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) ≤ 8 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ p ∈ Nat.primesLE n, (Real.log (p : ℝ) / ((p : ℝ) - 1) - Real.log (p : ℝ) / (p : ℝ))
          = ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
            field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
        _ ≤ ∑ m ∈ Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun m hm _ => ?_)
            · rcases Nat.mem_primesLE.mp hp with ⟨hpn, hpr⟩
              exact mem_Icc.mpr ⟨hpr.two_le, hpn⟩
            · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
              exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
        _ ≤ 8 := sum_log_div_mul_pred_le n
    nlinarith
  · have h1 : ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        Real.log (n.factorial : ℝ) := by
      rw [hlog_fac]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (Nat.mem_primesLE.mp hp).2
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      refine mul_le_mul_of_nonneg_right ?_ hlogp
      exact_mod_cast show n / p ≤ n.factorial.factorization p by
        have hpn : p ≤ n := (Nat.mem_primesLE.mp hp).1
        rw [Nat.factorization_factorial hpr (Nat.lt_succ_self (Nat.log p n))]
        have h1m : 1 ∈ Ico 1 (Nat.log p n + 1) := by
          simp only [mem_Ico, le_rfl, true_and]
          have : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hpr.one_lt (by simpa using hpn)
          omega
        calc n / p = n / p ^ 1 := by simp
          _ ≤ ∑ i ∈ Ico 1 (Nat.log p n + 1), n / p ^ i :=
              Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1m
    have hfloor : (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) -
        ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) ≤
        ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (Nat.mem_primesLE.mp hp).2
      have hpp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      have hdm : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
        have := Nat.div_add_mod n p
        have hmod : n % p < p := Nat.mod_lt n hpr.pos
        rw [sub_le_iff_le_add, div_le_iff₀ hpp]
        have hEq : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) := by exact_mod_cast this.symm
        have hLt : ((n % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hmod
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hdm hlogp
      nlinarith [show (n : ℝ) / (p : ℝ) * Real.log (p : ℝ) = (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) by ring]
    have htheta : ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) ≤ Real.log 4 * (n : ℝ) := by
      have ht := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (Nat.cast_nonneg n)
      have heq : Chebyshev.theta (n : ℝ) = ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) := by
        simp only [Chebyshev.theta, Nat.floor_natCast]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p
        simp only [mem_filter, mem_Ioc, Nat.mem_primesLE]
        exact ⟨fun ⟨⟨_, hpn⟩, hpr⟩ => ⟨hpn, hpr⟩, fun ⟨hpn, hpr⟩ => ⟨⟨hpr.pos, hpn⟩, hpr⟩⟩
      linarith
    nlinarith

lemma mertens1_interval {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    ∑ p ∈ primesIoc u v, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (v / u) + 12 := by
  have hsub := primesLE_subset_mono (Nat.floor_mono huv)
  rw [primesIoc_eq_sdiff (by linarith) huv]
  have hsdiff : (∑ p ∈ Nat.primesLE (Nat.floor v) \ Nat.primesLE (Nat.floor u), Real.log (p : ℝ) / (p : ℝ)) +
      (∑ p ∈ Nat.primesLE (Nat.floor u), Real.log (p : ℝ) / (p : ℝ)) =
      ∑ p ∈ Nat.primesLE (Nat.floor v), Real.log (p : ℝ) / (p : ℝ) := Finset.sum_sdiff hsub
  have hfu : 1 ≤ Nat.floor u := Nat.le_floor (by norm_cast)
  have hfv : 1 ≤ Nat.floor v := hfu.trans (Nat.floor_mono huv)
  have hup := (mertens1_bounds (Nat.floor v) hfv).2
  have hlo := (mertens1_bounds (Nat.floor u) hfu).1
  have hlv : Real.log (Nat.floor v : ℝ) ≤ Real.log v :=
    Real.log_le_log (Nat.cast_pos.mpr hfv) (Nat.floor_le (by linarith))
  have hlu : Real.log u - Real.log 2 ≤ Real.log (Nat.floor u : ℝ) := by
    have hlt := Nat.lt_floor_add_one u
    have hfur : (1 : ℝ) ≤ (Nat.floor u : ℝ) := by exact_mod_cast hfu
    have : u ≤ 2 * (Nat.floor u : ℝ) := by linarith
    have := Real.log_le_log (by linarith) this
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [Real.log_div (by linarith) (by linarith)]
  linarith [log_two_le_one]

lemma mertens1_interval_lower {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    Real.log (v / u) - 12 ≤ ∑ p ∈ primesIoc u v, Real.log (p : ℝ) / (p : ℝ) := by
  have hsub := primesLE_subset_mono (Nat.floor_mono huv)
  rw [primesIoc_eq_sdiff (by linarith) huv]
  have hsdiff : (∑ p ∈ Nat.primesLE (Nat.floor v) \ Nat.primesLE (Nat.floor u), Real.log (p : ℝ) / (p : ℝ)) +
      (∑ p ∈ Nat.primesLE (Nat.floor u), Real.log (p : ℝ) / (p : ℝ)) =
      ∑ p ∈ Nat.primesLE (Nat.floor v), Real.log (p : ℝ) / (p : ℝ) := Finset.sum_sdiff hsub
  have hfu : 1 ≤ Nat.floor u := Nat.le_floor (by norm_cast)
  have hfv : 1 ≤ Nat.floor v := hfu.trans (Nat.floor_mono huv)
  have hlo := (mertens1_bounds (Nat.floor v) hfv).1
  have hup := (mertens1_bounds (Nat.floor u) hfu).2
  have hlu : Real.log (Nat.floor u : ℝ) ≤ Real.log u :=
    Real.log_le_log (Nat.cast_pos.mpr hfu) (Nat.floor_le (by linarith))
  have hlv : Real.log v - Real.log 2 ≤ Real.log (Nat.floor v : ℝ) := by
    have hlt := Nat.lt_floor_add_one v
    have hfvr : (1 : ℝ) ≤ (Nat.floor v : ℝ) := by exact_mod_cast hfv
    have : v ≤ 2 * (Nat.floor v : ℝ) := by linarith
    have := Real.log_le_log (by linarith) this
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [Real.log_div (by linarith) (by linarith)]
  linarith [log_two_le_one]

/-- Sharp-enough Mertens bound on `(v, v^2]` for `v ≥ exp 24`:
`1/4 ≤ ∑_{v < p ≤ v^2} 1/p ≤ 2` and `1/4 ≤ ∑_{v < p ≤ v^2} 1/(p-1) ≤ 4`. -/
lemma sum_inv_primes_Ioc_sq_bounds {v : ℝ} (hv : Real.exp 24 ≤ v) :
    (1 : ℝ) / 4 ≤ ∑ p ∈ primesIoc v (v ^ 2), ((p : ℝ) - 1)⁻¹ ∧
    ∑ p ∈ primesIoc v (v ^ 2), ((p : ℝ) - 1)⁻¹ ≤ 4 := by
  have hv_gt1 : 1 < v := lt_of_lt_of_le (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)) hv
  have hlv : 24 ≤ Real.log v := by
    have := Real.log_le_log (Real.exp_pos 24) hv
    rwa [Real.log_exp] at this
  have hvv : v ≤ v ^ 2 := by nlinarith
  have hm_lo := mertens1_interval_lower hv_gt1.le hvv
  have hm_hi := mertens1_interval hv_gt1.le hvv
  have hdiv : Real.log (v ^ 2 / v) = Real.log v := by
    rw [show v ^ 2 / v = v by field_simp [show v ≠ 0 by linarith]]
  rw [hdiv] at hm_lo hm_hi
  have hsum_lo : Real.log v - 12 ≤ (2 * Real.log v) * ∑ p ∈ primesIoc v (v ^ 2), (p : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine hm_lo.trans (Finset.sum_le_sum fun p hp => ?_)
    rcases mem_primesIoc.mp hp with ⟨hpr, _, hpv⟩
    have hpp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hlp : Real.log (p : ℝ) ≤ 2 * Real.log v := by
      calc Real.log (p : ℝ) ≤ Real.log (v ^ 2) := Real.log_le_log hpp hpv
        _ = 2 * Real.log v := by rw [Real.log_pow]; norm_num
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hlp (inv_nonneg.mpr hpp.le)
  have hsum_hi : Real.log v * ∑ p ∈ primesIoc v (v ^ 2), (p : ℝ)⁻¹ ≤ Real.log v + 12 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun p hp => ?_).trans hm_hi
    rcases mem_primesIoc.mp hp with ⟨hpr, hvp, _⟩
    have hpp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hlp : Real.log v ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith) hvp.le
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hlp (inv_nonneg.mpr hpp.le)
  have hge : (1 : ℝ) / 4 ≤ ∑ p ∈ primesIoc v (v ^ 2), (p : ℝ)⁻¹ := by nlinarith
  have hle : ∑ p ∈ primesIoc v (v ^ 2), (p : ℝ)⁻¹ ≤ 2 := by nlinarith
  constructor
  · refine hge.trans (Finset.sum_le_sum fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (primesIoc_prime hp).two_le
    exact inv_anti₀ (by linarith) (by linarith)
  · calc ∑ p ∈ primesIoc v (v ^ 2), ((p : ℝ) - 1)⁻¹
        ≤ ∑ p ∈ primesIoc v (v ^ 2), 2 * (p : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (primesIoc_prime hp).two_le
          rw [mul_comm, ← div_eq_inv_mul, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
      _ = 2 * ∑ p ∈ primesIoc v (v ^ 2), (p : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 := by linarith

lemma eulerProd_pos (N : ℕ) : 0 < eulerProd N := by
  unfold eulerProd
  refine Finset.prod_pos fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  exact inv_pos.mpr (by linarith)

noncomputable def cMert3 : ℝ := Real.exp (6 * Real.log 4)

lemma cMert3_pos : 0 < cMert3 := Real.exp_pos _
lemma cMert3_ge_one : 1 ≤ cMert3 := by
  refine Real.one_le_exp ?_
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith [half_le_log_two]

lemma eulerProd_floor_bounds {x : ℝ} (hx : 2 ≤ x) :
    Real.log x ≤ eulerProd (Nat.floor x) ∧ eulerProd (Nat.floor x) ≤ 3 * cMert3 * Real.log x := by
  have hf : 2 ≤ Nat.floor x := Nat.le_floor (by norm_cast)
  have hb := eulerProd_bounds (Nat.floor x) hf
  constructor
  · have hlt : x ≤ ((Nat.floor x + 1 : ℕ) : ℝ) := by
      push_cast; exact (Nat.lt_floor_add_one x).le
    exact (Real.log_le_log (by linarith) hlt).trans hb.1
  · have hlf : Real.log (Nat.floor x : ℝ) ≤ Real.log x :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.floor_le (by linarith))
    have hlogx : (1 : ℝ) / 2 ≤ Real.log x :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) hx)
    have hc : 0 < cMert3 := cMert3_pos
    have hb2 : eulerProd (Nat.floor x) ≤ cMert3 * (1 + Real.log (Nat.floor x : ℝ)) := hb.2
    nlinarith

lemma prod_one_sub_inv_Ioc_eq {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ∏ p ∈ primesIoc u v, (1 - (p : ℝ)⁻¹) = eulerProd (Nat.floor u) / eulerProd (Nat.floor v) := by
  rw [primesIoc_eq_sdiff hu huv]
  have hsub := primesLE_subset_mono (Nat.floor_mono huv)
  have hsdiff : (∏ p ∈ Nat.primesLE (Nat.floor v) \ Nat.primesLE (Nat.floor u), (1 - (p : ℝ)⁻¹)⁻¹) *
      eulerProd (Nat.floor u) = eulerProd (Nat.floor v) :=
    Finset.prod_sdiff hsub
  have hinv : (∏ p ∈ Nat.primesLE (Nat.floor v) \ Nat.primesLE (Nat.floor u), (1 - (p : ℝ)⁻¹)) =
      (∏ p ∈ Nat.primesLE (Nat.floor v) \ Nat.primesLE (Nat.floor u), (1 - (p : ℝ)⁻¹)⁻¹)⁻¹ := by
    rw [← Finset.prod_inv_distrib (f := fun p : ℕ => (1 - (p : ℝ)⁻¹)⁻¹)]
    refine Finset.prod_congr rfl fun p _ => (inv_inv (1 - (p : ℝ)⁻¹)).symm
  rw [hinv, eq_div_iff (eulerProd_pos _).ne']
  rw [← hsdiff]
  have hne : (∏ p ∈ Nat.primesLE (Nat.floor v) \ Nat.primesLE (Nat.floor u), (1 - (p : ℝ)⁻¹)⁻¹) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hsdiff; exact (eulerProd_pos _).ne' hsdiff.symm
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Mertens' third product bounds on `primesIoc u v` for real `2 ≤ u ≤ v`. -/
lemma prod_one_sub_inv_Ioc_bounds {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    (1 / (3 * cMert3)) * (Real.log u / Real.log v) ≤ ∏ p ∈ primesIoc u v, (1 - (p : ℝ)⁻¹) ∧
    ∏ p ∈ primesIoc u v, (1 - (p : ℝ)⁻¹) ≤ (3 * cMert3) * (Real.log u / Real.log v) := by
  rw [prod_one_sub_inv_Ioc_eq (by linarith) huv]
  have hbu := eulerProd_floor_bounds hu
  have hbv := eulerProd_floor_bounds (hu.trans huv)
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlv : 0 < Real.log v := Real.log_pos (by linarith)
  have heu : 0 < eulerProd (Nat.floor u) := eulerProd_pos _
  have hev : 0 < eulerProd (Nat.floor v) := eulerProd_pos _
  have hc : 0 < cMert3 := cMert3_pos
  constructor
  · rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) hev]
    nlinarith
  · rw [mul_div_assoc', div_le_div_iff₀ hev hlv]
    nlinarith

/-- Mertens' second bounds on `primesIoc u v` for real `2 ≤ u ≤ v`. -/
noncomputable def cMert2 : ℝ := Real.log (3 * cMert3) + 2

lemma cMert2_pos : 0 < cMert2 := by
  unfold cMert2
  linarith [Real.log_nonneg (show 1 ≤ 3 * cMert3 by linarith [cMert3_ge_one])]

lemma sum_inv_primes_Ioc_bounds {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    Real.log (Real.log v / Real.log u) - cMert2 ≤ ∑ p ∈ primesIoc u v, (p : ℝ)⁻¹ ∧
    ∑ p ∈ primesIoc u v, (p : ℝ)⁻¹ ≤ Real.log (Real.log v / Real.log u) + cMert2 := by
  have hsub := primesLE_subset_mono (Nat.floor_mono huv)
  rw [primesIoc_eq_sdiff (by linarith) huv]
  have hsdiff := Finset.sum_sdiff hsub (f := fun p : ℕ => (p : ℝ)⁻¹)
  have hcv := sum_inv_primes_le_log_eulerProd_and_upper (Nat.floor v)
  have hcu := sum_inv_primes_le_log_eulerProd_and_upper (Nat.floor u)
  have hbu := eulerProd_floor_bounds hu
  have hbv := eulerProd_floor_bounds (hu.trans huv)
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlv : 0 < Real.log v := Real.log_pos (by linarith)
  have hc : 0 < 3 * cMert3 := by linarith [cMert3_pos]
  have hluv : Real.log (eulerProd (Nat.floor v)) ≤ Real.log (3 * cMert3) + Real.log (Real.log v) := by
    rw [← Real.log_mul hc.ne' hlv.ne']
    exact Real.log_le_log (eulerProd_pos _) hbv.2
  have hllv : Real.log (Real.log v) ≤ Real.log (eulerProd (Nat.floor v)) :=
    Real.log_le_log hlv hbv.1
  have hluu : Real.log (eulerProd (Nat.floor u)) ≤ Real.log (3 * cMert3) + Real.log (Real.log u) := by
    rw [← Real.log_mul hc.ne' hlu.ne']
    exact Real.log_le_log (eulerProd_pos _) hbu.2
  have hllu : Real.log (Real.log u) ≤ Real.log (eulerProd (Nat.floor u)) :=
    Real.log_le_log hlu hbu.1
  rw [Real.log_div hlv.ne' hlu.ne']
  unfold cMert2
  constructor <;> linarith

lemma sum_inv_pred_sub_inv_le {u v : ℝ} (hu : 2 ≤ u) (_huv : u ≤ v) :
    0 ≤ ∑ p ∈ primesIoc u v, ((p : ℝ) - 1)⁻¹ - ∑ p ∈ primesIoc u v, (p : ℝ)⁻¹ ∧
    ∑ p ∈ primesIoc u v, ((p : ℝ) - 1)⁻¹ - ∑ p ∈ primesIoc u v, (p : ℝ)⁻¹ ≤
      ((Nat.floor u : ℝ) - 1)⁻¹ := by
  have hfu : 2 ≤ Nat.floor u := Nat.le_floor (by norm_cast)
  rw [← Finset.sum_sub_distrib]
  have heq : ∑ p ∈ primesIoc u v, (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹) =
      ∑ p ∈ primesIoc u v, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (primesIoc_prime hp).two_le
    rw [inv_sub_inv (by linarith) (by linarith)]; ring
  rw [heq]
  constructor
  · refine Finset.sum_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (primesIoc_prime hp).two_le
    exact inv_nonneg.mpr (by nlinarith)
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (s := primesIoc u v)
      (t := Icc (Nat.floor u) (Nat.floor v)) (fun p hp => ?_) (fun n hn _ => ?_)).trans ?_
    · rcases mem_primesIoc.mp hp with ⟨_, hup, hpv⟩
      exact mem_Icc.mpr ⟨(Nat.floor_le_floor hup.le).trans (by simp), Nat.le_floor hpv⟩
    · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hfu.trans (mem_Icc.mp hn).1)
      exact inv_nonneg.mpr (by nlinarith)
    · have h := sum_inv_mul_pred_Icc_le (a := Nat.floor u) (b := Nat.floor v) hfu
      have hnm : ((Nat.floor u - 1 : ℕ) : ℝ) = (Nat.floor u : ℝ) - 1 := by
        exact_mod_cast Nat.cast_sub (by omega : 1 ≤ Nat.floor u)
      rwa [hnm] at h

/-- Stronger Mertens' second bound for `1/(p-1)` on `(u, u^2]`: equals `log 2` up to `O(1)`.
Also: `prod_one_sub_inv_inv_le_of_card` bounds skipped primes by cardinality. -/
lemma prod_one_sub_inv_inv_le_of_card (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {k : ℕ} (hk : S.card ≤ k) :
    ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ ≤ 3 * Real.exp 1 * cMert3 * (1 + Real.log ((k + 2 : ℕ) : ℝ)) := by
  let S₁ := S.filter (fun p => p ≤ k + 2)
  let S₂ := S.filter (fun p => ¬ p ≤ k + 2)
  have hsplit : ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ =
      (∏ p ∈ S₁, (1 - (p : ℝ)⁻¹)⁻¹) * (∏ p ∈ S₂, (1 - (p : ℝ)⁻¹)⁻¹) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ k + 2) _).symm
  rw [hsplit]
  have hge1 : ∀ p, Nat.Prime p → 1 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact (one_le_inv₀ (by linarith)).mpr (by linarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)])
  have h1 : ∏ p ∈ S₁, (1 - (p : ℝ)⁻¹)⁻¹ ≤ 3 * cMert3 * (1 + Real.log ((k + 2 : ℕ) : ℝ)) := by
    have hsub : S₁ ⊆ Nat.primesLE (k + 2) := fun p hp =>
      Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2, hS p (mem_filter.mp hp).1⟩
    calc ∏ p ∈ S₁, (1 - (p : ℝ)⁻¹)⁻¹
        ≤ eulerProd (k + 2) := prod_le_prod_subset_real hsub
            (fun p hp => hge1 p (Nat.mem_primesLE.mp hp).2)
      _ ≤ cMert3 * (1 + Real.log ((k + 2 : ℕ) : ℝ)) :=
          (eulerProd_bounds (k + 2) (by omega)).2
      _ ≤ 3 * cMert3 * (1 + Real.log ((k + 2 : ℕ) : ℝ)) := by
          have : 0 ≤ 1 + Real.log ((k + 2 : ℕ) : ℝ) := by
            linarith [Real.log_nonneg (show (1 : ℝ) ≤ (k + 2 : ℕ) by exact_mod_cast (by omega : 1 ≤ k + 2))]
          nlinarith [cMert3_pos]
  have h2 : ∏ p ∈ S₂, (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp 1 := by
    have hcard : S₂.card ≤ k := (Finset.card_filter_le _ _).trans hk
    calc ∏ p ∈ S₂, (1 - (p : ℝ)⁻¹)⁻¹
        ≤ ∏ _p ∈ S₂, Real.exp ((k + 1 : ℝ)⁻¹) := by
          refine prod_le_prod_real (fun p hp => by linarith [hge1 p (hS p (mem_filter.mp hp).1)]) fun p hp => ?_
          have hpgt : k + 3 ≤ p := by have := (mem_filter.mp hp).2; omega
          have hpr : (k : ℝ) + 3 ≤ (p : ℝ) := by exact_mod_cast hpgt
          have h1e : (1 - (p : ℝ)⁻¹)⁻¹ = 1 + ((p : ℝ) - 1)⁻¹ := by
            field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
          rw [h1e]
          refine (add_le_add_right (inv_anti₀ (by positivity) (by linarith : ((k : ℝ) + 1) ≤ (p : ℝ) - 1)) 1).trans ?_
          linarith [Real.add_one_le_exp ((k + 1 : ℝ)⁻¹)]
      _ = Real.exp ((S₂.card : ℝ) * ((k + 1 : ℝ)⁻¹)) := by
          rw [Finset.prod_const, ← Real.exp_natCast_mul]
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.mpr ?_
          rw [mul_inv_le_iff₀ (by positivity), one_mul]
          have : (S₂.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard
          linarith
  have h1nn : 0 ≤ ∏ p ∈ S₁, (1 - (p : ℝ)⁻¹)⁻¹ :=
    Finset.prod_nonneg fun p hp => by linarith [hge1 p (hS p (mem_filter.mp hp).1)]
  have h2nn : 0 ≤ ∏ p ∈ S₂, (1 - (p : ℝ)⁻¹)⁻¹ :=
    Finset.prod_nonneg fun p hp => by linarith [hge1 p (hS p (mem_filter.mp hp).1)]
  calc (∏ p ∈ S₁, (1 - (p : ℝ)⁻¹)⁻¹) * (∏ p ∈ S₂, (1 - (p : ℝ)⁻¹)⁻¹)
      ≤ (3 * cMert3 * (1 + Real.log ((k + 2 : ℕ) : ℝ))) * Real.exp 1 :=
        mul_le_mul h1 h2 h2nn (by
          have : 0 ≤ 1 + Real.log ((k + 2 : ℕ) : ℝ) := by
            linarith [Real.log_nonneg (show (1 : ℝ) ≤ (k + 2 : ℕ) by exact_mod_cast (by omega : 1 ≤ k + 2))]
          nlinarith [cMert3_pos])
    _ = 3 * Real.exp 1 * cMert3 * (1 + Real.log ((k + 2 : ℕ) : ℝ)) := by ring

lemma sum_inv_powerset_eq_prod (P : Finset ℕ) (f : ℕ → ℝ) :
    ∑ S ∈ P.powerset, ∏ p ∈ S, f p = ∏ p ∈ P, (1 + f p) := by
  rw [Finset.prod_one_add]

lemma sum_inv_powerset_primesIoc_le {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    ∑ S ∈ (primesIoc u v).powerset, (∏ p ∈ S, (p : ℝ))⁻¹ ≤
      3 * cMert3 * (Real.log v / Real.log u) := by
  have heq : ∑ S ∈ (primesIoc u v).powerset, (∏ p ∈ S, (p : ℝ))⁻¹ =
      ∏ p ∈ primesIoc u v, (1 + (p : ℝ)⁻¹) := by
    rw [← sum_inv_powerset_eq_prod]
    exact Finset.sum_congr rfl fun S _ => (Finset.prod_inv_distrib _).symm
  rw [heq]
  have hle : ∏ p ∈ primesIoc u v, (1 + (p : ℝ)⁻¹) ≤
      (∏ p ∈ primesIoc u v, (1 - (p : ℝ)⁻¹))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine prod_le_prod_real (fun _ _ => by positivity) fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (primesIoc_prime hp).two_le
    have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    rw [inv_eq_one_div (1 - (p : ℝ)⁻¹), le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (p : ℝ)⁻¹]
  exact hle.trans (by
    have hb := (prod_one_sub_inv_Ioc_bounds hu huv).1
    have hlu : 0 < Real.log u := Real.log_pos (by linarith)
    have hlv : 0 < Real.log v := Real.log_pos (by linarith)
    have hc : 0 < cMert3 := cMert3_pos
    have hinv := inv_anti₀ (by positivity) hb
    simpa [mul_inv, inv_div, mul_comm] using hinv)

/-! ### 4. Arithmetic progressions, squarefree bijections, and CRT -/

lemma abs_card_ap_Ico_sub_le_one (a r : ℤ) (H L : ℕ) (hL : 0 < L) :
    |(((Finset.Ico a (a + (H : ℤ))).filter (fun n => n ≡ r [ZMOD (L : ℤ)])).card : ℝ) -
      (H : ℝ) / (L : ℝ)| ≤ 1 := by
  have hbij : ((Finset.Ico a (a + (H : ℤ))).filter (fun n => n ≡ r [ZMOD (L : ℤ)])).card =
      ((Finset.Ico (a - r) ((a - r) + (H : ℤ))).filter (fun m => (L : ℤ) ∣ m)).card := by
    refine Finset.card_bij (fun n _ => n - r) ?_ ?_ ?_
    · intro n hn
      simp only [mem_filter, mem_Ico] at hn ⊢
      refine ⟨⟨by omega, by omega⟩, Int.modEq_iff_dvd.mp hn.2.symm⟩
    · intro n₁ _ n₂ _ h; omega
    · intro m hm
      simp only [mem_filter, mem_Ico] at hm
      refine ⟨m + r, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      exact (Int.modEq_iff_dvd.mpr (by simpa using hm.2)).symm
  rw [hbij]
  exact abs_card_multiples_Ico_sub_le_one (a - r) H L hL

lemma card_ap_Ico_le (a r : ℤ) (H L : ℕ) (hL : 0 < L) :
    (((Finset.Ico a (a + (H : ℤ))).filter (fun n => n ≡ r [ZMOD (L : ℤ)])).card : ℝ) ≤
      (H : ℝ) / (L : ℝ) + 1 := by
  linarith [(abs_le.mp (abs_card_ap_Ico_sub_le_one a r H L hL)).2]

lemma card_ap_Ico_nat_le (a H L : ℕ) (r : ℤ) (hL : 0 < L) :
    (((Finset.Ico a (a + H)).filter (fun n : ℕ => (n : ℤ) ≡ r [ZMOD (L : ℤ)])).card : ℝ) ≤
      (H : ℝ) / (L : ℝ) + 1 := by
  have hbij : ((Finset.Ico a (a + H)).filter (fun n : ℕ => (n : ℤ) ≡ r [ZMOD (L : ℤ)])).card =
      ((Finset.Ico (a : ℤ) ((a : ℤ) + (H : ℤ))).filter (fun n => n ≡ r [ZMOD (L : ℤ)])).card := by
    refine Finset.card_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_
    · intro n hn
      simp only [mem_filter, mem_Ico] at hn ⊢
      exact ⟨⟨by omega, by omega⟩, hn.2⟩
    · intro n₁ _ n₂ _ h; omega
    · intro m hm
      simp only [mem_filter, mem_Ico] at hm
      refine ⟨m.toNat, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      rw [Int.toNat_of_nonneg (by omega)]; exact hm.2
  rw [hbij]
  exact card_ap_Ico_le (a : ℤ) r H L hL

/-- Product of a finite set of primes is positive, squarefree, and recovers the set via `primeFactors`. -/
lemma prod_primes_pos (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    0 < ∏ p ∈ S, p :=
  Finset.prod_pos fun p hp => (hS p hp).pos

lemma primeFactors_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.primeFactors_mul (hS a (mem_insert_self _ _)).ne_zero
      (prod_primes_pos s (fun p hp => hS p (mem_insert_of_mem hp))).ne',
      (hS a (mem_insert_self _ _)).primeFactors, ih (fun p hp => hS p (mem_insert_of_mem hp)),
      Finset.singleton_union]

lemma prime_dvd_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {p : ℕ} (hp : Nat.Prime p) :
    p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  constructor
  · intro hd
    have hmem : p ∈ (∏ q ∈ S, q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hd, (prod_primes_pos S hS).ne'⟩
    rwa [primeFactors_prod_primes S hS] at hmem
  · intro hmem
    exact Finset.dvd_prod_of_mem id hmem

lemma coprime_prod_primes_iff {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {m : ℕ} :
    Nat.Coprime m (∏ p ∈ S, p) ↔ ∀ p ∈ S, ¬ p ∣ m := by
  rw [Nat.coprime_prod_right_iff]
  refine ⟨fun h p hp => (hS p hp).coprime_iff_not_dvd.mp (h p hp).symm,
    fun h p hp => ((hS p hp).coprime_iff_not_dvd.mpr (h p hp)).symm⟩

lemma coprime_prod_primes_of_disjoint {S T : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hT : ∀ p ∈ T, Nat.Prime p) (hd : Disjoint S T) :
    Nat.Coprime (∏ p ∈ S, p) (∏ p ∈ T, p) := by
  rw [coprime_prod_primes_iff hT]
  intro p hp hdvd
  have hmem : p ∈ S := (primeFactors_prod_primes S hS) ▸
    Nat.mem_primeFactors.mpr ⟨hT p hp, hdvd, (prod_primes_pos S hS).ne'⟩
  exact Finset.disjoint_left.mp hd hmem hp

lemma prod_primeFactors_eq_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d :=
  Nat.prod_primeFactors_of_squarefree hd

lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.squarefree_mul]
    · exact ⟨(hS a (mem_insert_self _ _)).squarefree, ih (fun p hp => hS p (mem_insert_of_mem hp))⟩
    · rw [coprime_prod_primes_iff (fun p hp => hS p (mem_insert_of_mem hp))]
      intro p hp hpa
      have := (Nat.prime_dvd_prime_iff_eq (hS p (mem_insert_of_mem hp))
        (hS a (mem_insert_self _ _))).mp hpa
      exact ha (this ▸ hp)

lemma int_modEq_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {x y : ℤ} :
    x ≡ y [ZMOD ((∏ p ∈ S, p : ℕ) : ℤ)] ↔ ∀ p ∈ S, x ≡ y [ZMOD (p : ℤ)] := by
  simp only [Int.modEq_iff_dvd]
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (mem_insert_of_mem hp)
    have hcop : IsCoprime (a : ℤ) ((∏ p ∈ s, p : ℕ) : ℤ) := by
      refine Nat.isCoprime_iff_coprime.mpr ?_
      rw [coprime_prod_primes_iff hs]
      intro p hp hpa
      exact ha ((Nat.prime_dvd_prime_iff_eq (hs p hp) (hS a (mem_insert_self _ _))).mp hpa ▸ hp)
    rw [Finset.prod_insert ha, Nat.cast_mul]
    constructor
    · intro hd; simp only [mem_insert, forall_eq_or_imp]; exact ⟨(dvd_mul_right _ _).trans hd, fun p hp => (ih hs).mp ((dvd_mul_left _ _).trans hd) p hp⟩
    · intro hall; simp only [mem_insert, forall_eq_or_imp] at hall; exact hcop.mul_dvd hall.1 ((ih hs).mpr hall.2)

/-- Chinese Remainder Theorem for a finite set of primes (in `ℤ`). -/
lemma exists_int_modEq_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (r : ℕ → ℤ) :
    ∃ x : ℤ, ∀ p ∈ S, x ≡ r p [ZMOD (p : ℤ)] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (mem_insert_of_mem hp)
    rcases ih hs with ⟨x₀, hx₀⟩
    let M : ℕ := ∏ p ∈ s, p
    have hcop : Nat.Coprime a M := by
      rw [coprime_prod_primes_iff hs]
      intro p hp hpa
      exact ha ((Nat.prime_dvd_prime_iff_eq (hs p hp) (hS a (mem_insert_self _ _))).mp hpa ▸ hp)
    let r' : ℕ := (r a).toNat -- Wait: r a could be negative, shift via emod
    have ha_pos : 0 < a := (hS a (mem_insert_self _ _)).pos
    have hM_pos : 0 < M := prod_primes_pos s hs
    have hbez := Nat.gcd_eq_gcd_ab a M
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    -- x = x₀ + (r a - x₀) * M * gcdB a M
    refine ⟨x₀ + (r a - x₀) * (M : ℤ) * Nat.gcdB a M, fun p hp => ?_⟩
    rcases mem_insert.mp hp with rfl | hps
    · rw [Int.modEq_iff_dvd]
      refine ⟨(r p - x₀) * Nat.gcdA p M, ?_⟩
      linear_combination (r p - x₀) * hbez
    · have h1 : x₀ + (r a - x₀) * (M : ℤ) * Nat.gcdB a M ≡ x₀ [ZMOD (M : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-(r a - x₀) * Nat.gcdB a M, by ring⟩
      have h2 := (int_modEq_prod_primes hs).mp h1 p hps
      exact h2.trans (hx₀ p hps)

/-- Chinese Remainder Theorem for two coprime positive moduli in `ℤ`. -/
lemma exists_int_modEq_pair {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) (r₁ r₂ : ℤ) :
    ∃ x : ℤ, x ≡ r₁ [ZMOD (m₁ : ℤ)] ∧ x ≡ r₂ [ZMOD (m₂ : ℤ)] := by
  have hbez := Nat.gcd_eq_gcd_ab m₁ m₂
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  refine ⟨r₂ + (r₁ - r₂) * (m₂ : ℤ) * Nat.gcdB m₁ m₂, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]; refine ⟨(r₁ - r₂) * Nat.gcdA m₁ m₂, by linear_combination (r₁ - r₂) * hbez⟩
  · rw [Int.modEq_iff_dvd]; exact ⟨-(r₁ - r₂) * Nat.gcdB m₁ m₂, by ring⟩

/-- Modular inverse in `ℤ` for coprime `a, m : ℕ` (`m ≥ 1`): returns `u ∈ Ico 0 m` with `a * u ≡ 1 [ZMOD m]`. -/
lemma exists_mod_inv {a m : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime a m) :
    ∃ u : ℕ, u < m ∧ (a : ℤ) * (u : ℤ) ≡ 1 [ZMOD (m : ℤ)] := by
  have hbez := Nat.gcd_eq_gcd_ab a m
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  let u_int := Nat.gcdA a m % (m : ℤ)
  have hm_z : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  have hu0 : 0 ≤ u_int := Int.emod_nonneg _ hm_z.ne'
  have hum : u_int < (m : ℤ) := Int.emod_lt_of_pos _ hm_z
  refine ⟨u_int.toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hu0]
  have h1 : u_int ≡ Nat.gcdA a m [ZMOD (m : ℤ)] := Int.mod_modEq _ _
  have h2 : (a : ℤ) * u_int ≡ (a : ℤ) * Nat.gcdA a m [ZMOD (m : ℤ)] := h1.mul_left _
  refine h2.trans ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨Nat.gcdB a m, by linarith⟩

/-- Harmonic sum on an arithmetic progression `h ∈ [p, p*N]` hitting a single class mod `p`. -/
lemma sum_inv_ap_Icc_le {p a b : ℕ} (hp : 2 ≤ p) (hpa : p ≤ a) (r : ℤ) :
    ∑ h ∈ (Icc a b).filter (fun h : ℕ => (h : ℤ) ≡ r [ZMOD (p : ℤ)]), (h : ℝ)⁻¹ ≤
      (2 / (p : ℝ)) * (1 + Real.log (((b / p + 1 : ℕ) : ℝ))) := by
  have hpp : 0 < p := by omega
  have hpr : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp
  -- Map h ↦ h / p; injective because h % p is fixed!
  let S := (Icc a b).filter (fun h : ℕ => (h : ℤ) ≡ r [ZMOD (p : ℤ)])
  have hinj : Set.InjOn (fun h => h / p) (S : Set ℕ) := by
    intro h₁ hh₁ h₂ hh₂ hq
    have hm1 : (h₁ : ℤ) % (p : ℤ) = r % (p : ℤ) := (mem_filter.mp hh₁).2
    have hm2 : (h₂ : ℤ) % (p : ℤ) = r % (p : ℤ) := (mem_filter.mp hh₂).2
    have h1' : (h₁ : ℤ) % (p : ℤ) = (h₂ : ℤ) % (p : ℤ) := hm1.trans hm2.symm
    have hmod : h₁ % p = h₂ % p := by
      rw [← Int.natCast_emod, ← Int.natCast_emod] at h1'
      exact Int.ofNat.inj h1'
    have hq' : h₁ / p = h₂ / p := hq
    rw [← Nat.div_add_mod h₁ p, ← Nat.div_add_mod h₂ p, hq', hmod]
  calc ∑ h ∈ S, (h : ℝ)⁻¹
      ≤ ∑ h ∈ S, (p : ℝ)⁻¹ * ((h / p : ℕ) : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun h hh => ?_
        have ha : p ≤ h := hpa.trans (mem_Icc.mp (mem_filter.mp hh).1).1
        have hq : 1 ≤ h / p := Nat.div_pos ha hpp
        have hmul : (p : ℝ) * ((h / p : ℕ) : ℝ) ≤ (h : ℝ) := by
          exact_mod_cast Nat.mul_div_le h p
        rw [← mul_inv]
        exact inv_anti₀ (mul_pos hpr (Nat.cast_pos.mpr hq)) hmul
    _ = (p : ℝ)⁻¹ * ∑ h ∈ S, ((h / p : ℕ) : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ = (p : ℝ)⁻¹ * ∑ q ∈ S.image (fun h => h / p), (q : ℝ)⁻¹ := by
        rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    _ ≤ (p : ℝ)⁻¹ * ∑ q ∈ Icc 1 (b / p + 1), (q : ℝ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_)
          (fun _ _ _ => by positivity)) (inv_nonneg.mpr hpr.le)
        rcases mem_image.mp hq with ⟨h, hh, rfl⟩
        rcases mem_Icc.mp (mem_filter.mp hh).1 with ⟨hh1, hh2⟩
        exact mem_Icc.mpr ⟨Nat.div_pos (hpa.trans hh1) hpp,
          (Nat.div_le_div_right hh2).trans (Nat.le_succ _)⟩
    _ ≤ (2 / (p : ℝ)) * (1 + Real.log ((b / p + 1 : ℕ) : ℝ)) := by
        have hsum := sum_inv_Icc_one_le (b / p + 1) (Nat.succ_pos _)
        have hnn : 0 ≤ 1 + Real.log ((b / p + 1 : ℕ) : ℝ) := by
          linarith [Real.log_nonneg (show (1 : ℝ) ≤ (b / p + 1 : ℕ) by exact_mod_cast Nat.succ_pos _)]
        have h12 : (p : ℝ)⁻¹ ≤ 2 / (p : ℝ) := by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hpr.le
        exact mul_le_mul h12 hsum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

end Erdos25Agxd3y.Mertens
