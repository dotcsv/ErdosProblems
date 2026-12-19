/-
Copyright 2026 Formalization of Erdős Problem 25 (Arithmetic Core).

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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Arithmetic Core for Erdős Problem #25 (`25/4g4rzh` & `25/9sdnbe`)

Proves unconditionally, with explicit constants and zero external axioms:
1. Exact count of multiples of `L` in any integer interval `[a, a + H)`.
2. Explicit Selberg upper-bound sieve on any integer interval `[a, a + H)`:
   `#{n ∈ [a, a + H) : ∀ p ≤ Z prime, ¬ p ∣ n} ≤ 2 H / log Z + Z⁴` (`Z ≥ 2`).
3. Mertens' first bound `∑_{p ≤ Z} log p / (p - 1) ≤ 2 log 4 * (1 + log Z)` (`Z ≥ 1`).
4. Mertens' third bounds `log (Z + 1) ≤ ∏_{p ≤ Z} (1 - 1/p)⁻¹ ≤ exp (6 log 4) * (1 + log Z)`.
5. Prime reciprocal comparison `∑_{p ≤ Z} 1/p ≤ log Z_Z ≤ ∑_{p ≤ Z} 1/p + 1`.
-/

@[expose] public section

open scoped ArithmeticFunction.Moebius
open Finset

namespace Erdos25Arith

/-- The Euler product `Z_N = ∏_{p ≤ N} (1 - 1/p)⁻¹` over primes `p ≤ N`. -/
noncomputable def eulerProd (N : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)⁻¹

/-- An integer `n` is `Z`-rough if no prime `p ≤ Z` divides `n`. -/
def IsRough (Z : ℕ) (n : ℤ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ≤ Z → ¬ (p : ℤ) ∣ n


/-! ### 1. Multiples in an integer interval -/

/-- The number of integers in `[a, a + H)` divisible by `L > 0` differs from `H / L` by at most `1`. -/
theorem abs_card_multiples_Ico_sub_le_one (a : ℤ) (H L : ℕ) (hL : 0 < L) :
    |(((Finset.Ico a (a + (H : ℤ))).filter (fun n => (L : ℤ) ∣ n)).card : ℝ) -
      (H : ℝ) / (L : ℝ)| ≤ 1 := by
  have hLz : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
  have hLr : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let u : ℤ := a - 1
  let v : ℤ := a + (H : ℤ) - 1
  let lo : ℤ := u / (L : ℤ)
  let hi : ℤ := v / (L : ℤ)
  have hcard : ((Finset.Ico a (a + (H : ℤ))).filter (fun n => (L : ℤ) ∣ n)).card =
      (Finset.Ioc lo hi).card := by
    refine Finset.card_bij (fun n _ => n / (L : ℤ)) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨han, hnaH⟩, ⟨q, rfl⟩⟩
      have hq : (L : ℤ) * q / (L : ℤ) = q := Int.mul_ediv_cancel_left q hLz.ne'
      rw [hq, Finset.mem_Ioc]
      constructor
      · exact (Int.ediv_lt_iff_lt_mul hLz).mpr (by dsimp [u]; linarith)
      · exact Int.le_ediv_of_mul_le hLz (by dsimp [v]; linarith)
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter] at hn₁ hn₂
      rcases hn₁.2 with ⟨q₁, rfl⟩
      rcases hn₂.2 with ⟨q₂, rfl⟩
      simp only [Int.mul_ediv_cancel_left _ hLz.ne'] at heq
      rw [heq]
    · intro q hq
      simp only [Finset.mem_Ioc] at hq
      refine ⟨(L : ℤ) * q, ?_, Int.mul_ediv_cancel_left q hLz.ne'⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have h1 : u < q * (L : ℤ) := (Int.ediv_lt_iff_lt_mul hLz).mp hq.1
      have h2 : q * (L : ℤ) ≤ v := by
        have := Int.mul_le_mul_of_nonneg_right hq.2 hLz.le
        have hdm := Int.ediv_mul_le v hLz.ne'
        linarith
      exact ⟨⟨by dsimp [u] at h1; linarith, by dsimp [v] at h2; linarith⟩, ⟨q, rfl⟩⟩
  rw [hcard, Int.card_Ioc]
  have hle : lo ≤ hi := Int.ediv_le_ediv hLz (by dsimp [u, v]; omega)
  have hcast : ((hi - lo).toNat : ℝ) = (hi : ℝ) - (lo : ℝ) := by
    have : ((hi - lo).toNat : ℤ) = hi - lo := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [hcast]
  have hu1 : lo * (L : ℤ) ≤ u := Int.ediv_mul_le u hLz.ne'
  have hu2 : u < (lo + 1) * (L : ℤ) := by
    have := Int.mul_ediv_add_emod u (L : ℤ)
    have := Int.emod_lt_of_pos u hLz
    nlinarith
  have hv1 : hi * (L : ℤ) ≤ v := Int.ediv_mul_le v hLz.ne'
  have hv2 : v < (hi + 1) * (L : ℤ) := by
    have := Int.mul_ediv_add_emod v (L : ℤ)
    have := Int.emod_lt_of_pos v hLz
    nlinarith
  have hdiff_lo : (H : ℤ) - (L : ℤ) ≤ (hi - lo) * (L : ℤ) := by dsimp [u, v] at *; nlinarith
  have hdiff_hi : (hi - lo) * (L : ℤ) ≤ (H : ℤ) + (L : ℤ) := by dsimp [u, v] at *; nlinarith
  have hdiff_lo_r : (H : ℝ) - (L : ℝ) ≤ ((hi : ℝ) - (lo : ℝ)) * (L : ℝ) := by exact_mod_cast hdiff_lo
  have hdiff_hi_r : ((hi : ℝ) - (lo : ℝ)) * (L : ℝ) ≤ (H : ℝ) + (L : ℝ) := by exact_mod_cast hdiff_hi
  rw [abs_le]
  have ha1 : (H : ℝ) / (L : ℝ) - 1 ≤ (hi : ℝ) - (lo : ℝ) := by
    rw [div_sub_one hLr.ne', div_le_iff₀ hLr]; linarith
  have ha2 : (hi : ℝ) - (lo : ℝ) ≤ (H : ℝ) / (L : ℝ) + 1 := by
    rw [div_add_one hLr.ne', le_div_iff₀ hLr]; linarith
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Selberg upper-bound sieve -/

private lemma exists_squarefree_mul_sq (n : ℕ) (hn : 0 < n) :
    ∃ r k : ℕ, Squarefree r ∧ 0 < k ∧ n = r * k ^ 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsf : Squarefree n
    · exact ⟨n, 1, hsf, Nat.one_pos, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      rcases hsf with ⟨p, hp, hpp⟩
      rcases hpp with ⟨m, rfl⟩
      have hm_pos : 0 < m := by
        by_contra h0
        simp only [not_lt, Nat.le_zero] at h0
        simp [h0] at hn
      have hp2 : 1 < p * p := by nlinarith [hp.two_le]
      have hm_lt : m < p * p * m := lt_mul_of_one_lt_left hm_pos hp2
      rcases ih m hm_lt hm_pos with ⟨r, k, hrf, hk_pos, rfl⟩
      exact ⟨r, p * k, hrf, Nat.mul_pos hp.pos hk_pos, by ring⟩

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · have hstrong : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 (m + 1), ((k : ℝ) ^ 2)⁻¹ ≤
          2 - ((m + 1 : ℕ) : ℝ)⁻¹ := by
        intro m
        induction m with
        | zero => norm_num
        | succ t iht =>
          rw [Finset.sum_Icc_succ_top (by omega)]
          have ht : (1 : ℝ) ≤ (t + 1 : ℕ) := by exact_mod_cast Nat.succ_pos t
          have hstep : (((t + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
              ((t + 1 : ℕ) : ℝ)⁻¹ - ((t + 2 : ℕ) : ℝ)⁻¹ := by
            push_cast
            have h1 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
            have h2 : (0 : ℝ) < (t : ℝ) + 2 := by linarith
            rw [inv_sub_inv h1.ne' h2.ne', le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
            nlinarith
          have hgoal : (2 - ((t + 1 : ℕ) : ℝ)⁻¹) + (((t + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
              2 - ((t + 2 : ℕ) : ℝ)⁻¹ := by linarith
          exact (add_le_add_left iht _).trans hgoal
      exact (hstrong n).trans (by linarith [inv_nonneg.mpr (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ (n + 1 : ℕ))])

private lemma sum_inv_totient_squarefree_ge (Z : ℕ) (hZ : 2 ≤ Z) :
    Real.log (Z : ℝ) / 2 ≤ ∑ r ∈ (Finset.Icc 1 Z).filter Squarefree, (Nat.totient r : ℝ)⁻¹ := by
  let S := (Finset.Icc 1 Z).filter Squarefree
  have h1 : ∑ r ∈ S, (r : ℝ)⁻¹ ≤ ∑ r ∈ S, (Nat.totient r : ℝ)⁻¹ := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_pos : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hphi_pos : (0 : ℝ) < Nat.totient r := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr_pos)
    have hphi_le : (Nat.totient r : ℝ) ≤ r := Nat.cast_le.mpr (Nat.totient_le r)
    exact inv_anti₀ hphi_pos hphi_le
  have h2 : (harmonic Z : ℝ) ≤ (∑ r ∈ S, (r : ℝ)⁻¹) * (∑ k ∈ Finset.Icc 1 Z, ((k : ℝ) ^ 2)⁻¹) := by
    rw [Finset.sum_mul_sum, harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    have hmap : ∀ n ∈ Finset.Icc 1 Z, ∃ p ∈ S ×ˢ Finset.Icc 1 Z, p.1 * p.2 ^ 2 = n := by
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnZ⟩
      rcases exists_squarefree_mul_sq n hn1 with ⟨r, k, hrf, hk_pos, hnk⟩
      refine ⟨(r, k), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hrf⟩,
        Finset.mem_Icc.mpr ⟨hk_pos, ?_⟩⟩, hnk.symm⟩
      · exact ⟨by exact Nat.pos_of_ne_zero hrf.ne_zero,
          by nlinarith [Nat.one_le_pow 2 k hk_pos]⟩
      · have hr1 : 1 ≤ r := hrf.ne_zero |> Nat.pos_of_ne_zero
        have : k * k ≤ Z := by nlinarith
        nlinarith
    choose f hf_mem hf_eq using hmap
    let g : ℕ → ℕ × ℕ := fun n => if hn : n ∈ Finset.Icc 1 Z then f n hn else (1, 1)
    have hg_inj : Set.InjOn g (Finset.Icc 1 Z : Set ℕ) := by
      intro a ha b hb hab
      simp only [g, Finset.mem_coe.mp ha, Finset.mem_coe.mp hb, ↓reduceDIte] at hab
      have := congrArg (fun p : ℕ × ℕ => p.1 * p.2 ^ 2) hab
      rw [hf_eq a ha, hf_eq b hb] at this
      exact this
    have hg_maps : Finset.image g (Finset.Icc 1 Z) ⊆ S ×ˢ Finset.Icc 1 Z := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
      simp only [g, hn, ↓reduceDIte]
      exact hf_mem n hn
    calc ∑ n ∈ Finset.Icc 1 Z, (n : ℝ)⁻¹
        = ∑ n ∈ Finset.Icc 1 Z, ((g n).1 : ℝ)⁻¹ * (((g n).2 : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_congr rfl fun n hn => ?_
          simp only [g, hn, ↓reduceDIte, ← mul_inv]
          congr 1
          exact_mod_cast (hf_eq n hn).symm
      _ = ∑ p ∈ Finset.image g (Finset.Icc 1 Z), (p.1 : ℝ)⁻¹ * ((p.2 : ℝ) ^ 2)⁻¹ :=
          (Finset.sum_image (f := fun p : ℕ × ℕ => (p.1 : ℝ)⁻¹ * ((p.2 : ℝ) ^ 2)⁻¹) (fun a ha b hb h => hg_inj ha hb h)).symm
      _ ≤ ∑ p ∈ S ×ˢ Finset.Icc 1 Z, (p.1 : ℝ)⁻¹ * ((p.2 : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hg_maps (fun _ _ _ => by positivity)
      _ = ∑ i ∈ S, ∑ j ∈ Finset.Icc 1 Z, (i : ℝ)⁻¹ * ((j : ℝ) ^ 2)⁻¹ :=
          Finset.sum_product _ _ _
  have hlog : Real.log (Z : ℝ) ≤ (harmonic Z : ℝ) := by
    refine (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (Nat.le_succ Z : Z ≤ Z + 1) : (Z : ℝ) ≤ ((Z + 1 : ℕ) : ℝ))).trans ?_
    exact log_add_one_le_harmonic Z
  have hsq : ∑ k ∈ Finset.Icc 1 Z, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := sum_inv_sq_le_two Z
  have hS_nn : 0 ≤ ∑ r ∈ S, (r : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
  nlinarith

private lemma sum_moebius_dvd_of_squarefree {r s : ℕ} (hs : Squarefree s) (hrs : r ∣ s) :
    ∑ d ∈ s.divisors with r ∣ d, (μ d : ℝ) = if r = s then (μ r : ℝ) else 0 := by
  rcases hrs with ⟨m, rfl⟩
  have hrm_pos : r * m ≠ 0 := hs.ne_zero
  have hr_ne : r ≠ 0 := left_ne_zero_of_mul hrm_pos
  have hm_ne : m ≠ 0 := right_ne_zero_of_mul hrm_pos
  have hcop : Nat.Coprime r m := by
    refine Nat.coprime_of_dvd fun p hp hpr hpm => ?_
    exact hp.not_isUnit (hs p (mul_dvd_mul hpr hpm))
  have hbij : ∑ d ∈ (r * m).divisors with r ∣ d, (μ d : ℝ) =
      ∑ k ∈ m.divisors, (μ (r * k) : ℝ) := by
    refine Finset.sum_bij (fun d _ => d / r) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd.2 with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hr_ne), Nat.mem_divisors]
      exact ⟨(Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hr_ne)).mp hd.1.1, hm_ne⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_filter] at hd₁ hd₂
      rw [← Nat.mul_div_cancel' hd₁.2, ← Nat.mul_div_cancel' hd₂.2, heq]
    · intro k hk
      rw [Nat.mem_divisors] at hk
      refine ⟨r * k, ?_, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hr_ne)⟩
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨Nat.mul_dvd_mul_left r hk.1, hrm_pos⟩, dvd_mul_right r k⟩
    · intro d hd
      simp only [Finset.mem_filter] at hd
      rw [Nat.mul_div_cancel' hd.2]
  rw [hbij]
  have hfac : ∑ k ∈ m.divisors, (μ (r * k) : ℝ) = (μ r : ℝ) * ∑ k ∈ m.divisors, (μ k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hcop_rk : Nat.Coprime r k := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hk)
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_rk
  rw [hfac]
  have hzeta : (∑ k ∈ m.divisors, (μ k : ℤ)) = if m = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
    have hsum : ∑ x ∈ m.divisorsAntidiagonal, μ x.1 * (ArithmeticFunction.zeta x.2 : ℤ) =
        ∑ k ∈ m.divisors, μ k := by
      rw [← Nat.sum_divisorsAntidiagonal (fun x _ => μ x)]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx2 : x.2 ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hx).2 |> fun hm =>
        fun h0 => hm (by rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, h0, mul_zero])
      simp [ArithmeticFunction.zeta_apply_ne hx2]
    exact hsum.symm.trans h
  have hzetar : (∑ k ∈ m.divisors, (μ k : ℝ)) = if m = 1 then 1 else 0 := by
    have := congrArg (Int.cast (R := ℝ)) hzeta
    simpa using this
  rw [hzetar]
  by_cases hm1 : m = 1
  · subst hm1; simp
  · have hne : r ≠ r * m := by
      intro h
      have : r * 1 = r * m := by simpa using h
      exact hm1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr_ne) this).symm
    simp [hm1, hne]

/-- Explicit Selberg upper-bound sieve on any integer interval `[a, a + H)` for `Z ≥ 2`. -/
theorem selberg_sieve_Ico (a : ℤ) (H Z : ℕ) (hZ : 2 ≤ Z) [DecidablePred (IsRough Z)] :
    (((Finset.Ico a (a + (H : ℤ))).filter (IsRough Z)).card : ℝ) ≤
      2 * (H : ℝ) / Real.log (Z : ℝ) + (Z : ℝ) ^ 4 := by
  let S := (Finset.Icc 1 Z).filter Squarefree
  let G : ℝ := ∑ r ∈ S, (Nat.totient r : ℝ)⁻¹
  have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
  have hG_ge : Real.log (Z : ℝ) / 2 ≤ G := sum_inv_totient_squarefree_ge Z hZ
  have hG_pos : 0 < G := by linarith
  have hphi_pos : ∀ r ∈ S, (0 : ℝ) < (Nat.totient r : ℝ) := fun r hr =>
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1)
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, squarefree_one⟩
  let lam : ℕ → ℝ := fun d =>
    (d : ℝ) * (μ d : ℝ) * (∑ s ∈ S with d ∣ s, (Nat.totient s : ℝ)⁻¹) / G
  have hlam1 : lam 1 = 1 := by
    simp only [lam, Nat.cast_one, ArithmeticFunction.moebius_apply_one, Int.cast_one, mul_one,
      one_mul, one_dvd, Finset.filter_true]
    exact div_self hG_pos.ne'
  have hlam_abs : ∀ d ∈ S, |lam d| ≤ (d : ℝ) := by
    intro d hd
    simp only [lam]
    have hmu : |(μ d : ℝ)| ≤ 1 := by
      have : |(μ d : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      exact_mod_cast this
    have hsum_nn : 0 ≤ ∑ s ∈ S with d ∣ s, (Nat.totient s : ℝ)⁻¹ :=
      Finset.sum_nonneg fun s hs => (inv_pos.mpr (hphi_pos s (Finset.mem_filter.mp hs).1)).le
    have hsum_le : ∑ s ∈ S with d ∣ s, (Nat.totient s : ℝ)⁻¹ ≤ G :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
        (fun s hs _ => (inv_pos.mpr (hphi_pos s hs)).le)
    rw [abs_div, abs_of_pos hG_pos, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d),
      abs_of_nonneg hsum_nn, div_le_iff₀ hG_pos]
    calc (d : ℝ) * |(μ d : ℝ)| * ∑ s ∈ S with d ∣ s, (Nat.totient s : ℝ)⁻¹
        ≤ (d : ℝ) * 1 * G := mul_le_mul (mul_le_mul_of_nonneg_left hmu (Nat.cast_nonneg d)) hsum_le hsum_nn (by positivity)
      _ = (d : ℝ) * G := by ring
  have hinv : ∀ r ∈ S, ∑ d ∈ S with r ∣ d, lam d / (d : ℝ) = (μ r : ℝ) / ((Nat.totient r : ℝ) * G) := by
    intro r hr
    have h1 : ∑ d ∈ S with r ∣ d, lam d / (d : ℝ) =
        G⁻¹ * ∑ d ∈ S with r ∣ d, ∑ s ∈ S with d ∣ s, (μ d : ℝ) * (Nat.totient s : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) :=
        Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
      rw [← Finset.mul_sum]
      simp only [lam]
      field_simp [hd_pos.ne', hG_pos.ne']
    rw [h1]
    have hswap' : ∑ d ∈ S with r ∣ d, ∑ s ∈ S with d ∣ s, (μ d : ℝ) * (Nat.totient s : ℝ)⁻¹ =
        ∑ s ∈ S, (Nat.totient s : ℝ)⁻¹ * (∑ d ∈ S, if r ∣ d ∧ d ∣ s then (μ d : ℝ) else 0) := by
      calc ∑ d ∈ S with r ∣ d, ∑ s ∈ S with d ∣ s, (μ d : ℝ) * (Nat.totient s : ℝ)⁻¹
          = ∑ d ∈ S, if r ∣ d then ∑ s ∈ S, if d ∣ s then (μ d : ℝ) * (Nat.totient s : ℝ)⁻¹ else 0 else 0 := by
            simp_rw [Finset.sum_filter]
        _ = ∑ d ∈ S, ∑ s ∈ S, if r ∣ d ∧ d ∣ s then (μ d : ℝ) * (Nat.totient s : ℝ)⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hrd : r ∣ d <;> simp [hrd]
        _ = ∑ s ∈ S, ∑ d ∈ S, if r ∣ d ∧ d ∣ s then (μ d : ℝ) * (Nat.totient s : ℝ)⁻¹ else 0 :=
            Finset.sum_comm
        _ = ∑ s ∈ S, (Nat.totient s : ℝ)⁻¹ * ∑ d ∈ S, if r ∣ d ∧ d ∣ s then (μ d : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            split_ifs <;> ring
    rw [hswap']
    have hterm : ∀ s ∈ S, (∑ d ∈ S, if r ∣ d ∧ d ∣ s then (μ d : ℝ) else 0) =
        if r = s then (μ r : ℝ) else 0 := by
      intro s hs
      have hsf := (Finset.mem_filter.mp hs).2
      have hsI := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
      by_cases hrs : r ∣ s
      · rw [← sum_moebius_dvd_of_squarefree hsf hrs, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, S, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨hd1, hdZ⟩, _⟩, hrd, hds⟩
          exact ⟨⟨hds, hsf.ne_zero⟩, hrd⟩
        · rintro ⟨⟨hds, _⟩, hrd⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hds hsI.1, (Nat.le_of_dvd hsI.1 hds).trans hsI.2⟩,
            hsf.squarefree_of_dvd hds⟩, hrd, hds⟩
      · have hne : r ≠ s := fun h => hrs (h ▸ dvd_rfl)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
        rintro ⟨hrd, hds⟩
        exact hrs (hrd.trans hds)
    rw [Finset.sum_congr rfl fun s hs => by rw [hterm s hs]]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq S r, ite_eq_left_of_eq_true _ _ (eq_true hr)]
    ring
  -- Step 1: bound the indicator of IsRough Z by (∑_{d ∈ S, d ∣ n} lam d)^2
  have hpt : (((Finset.Ico a (a + (H : ℤ))).filter (IsRough Z)).card : ℝ) ≤
      ∑ n ∈ Finset.Ico a (a + (H : ℤ)), (∑ d ∈ S.filter (fun d : ℕ => (d : ℤ) ∣ n), lam d) ^ 2 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hrn : IsRough Z n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hrn), Nat.cast_one]
      have hfilt : S.filter (fun d : ℕ => (d : ℤ) ∣ n) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton, S, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨hd1, hdZ⟩, _⟩, hdn⟩
          by_contra hdne
          rcases Nat.exists_prime_and_dvd hdne with ⟨p, hp, hpd⟩
          exact hrn p hp ((Nat.le_of_dvd hd1 hpd).trans hdZ) ((Int.ofNat_dvd.mpr hpd).trans hdn)
        · rintro rfl
          exact ⟨⟨⟨le_rfl, by omega⟩, squarefree_one⟩, by simp⟩
      rw [hfilt, Finset.sum_singleton, hlam1]; norm_num
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hrn), Nat.cast_zero]; exact sq_nonneg _
  -- Step 2: expand the square and swap sums
  have hexp : ∑ n ∈ Finset.Ico a (a + (H : ℤ)), (∑ d ∈ S.filter (fun d : ℕ => (d : ℤ) ∣ n), lam d) ^ 2 =
      ∑ d ∈ S, ∑ e ∈ S, lam d * lam e *
        (((Finset.Ico a (a + (H : ℤ))).filter (fun n => ((d.lcm e : ℕ) : ℤ) ∣ n)).card : ℝ) := by
    calc ∑ n ∈ Finset.Ico a (a + (H : ℤ)), (∑ d ∈ S.filter (fun d : ℕ => (d : ℤ) ∣ n), lam d) ^ 2
        = ∑ n ∈ Finset.Ico a (a + (H : ℤ)),
            ∑ d ∈ S, ∑ e ∈ S, if (d : ℤ) ∣ n ∧ (e : ℤ) ∣ n then lam d * lam e else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [sq, Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hd : (d : ℤ) ∣ n <;> by_cases he : (e : ℤ) ∣ n <;> simp [hd, he, mul_comm]
      _ = ∑ d ∈ S, ∑ n ∈ Finset.Ico a (a + (H : ℤ)),
            ∑ e ∈ S, if (d : ℤ) ∣ n ∧ (e : ℤ) ∣ n then lam d * lam e else 0 := Finset.sum_comm
      _ = ∑ d ∈ S, ∑ e ∈ S, ∑ n ∈ Finset.Ico a (a + (H : ℤ)),
            if (d : ℤ) ∣ n ∧ (e : ℤ) ∣ n then lam d * lam e else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hfeq : (Finset.Ico a (a + (H : ℤ))).filter (fun n => (d : ℤ) ∣ n ∧ (e : ℤ) ∣ n) =
              (Finset.Ico a (a + (H : ℤ))).filter (fun n => ((d.lcm e : ℕ) : ℤ) ∣ n) := by
            ext n
            simp only [Finset.mem_filter, Int.ofNat_dvd_left, Nat.lcm_dvd_iff]
          rw [hfeq]
  -- Step 3: split into main term and remainder
  have hmain_err : ∑ d ∈ S, ∑ e ∈ S, lam d * lam e *
        (((Finset.Ico a (a + (H : ℤ))).filter (fun n => ((d.lcm e : ℕ) : ℤ) ∣ n)).card : ℝ) ≤
      (H : ℝ) * (∑ d ∈ S, ∑ e ∈ S, lam d * lam e / (d.lcm e : ℝ)) +
        ∑ d ∈ S, ∑ e ∈ S, |lam d| * |lam e| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have he_pos : 0 < e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
    have hL_pos : 0 < d.lcm e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd_pos.ne' he_pos.ne')
    have hrem := abs_card_multiples_Ico_sub_le_one a H (d.lcm e) hL_pos
    set c : ℝ := (((Finset.Ico a (a + (H : ℤ))).filter (fun n => ((d.lcm e : ℕ) : ℤ) ∣ n)).card : ℝ)
    set q : ℝ := (H : ℝ) / (d.lcm e : ℝ)
    have hdiff : lam d * lam e * c - (H : ℝ) * (lam d * lam e / (d.lcm e : ℝ)) =
        lam d * lam e * (c - q) := by dsimp [q]; ring
    have hbd : lam d * lam e * (c - q) ≤ |lam d| * |lam e| := by
      calc lam d * lam e * (c - q)
          ≤ |lam d * lam e * (c - q)| := le_abs_self _
        _ = |lam d| * |lam e| * |c - q| := by rw [abs_mul, abs_mul]
        _ ≤ |lam d| * |lam e| * 1 := mul_le_mul_of_nonneg_left hrem (by positivity)
        _ = |lam d| * |lam e| := mul_one _
    linarith
  -- Step 4: diagonalize the main sum to 1 / G
  have hdiag : ∑ d ∈ S, ∑ e ∈ S, lam d * lam e / (d.lcm e : ℝ) = G⁻¹ := by
    have h1 : ∀ d ∈ S, ∀ e ∈ S, lam d * lam e / (d.lcm e : ℝ) =
        (lam d / (d : ℝ)) * (lam e / (e : ℝ)) * ∑ r ∈ S, if r ∣ d ∧ r ∣ e then (Nat.totient r : ℝ) else 0 := by
      intro d hd e he
      have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      have heI := Finset.mem_Icc.mp (Finset.mem_filter.mp he).1
      have hdsf := (Finset.mem_filter.mp hd).2
      have htot : (∑ r ∈ S, if r ∣ d ∧ r ∣ e then (Nat.totient r : ℝ) else 0) = (d.gcd e : ℝ) := by
        rw [← Finset.sum_filter]
        have heq : S.filter (fun r => r ∣ d ∧ r ∣ e) = (d.gcd e).divisors := by
          ext r
          simp only [Finset.mem_filter, Nat.mem_divisors, S, Finset.mem_Icc, Nat.dvd_gcd_iff]
          constructor
          · rintro ⟨_, hrd, hre⟩
            exact ⟨⟨hrd, hre⟩, Nat.gcd_ne_zero_left (by omega : d ≠ 0)⟩
          · rintro ⟨⟨hrd, hre⟩, _⟩
            exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hrd hdI.1, (Nat.le_of_dvd hdI.1 hrd).trans hdI.2⟩,
              hdsf.squarefree_of_dvd hrd⟩, hrd, hre⟩
        rw [heq]
        exact_mod_cast Nat.sum_totient (d.gcd e)
      rw [htot]
      have hgl : (d.gcd e : ℝ) * (d.lcm e : ℝ) = (d : ℝ) * (e : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d e
      have hL_ne : (d.lcm e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero (by omega : d ≠ 0) (by omega : e ≠ 0))
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : d ≠ 0)
      have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : e ≠ 0)
      field_simp [hL_ne, hd_ne, he_ne]
      linear_combination -(lam d * lam e) * hgl
    calc ∑ d ∈ S, ∑ e ∈ S, lam d * lam e / (d.lcm e : ℝ)
        = ∑ d ∈ S, ∑ e ∈ S, ∑ r ∈ S,
            if r ∣ d ∧ r ∣ e then (Nat.totient r : ℝ) * (lam d / (d : ℝ)) * (lam e / (e : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
          rw [h1 d hd e he, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> ring
      _ = ∑ d ∈ S, ∑ r ∈ S, ∑ e ∈ S,
            if r ∣ d ∧ r ∣ e then (Nat.totient r : ℝ) * (lam d / (d : ℝ)) * (lam e / (e : ℝ)) else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r ∈ S, ∑ d ∈ S, ∑ e ∈ S,
            if r ∣ d ∧ r ∣ e then (Nat.totient r : ℝ) * (lam d / (d : ℝ)) * (lam e / (e : ℝ)) else 0 :=
          Finset.sum_comm
      _ = ∑ r ∈ S, (Nat.totient r : ℝ) * (∑ d ∈ S with r ∣ d, lam d / (d : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sq, Finset.sum_filter (s := S), Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          by_cases hrd : r ∣ d
          · simp only [hrd, true_and, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            split_ifs <;> ring
          · simp [hrd]
      _ = ∑ r ∈ S, (Nat.totient r : ℝ) * ((μ r : ℝ) / ((Nat.totient r : ℝ) * G)) ^ 2 :=
          Finset.sum_congr rfl fun r hr => by rw [hinv r hr]
      _ = ∑ r ∈ S, (Nat.totient r : ℝ)⁻¹ * (G ^ 2)⁻¹ := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hsf := (Finset.mem_filter.mp hr).2
          have hmu_sq : (μ r : ℝ) ^ 2 = 1 := by
            have : (μ r : ℤ) ^ 2 = 1 := by
              rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            exact_mod_cast this
          have hp := (hphi_pos r hr).ne'
          field_simp [hp, hG_pos.ne']
          exact hmu_sq
      _ = G * (G ^ 2)⁻¹ := (Finset.sum_mul S _ _).symm
      _ = G⁻¹ := by field_simp [hG_pos.ne']
  -- Step 5: bound remainder by Z⁴
  have herr_bd : ∑ d ∈ S, ∑ e ∈ S, |lam d| * |lam e| ≤ (Z : ℝ) ^ 4 := by
    rw [← Finset.sum_mul_sum]
    have hs1 : ∑ d ∈ S, |lam d| ≤ (Z : ℝ) ^ 2 := by
      calc ∑ d ∈ S, |lam d|
          ≤ ∑ d ∈ S, (Z : ℝ) := Finset.sum_le_sum fun d hd =>
            (hlam_abs d hd).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2)
        _ = (S.card : ℝ) * (Z : ℝ) := by simp
        _ ≤ (Z : ℝ) * (Z : ℝ) := by
            gcongr
            have : S.card ≤ (Finset.Icc 1 Z).card := Finset.card_le_card (Finset.filter_subset _ _)
            simpa using this
        _ = (Z : ℝ) ^ 2 := by ring
    have hs_nn : 0 ≤ ∑ d ∈ S, |lam d| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  have hmain_bd : (H : ℝ) * G⁻¹ ≤ 2 * (H : ℝ) / Real.log (Z : ℝ) := by
    have hinv_le : G⁻¹ ≤ 2 / Real.log (Z : ℝ) := by
      rw [le_div_iff₀ hlogZ_pos, inv_mul_le_iff₀ hG_pos]; linarith
    calc (H : ℝ) * G⁻¹ ≤ (H : ℝ) * (2 / Real.log (Z : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg H)
      _ = 2 * (H : ℝ) / Real.log (Z : ℝ) := by ring
  rw [hdiag] at hmain_err
  linarith

/-! ### 3. Mertens' first and third bounds -/

/-- Mertens' first upper bound: `∑_{p ≤ Z} log p / (p - 1) ≤ 2 log 4 * (1 + log Z)` for `Z ≥ 1`. -/
theorem sum_primes_log_div_sub_one_le (Z : ℕ) (hZ : 1 ≤ Z) :
    ∑ p ∈ Nat.primesLE Z, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤
      2 * Real.log 4 * (1 + Real.log (Z : ℝ)) := by
  have hstep1 : ∑ p ∈ Nat.primesLE Z, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤
      2 * ∑ p ∈ Nat.primesLE Z, Real.log (p : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp2 : 2 ≤ p := (Nat.mem_primesLE.mp hp).2.two_le
    have hpr : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp2
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  -- Abel summation using Chebyshev's theta
  have habel : ∀ N : ℕ, 1 ≤ N →
      ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) =
        Chebyshev.theta N / (N : ℝ) +
          ∑ k ∈ Finset.Ico 1 N, Chebyshev.theta k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      have : Nat.primesLE 1 = ∅ := by decide
      simp [this, Chebyshev.theta_eq_sum_primesLE_log]
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm]
      have hdiff_set : ∑ p ∈ Nat.primesLE (m + 1), Real.log (p : ℝ) / (p : ℝ) -
          ∑ p ∈ Nat.primesLE m, Real.log (p : ℝ) / (p : ℝ) =
          (Chebyshev.theta (m + 1 : ℕ) - Chebyshev.theta (m : ℕ)) / ((m + 1 : ℕ) : ℝ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
        by_cases hpm : Nat.Prime (m + 1)
        · have heq : Nat.primesLE (m + 1) = insert (m + 1) (Nat.primesLE m) := by
            ext p; simp only [Nat.mem_primesLE, Finset.mem_insert]; constructor
            · rintro ⟨h1, h2⟩
              rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr ⟨Nat.lt_succ_iff.mp hlt, h2⟩
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨le_rfl, hpm⟩
              · exact ⟨Nat.le_succ_of_le h1, h2⟩
          have hnm : m + 1 ∉ Nat.primesLE m := by simp [Nat.mem_primesLE]
          rw [heq, Finset.sum_insert hnm, Finset.sum_insert hnm]; ring
        · have heq : Nat.primesLE (m + 1) = Nat.primesLE m := by
            ext p; simp only [Nat.mem_primesLE]
            constructor
            · rintro ⟨hle, hp⟩
              refine ⟨?_, hp⟩
              by_contra hlt
              have : p = m + 1 := by omega
              exact hpm (this ▸ hp)
            · rintro ⟨hle, hp⟩; exact ⟨by omega, hp⟩
          rw [heq]; ring
      push_cast at hdiff_set ⊢
      have hsub_div : (Chebyshev.theta ((m : ℝ) + 1) - Chebyshev.theta (m : ℝ)) / ((m : ℝ) + 1) =
          Chebyshev.theta ((m : ℝ) + 1) / ((m : ℝ) + 1) - Chebyshev.theta (m : ℝ) * ((m : ℝ) + 1)⁻¹ := by
        rw [sub_div, div_eq_mul_inv (Chebyshev.theta (m : ℝ))]
      have hdiv_m : Chebyshev.theta (m : ℝ) / (m : ℝ) = Chebyshev.theta (m : ℝ) * (m : ℝ)⁻¹ :=
        div_eq_mul_inv _ _
      have hsum_cast : ∑ k ∈ Finset.Ico 1 m, Chebyshev.theta k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) =
          ∑ x ∈ Finset.Ico 1 m, Chebyshev.theta (x : ℝ) * ((x : ℝ)⁻¹ - ((x : ℝ) + 1)⁻¹) := by
        refine Finset.sum_congr rfl fun x _ => by push_cast; rfl
      rw [hsum_cast] at ih
      linarith
  have hcheb : ∑ p ∈ Nat.primesLE Z, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log 4 * (1 + Real.log (Z : ℝ)) := by
    rw [habel Z hZ]
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ
    have htop : Chebyshev.theta Z / (Z : ℝ) ≤ Real.log 4 := by
      rw [div_le_iff₀ hZ_pos]
      exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Z)
    have hmid : ∑ k ∈ Finset.Ico 1 Z, Chebyshev.theta k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) ≤
        Real.log 4 * ∑ k ∈ Finset.Ico 1 Z, ((k + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Ico.mp hk).1
      have hdiff_nn : 0 ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; exact sub_nonneg.mpr (inv_anti₀ (by linarith) (by linarith))
      calc Chebyshev.theta k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)
          ≤ (Real.log 4 * (k : ℝ)) * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (by linarith)) hdiff_nn
        _ = Real.log 4 * ((k + 1 : ℕ) : ℝ)⁻¹ := by push_cast; field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) + 1 ≠ 0 by linarith]; ring
    have hharm : 1 + ∑ k ∈ Finset.Ico 1 Z, ((k + 1 : ℕ) : ℝ)⁻¹ = (harmonic Z : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [← Finset.sum_erase_add _ _ (Finset.left_mem_Icc.mpr hZ), add_comm,
        Finset.Icc_erase_left, Nat.cast_one, inv_one]
      congr 1
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hk ⊢; omega
      · intro a _ b _ h; omega
      · intro b hb; simp only [Finset.mem_Ioc] at hb; exact ⟨b - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; rfl
    have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hle := harmonic_le_one_add_log Z
    nlinarith
  linarith

private lemma sum_inv_mul_sub_one_le_one (Z : ℕ) :
    ∑ p ∈ Nat.primesLE Z, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ ≤ 1 := by
  have hsub : Nat.primesLE Z ⊆ Finset.Icc 2 Z := by
    intro p hp
    simp only [Nat.mem_primesLE, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.2.two_le, hp.1⟩
  calc ∑ p ∈ Nat.primesLE Z, ((p : ℝ) * ((p : ℝ) - 1))⁻¹
      ≤ ∑ k ∈ Finset.Icc 2 Z, ((k : ℝ) * ((k : ℝ) - 1))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          exact inv_nonneg.mpr (mul_nonneg (by linarith) (by linarith))
    _ ≤ 1 := by
        induction Z with
        | zero => simp
        | succ n ih =>
          by_cases hn : n = 0
          · subst hn; simp
          · have htel : ∀ m : ℕ, 1 ≤ m →
                ∑ k ∈ Finset.Icc 2 m, ((k : ℝ) * ((k : ℝ) - 1))⁻¹ = 1 - (m : ℝ)⁻¹ := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => simp
              | succ t ht iht =>
                rw [Finset.sum_Icc_succ_top (by omega), iht]
                have htr : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
                push_cast; field_simp [show (t : ℝ) ≠ 0 by linarith, show (t : ℝ) + 1 ≠ 0 by linarith]; ring
            rw [htel (n + 1) (by omega)]
            linarith [inv_nonneg.mpr (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ (n + 1 : ℕ))]

/-- Prime reciprocal comparison with `log (eulerProd Z)`. -/
theorem sum_inv_primes_le_log_eulerProd_and_upper (Z : ℕ) :
    (∑ p ∈ Nat.primesLE Z, (p : ℝ)⁻¹ ≤ Real.log (eulerProd Z)) ∧
    Real.log (eulerProd Z) ≤ (∑ p ∈ Nat.primesLE Z, (p : ℝ)⁻¹) + 1 := by
  have hlog_eq : Real.log (eulerProd Z) =
      ∑ p ∈ Nat.primesLE Z, -Real.log (1 - (p : ℝ)⁻¹) := by
    unfold eulerProd
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => Real.log_inv _
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).2.two_le
      have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      exact inv_ne_zero (by linarith)
  rw [hlog_eq]
  constructor
  · refine Finset.sum_le_sum fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).2.two_le
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 - (p : ℝ)⁻¹ by linarith)
    linarith
  · calc ∑ p ∈ Nat.primesLE Z, -Real.log (1 - (p : ℝ)⁻¹)
        ≤ ∑ p ∈ Nat.primesLE Z, ((p : ℝ)⁻¹ + ((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).2.two_le
          have h1 : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
          rw [← Real.log_inv]
          have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
          have hid : (1 - (p : ℝ)⁻¹)⁻¹ - 1 = (p : ℝ)⁻¹ + ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
            field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
          linarith
      _ = (∑ p ∈ Nat.primesLE Z, (p : ℝ)⁻¹) + ∑ p ∈ Nat.primesLE Z, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ :=
          Finset.sum_add_distrib
      _ ≤ _ := add_le_add_right (sum_inv_mul_sub_one_le_one Z) _

private lemma prod_geom_ge_sum_smooth (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (σ : ℝ) (_hσ : 0 ≤ σ) (M : ℕ) (A : Finset ℕ)
    (hA : ∀ n ∈ A, 0 < n ∧ (∀ p ∈ n.primeFactors, p ∈ P) ∧ ∀ p ∈ P, n.factorization p ≤ M) :
    ∑ n ∈ A, ((n : ℝ) ^ σ)⁻¹ ≤ ∏ p ∈ P, ∑ k ∈ Finset.range (M + 1), (((p : ℝ) ^ k) ^ σ)⁻¹ := by
  let box := P.pi (fun _ => Finset.range (M + 1))
  rw [Finset.prod_sum]
  let enc : ℕ → ∀ p ∈ P, ℕ := fun n p _ => n.factorization p
  have henc_maps : Finset.image enc A ⊆ box := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨n, hn, rfl⟩
    rw [Finset.mem_pi]
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((hA n hn).2.2 p hp))
  have henc_inj : Set.InjOn enc (A : Set ℕ) := by
    intro a ha b hb hab
    have hfac : a.factorization = b.factorization := by
      ext p
      by_cases hp : p ∈ P
      · exact congrFun (congrFun hab p) hp
      · have ha0 : a.factorization p = 0 := by
          by_contra hne
          exact hp ((hA a ha).2.1 p (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne))
        have hb0 : b.factorization p = 0 := by
          by_contra hne
          exact hp ((hA b hb).2.1 p (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne))
        rw [ha0, hb0]
    exact Nat.factorization_inj (hA a ha).1.ne' (hA b hb).1.ne' hfac
  have henc_val : ∀ n ∈ A, ((n : ℝ) ^ σ)⁻¹ =
      ∏ p ∈ P.attach, (((p.1 : ℝ) ^ enc n p.1 p.2) ^ σ)⁻¹ := by
    intro n hn
    have hprod_nat : ∏ p ∈ P, p ^ n.factorization p = n := by
      have h1 := Nat.prod_factorization_pow_eq_self (hA n hn).1.ne'
      rw [Finsupp.prod, Nat.support_factorization] at h1
      refine Eq.trans ?_ h1
      symm
      refine Finset.prod_subset (s₁ := n.primeFactors) (s₂ := P) (f := fun p => p ^ n.factorization p) (fun p hp => (hA n hn).2.1 p hp) ?_
      intro p _ hnot
      rw [Nat.mem_primeFactors] at hnot
      have : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (by
        intro hdvd
        exact hnot ⟨by exact hP p (by assumption), hdvd, (hA n hn).1.ne'⟩)
      simp [this]
    rw [show (∏ p ∈ P.attach, (((p.1 : ℝ) ^ enc n p.1 p.2) ^ σ)⁻¹) = ∏ p ∈ P, (((p : ℝ) ^ n.factorization p) ^ σ)⁻¹ from Finset.prod_attach P (fun p => (((p : ℝ) ^ n.factorization p) ^ σ)⁻¹), Finset.prod_inv_distrib]
    congr 1
    have hrpow : ∀ (T : Finset ℕ) (g : ℕ → ℝ), (∀ x ∈ T, 0 ≤ g x) →
        (∏ x ∈ T, g x) ^ σ = ∏ x ∈ T, (g x) ^ σ := by
      intro T g hg
      induction T using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, Real.mul_rpow (hg a (Finset.mem_cons_self _ _))
          (Finset.prod_nonneg fun x hx => hg x (Finset.mem_cons_of_mem hx)),
          ih (fun x hx => hg x (Finset.mem_cons_of_mem hx))]
    rw [← hrpow P _ (fun p _ => by positivity), show (∏ x ∈ P, (x : ℝ) ^ n.factorization x) = (n : ℝ) by exact_mod_cast hprod_nat]
  calc ∑ n ∈ A, ((n : ℝ) ^ σ)⁻¹
      = ∑ n ∈ A, ∏ p ∈ P.attach, (((p.1 : ℝ) ^ enc n p.1 p.2) ^ σ)⁻¹ :=
        Finset.sum_congr rfl henc_val
    _ = ∑ f ∈ Finset.image enc A, ∏ p ∈ P.attach, (((p.1 : ℝ) ^ f p.1 p.2) ^ σ)⁻¹ :=
        (Finset.sum_image (f := fun f : ∀ p ∈ P, ℕ => ∏ p ∈ P.attach, (((p.1 : ℝ) ^ f p.1 p.2) ^ σ)⁻¹) (fun a ha b hb h => henc_inj ha hb h)).symm
    _ ≤ ∑ f ∈ box, ∏ p ∈ P.attach, (((p.1 : ℝ) ^ f p.1 p.2) ^ σ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg henc_maps (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)

private lemma sum_Icc_rpow_neg_le (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ (1 + ε))⁻¹ ≤ 1 + ε⁻¹ := by
  by_cases hN : N = 0
  · subst hN; simp; positivity
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
  rw [← Finset.sum_erase_add _ _ (Finset.left_mem_Icc.mpr hN1), add_comm,
    Finset.Icc_erase_left, Nat.cast_one, Real.one_rpow, inv_one]
  gcongr
  have hstep : ∀ n : ℕ, 2 ≤ n →
      ((n : ℝ) ^ (1 + ε))⁻¹ ≤ (((n - 1 : ℕ) : ℝ) ^ (-ε) - (n : ℝ) ^ (-ε)) / ε := by
    intro n hn
    have hn1_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-(1 + ε))) (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
      intro x hx y hy hxy
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn1_pos hx.1) hxy (by linarith)
    have hint : IntervalIntegrable (fun x : ℝ => x ^ (-(1 + ε))) MeasureTheory.volume
        ((n - 1 : ℕ) : ℝ) (n : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow (Or.inr (Set.notMem_uIcc_of_lt hn1_pos hn_pos))
    have h1 : (n : ℝ) ^ (-(1 + ε)) ≤
        ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-(1 + ε)) := by
      have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hmono := intervalIntegral.integral_mono_on (by linarith : ((n - 1 : ℕ) : ℝ) ≤ n)
        intervalIntegrable_const hint (fun x hx => hanti hx ⟨by linarith, le_rfl⟩ hx.2)
      simp only [intervalIntegral.integral_const, hlen, smul_eq_mul, one_mul] at hmono
      exact hmono
    have heval : ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-(1 + ε)) =
        ((n : ℝ) ^ (-ε) - ((n - 1 : ℕ) : ℝ) ^ (-ε)) / (-ε) := by
      have hr := integral_rpow (a := ((n - 1 : ℕ) : ℝ)) (b := (n : ℝ)) (r := -(1 + ε))
        (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt hn1_pos hn_pos⟩)
      have hadd : -(1 + ε) + 1 = -ε := by ring
      rwa [hadd] at hr
    rw [heval] at h1
    rw [← Real.rpow_neg hn_pos.le]
    linarith [show ((n : ℝ) ^ (-ε) - ((n - 1 : ℕ) : ℝ) ^ (-ε)) / (-ε) =
      (((n - 1 : ℕ) : ℝ) ^ (-ε) - (n : ℝ) ^ (-ε)) / ε by field_simp; ring]
  calc ∑ n ∈ Finset.Ico 2 (N + 1), ((n : ℝ) ^ (1 + ε))⁻¹
      ≤ ∑ n ∈ Finset.Ico 2 (N + 1), (((n - 1 : ℕ) : ℝ) ^ (-ε) - (n : ℝ) ^ (-ε)) / ε :=
        Finset.sum_le_sum fun n hn => hstep n (Finset.mem_Ico.mp hn).1
    _ = (∑ n ∈ Finset.Ico 1 N, ((n : ℝ) ^ (-ε) - ((n + 1 : ℕ) : ℝ) ^ (-ε))) / ε := by
        rw [← Finset.sum_div]
        congr 1
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
        · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨b + 1, by simp; omega, by omega⟩
        · intro n hn; simp only [Finset.mem_Ico] at hn; rw [Nat.sub_add_cancel (by omega)]
    _ = ((1 : ℝ) - (N : ℝ) ^ (-ε)) / ε := by
        congr 1
        have hi : ∀ m : ℕ, 1 ≤ m →
            ∑ n ∈ Finset.Ico 1 m, ((n : ℝ) ^ (-ε) - ((n + 1 : ℕ) : ℝ) ^ (-ε)) =
              (1 : ℝ) - (m : ℝ) ^ (-ε) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp
          | succ t ht iht => rw [Finset.sum_Ico_succ_top ht, iht]; ring
        exact hi N hN1
    _ ≤ ε⁻¹ := by
        rw [div_le_iff₀ hε, inv_mul_cancel₀ hε.ne']
        linarith [Real.rpow_nonneg (Nat.cast_nonneg N) (-ε)]

/-- Mertens' third bounds: `log (Z + 1) ≤ eulerProd Z ≤ exp (6 log 4) * (1 + log Z)` for `Z ≥ 2`. -/
theorem eulerProd_bounds (Z : ℕ) (hZ : 2 ≤ Z) :
    Real.log ((Z + 1 : ℕ) : ℝ) ≤ eulerProd Z ∧
    eulerProd Z ≤ Real.exp (6 * Real.log 4) * (1 + Real.log (Z : ℝ)) := by
  have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
  have hP : ∀ p ∈ Nat.primesLE Z, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp hp).2
  constructor
  · have h1 : ∑ n ∈ Finset.Icc 1 Z, ((n : ℝ) ^ (1 : ℝ))⁻¹ ≤
        ∏ p ∈ Nat.primesLE Z, ∑ k ∈ Finset.range (Z + 1), (((p : ℝ) ^ k) ^ (1 : ℝ))⁻¹ := by
      refine prod_geom_ge_sum_smooth (Nat.primesLE Z) hP 1 zero_le_one Z (Finset.Icc 1 Z) ?_
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnZ⟩
      refine ⟨hn1, ?_, ?_⟩
      · intro p hp
        rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hpd, _⟩
        exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn1 hpd).trans hnZ, hpr⟩
      · intro p hp
        have hpr := (Nat.mem_primesLE.mp hp).2
        have hpow : p ^ n.factorization p ≤ n := Nat.ordProj_le p (by omega)
        have hlt : n.factorization p < p ^ n.factorization p := Nat.lt_pow_self hpr.one_lt
        omega
    have h2 : ∏ p ∈ Nat.primesLE Z, ∑ k ∈ Finset.range (Z + 1), (((p : ℝ) ^ k) ^ (1 : ℝ))⁻¹ ≤
        eulerProd Z := by
      unfold eulerProd
      gcongr with p hp
      have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP p hp).two_le
      have hr_nn : 0 ≤ (p : ℝ)⁻¹ := by positivity
      have hr_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      simp_rw [Real.rpow_one, ← inv_pow, geom_sum_eq hr_lt.ne]
      rw [show (1 - (p : ℝ)⁻¹)⁻¹ = 1 / (1 - (p : ℝ)⁻¹) by rw [one_div],
        show ((p : ℝ)⁻¹ ^ (Z + 1) - 1) / ((p : ℝ)⁻¹ - 1) = (1 - (p : ℝ)⁻¹ ^ (Z + 1)) / (1 - (p : ℝ)⁻¹) by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]]
      gcongr
      linarith [pow_nonneg hr_nn (Z + 1)]
    have h3 : (harmonic Z : ℝ) = ∑ n ∈ Finset.Icc 1 Z, ((n : ℝ) ^ (1 : ℝ))⁻¹ := by
      simp [harmonic_eq_sum_Icc]
    exact (log_add_one_le_harmonic Z).trans (h3 ▸ h1.trans h2)
  · -- Upper bound via σ = 1 + 1 / log Z
    let ε : ℝ := (Real.log (Z : ℝ))⁻¹
    have hε : 0 < ε := inv_pos.mpr hlogZ_pos
    let σ : ℝ := 1 + ε
    have hσ_pos : 0 ≤ σ := by linarith
    have heul_sigma : ∏ p ∈ Nat.primesLE Z, (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ ≤ 1 + ε⁻¹ := by
      -- For every M, the partial geometric product is ≤ 1 + ε⁻¹; take limit as M → ∞
      have hpart : ∀ M : ℕ, ∏ p ∈ Nat.primesLE Z, ∑ k ∈ Finset.range (M + 1), (((p : ℝ) ^ σ)⁻¹) ^ k ≤
          1 + ε⁻¹ := by
        intro M
        let box := (Nat.primesLE Z).pi (fun _ => Finset.range (M + 1))
        let val : (∀ p ∈ Nat.primesLE Z, ℕ) → ℕ := fun f =>
          ∏ p ∈ (Nat.primesLE Z).attach, p.1 ^ f p.1 p.2
        have hval_pos : ∀ f ∈ box, 0 < val f := fun f _ =>
          Finset.prod_pos fun p _ => pow_pos (hP p.1 p.2).pos _
        have hval_inj : Set.InjOn val (box : Set _) := by
          intro f hf g hg hfg
          funext p hp
          have hfp := congrArg (fun m => m.factorization p) hfg
          simp only [val] at hfp
          have hfac : ∀ h : ∀ q ∈ Nat.primesLE Z, ℕ,
              (∏ q ∈ (Nat.primesLE Z).attach, q.1 ^ h q.1 q.2).factorization p = h p hp := by
            intro h
            have hfs : ∀ {α : Type} (T : Finset α) (F : α → ℕ →₀ ℕ), (∑ q ∈ T, F q) p = ∑ q ∈ T, F q p := by
              intro α T F
              induction T using Finset.cons_induction with
              | empty => simp
              | cons a s ha ih => simp [Finset.sum_cons, ih]
            rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (hP q.1 q.2).ne_zero), hfs (Z.primesLE.attach) (fun q => (q.1 ^ h q.1 q.2).factorization)]
            have hterm : ∀ q ∈ (Nat.primesLE Z).attach,
                (q.1 ^ h q.1 q.2).factorization p = if q = ⟨p, hp⟩ then h p hp else 0 := by
              intro q _
              rw [Nat.factorization_pow, smul_apply, smul_eq_mul,
                Nat.Prime.factorization (hP q.1 q.2), Finsupp.single_apply]
              by_cases hqp : q.1 = p
              · have : q = ⟨p, hp⟩ := Subtype.ext hqp
                simp [this]
              · have : q ≠ ⟨p, hp⟩ := fun h => hqp (congrArg Subtype.val h)
                simp [this, Ne.symm hqp]
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
            simp
          rw [hfac f, hfac g] at hfp
          exact hfp
        let Nmax : ℕ := (box.sup val)
        rw [Finset.prod_sum]
        calc ∑ f ∈ box, ∏ p ∈ (Nat.primesLE Z).attach, (((p.1 : ℝ) ^ σ)⁻¹) ^ f p.1 p.2
            = ∑ f ∈ box, ((val f : ℝ) ^ σ)⁻¹ := by
              refine Finset.sum_congr rfl fun f _ => ?_
              dsimp only [val]
              rw [Nat.cast_prod]
              have hrpow : ∀ {α : Type} (T : Finset α) (g : α → ℝ), (∀ x ∈ T, 0 ≤ g x) →
                  (∏ x ∈ T, g x) ^ σ = ∏ x ∈ T, (g x) ^ σ := by
                intro α T g hg
                induction T using Finset.cons_induction with
                | empty => simp
                | cons a s ha ih =>
                  rw [Finset.prod_cons, Finset.prod_cons, Real.mul_rpow (hg a (Finset.mem_cons_self _ _))
                    (Finset.prod_nonneg fun x hx => hg x (Finset.mem_cons_of_mem hx)),
                    ih (fun x hx => hg x (Finset.mem_cons_of_mem hx))]
              rw [hrpow (Z.primesLE.attach) (fun p => ((p.1 ^ f p.1 p.2 : ℕ) : ℝ)) (fun p _ => by positivity), ← Finset.prod_inv_distrib]
              refine Finset.prod_congr rfl fun p _ => ?_
              rw [inv_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
                ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
          _ = ∑ n ∈ Finset.image val box, ((n : ℝ) ^ σ)⁻¹ :=
              (Finset.sum_image (f := fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) (fun a ha b hb h => hval_inj ha hb h)).symm
          _ ≤ ∑ n ∈ Finset.Icc 1 Nmax, ((n : ℝ) ^ σ)⁻¹ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro n hn
              rcases Finset.mem_image.mp hn with ⟨f, hf, rfl⟩
              exact Finset.mem_Icc.mpr ⟨hval_pos f hf, Finset.le_sup hf⟩
          _ ≤ 1 + ε⁻¹ := sum_Icc_rpow_neg_le ε hε Nmax
      have htend : Filter.Tendsto
          (fun M : ℕ => ∏ p ∈ Nat.primesLE Z, ∑ k ∈ Finset.range (M + 1), (((p : ℝ) ^ σ)⁻¹) ^ k)
          Filter.atTop (nhds (∏ p ∈ Nat.primesLE Z, (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹)) := by
        have htp : ∀ (T : Finset ℕ) (F : ℕ → ℕ → ℝ) (L : ℕ → ℝ),
            (∀ p ∈ T, Filter.Tendsto (fun M => F p M) Filter.atTop (nhds (L p))) →
            Filter.Tendsto (fun M => ∏ p ∈ T, F p M) Filter.atTop (nhds (∏ p ∈ T, L p)) := by
          intro T F L hF
          induction T using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            simp only [Finset.prod_cons]
            exact (hF a (Finset.mem_cons_self _ _)).mul (ih (fun p hp => hF p (Finset.mem_cons_of_mem hp)))
        refine htp _ _ _ fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP p hp).two_le
        have hgt1 : 1 < (p : ℝ) ^ σ := Real.one_lt_rpow (by linarith) (by linarith)
        have hlt1 : ((p : ℝ) ^ σ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
        have hbase := (hasSum_geometric_of_lt_one (by positivity) hlt1).tendsto_sum_nat
        exact hbase.comp (Filter.tendsto_add_atTop_nat 1)
      exact le_of_tendsto htend (Filter.Eventually.of_forall hpart)
    have hprod_pos : 0 < ∏ p ∈ Nat.primesLE Z, (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ :=
      Finset.prod_pos fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP p hp).two_le
        exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))))
    have heul_pos : 0 < eulerProd Z :=
      Finset.prod_pos fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP p hp).two_le
        exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))
    have hratio : Real.log (eulerProd Z) - Real.log (∏ p ∈ Nat.primesLE Z, (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹) ≤
        6 * Real.log 4 := by
      rw [eulerProd, Real.log_prod, Real.log_prod, ← Finset.sum_sub_distrib]
      · calc ∑ p ∈ Nat.primesLE Z,
              (Real.log (1 - (p : ℝ)⁻¹)⁻¹ - Real.log (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹)
            ≤ ∑ p ∈ Nat.primesLE Z, ε * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP p hp).two_le
              have hp_pos : (0 : ℝ) < p := by linarith
              have ha : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
              have hb : 0 < 1 - ((p : ℝ) ^ σ)⁻¹ :=
                sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith)))
              rw [Real.log_inv, Real.log_inv, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Real.log_div hb.ne' ha.ne']
              have hle := Real.log_le_sub_one_of_pos (div_pos hb ha)
              have hexp_bound : 1 - (p : ℝ) ^ (-ε) ≤ ε * Real.log (p : ℝ) := by
                rw [Real.rpow_def_of_pos hp_pos]
                have := Real.add_one_le_exp (Real.log (p : ℝ) * -ε)
                linarith
              have hps : ((p : ℝ) ^ σ)⁻¹ = (p : ℝ)⁻¹ * (p : ℝ) ^ (-ε) := by
                rw [show σ = 1 + ε from rfl, Real.rpow_add hp_pos, Real.rpow_one,
                  mul_inv, Real.rpow_neg hp_pos.le]
              have hid : (1 - ((p : ℝ) ^ σ)⁻¹) / (1 - (p : ℝ)⁻¹) - 1 =
                  (1 - (p : ℝ) ^ (-ε)) / ((p : ℝ) - 1) := by
                rw [hps]; field_simp [hp_pos.ne', ha.ne', show (p : ℝ) - 1 ≠ 0 by linarith]; ring
              rw [hid] at hle
              calc Real.log ((1 - ((p : ℝ) ^ σ)⁻¹) / (1 - (p : ℝ)⁻¹))
                  ≤ (1 - (p : ℝ) ^ (-ε)) / ((p : ℝ) - 1) := hle
                _ ≤ (ε * Real.log (p : ℝ)) / ((p : ℝ) - 1) := div_le_div_of_nonneg_right hexp_bound (by linarith)
                _ = ε * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by ring
          _ = ε * ∑ p ∈ Nat.primesLE Z, Real.log (p : ℝ) / ((p : ℝ) - 1) := (Finset.mul_sum _ _ _).symm
          _ ≤ ε * (2 * Real.log 4 * (1 + Real.log (Z : ℝ))) :=
              mul_le_mul_of_nonneg_left (sum_primes_log_div_sub_one_le Z (by omega)) hε.le
          _ = 2 * Real.log 4 * (ε + 1) := by
              have : ε * Real.log (Z : ℝ) = 1 := inv_mul_cancel₀ hlogZ_pos.ne'
              linear_combination 2 * Real.log 4 * this
          _ ≤ 6 * Real.log 4 := by
              have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
                have := Real.log_two_gt_d9; linarith
              have hlogZ_ge : (1 : ℝ) / 2 ≤ Real.log (Z : ℝ) :=
                hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hZ))
              have hε_le : ε ≤ 2 := by
                dsimp [ε]; rw [inv_le_comm₀ hlogZ_pos (by norm_num)]; linarith
              have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
              nlinarith
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP p hp).two_le
        exact inv_ne_zero (sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith)))).ne'
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP p hp).two_le
        exact inv_ne_zero (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))).ne'
    calc eulerProd Z
        = Real.exp (Real.log (eulerProd Z)) := (Real.exp_log heul_pos).symm
      _ ≤ Real.exp (6 * Real.log 4 + Real.log (∏ p ∈ Nat.primesLE Z, (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (6 * Real.log 4) * (∏ p ∈ Nat.primesLE Z, (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹) := by
          rw [Real.exp_add, Real.exp_log hprod_pos]
      _ ≤ Real.exp (6 * Real.log 4) * (1 + ε⁻¹) := by gcongr
      _ = Real.exp (6 * Real.log 4) * (1 + Real.log (Z : ℝ)) := by simp [ε]

end Erdos25Arith
