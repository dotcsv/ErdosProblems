/-
Copyright 2026 Formalization of Erdős Problem 25 Submission 9sdnbe (Section 4: Regularity).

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

public import Erdos25Sdnbe.Model
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 4: High Singletons and Regularity Weights `(5)`

Adapted from `4g4rzh/Erdos25/Sec4.lean` for `25/9sdnbe` (`isHighSingleton` with threshold
`y_i^{D0Const + 1}`, Chernoff bounds, exponential moments of `blockLogSum`, `badW`,
and the `ν_X` transfer estimate `O(α + θ / α + exp(-c1Sec4 * s₀))`).
-/

@[expose] public section

open scoped BigOperators ENNReal
open Erdos25Arith Erdos25Smooth Erdos25Geo Erdos25SdnbeDensity Erdos25SdnbeSieve Erdos25SdnbeModel

namespace Erdos25SdnbeRegularity

/-! ### 1. Constants and elementary helpers -/

noncomputable def c1Sec4 : ℝ := kappaConst / 64

lemma c1Sec4_pos : 0 < c1Sec4 := by unfold c1Sec4; linarith [kappaConst_pos]

lemma c1Sec4_le_one : c1Sec4 ≤ 1 := by
  unfold c1Sec4; linarith [kappaConst_pos, kappaConst_le_one]

/-- Primes through `⌊yScale X θ i⌋₊`. -/
noncomputable def scalePrimes (X : ℕ) (θ : ℝ) (i : ℕ) : Finset ℕ :=
  Nat.primesLE ⌊yScale X θ i⌋₊

lemma scalePrimes_prime {X i p : ℕ} {θ : ℝ} (hp : p ∈ scalePrimes X θ i) : Nat.Prime p :=
  (Nat.mem_primesLE.mp hp).2

lemma log_yScale_succ (X : ℕ) (θ : ℝ) (i : ℕ) :
    Real.log (yScale X θ i) = (RConst : ℝ) * Real.log (yScale X θ (i + 1)) := by
  rw [yScale_eq_pow_R X θ i, Real.log_pow]

lemma yScale_ge_two_of_le_J {k C s₀ X i : ℕ} {α θ : ℝ} (hX : GoodX k C α θ s₀ X)
    (hi : i ≤ JBlocks X θ) : (2 : ℝ) ≤ yScale X θ i := by
  have h1 := yScale_anti (X := X) (by have := hX.hX; omega) hX.hθ0.le hi
  have h0 : (0 : ℝ) ≤ ((2 : ℕ) * 4 ^ B0Const + C : ℝ) := by positivity
  linarith only [h1, h0, hX.hyJ_ge]

lemma blockPrimes_disjoint_primesLE {X i j : ℕ} {θ : ℝ} (hX : 1 ≤ X) (hθ0 : 0 ≤ θ)
    (_hi : 1 ≤ i) (hij : i ≤ j) :
    Disjoint (blockPrimes X θ i) (scalePrimes X θ j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have hle : ⌊yScale X θ j⌋₊ ≤ ⌊yScale X θ i⌋₊ := Nat.floor_mono (yScale_anti hX hθ0 hij)
  have hpm := Nat.mem_primesLE.mp hpj
  exact (Finset.mem_sdiff.mp hpi).2 (Nat.mem_primesLE.mpr ⟨hpm.1.trans hle, hpm.2⟩)

lemma half_log_le_log_floor' {z : ℝ} (hz : 2 ≤ z) : Real.log z / 2 ≤ Real.log ((⌊z⌋₊ : ℕ) : ℝ) :=
  half_log_le_log_floor hz

lemma half_le_log_two' : (1 : ℝ) / 2 ≤ Real.log 2 := Erdos25SdnbeModel.half_le_log_two
lemma log_two_le_one' : Real.log 2 ≤ 1 := Erdos25SdnbeModel.log_two_le_one

lemma sum_exp_neg_Icc_le {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (k₀ K : ℕ) :
    ∑ k ∈ Finset.Icc k₀ K, Real.exp (-c * (k : ℝ)) ≤ (2 / c) * Real.exp (-c * (k₀ : ℝ)) := by
  have hr_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_nn : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr_le : Real.exp (-c) ≤ 1 - c / 2 := by
    have h1 := Real.add_one_le_exp c
    have h2 : Real.exp (-c) = (Real.exp c)⁻¹ := Real.exp_neg c
    rw [h2]
    have h3 : (Real.exp c)⁻¹ ≤ (1 + c)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have h4 : (1 + c)⁻¹ ≤ 1 - c / 2 := by
      rw [← one_div, div_le_iff₀ (by linarith)]
      nlinarith
    exact h3.trans h4
  have h1mr : c / 2 ≤ 1 - Real.exp (-c) := by linarith
  have hgeom : ∀ M : ℕ, ∑ t ∈ Finset.range M, Real.exp (-c) ^ t ≤ 2 / c := by
    intro M
    have hhs := hasSum_geometric_of_lt_one hr_nn hr_lt
    have hle := hhs.summable.sum_le_tsum (Finset.range M) (fun _ _ => by positivity)
    rw [hhs.tsum_eq] at hle
    exact hle.trans (by rw [← one_div, div_le_div_iff₀ (by linarith) hc0]; linarith)
  by_cases hle : k₀ ≤ K
  · have hsum_eq : ∑ k ∈ Finset.Icc k₀ K, Real.exp (-c * (k : ℝ)) =
        Real.exp (-c * (k₀ : ℝ)) * ∑ t ∈ Finset.range (K + 1 - k₀), Real.exp (-c) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - k₀) ?_ ?_ ?_ ?_
      · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
      · intro k₁ h₁ k₂ h₂ heq; have := (Finset.mem_Icc.mp h₁).1; have := (Finset.mem_Icc.mp h₂).1; omega
      · intro t ht; rw [Finset.mem_range] at ht
        exact ⟨k₀ + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hk0 := (Finset.mem_Icc.mp hk).1
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        have : (k : ℝ) = (k₀ : ℝ) + ((k - k₀ : ℕ) : ℝ) := by exact_mod_cast (Nat.add_sub_cancel' hk0).symm
        rw [this]; ring
    rw [hsum_eq]
    have := hgeom (K + 1 - k₀)
    have : 0 ≤ Real.exp (-c * (k₀ : ℝ)) := (Real.exp_pos _).le
    nlinarith
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]; positivity

lemma log_smoothPart_eq_sum (W m : ℕ) :
    Real.log ((smoothPart W m : ℕ) : ℝ) =
      ∑ p ∈ Nat.primesLE W, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  unfold smoothPart
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    have := (Nat.mem_primesLE.mp hp).2.pos
    exact_mod_cast (pow_pos this _).ne')]
  refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]


lemma kappa_bound_ratio :
    (4 : ℝ) * (C1Const : ℝ) / ((RConst : ℝ) * (D0Const : ℝ)) ≤ kappaConst / 32 := by
  unfold C1Const kappaConst
  have hR_pos : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
  have hD_pos : (0 : ℝ) < D0Const := by exact_mod_cast D0Const_pos
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hD_ge : (10 ^ 12 : ℝ) ≤ (D0Const : ℝ) := by
    have h1 : (2 ^ 50 : ℕ) ≥ 10 ^ 4 := by norm_num
    have h2 : (10 ^ 4) ^ 3 ≤ uConst ^ 3 := Nat.pow_le_pow_left h1 3
    have h3 : (10 ^ 12 : ℕ) ≤ D0Const := le_trans (by norm_num) h2
    exact_mod_cast h3
  have hlog : (100 : ℝ) ≤ logR := logR_ge_100
  push_cast
  have hstep : 4 * (240 : ℝ) * (196608 * 32) ≤ logR * (D0Const : ℝ) := by nlinarith
  nlinarith

lemma exp_tail_le_kappa_div :
    Real.exp 6 * Real.exp (-((D0Const : ℝ) / 16)) ≤ kappaConst / 2048 := by
  rw [← Real.exp_add]
  unfold kappaConst
  have hR_pos : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
  have hlog : (100 : ℝ) ≤ logR := logR_ge_100
  rw [div_div, le_div_iff₀ (by positivity)]
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hD_ge : (250 : ℝ) * 16 ≤ (D0Const : ℝ) := by
    have h1 : 16 ≤ uConst := by unfold uConst; norm_num
    have h2 : 16 ^ 3 ≤ uConst ^ 3 := Nat.pow_le_pow_left h1 3
    have h3 : 4000 ≤ D0Const := le_trans (by norm_num) h2
    have h4 : (4000 : ℝ) ≤ D0Const := by exact_mod_cast h3
    linarith
  have hexp_ge : (2 : ℝ) ^ 240 ≤ Real.exp ((D0Const : ℝ) / 16 - 6) := by
    calc (2 : ℝ) ^ 240 ≤ (Real.exp 1) ^ 240 := pow_le_pow_left₀ (by norm_num) h2_le_e 240
      _ = Real.exp 240 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ Real.exp ((D0Const : ℝ) / 16 - 6) := Real.exp_le_exp.mpr (by linarith)
  have hR_eq : (RConst : ℝ) = (2 : ℝ) ^ 200 := by unfold RConst uConst; push_cast; norm_num
  have hprod_le : 196608 * 2048 * (RConst : ℝ) ≤ (2 : ℝ) ^ 240 := by
    rw [hR_eq]
    have : (196608 * 2048 : ℝ) ≤ (2 : ℝ) ^ 40 := by norm_num
    calc 196608 * 2048 * (2 : ℝ) ^ 200 ≤ (2 : ℝ) ^ 40 * (2 : ℝ) ^ 200 := by linarith
      _ = (2 : ℝ) ^ 240 := by rw [← pow_add]
  have hinv : Real.exp (6 + -((D0Const : ℝ) / 16)) * Real.exp ((D0Const : ℝ) / 16 - 6) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have he_pos : 0 < Real.exp (6 + -((D0Const : ℝ) / 16)) := Real.exp_pos _
  nlinarith

/-! ### 2. High singletons (`p > y_i^{D0Const + 1}`) and Chernoff bounds -/

/-- `m` has a single prime factor (counted with multiplicity) in `blockPrimes X θ i`,
and that prime exceeds `y_i^{D0Const + 1}`. -/
def isHighSingleton (X : ℕ) (θ : ℝ) (i m : ℕ) : Prop :=
  ∃ p ∈ blockPrimes X θ i, (yScale X θ i) ^ (D0Const + 1) < (p : ℝ) ∧
    restrictSmooth (blockPrimes X θ i) m = p

lemma highSingleton_prob_ge {k C s₀ X i : ℕ} {α θ : ℝ}
    (hGood : GoodX k C α θ s₀ X) (hi1 : 1 ≤ i) (hiJ : i ≤ JBlocks X θ) :
    ENNReal.ofReal kappaConst ≤
      ∑' a : ℕ, open Classical in if isHighSingleton X θ i a then geoWeight (blockPrimes X θ i) a else 0 := by
  classical
  set y := yScale X θ (i - 1)
  set z := yScale X θ i
  have hz_ge2 : (2 : ℝ) ≤ z := yScale_ge_two_of_le_J hGood hiJ
  have hy_eq : y = z ^ RConst := by
    have := yScale_eq_pow_R X θ (i - 1); rwa [show i - 1 + 1 = i by omega] at this
  have hlogz_lo : (1 : ℝ) / 2 ≤ Real.log z := half_le_log_two'.trans (Real.log_le_log (by norm_num) hz_ge2)
  have hlogy_eq : Real.log y = (RConst : ℝ) * Real.log z := by rw [hy_eq, Real.log_pow]
  have hzD_ge_z : z ≤ z ^ (D0Const + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hzD_ge2 : (2 : ℝ) ≤ z ^ (D0Const + 1) := hz_ge2.trans hzD_ge_z
  have hzD_le_y : z ^ (D0Const + 1) ≤ y := by
    rw [hy_eq]; exact pow_le_pow_right₀ (by linarith) D0Const_succ_le_RConst
  have hy_ge2 : (2 : ℝ) ≤ y := hzD_ge2.trans hzD_le_y
  let S := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊z ^ (D0Const + 1)⌋₊
  have hS_sub : S ⊆ blockPrimes X θ i := fun p hp => by
    have h1 := Finset.mem_sdiff.mp hp
    have hle : ⌊z⌋₊ ≤ ⌊z ^ (D0Const + 1)⌋₊ := Nat.floor_mono hzD_ge_z
    exact Finset.mem_sdiff.mpr ⟨h1.1, fun hz =>
      h1.2 (Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hz).1.trans hle, (Nat.mem_primesLE.mp hz).2⟩)⟩
  have hsum_le : ∑ p ∈ S, geoWeight (blockPrimes X θ i) p ≤
      ∑' a : ℕ, if isHighSingleton X θ i a then geoWeight (blockPrimes X θ i) a else 0 := by
    calc _ = ∑ p ∈ S, if isHighSingleton X θ i p then geoWeight (blockPrimes X θ i) p else 0 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp_in := hS_sub hp
          have hpr := blockPrimes_prime hp_in
          have hp_gt : z ^ (D0Const + 1) < (p : ℝ) := by
            have hnot := (Finset.mem_sdiff.mp hp).2
            have hgt : ⌊z ^ (D0Const + 1)⌋₊ < p := by
              by_contra hle; push Not at hle
              exact hnot (Nat.mem_primesLE.mpr ⟨hle, hpr⟩)
            exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
          have hsm : IsSmooth (blockPrimes X θ i) p :=
            isSmooth_mono (Finset.singleton_subset_iff.mpr hp_in) (by simpa using isSmooth_pow_prime hpr 1)
          have hrs : restrictSmooth (blockPrimes X θ i) p = p :=
            restrictSmooth_eq_self (fun _ hq => blockPrimes_prime hq) hsm
          have hhs : isHighSingleton X θ i p := ⟨p, hp_in, hp_gt, hrs⟩
          simp [hhs]
      _ ≤ _ := sum_le_tsum S
  refine le_trans ?_ hsum_le
  have hterm : ∀ p ∈ S, geoWeight (blockPrimes X θ i) p =
      ENNReal.ofReal ((p : ℝ)⁻¹ * (eulerProd ⌊z⌋₊ / eulerProd ⌊y⌋₊)) := by
    intro p hp
    have hp_in := hS_sub hp
    have hpr := blockPrimes_prime hp_in
    have hsm : IsSmooth (blockPrimes X θ i) p :=
      isSmooth_mono (Finset.singleton_subset_iff.mpr hp_in) (by simpa using isSmooth_pow_prime hpr 1)
    rw [geoWeight_eq_inv_mul_prod (fun _ hq => blockPrimes_prime hq) hsm, blockPrimes,
      prod_one_sub_inv_sdiff (Nat.floor_mono (hzD_ge_z.trans hzD_le_y))]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun p _ => by
    have := eulerProd_pos ⌊z⌋₊; have := eulerProd_pos ⌊y⌋₊; positivity), ← Finset.sum_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have hepz := eulerProd_floor_bounds hz_ge2
  have hepy := eulerProd_floor_bounds hy_ge2
  have hepzD := eulerProd_floor_bounds hzD_ge2
  have hR_pos : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
  have hratio_lb : (1 : ℝ) / (12288 * (RConst : ℝ)) ≤ eulerProd ⌊z⌋₊ / eulerProd ⌊y⌋₊ := by
    rw [div_le_div_iff₀ (by positivity) (eulerProd_pos _)]
    have h1 : eulerProd ⌊y⌋₊ ≤ 12288 * (RConst : ℝ) * Real.log z := by rw [mul_assoc, ← hlogy_eq]; linarith [hepy.2]
    nlinarith [hepz.1]
  have hsub_D : Nat.primesLE ⌊z ^ (D0Const + 1)⌋₊ ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono hzD_le_y), (Nat.mem_primesLE.mp hp).2⟩
  have hsum_sdiff : ∑ p ∈ S, (p : ℝ)⁻¹ =
      (∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹) - ∑ p ∈ Nat.primesLE ⌊z ^ (D0Const + 1)⌋₊, (p : ℝ)⁻¹ := by
    have := Finset.sum_sdiff hsub_D (f := fun p : ℕ => (p : ℝ)⁻¹)
    linarith
  have hm_y := (sum_inv_primes_le_log_eulerProd_and_upper ⌊y⌋₊).2
  have hm_zD := (sum_inv_primes_le_log_eulerProd_and_upper ⌊z ^ (D0Const + 1)⌋₊).1
  have hsum_lb1 : Real.log (eulerProd ⌊y⌋₊) - Real.log (eulerProd ⌊z ^ (D0Const + 1)⌋₊) - 1 ≤
      ∑ p ∈ S, (p : ℝ)⁻¹ := by linarith
  have hlogzD_eq : Real.log (z ^ (D0Const + 1)) = ((D0Const + 1 : ℕ) : ℝ) * Real.log z := Real.log_pow _ _
  have hD1_le : (2 : ℝ) * ((D0Const + 1 : ℕ) : ℝ) ≤ (4 : ℝ) * (D0Const : ℝ) := by
    push_cast; have : (1 : ℝ) ≤ D0Const := by exact_mod_cast D0Const_pos
    linarith
  have hR_div : (2 : ℝ) * (D0Const : ℝ) * ((uConst : ℝ) / 2) = (RConst : ℝ) := by
    have : D0Const * uConst = RConst := by unfold D0Const RConst; ring
    have h : (D0Const : ℝ) * (uConst : ℝ) = (RConst : ℝ) := by exact_mod_cast this
    linarith
  have hlog_quot : Real.log ((uConst : ℝ) / 2) - Real.log 12288 ≤
      Real.log (eulerProd ⌊y⌋₊) - Real.log (eulerProd ⌊z ^ (D0Const + 1)⌋₊) := by
    have hu_pos : (0 : ℝ) < uConst := by exact_mod_cast uConst_pos
    rw [← Real.log_div (by positivity) (by norm_num),
      ← Real.log_div (eulerProd_pos _).ne' (eulerProd_pos _).ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by norm_num) (eulerProd_pos _)]
    have hD_le2 : ((D0Const + 1 : ℕ) : ℝ) ≤ 2 * (D0Const : ℝ) := by
      push_cast; have : (1 : ℝ) ≤ D0Const := by exact_mod_cast D0Const_pos
      linarith
    have h1 : eulerProd ⌊z ^ (D0Const + 1)⌋₊ ≤ 12288 * (2 * (D0Const : ℝ)) * Real.log z := by
      have h0 : 0 ≤ Real.log z := by linarith
      nlinarith [hepzD.2, hlogzD_eq]
    have h2 : ((uConst : ℝ) / 2) * eulerProd ⌊z ^ (D0Const + 1)⌋₊ ≤ 12288 * (RConst : ℝ) * Real.log z := by
      have heq : ((uConst : ℝ) / 2) * (12288 * (2 * (D0Const : ℝ)) * Real.log z) = 12288 * (RConst : ℝ) * Real.log z := by
        nlinarith [hR_div]
      nlinarith
    rw [mul_assoc, ← hlogy_eq] at h2
    linarith [hepy.1]
  have hsum_lb2 : logR / 16 ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := by
    have hlogu : Real.log ((uConst : ℝ) / 2) = 49 * Real.log 2 := by
      have : (uConst : ℝ) / 2 = (2 : ℝ) ^ (49 : ℕ) := by unfold uConst; push_cast; norm_num
      rw [this, Real.log_pow]; norm_num
    have hlog12288 : Real.log 12288 ≤ 14 * Real.log 2 := by
      calc Real.log 12288 ≤ Real.log ((2 : ℝ) ^ (14 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 14 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hlog2 := half_le_log_two'
    rw [logR_eq]
    linarith
  unfold kappaConst
  have h1 : (logR / 16) * (1 / (12288 * (RConst : ℝ))) ≤
      (∑ p ∈ S, (p : ℝ)⁻¹) * (eulerProd ⌊z⌋₊ / eulerProd ⌊y⌋₊) :=
    mul_le_mul hsum_lb2 hratio_lb (by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)
  calc logR / (196608 * (RConst : ℝ)) = (logR / 16) * (1 / (12288 * (RConst : ℝ))) := by ring
    _ ≤ _ := h1

/-- Lower-tail Chernoff for independent indicator events on pairwise disjoint blocks:
using `h i a = if A i a then 1/2 else 1`, if each `P(A i) ≥ q` (`0 ≤ q`), then
`P(#{i ∈ J : A i} < q * |J| / 2) ≤ exp(-q * |J| / 8)`. -/
theorem chernoff_lower_tail {ι : Type} [DecidableEq ι] (J : Finset ι)
    (B : ι → Finset ℕ) (hB_prime : ∀ i ∈ J, ∀ p ∈ B i, Nat.Prime p)
    (hB_disj : Set.PairwiseDisjoint (J : Set ι) B)
    (A : ι → ℕ → Prop) [∀ i, DecidablePred (A i)]
    {q : ℝ} (hq0 : 0 ≤ q)
    (hA : ∀ i ∈ J, ENNReal.ofReal q ≤ ∑' a : ℕ, if A i a then geoWeight (B i) a else 0) :
    (∑' m : ℕ, open Classical in
      if ((J.filter (fun i => A i (restrictSmooth (B i) m))).card : ℝ) < q * (J.card : ℝ) / 2
      then geoWeight (J.biUnion B) m else 0) ≤
    ENNReal.ofReal (Real.exp (-(q * (J.card : ℝ) / 8))) := by
  classical
  let h : ι → ℕ → ℝ≥0∞ := fun i a => if A i a then ENNReal.ofReal (1 / 2) else 1
  -- Markov: multiply by `2^{q |J| / 2}` (via `exp(log 2 * q |J| / 2)`)
  have hpt : ∀ m : ℕ,
      (if ((J.filter (fun i => A i (restrictSmooth (B i) m))).card : ℝ) < q * (J.card : ℝ) / 2
        then geoWeight (J.biUnion B) m else 0) ≤
      ENNReal.ofReal (Real.exp (Real.log 2 * (q * (J.card : ℝ) / 2))) *
        (geoWeight (J.biUnion B) m * ∏ i ∈ J, h i (restrictSmooth (B i) m)) := by
    intro m
    split_ifs with hlt
    · have hprod_eq : ∏ i ∈ J, h i (restrictSmooth (B i) m) =
          (ENNReal.ofReal (1 / 2)) ^ (J.filter (fun i => A i (restrictSmooth (B i) m))).card := by
        simp only [h, Finset.prod_ite, Finset.prod_const, mul_one, one_pow]
      rw [hprod_eq, ← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc]
      refine le_mul_of_one_le_right' ?_
      rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
      refine ENNReal.ofReal_le_ofReal ?_
      set c := (J.filter (fun i => A i (restrictSmooth (B i) m))).card
      have hpow_eq' : ((1 : ℝ) / 2) ^ c = Real.exp (-(Real.log 2 * (c : ℝ))) := by
        rw [one_div, inv_pow, Real.exp_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      rw [hpow_eq', ← Real.exp_add]
      have hlog2_pos : 0 < Real.log 2 := by linarith [Erdos25SdnbeModel.half_le_log_two]
      exact Real.one_le_exp (by nlinarith)
    · exact bot_le
  have hfac : ∀ i ∈ J, ∑' a : ℕ, geoWeight (B i) a * h i a ≤ ENNReal.ofReal (Real.exp (-(q / 2))) := by
    intro i hi
    have hBi := hB_prime i hi
    set p_i := ∑' a : ℕ, if A i a then geoWeight (B i) a else 0
    have hp_le : p_i ≤ 1 := tsum_geoWeight_le_one hBi _
    have hsplit : (∑' a : ℕ, geoWeight (B i) a * h i a) + p_i * ENNReal.ofReal (1 / 2) = 1 := by
      have h1 : ∀ a : ℕ, geoWeight (B i) a * h i a +
          (if A i a then geoWeight (B i) a else 0) * ENNReal.ofReal (1 / 2) = geoWeight (B i) a := by
        intro a
        by_cases ha : A i a
        · simp only [h, ha, ↓reduceIte, ← mul_add]
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
        · simp [h, ha]
      rw [← ENNReal.tsum_mul_right, ← tsum_add]
      simp_rw [h1, tsum_geoWeight hBi]
    have hq_le1 : q ≤ 1 := by
      have : ENNReal.ofReal q ≤ ENNReal.ofReal 1 := by simpa using (hA i hi).trans hp_le
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp this
    have hle1 : ∑' a : ℕ, geoWeight (B i) a * h i a ≤ ENNReal.ofReal (1 - q / 2) := by
      have hsum_ge : ENNReal.ofReal (q / 2) ≤ p_i * ENNReal.ofReal (1 / 2) := by
        rw [show q / 2 = q * (1 / 2) by ring, ENNReal.ofReal_mul hq0]
        exact mul_le_mul_left (hA i hi) _
      have hne_top : p_i * ENNReal.ofReal (1 / 2) ≠ ⊤ :=
        ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hp_le) ENNReal.ofReal_ne_top
      have h1 : (∑' a : ℕ, geoWeight (B i) a * h i a) + ENNReal.ofReal (q / 2) ≤ 1 :=
        (add_le_add_right hsum_ge _).trans_eq hsplit
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (1 - q / 2) + ENNReal.ofReal (q / 2) by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf; simp] at h1
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h1
    exact hle1.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(q / 2))]))
  calc _ ≤ ∑' m : ℕ, ENNReal.ofReal (Real.exp (Real.log 2 * (q * (J.card : ℝ) / 2))) *
          (geoWeight (J.biUnion B) m * ∏ i ∈ J, h i (restrictSmooth (B i) m)) := tsum_le_tsum hpt
    _ = ENNReal.ofReal (Real.exp (Real.log 2 * (q * (J.card : ℝ) / 2))) *
          ∏ i ∈ J, ∑' a : ℕ, geoWeight (B i) a * h i a := by
        rw [ENNReal.tsum_mul_left, tsum_geoWeight_prod_blocks J B hB_prime hB_disj h]
    _ ≤ ENNReal.ofReal (Real.exp (Real.log 2 * (q * (J.card : ℝ) / 2))) *
          (ENNReal.ofReal (Real.exp (-(q / 2)))) ^ J.card := by
        refine mul_le_mul_right ?_ _
        exact (Finset.prod_le_prod hfac).trans (by rw [Finset.prod_const])
    _ ≤ ENNReal.ofReal (Real.exp (-(q * (J.card : ℝ) / 8))) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_natCast_mul, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hlog2 := log_two_le_three_quarters
        have hqJ : 0 ≤ q * (J.card : ℝ) := by positivity
        nlinarith

/-- Upper-tail Chernoff using `h i a = if A i a then 4 else 1`:
if `P(A i) ≤ q` (`0 ≤ q`), then for any `t : ℝ`,
`P(t < #{i ∈ J : A i}) ≤ exp(-(t - 3 * q * |J|))`. -/
theorem chernoff_upper_tail {ι : Type} [DecidableEq ι] (J : Finset ι)
    (B : ι → Finset ℕ) (hB_prime : ∀ i ∈ J, ∀ p ∈ B i, Nat.Prime p)
    (hB_disj : Set.PairwiseDisjoint (J : Set ι) B)
    (A : ι → ℕ → Prop) [∀ i, DecidablePred (A i)]
    {q t : ℝ} (hq0 : 0 ≤ q) (_ht0 : 0 ≤ t)
    (hA : ∀ i ∈ J, (∑' a : ℕ, if A i a then geoWeight (B i) a else 0) ≤ ENNReal.ofReal q) :
    (∑' m : ℕ, open Classical in
      if t < ((J.filter (fun i => A i (restrictSmooth (B i) m))).card : ℝ)
      then geoWeight (J.biUnion B) m else 0) ≤
    ENNReal.ofReal (Real.exp (-(t - 3 * q * (J.card : ℝ)))) := by
  classical
  let h : ι → ℕ → ℝ≥0∞ := fun i a => if A i a then ENNReal.ofReal 4 else 1
  have hpt : ∀ m : ℕ,
      (if t < ((J.filter (fun i => A i (restrictSmooth (B i) m))).card : ℝ)
        then geoWeight (J.biUnion B) m else 0) ≤
      ENNReal.ofReal (Real.exp (-t)) *
        (geoWeight (J.biUnion B) m * ∏ i ∈ J, h i (restrictSmooth (B i) m)) := by
    intro m
    split_ifs with hlt
    · have hprod_eq : ∏ i ∈ J, h i (restrictSmooth (B i) m) =
          (ENNReal.ofReal 4) ^ (J.filter (fun i => A i (restrictSmooth (B i) m))).card := by
        simp only [h, Finset.prod_ite, Finset.prod_const, mul_one, one_pow]
      rw [hprod_eq, ← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc]
      refine le_mul_of_one_le_right' ?_
      rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
      refine ENNReal.ofReal_le_ofReal ?_
      set c := (J.filter (fun i => A i (restrictSmooth (B i) m))).card
      have h4 : Real.exp (c : ℝ) ≤ (4 : ℝ) ^ c := by
        rw [show Real.exp (c : ℝ) = (Real.exp 1) ^ c by rw [← Real.exp_natCast_mul, mul_one]]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) c
      calc (1 : ℝ) = Real.exp (-t) * Real.exp t := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ Real.exp (-t) * Real.exp (c : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlt.le) (Real.exp_pos _).le
        _ ≤ Real.exp (-t) * (4 : ℝ) ^ c :=
            mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    · exact bot_le
  have hfac : ∀ i ∈ J, ∑' a : ℕ, geoWeight (B i) a * h i a ≤ ENNReal.ofReal (Real.exp (3 * q)) := by
    intro i hi
    have hBi := hB_prime i hi
    have hsplit : ∑' a : ℕ, geoWeight (B i) a * h i a =
        1 + ENNReal.ofReal 3 * ∑' a : ℕ, if A i a then geoWeight (B i) a else 0 := by
      have h1 : ∀ a : ℕ, geoWeight (B i) a * h i a =
          geoWeight (B i) a + ENNReal.ofReal 3 * (if A i a then geoWeight (B i) a else 0) := by
        intro a
        by_cases ha : A i a
        · simp only [h, ha, ↓reduceIte, mul_comm (ENNReal.ofReal 3)]
          rw [show geoWeight (B i) a + geoWeight (B i) a * ENNReal.ofReal 3 =
              geoWeight (B i) a * (1 + ENNReal.ofReal 3) by ring]
          congr 1; norm_num
        · simp [h, ha]
      simp_rw [h1, tsum_add, tsum_geoWeight hBi, ENNReal.tsum_mul_left]
    rw [hsplit]
    calc 1 + ENNReal.ofReal 3 * (∑' a : ℕ, if A i a then geoWeight (B i) a else 0)
        ≤ ENNReal.ofReal 1 + ENNReal.ofReal 3 * ENNReal.ofReal q := by
          simpa using add_le_add_right (mul_le_mul_right (hA i hi) _) 1
      _ = ENNReal.ofReal (1 + 3 * q) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add zero_le_one (by linarith)]
      _ ≤ ENNReal.ofReal (Real.exp (3 * q)) :=
          ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (3 * q)])
  calc _ ≤ ∑' m : ℕ, ENNReal.ofReal (Real.exp (-t)) *
          (geoWeight (J.biUnion B) m * ∏ i ∈ J, h i (restrictSmooth (B i) m)) := tsum_le_tsum hpt
    _ = ENNReal.ofReal (Real.exp (-t)) * ∏ i ∈ J, ∑' a : ℕ, geoWeight (B i) a * h i a := by
        rw [ENNReal.tsum_mul_left, tsum_geoWeight_prod_blocks J B hB_prime hB_disj h]
    _ ≤ ENNReal.ofReal (Real.exp (-t)) * (ENNReal.ofReal (Real.exp (3 * q))) ^ J.card := by
        refine mul_le_mul_right ?_ _
        exact (Finset.prod_le_prod hfac).trans (by rw [Finset.prod_const])
    _ = ENNReal.ofReal (Real.exp (-(t - 3 * q * (J.card : ℝ)))) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_natCast_mul, ← Real.exp_add]
        congr 2; ring

/-- Fewer than `kappaConst * s / 2` high singletons in `I_1..I_s`. -/
def fewHighSingletons (X : ℕ) (θ : ℝ) (s m : ℕ) : Prop :=
  open Classical in
  (((Finset.Icc 1 s).filter fun i => isHighSingleton X θ i m).card : ℝ) < kappaConst * (s : ℝ) / 2

lemma isHighSingleton_restrictSmooth {X i : ℕ} {θ : ℝ} (m : ℕ) :
    isHighSingleton X θ i (restrictSmooth (blockPrimes X θ i) m) ↔ isHighSingleton X θ i m := by
  have hsm := restrictSmooth_isSmooth (S := blockPrimes X θ i) (fun _ hp => blockPrimes_prime hp) m
  have heq : restrictSmooth (blockPrimes X θ i) (restrictSmooth (blockPrimes X θ i) m) =
      restrictSmooth (blockPrimes X θ i) m :=
    restrictSmooth_eq_self (S := blockPrimes X θ i) (fun _ hp => blockPrimes_prime hp) hsm
  simp [isHighSingleton, heq]

/-- Under `geoWeight` on `⋃_{i=1}^s I_i`, having fewer than `kappaConst * s / 2` high singletons
has probability at most `exp(-kappaConst * s / 8)`. -/
theorem geoWeight_fewHighSingletons_le {k C s₀ X s : ℕ} {α θ : ℝ}
    (hGood : GoodX k C α θ s₀ X) (hsJ : s ≤ JBlocks X θ) :
    (∑' m : ℕ, open Classical in
      if fewHighSingletons X θ s m then
        geoWeight ((Finset.Icc 1 s).biUnion (blockPrimes X θ)) m else 0) ≤
      ENNReal.ofReal (Real.exp (-(kappaConst * (s : ℝ) / 8))) := by
  classical
  have hcl := chernoff_lower_tail (Finset.Icc 1 s) (blockPrimes X θ)
    (fun _ _ _ hp => blockPrimes_prime hp)
    (fun i hi j hj hij => blockPrimes_pairwise_disjoint (X := X) (by have := hGood.hX; omega) hGood.hθ0.le i j
      (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1 hij)
    (fun i a => isHighSingleton X θ i a) kappaConst_pos.le
    (fun i hi => highSingleton_prob_ge hGood (Finset.mem_Icc.mp hi).1 ((Finset.mem_Icc.mp hi).2.trans hsJ))
  have hcard : (Finset.Icc 1 s).card = s := by simp
  rw [hcard] at hcl
  refine (le_of_eq ?_).trans hcl
  refine tsum_congr fun m => ?_
  have hfeq : (Finset.Icc 1 s).filter (fun i => isHighSingleton X θ i m) =
      (Finset.Icc 1 s).filter (fun i => isHighSingleton X θ i (restrictSmooth (blockPrimes X θ i) m)) := by
    ext i; simp [isHighSingleton_restrictSmooth]
  simp [fewHighSingletons, hfeq]

/-! ### 3. Exponential moments and `badW` -/


/-! ### 4. Exponential moment of `W_i` and regularity bound (5) -/

noncomputable def blockLogSum (S : Finset ℕ) (y : ℝ) (v : ℕ) : ℝ :=
  (∑ p ∈ S, (v.factorization p : ℝ) * Real.log (p : ℝ)) / Real.log y

lemma blockLogSum_nonneg {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {y : ℝ} (hy : 2 ≤ y) (v : ℕ) :
    0 ≤ blockLogSum S y v := by
  unfold blockLogSum
  have hlogy : 0 < Real.log y := lt_of_lt_of_le (by norm_num) (Erdos25SdnbeModel.half_le_log_two.trans (Real.log_le_log (by norm_num) hy))
  refine div_nonneg (Finset.sum_nonneg fun p hp => ?_) hlogy.le
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (hS p hp).one_le))

lemma exp_moment_blockLogSum_le {S : Finset ℕ} {y : ℝ} (hy : 2 ≤ y)
    (hS : S ⊆ Nat.primesLE ⌊y⌋₊) :
    ∑' m : ℕ, geoWeight S m * ENNReal.ofReal (Real.exp (blockLogSum S y m / 4)) ≤
      ENNReal.ofReal (Real.exp 6) := by
  have hS_prime : ∀ p ∈ S, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp (hS hp)).2
  have hlogy_lo : (1 : ℝ) / 2 ≤ Real.log y := Erdos25SdnbeModel.half_le_log_two.trans (Real.log_le_log (by norm_num) hy)
  have hfl_ge2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor hy
  have hfac_eq : ∀ m : ℕ, ENNReal.ofReal (Real.exp (blockLogSum S y m / 4)) =
      ∏ p ∈ S, ENNReal.ofReal (Real.exp (((m.factorization p : ℝ) * Real.log (p : ℝ)) / (4 * Real.log y))) := by
    intro m
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
      blockLogSum, div_div, div_eq_mul_inv, Finset.sum_mul]
    congr 2; refine Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hfac_eq]
  rw [tsum_geoWeight_prod hS_prime (fun p v => ENNReal.ofReal (Real.exp (((v : ℝ) * Real.log (p : ℝ)) / (4 * Real.log y))))]
  -- Bound each prime factor `≤ exp(log p / (2 (p - 1) log y))`
  have hprime_le : ∀ p ∈ S,
      (∑' k : ℕ, geoProb p k * ENNReal.ofReal (Real.exp (((k : ℝ) * Real.log (p : ℝ)) / (4 * Real.log y)))) ≤
        ENNReal.ofReal (Real.exp (Real.log (p : ℝ) / (2 * ((p : ℝ) - 1) * Real.log y))) := by
    intro p hp
    have hpr := (Nat.mem_primesLE.mp (hS hp)).2
    have hp_le_y : (p : ℝ) ≤ y := (by exact_mod_cast (Nat.mem_primesLE.mp (hS hp)).1 : (p : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le (by linarith))
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    let t := Real.log (p : ℝ) / (4 * Real.log y)
    have ht0 : 0 ≤ t := div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    have ht_le : t ≤ 1 / 4 := by
      dsimp [t]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith [Real.log_le_log (by linarith) hp_le_y]
    have het_le : Real.exp t ≤ 1 + 4 / 3 * t := by
      have h1 := Real.add_one_le_exp (-t)
      have h2 : Real.exp t ≤ (1 - t)⁻¹ := by
        rw [show Real.exp t = (Real.exp (-t))⁻¹ by rw [Real.exp_neg, inv_inv]]
        exact inv_anti₀ (by linarith) (by linarith)
      have h3 : (1 - t)⁻¹ ≤ 1 + 4 / 3 * t := by
        rw [← one_div, div_le_iff₀ (by linarith)]
        nlinarith
      exact h2.trans h3
    have het_le_43 : Real.exp t ≤ 4 / 3 := by linarith
    have hr_lt : (p : ℝ)⁻¹ * Real.exp t < 1 := by
      rw [inv_mul_lt_iff₀ (by linarith)]; linarith
    have hr_nn : 0 ≤ (p : ℝ)⁻¹ * Real.exp t := by positivity
    have hhs := (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left (1 - (p : ℝ)⁻¹)
    have h1mp : 0 ≤ 1 - (p : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
    have hterm_eq : ∀ k : ℕ, geoProb p k * ENNReal.ofReal (Real.exp (((k : ℝ) * Real.log (p : ℝ)) / (4 * Real.log y))) =
        ENNReal.ofReal ((1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹ * Real.exp t) ^ k) := by
      intro k
      unfold geoProb
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow, ← Real.exp_natCast_mul]
      have : (k : ℝ) * t = (k : ℝ) * Real.log (p : ℝ) / (4 * Real.log y) := by dsimp [t]; ring
      rw [this]; ring
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hhs.summable, hhs.tsum_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hval : (1 - (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹ * Real.exp t)⁻¹ =
        1 + (Real.exp t - 1) / ((p : ℝ) - Real.exp t) := by
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      have hd1 : 1 - (p : ℝ)⁻¹ * Real.exp t ≠ 0 := by linarith
      have hd2 : (p : ℝ) - Real.exp t ≠ 0 := by linarith
      field_simp [hp_ne, hd1, hd2]; ring
    rw [hval]
    have hfrac : (Real.exp t - 1) / ((p : ℝ) - Real.exp t) ≤
        Real.log (p : ℝ) / (2 * ((p : ℝ) - 1) * Real.log y) := by
      have hnum : Real.exp t - 1 ≤ 4 / 3 * t := by linarith
      have hden : 2 / 3 * ((p : ℝ) - 1) ≤ (p : ℝ) - Real.exp t := by linarith
      have h1 : (Real.exp t - 1) / ((p : ℝ) - Real.exp t) ≤ 2 * t / ((p : ℝ) - 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have h2 : 2 * t / ((p : ℝ) - 1) = Real.log (p : ℝ) / (2 * ((p : ℝ) - 1) * Real.log y) := by
        dsimp [t]; field_simp; ring
      linarith
    linarith [Real.add_one_le_exp (Real.log (p : ℝ) / (2 * ((p : ℝ) - 1) * Real.log y))]
  calc _ ≤ ∏ p ∈ S, ENNReal.ofReal (Real.exp (Real.log (p : ℝ) / (2 * ((p : ℝ) - 1) * Real.log y))) :=
        Finset.prod_le_prod hprime_le
    _ = ENNReal.ofReal (Real.exp (∑ p ∈ S, Real.log (p : ℝ) / (2 * ((p : ℝ) - 1) * Real.log y))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), Real.exp_sum]
    _ ≤ ENNReal.ofReal (Real.exp 6) := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hrew : (∑ p ∈ S, Real.log (p : ℝ) / (2 * ((p : ℝ) - 1) * Real.log y)) =
            (∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) - 1)) / (2 * Real.log y) := by
          rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]; ring
        rw [hrew, div_le_iff₀ (by linarith)]
        have hsub_le : ∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤
            ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / ((p : ℝ) - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS fun p hp _ => by
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
            exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
        have hmert := sum_primes_log_div_sub_one_le ⌊y⌋₊ (by omega)
        have hlogfl : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log y :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊y⌋₊)) (Nat.floor_le (by linarith))
        have hlog4 : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Erdos25SdnbeModel.log_two_le_one]
        have h1log : 0 ≤ 1 + Real.log (⌊y⌋₊ : ℝ) := by
          have : 0 ≤ Real.log (⌊y⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ⌊y⌋₊))
          linarith
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]


/-- Reference inequality `(5)` for fixed `1 ≤ k ≤ K` under `geoWeight (scalePrimes X θ 0)`. -/
theorem geoWeight_badW_single_k_le {k₀ C s₀ X k : ℕ} {α θ : ℝ}
    (hGood : GoodX k₀ C α θ s₀ X)
    (hk1 : 1 ≤ k) (hkK : k ≤ JBlocks X θ) :
    (∑' m : ℕ, open Classical in
      if kappaConst * (k : ℝ) / 16 <
        (((Finset.range (k + 1)).filter
          (fun i => (D0Const : ℝ) / 2 < blockLogSum (scalePrimes X θ i) (yScale X θ i) m)).card : ℝ)
      then geoWeight (scalePrimes X θ 0) m else 0) ≤
    ENNReal.ofReal (2 * Real.exp (-c1Sec4 * (k : ℝ))) := by
  classical
  have hX : 1 ≤ X := by have := hGood.hX; omega
  have hθ0 : 0 ≤ θ := hGood.hθ0.le
  -- Partition `scalePrimes X θ 0` into `B i` for `i ∈ range (k + 1)`
  let B : ℕ → Finset ℕ := fun i => if i < k then blockPrimes X θ (i + 1) else scalePrimes X θ k
  have hB_sub : ∀ i ∈ Finset.range (k + 1), B i ⊆ scalePrimes X θ i := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp [B]; split_ifs with hlt
    · intro p hp
      have := (Finset.mem_sdiff.mp hp).1
      rwa [show i + 1 - 1 = i by omega] at this
    · have : i = k := by omega
      subst this; exact Finset.Subset.rfl
  have hB_prime : ∀ i ∈ Finset.range (k + 1), ∀ p ∈ B i, Nat.Prime p :=
    fun i hi p hp => scalePrimes_prime (hB_sub i hi hp)
  have hB_disj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ) B := by
    intro i hi j hj hij
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    change Disjoint (B i) (B j); dsimp [B]; split_ifs with h1 h2
    · exact blockPrimes_pairwise_disjoint hX hθ0 (i + 1) (j + 1) (by omega) (by omega) (by omega)
    · exact blockPrimes_disjoint_primesLE hX hθ0 (by omega) (by omega)
    · exact (blockPrimes_disjoint_primesLE hX hθ0 (by omega) (by omega)).symm
    · omega
  have hB_union : (Finset.range (k + 1)).biUnion B = scalePrimes X θ 0 := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨i, _, hpi⟩
      have h1 := hB_sub i (Finset.mem_range.mpr ‹_›) hpi
      have hm := Nat.mem_primesLE.mp h1
      exact Nat.mem_primesLE.mpr ⟨hm.1.trans (Nat.floor_mono (yScale_anti hX hθ0 (Nat.zero_le i))), hm.2⟩
    · intro hp0
      have hpm := Nat.mem_primesLE.mp hp0
      by_cases hpk : p ∈ scalePrimes X θ k
      · exact ⟨k, by omega, by simp [B, hpk]⟩
      · have hex : ∃ i, p ∉ scalePrimes X θ (i + 1) := by
          obtain ⟨t, ht⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
          exact ⟨t, ht ▸ hpk⟩
        let i := Nat.find hex
        have hi_lt : i < k := by
          by_contra hge; push Not at hge
          have h1 := Nat.find_spec hex
          have h2 : Nat.find (p := fun i => p ∉ scalePrimes X θ (i + 1)) hex = i := rfl
          have hle : i ≤ k - 1 := Nat.find_min' hex (by rwa [show k - 1 + 1 = k by omega])
          omega
        refine ⟨i, by omega, ?_⟩
        simp only [B, hi_lt, ↓reduceIte, blockPrimes, show i + 1 - 1 = i by omega, Finset.mem_sdiff]
        refine ⟨?_, Nat.find_spec hex⟩
        by_cases hi0 : i = 0
        · rwa [hi0]
        · have := Nat.find_min hex (m := i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at this
          exact not_not.mp this
  let U : ℕ → ℕ → ℝ := fun i v => blockLogSum (B i) (yScale X θ i) v
  let W : ℕ → ℕ → ℝ := fun i v => blockLogSum (scalePrimes X θ i) (yScale X θ i) v
  have hU_eq_W : ∀ (m : ℕ) (i : ℕ), i ≤ k →
      W i m = if i < k then U i m + W (i + 1) m / (RConst : ℝ) else U i m := by
    intro m i hik
    dsimp [W, U, B]; split_ifs with hlt
    · unfold blockLogSum
      have hsub : scalePrimes X θ (i + 1) ⊆ scalePrimes X θ i := fun p hp =>
        Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono (yScale_anti hX hθ0 (by omega))), (Nat.mem_primesLE.mp hp).2⟩
      have hsdiff : blockPrimes X θ (i + 1) = scalePrimes X θ i \ scalePrimes X θ (i + 1) := by
        unfold blockPrimes scalePrimes; simp [show i + 1 - 1 = i by omega]
      rw [hsdiff, ← Finset.sum_sdiff hsub (f := fun p => (m.factorization p : ℝ) * Real.log (p : ℝ)),
        add_div, log_yScale_succ X θ i, div_div, mul_comm (RConst : ℝ)]
    · have : i = k := by omega
      subst this; rfl
  have hsumW_le : ∀ m : ℕ, ∑ i ∈ Finset.range (k + 1), W i m ≤ 2 * ∑ i ∈ Finset.range (k + 1), U i m := by
    intro m
    have hW_nn : ∀ i ≤ k, 0 ≤ W i m := fun i hik =>
      blockLogSum_nonneg (fun _ hp => scalePrimes_prime hp) (yScale_ge_two_of_le_J hGood (hik.trans hkK)) m
    have hstep : ∑ i ∈ Finset.range (k + 1), W i m ≤
        (∑ i ∈ Finset.range (k + 1), U i m) + (1 / (RConst : ℝ)) * ∑ i ∈ Finset.range (k + 1), W i m := by
      have heq1 : ∑ i ∈ Finset.range (k + 1), W i m =
          (∑ i ∈ Finset.range (k + 1), U i m) + (∑ i ∈ Finset.range k, W (i + 1) m) / (RConst : ℝ) := by
        rw [Finset.sum_range_succ (f := fun i => W i m), Finset.sum_range_succ (f := fun i => U i m)]
        have hk_eq : W k m = U k m := by simpa using hU_eq_W m k le_rfl
        have hlt_eq : ∑ i ∈ Finset.range k, W i m =
            (∑ i ∈ Finset.range k, U i m) + (∑ i ∈ Finset.range k, W (i + 1) m) / (RConst : ℝ) := by
          rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => by
            have hlt := Finset.mem_range.mp hi
            rw [hU_eq_W m i hlt.le]; simp only [hlt, ↓reduceIte, div_eq_mul_inv]
        linarith
      have hshift : ∑ i ∈ Finset.range k, W (i + 1) m ≤ ∑ i ∈ Finset.range (k + 1), W i m := by
        rw [Finset.sum_range_succ']; linarith [hW_nn 0 (Nat.zero_le k)]
      have hR_pos : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
      have hdiv : (∑ i ∈ Finset.range k, W (i + 1) m) / (RConst : ℝ) ≤
          (1 / (RConst : ℝ)) * ∑ i ∈ Finset.range (k + 1), W i m := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hshift hR_pos.le
      linarith
    have hR2 : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), W i m :=
      Finset.sum_nonneg fun i hi => hW_nn i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hinv : (1 / (RConst : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    nlinarith
  have hcnt_le : ∀ m : ℕ,
      (((Finset.range (k + 1)).filter (fun i => (D0Const : ℝ) / 2 < W i m)).card : ℝ) ≤
        (((Finset.range (k + 1)).filter (fun i => (D0Const : ℝ) / 4 < U i m)).card : ℝ) +
        (4 / ((RConst : ℝ) * (D0Const : ℝ))) * ∑ i ∈ Finset.range (k + 1), W i m := by
    intro m
    have hW_nn : ∀ i ≤ k, 0 ≤ W i m := fun i hik =>
      blockLogSum_nonneg (fun _ hp => scalePrimes_prime hp) (yScale_ge_two_of_le_J hGood (hik.trans hkK)) m
    have hR_pos : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
    have hD_pos : (0 : ℝ) < D0Const := by exact_mod_cast D0Const_pos
    have hsub : (Finset.range (k + 1)).filter (fun i => (D0Const : ℝ) / 2 < W i m) ⊆
        (Finset.range (k + 1)).filter (fun i => (D0Const : ℝ) / 4 < U i m) ∪
        (Finset.range k).filter (fun i => (D0Const : ℝ) / 4 < W (i + 1) m / (RConst : ℝ)) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, hW⟩
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hir)
      by_cases hU : (D0Const : ℝ) / 4 < U i m
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hir, hU⟩)
      · push Not at hU
        have heq := hU_eq_W m i hik
        by_cases hlt : i < k
        · simp only [hlt, ↓reduceIte] at heq
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by linarith⟩)
        · simp only [hlt, ↓reduceIte] at heq; linarith
    have hcard_u : ((Finset.range (k + 1)).filter (fun i => (D0Const : ℝ) / 2 < W i m)).card ≤
        ((Finset.range (k + 1)).filter (fun i => (D0Const : ℝ) / 4 < U i m)).card +
        ((Finset.range k).filter (fun i => (D0Const : ℝ) / 4 < W (i + 1) m / (RConst : ℝ))).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hmarkov : (((Finset.range k).filter (fun i => (D0Const : ℝ) / 4 < W (i + 1) m / (RConst : ℝ))).card : ℝ) ≤
        (4 / ((RConst : ℝ) * (D0Const : ℝ))) * ∑ i ∈ Finset.range (k + 1), W i m := by
      calc _ = ∑ _i ∈ (Finset.range k).filter (fun i => (D0Const : ℝ) / 4 < W (i + 1) m / (RConst : ℝ)), (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ (Finset.range k).filter (fun i => (D0Const : ℝ) / 4 < W (i + 1) m / (RConst : ℝ)),
              (4 / ((RConst : ℝ) * (D0Const : ℝ))) * W (i + 1) m := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h1 := (Finset.mem_filter.mp hi).2
            rw [lt_div_iff₀ hR_pos] at h1
            rw [div_mul_eq_mul_div, one_le_div (by positivity)]; nlinarith
        _ ≤ ∑ i ∈ Finset.range k, (4 / ((RConst : ℝ) * (D0Const : ℝ))) * W (i + 1) m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ =>
              mul_nonneg (by positivity) (hW_nn (i + 1) (by have := Finset.mem_range.mp hi; omega))
        _ = (4 / ((RConst : ℝ) * (D0Const : ℝ))) * ∑ i ∈ Finset.range k, W (i + 1) m := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Finset.sum_range_succ']; linarith [hW_nn 0 (Nat.zero_le k)]
    have hcard_r : (((Finset.range (k + 1)).filter (fun i => (D0Const : ℝ) / 2 < W i m)).card : ℝ) ≤
        (((Finset.range (k + 1)).filter (fun i => (D0Const : ℝ) / 4 < U i m)).card : ℝ) +
        (((Finset.range k).filter (fun i => (D0Const : ℝ) / 4 < W (i + 1) m / (RConst : ℝ))).card : ℝ) := by
      exact_mod_cast hcard_u
    linarith
  -- Notice `U i m = U i (restrictSmooth (B i) m)`
  have hU_loc : ∀ i ∈ Finset.range (k + 1), ∀ m : ℕ, U i (restrictSmooth (B i) m) = U i m := by
    intro i hi m
    dsimp [U]; unfold blockLogSum; congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [factorization_restrictSmooth (hB_prime i hi), hp, ↓reduceIte]
  -- Split the target event into (E1) `sum U > 120 k` or (E2) `#{i : U i > D/4} > κ k / 32`
  have hsplit_ev : ∀ m : ℕ,
      (if kappaConst * (k : ℝ) / 16 < (((Finset.range (k + 1)).filter (fun i => (D0Const : ℝ) / 2 < W i m)).card : ℝ)
        then geoWeight (scalePrimes X θ 0) m else 0) ≤
      (if (120 * (k : ℝ)) < ∑ i ∈ Finset.range (k + 1), U i m then geoWeight (scalePrimes X θ 0) m else 0) +
      (if kappaConst * (k : ℝ) / 32 < (((Finset.range (k + 1)).filter (fun i => (D0Const : ℝ) / 4 < U i (restrictSmooth (B i) m))).card : ℝ)
        then geoWeight (scalePrimes X θ 0) m else 0) := by
    intro m
    by_cases h0 : kappaConst * (k : ℝ) / 16 < (((Finset.range (k + 1)).filter (fun i => (D0Const : ℝ) / 2 < W i m)).card : ℝ)
    swap
    · simp only [h0, ↓reduceIte]; exact bot_le
    simp only [h0, ↓reduceIte]
    by_cases h1 : (120 * (k : ℝ)) < ∑ i ∈ Finset.range (k + 1), U i m
    · simp only [h1, ↓reduceIte]; exact le_self_add
    by_cases h2 : kappaConst * (k : ℝ) / 32 < (((Finset.range (k + 1)).filter (fun i => (D0Const : ℝ) / 4 < U i (restrictSmooth (B i) m))).card : ℝ)
    · simp only [h2, ↓reduceIte]; exact le_add_self
    · exfalso; push Not at h1 h2
      have hcnt := hcnt_le m
      have hsw := hsumW_le m
      have hrat := kappa_bound_ratio
      have hfeq : (Finset.range (k + 1)).filter (fun i => (D0Const : ℝ) / 4 < U i (restrictSmooth (B i) m)) =
          (Finset.range (k + 1)).filter (fun i => (D0Const : ℝ) / 4 < U i m) := by
        ext i; simp only [Finset.mem_filter]; exact and_congr_right fun hi => by rw [hU_loc i hi]
      rw [hfeq] at h2
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hC1 : (C1Const : ℝ) = 240 := by unfold C1Const; norm_num
      rw [hC1] at hrat
      have hterm : (4 / ((RConst : ℝ) * (D0Const : ℝ))) * ∑ i ∈ Finset.range (k + 1), W i m ≤
          kappaConst * (k : ℝ) / 32 := by
        calc _ ≤ (4 / ((RConst : ℝ) * (D0Const : ℝ))) * (240 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (4 * 240 / ((RConst : ℝ) * (D0Const : ℝ))) * (k : ℝ) := by ring
          _ ≤ (kappaConst / 32) * (k : ℝ) := mul_le_mul_of_nonneg_right hrat hk_nn
          _ = _ := by ring
      linarith
  -- Bound E1 via `exp((sum U)/4)`
  have hE1 : (∑' m : ℕ, if (120 * (k : ℝ)) < ∑ i ∈ Finset.range (k + 1), U i m
        then geoWeight (scalePrimes X θ 0) m else 0) ≤ ENNReal.ofReal (Real.exp (-c1Sec4 * (k : ℝ))) := by
    have hpt1 : ∀ m : ℕ,
        (if (120 * (k : ℝ)) < ∑ i ∈ Finset.range (k + 1), U i m then geoWeight (scalePrimes X θ 0) m else 0) ≤
        ENNReal.ofReal (Real.exp (-(30 * (k : ℝ)))) *
          (geoWeight ((Finset.range (k + 1)).biUnion B) m *
            ∏ i ∈ Finset.range (k + 1), ENNReal.ofReal (Real.exp (U i (restrictSmooth (B i) m) / 4))) := by
      intro m
      rw [hB_union]
      split_ifs with hlt
      · have hsdiv : ∑ i ∈ Finset.range (k + 1), U i (restrictSmooth (B i) m) / 4 =
            (∑ i ∈ Finset.range (k + 1), U i (restrictSmooth (B i) m)) / 4 := by
          rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
          hsdiv, ← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc]
        refine le_mul_of_one_le_right' ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
        refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
        have heq : ∑ i ∈ Finset.range (k + 1), U i (restrictSmooth (B i) m) =
            ∑ i ∈ Finset.range (k + 1), U i m := Finset.sum_congr rfl fun i hi => hU_loc i hi m
        rw [heq]; linarith
      · exact bot_le
    calc _ ≤ ∑' m : ℕ, ENNReal.ofReal (Real.exp (-(30 * (k : ℝ)))) *
            (geoWeight ((Finset.range (k + 1)).biUnion B) m *
              ∏ i ∈ Finset.range (k + 1), ENNReal.ofReal (Real.exp (U i (restrictSmooth (B i) m) / 4))) :=
          tsum_le_tsum hpt1
      _ = ENNReal.ofReal (Real.exp (-(30 * (k : ℝ)))) *
            ∏ i ∈ Finset.range (k + 1), ∑' a : ℕ, geoWeight (B i) a * ENNReal.ofReal (Real.exp (U i a / 4)) := by
          rw [ENNReal.tsum_mul_left,
            tsum_geoWeight_prod_blocks (Finset.range (k + 1)) B hB_prime hB_disj
              (fun i a => ENNReal.ofReal (Real.exp (U i a / 4)))]
      _ ≤ ENNReal.ofReal (Real.exp (-(30 * (k : ℝ)))) * (ENNReal.ofReal (Real.exp 6)) ^ (k + 1) := by
          refine mul_le_mul_right ?_ _
          refine (Finset.prod_le_prod fun i hi => ?_).trans (by rw [Finset.prod_const, Finset.card_range])
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact exp_moment_blockLogSum_le (yScale_ge_two_of_le_J hGood (hik.trans hkK)) (hB_sub i hi)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_natCast_mul, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          have hc1 := c1Sec4_le_one
          push_cast; nlinarith
  -- Bound E2 via `chernoff_upper_tail` with `q = kappaConst / 2048`
  have hE2 : (∑' m : ℕ, if kappaConst * (k : ℝ) / 32 <
        (((Finset.range (k + 1)).filter (fun i => (D0Const : ℝ) / 4 < U i (restrictSmooth (B i) m))).card : ℝ)
        then geoWeight (scalePrimes X θ 0) m else 0) ≤ ENNReal.ofReal (Real.exp (-c1Sec4 * (k : ℝ))) := by
    rw [← hB_union]
    have hch := chernoff_upper_tail (Finset.range (k + 1)) B hB_prime hB_disj
      (fun i a => (D0Const : ℝ) / 4 < U i a) (q := kappaConst / 2048) (t := kappaConst * (k : ℝ) / 32)
      (by linarith [kappaConst_pos]) (by have := kappaConst_pos; positivity) fun i hi => by
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpt : ∀ a : ℕ, (if (D0Const : ℝ) / 4 < U i a then geoWeight (B i) a else 0) ≤
            ENNReal.ofReal (Real.exp (-((D0Const : ℝ) / 16))) *
              (geoWeight (B i) a * ENNReal.ofReal (Real.exp (U i a / 4))) := by
          intro a; split_ifs with hlt
          · rw [← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc]
            refine le_mul_of_one_le_right' ?_
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
              show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
            exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
          · exact bot_le
        calc _ ≤ ENNReal.ofReal (Real.exp (-((D0Const : ℝ) / 16))) *
                ∑' a : ℕ, geoWeight (B i) a * ENNReal.ofReal (Real.exp (U i a / 4)) := by
              rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum hpt
          _ ≤ ENNReal.ofReal (Real.exp (-((D0Const : ℝ) / 16))) * ENNReal.ofReal (Real.exp 6) :=
              mul_le_mul_right (exp_moment_blockLogSum_le
                (yScale_ge_two_of_le_J hGood (hik.trans hkK)) (hB_sub i hi)) _
          _ ≤ ENNReal.ofReal (kappaConst / 2048) := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
              exact ENNReal.ofReal_le_ofReal exp_tail_le_kappa_div
    refine hch.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    rw [Finset.card_range]; push_cast
    unfold c1Sec4
    have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkp := kappaConst_pos
    nlinarith
  calc _ ≤ (∑' m : ℕ, if (120 * (k : ℝ)) < ∑ i ∈ Finset.range (k + 1), U i m
            then geoWeight (scalePrimes X θ 0) m else 0) +
          (∑' m : ℕ, if kappaConst * (k : ℝ) / 32 <
            (((Finset.range (k + 1)).filter (fun i => (D0Const : ℝ) / 4 < U i (restrictSmooth (B i) m))).card : ℝ)
            then geoWeight (scalePrimes X θ 0) m else 0) := by
        rw [← tsum_add]; exact tsum_le_tsum hsplit_ev
    _ ≤ ENNReal.ofReal (Real.exp (-c1Sec4 * (k : ℝ))) + ENNReal.ofReal (Real.exp (-c1Sec4 * (k : ℝ))) :=
        add_le_add hE1 hE2
    _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring


/-- Bad regularity-weight event on an integer `v`: for some `s₀ ≤ s ≤ J`, strictly more than
`kappaConst * s / 16` of `W_0, ..., W_s` exceed `D0Const / 2`. -/
def badW (X s₀ : ℕ) (θ : ℝ) (v : ℕ) : Prop :=
  open Classical in
  ∃ s ∈ Finset.Icc s₀ (JBlocks X θ),
    kappaConst * (s : ℝ) / 16 <
      (((Finset.range (s + 1)).filter
        (fun i => (D0Const : ℝ) / 2 < blockLogSum (scalePrimes X θ i) (yScale X θ i) v)).card : ℝ)

theorem badW_iff_smoothPart {X s₀ : ℕ} {θ : ℝ} (hX : 1 ≤ X) (hθ0 : 0 ≤ θ) (v : ℕ) :
    badW X s₀ θ v ↔ badW X s₀ θ (smoothPart ⌊yScale X θ 0⌋₊ v) := by
  classical
  unfold badW
  refine exists_congr fun s => and_congr_right fun _ => ?_
  have hfeq : (Finset.range (s + 1)).filter
        (fun i => (D0Const : ℝ) / 2 < blockLogSum (scalePrimes X θ i) (yScale X θ i) v) =
      (Finset.range (s + 1)).filter
        (fun i => (D0Const : ℝ) / 2 < blockLogSum (scalePrimes X θ i) (yScale X θ i) (smoothPart ⌊yScale X θ 0⌋₊ v)) := by
    ext i; simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    have heq : blockLogSum (scalePrimes X θ i) (yScale X θ i) (smoothPart ⌊yScale X θ 0⌋₊ v) =
        blockLogSum (scalePrimes X θ i) (yScale X θ i) v := by
      unfold blockLogSum; congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have h1 := Nat.mem_primesLE.mp hp
      have hp0 : p ∈ Nat.primesLE ⌊yScale X θ 0⌋₊ :=
        Nat.mem_primesLE.mpr ⟨h1.1.trans (Nat.floor_mono (yScale_anti hX hθ0 (Nat.zero_le i))), h1.2⟩
      simp only [factorization_smoothPart, hp0, ↓reduceIte]
    rw [heq]
  rw [hfeq]

/-- Transfer `badW` to `ν_X` (Section 4 of `25/9sdnbe`). -/
theorem nuX_badW_le {k C s₀ X c : ℕ} {α θ : ℝ}
    (hGood : GoodX k C α θ s₀ X) :
    nuX X (fun n => badW X s₀ θ (n + c)) ≤
      ENNReal.ofReal (2 * α + 64000 * (θ / α) + (2359296 / c1Sec4) * Real.exp (-c1Sec4 * (s₀ : ℝ))) := by
  classical
  have hX : 2 ≤ X := by have := hGood.hX; omega
  have hα0 := hGood.hα0
  have hθ0 := hGood.hθ0
  have hθ_lt_α : θ < α := by
    have h1 := (lt_div_iff₀ (by unfold B1Const; norm_num)).mp hGood.hθ
    have hB : (4 * (B1Const : ℝ)) = 2560 := by unfold B1Const; norm_num
    rw [hB] at h1
    linarith only [h1, hθ0]
  set y₀ := yScale X θ 0
  let W₀ := ⌊y₀⌋₊
  have hy₀_ge2 : (2 : ℝ) ≤ y₀ := yScale_ge_two_of_le_J hGood (Nat.zero_le _)
  have hW₀2 : 2 ≤ W₀ := Nat.le_floor hy₀_ge2
  have hlogy₀_eq : Real.log y₀ = θ * Real.log (X : ℝ) := by rw [log_yScale, pow_zero, div_one]; rfl
  have hlogy₀_lo : (1 : ℝ) / 2 ≤ Real.log y₀ := half_le_log_two'.trans (Real.log_le_log (by norm_num) hy₀_ge2)
  have hlogW₀_lo : Real.log y₀ / 2 ≤ Real.log (W₀ : ℝ) := half_log_le_log_floor hy₀_ge2
  have hlogX_lo : (10000 : ℝ) ≤ Real.log (X : ℝ) := hGood.hL_ge
  have hαlogX_ge : (2 : ℝ) ≤ α * Real.log (X : ℝ) := by
    have h1 : (100 : ℝ) ≤ θ * Real.log (X : ℝ) := by rw [← hlogy₀_eq]; exact hGood.hy0_log
    nlinarith only [h1, hθ_lt_α, hlogX_lo]
  have hgeo_badW : (∑' m : ℕ, if badW X s₀ θ m then geoWeight (scalePrimes X θ 0) m else 0) ≤
      ENNReal.ofReal ((4 / c1Sec4) * Real.exp (-c1Sec4 * (s₀ : ℝ))) := by
    set J := JBlocks X θ
    have hpt : ∀ m : ℕ, (if badW X s₀ θ m then geoWeight (scalePrimes X θ 0) m else 0) ≤
        ∑ s ∈ Finset.Icc s₀ J,
          if kappaConst * (s : ℝ) / 16 <
            (((Finset.range (s + 1)).filter
              (fun i => (D0Const : ℝ) / 2 < blockLogSum (scalePrimes X θ i) (yScale X θ i) m)).card : ℝ)
          then geoWeight (scalePrimes X θ 0) m else 0 := by
      intro m; split_ifs with hb
      · rcases hb with ⟨s, hsI, hlt⟩
        have := Finset.single_le_sum (f := fun s : ℕ =>
          if kappaConst * (s : ℝ) / 16 <
            (((Finset.range (s + 1)).filter
              (fun i => (D0Const : ℝ) / 2 < blockLogSum (scalePrimes X θ i) (yScale X θ i) m)).card : ℝ)
          then geoWeight (scalePrimes X θ 0) m else 0) (fun _ _ => bot_le) hsI
        simpa [hlt] using this
      · exact bot_le
    calc _ ≤ ∑ s ∈ Finset.Icc s₀ J, ∑' m : ℕ,
            if kappaConst * (s : ℝ) / 16 <
              (((Finset.range (s + 1)).filter
                (fun i => (D0Const : ℝ) / 2 < blockLogSum (scalePrimes X θ i) (yScale X θ i) m)).card : ℝ)
            then geoWeight (scalePrimes X θ 0) m else 0 := by
          refine (tsum_le_tsum hpt).trans_eq ?_
          exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
      _ ≤ ∑ s ∈ Finset.Icc s₀ J, ENNReal.ofReal (2 * Real.exp (-c1Sec4 * (s : ℝ))) :=
          Finset.sum_le_sum fun s hs => geoWeight_badW_single_k_le hGood
            (hGood.hs0.trans (Finset.mem_Icc.mp hs).1) (Finset.mem_Icc.mp hs).2
      _ = ENNReal.ofReal (2 * ∑ s ∈ Finset.Icc s₀ J, Real.exp (-c1Sec4 * (s : ℝ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.mul_sum]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hse := sum_exp_neg_Icc_le c1Sec4_pos c1Sec4_le_one s₀ J
          calc 2 * ∑ s ∈ Finset.Icc s₀ J, Real.exp (-c1Sec4 * (s : ℝ))
              ≤ 2 * (2 / c1Sec4 * Real.exp (-c1Sec4 * (s₀ : ℝ))) := by linarith
            _ = 4 / c1Sec4 * Real.exp (-c1Sec4 * (s₀ : ℝ)) := by ring
  let ncut := ⌊Real.exp (α * Real.log (X : ℝ))⌋₊
  let scales := (Finset.range (Nat.log 2 X + 1)).filter (fun a => Real.exp (α * Real.log (X : ℝ)) < ((2 ^ (a + 1) : ℕ) : ℝ))
  have hsplit : nuX X (fun n => badW X s₀ θ (n + c)) ≤
      nuX X (fun n => n ≤ ncut) +
      nuX X (fun n => ∃ a ∈ scales, 2 ^ a ≤ n ∧ n < 2 ^ (a + 1) ∧ 2 ^ a ≤ (smoothPart W₀ (n + c)) ^ 2) +
      nuX X (fun n => ∃ a ∈ scales, 2 ^ a ≤ n ∧ n < 2 ^ (a + 1) ∧ (smoothPart W₀ (n + c)) ^ 2 < 2 ^ a ∧
        badW X s₀ θ (smoothPart W₀ (n + c))) := by
    have h1 := nuX_mono (X := X) (E₁ := fun n => badW X s₀ θ (n + c))
      (E₂ := fun n => (n ≤ ncut ∨ ∃ a ∈ scales, 2 ^ a ≤ n ∧ n < 2 ^ (a + 1) ∧ 2 ^ a ≤ (smoothPart W₀ (n + c)) ^ 2) ∨
        ∃ a ∈ scales, 2 ^ a ≤ n ∧ n < 2 ^ (a + 1) ∧ (smoothPart W₀ (n + c)) ^ 2 < 2 ^ a ∧
          badW X s₀ θ (smoothPart W₀ (n + c))) fun n hn1 hnX hb => by
      by_cases hle : n ≤ ncut
      · exact Or.inl (Or.inl hle)
      · push Not at hle
        have hn_gt : Real.exp (α * Real.log (X : ℝ)) < (n : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hle)
        let a := Nat.log 2 n
        have ha_lo : 2 ^ a ≤ n := Nat.pow_log_le_self 2 (by omega)
        have ha_hi : n < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
        have ha_sc : a ∈ scales := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hnX)),
            hn_gt.trans (by exact_mod_cast ha_hi)⟩
        by_cases hsq : 2 ^ a ≤ (smoothPart W₀ (n + c)) ^ 2
        · exact Or.inl (Or.inr ⟨a, ha_sc, ha_lo, ha_hi, hsq⟩)
        · push Not at hsq
          exact Or.inr ⟨a, ha_sc, ha_lo, ha_hi, hsq, (badW_iff_smoothPart (by omega) hθ0.le (n + c)).mp hb⟩
    exact h1.trans ((nuX_or_le _ _).trans (add_le_add_left (nuX_or_le _ _) _))
  have hp1 : nuX X (fun n => n ≤ ncut) ≤ ENNReal.ofReal (2 * α) := by
    by_cases hnc : 1 ≤ ncut
    · have hsub : (Finset.Icc 1 X).filter (fun n => n ≤ ncut) ⊆ Finset.Icc 1 ncut := fun n hn => by
        rcases Finset.mem_filter.mp hn with ⟨hI, hle⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hle⟩
      rw [nuX_eq_sum_ite]
      calc _ ≤ ∑ n ∈ Finset.Icc 1 ncut, ENNReal.ofReal ((n : ℝ) * Real.log (X : ℝ))⁻¹ :=
            Finset.sum_le_sum_of_subset hsub
        _ = ENNReal.ofReal ((∑ n ∈ Finset.Icc 1 ncut, (n : ℝ)⁻¹) / Real.log (X : ℝ)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), div_eq_mul_inv, Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ENNReal.ofReal (2 * α) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_le_iff₀ (by linarith)]
            have hs := sum_inv_Icc_one_le ncut hnc
            have hlog_nc : Real.log (ncut : ℝ) ≤ α * Real.log (X : ℝ) := by
              calc Real.log (ncut : ℝ) ≤ Real.log (Real.exp (α * Real.log (X : ℝ))) :=
                    Real.log_le_log (by exact_mod_cast (by omega : 0 < ncut)) (Nat.floor_le (Real.exp_pos _).le)
                _ = α * Real.log (X : ℝ) := Real.log_exp _
            linarith
    · rw [nuX_eq_zero]; exact bot_le
      intro n hn1 _ hle; omega
  have hsc_card : (scales.card : ℝ) ≤ 4 * Real.log (X : ℝ) := by
    have h1 : scales.card ≤ Nat.log 2 X + 1 := (Finset.card_filter_le _ _).trans (by simp)
    have h2 : ((Nat.log 2 X : ℕ) : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) :=
      nat_log_two_le_mul_log (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
    have hlog2 := half_le_log_two'
    have h1r : (scales.card : ℝ) ≤ (Nat.log 2 X : ℝ) + 1 := by exact_mod_cast h1
    nlinarith
  have hW₀10 : ∀ a ∈ scales, W₀ ^ 10 ≤ 2 * 2 ^ a := fun a ha => by
    have hgt := (Finset.mem_filter.mp ha).2
    have h1 : (W₀ : ℝ) ^ 10 ≤ y₀ ^ 10 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) 10
    have h2 : y₀ ^ 10 ≤ Real.exp (α * Real.log (X : ℝ)) := by
      have hpow : y₀ ^ 10 ≤ y₀ ^ (2 * B0Const + 10) := pow_le_pow_right₀ (by linarith) (by omega)
      have := hGood.hXα_y0
      change y₀ ^ (2 * B0Const + 10) * 16 ≤ Real.exp (α * Real.log (X : ℝ)) at this
      linarith [pow_nonneg (by linarith : 0 ≤ y₀) (2 * B0Const + 10)]
    have h3 : (W₀ : ℝ) ^ 10 < ((2 * 2 ^ a : ℕ) : ℝ) := by
      have : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
      rw [← this]; linarith
    have : W₀ ^ 10 < 2 * 2 ^ a := by exact_mod_cast h3
    omega
  have hp2 : nuX X (fun n => ∃ a ∈ scales, 2 ^ a ≤ n ∧ n < 2 ^ (a + 1) ∧ 2 ^ a ≤ (smoothPart W₀ (n + c)) ^ 2) ≤
      ENNReal.ofReal (64000 * (θ / α)) := by
    refine (nuX_exists_le _ _).trans ?_
    calc _ ≤ ∑ _a ∈ scales, ENNReal.ofReal (16000 * (θ / α) / Real.log (X : ℝ)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          let H := 2 ^ a
          have hH_pos : 0 < H := pow_pos (by norm_num) a
          have hH_r : (0 : ℝ) < H := by exact_mod_cast hH_pos
          have h2H_eq : 2 ^ (a + 1) = 2 * H := by dsimp [H]; rw [pow_succ]; ring
          set S₂ := (Finset.Ico H (2 * H)).filter (fun h => H ≤ (smoothPart W₀ (h + c)) ^ 2)
          have hsub : (Finset.Icc 1 X).filter (fun n => 2 ^ a ≤ n ∧ n < 2 ^ (a + 1) ∧ 2 ^ a ≤ (smoothPart W₀ (n + c)) ^ 2) ⊆ S₂ :=
            fun n hn => by
              rcases Finset.mem_filter.mp hn with ⟨_, h1, h2, h3⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2H_eq ▸ h2⟩, h3⟩
          have hstep := nuX_le_card_mul (X := X)
            (E := fun n => 2 ^ a ≤ n ∧ n < 2 ^ (a + 1) ∧ 2 ^ a ≤ (smoothPart W₀ (n + c)) ^ 2)
            (w := ENNReal.ofReal ((H : ℝ) * Real.log (X : ℝ))⁻¹) fun n _ _ h =>
              ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) (by
                have : (H : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.1
                nlinarith))
          refine hstep.trans ((mul_le_mul_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) _).trans ?_)
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have htl := smooth_part_tail H W₀ c hW₀2 (hW₀10 a ha)
          have hlog2H : α * Real.log (X : ℝ) < Real.log ((2 : ℝ) * (H : ℝ)) := by
            rw [← Real.log_exp (α * Real.log (X : ℝ))]
            refine Real.log_lt_log (Real.exp_pos _) ?_
            have := (Finset.mem_filter.mp ha).2
            rw [h2H_eq] at this; exact_mod_cast this
          rw [Real.log_mul (by norm_num) hH_r.ne'] at hlog2H
          have hlogH_lo : α * Real.log (X : ℝ) / 2 ≤ Real.log (H : ℝ) := by linarith [log_two_le_one']
          have hlogW₀_le : Real.log (W₀ : ℝ) ≤ θ * Real.log (X : ℝ) := by
            rw [← hlogy₀_eq]
            exact Real.log_le_log (by exact_mod_cast (by omega : 0 < W₀)) (Nat.floor_le (by linarith))
          have hq : Real.log (W₀ : ℝ) / Real.log (H : ℝ) ≤ 2 * (θ / α) := by
            rw [div_le_iff₀ (by linarith)]
            have : 2 * (θ / α) * (α * Real.log (X : ℝ) / 2) = θ * Real.log (X : ℝ) := by field_simp
            have hnn : 0 ≤ 2 * (θ / α) := by positivity
            nlinarith
          have hq1 : θ / α ≤ 1 := by rw [div_le_one hα0]; exact hθ_lt_α.le
          have hq2 : (Real.log (W₀ : ℝ) / Real.log (H : ℝ)) ^ 2 ≤ 4 * (θ / α) := by
            have h0 := pow_le_pow_left₀ (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W₀))) (by linarith)) hq 2
            have hsq : (θ / α) ^ 2 ≤ θ / α := by nlinarith [show 0 ≤ θ / α by positivity]
            linarith
          calc (S₂.card : ℝ) * ((H : ℝ) * Real.log (X : ℝ))⁻¹
              ≤ (4000 * (H : ℝ) * (Real.log (W₀ : ℝ) / Real.log (H : ℝ)) ^ 2) * ((H : ℝ) * Real.log (X : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right htl (by positivity)
            _ = 4000 * (Real.log (W₀ : ℝ) / Real.log (H : ℝ)) ^ 2 / Real.log (X : ℝ) := by field_simp
            _ ≤ 16000 * (θ / α) / Real.log (X : ℝ) := div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ = (scales.card : ℝ≥0∞) * ENNReal.ofReal (16000 * (θ / α) / Real.log (X : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (scales.card : ℝ) * (16000 * (θ / α) / Real.log (X : ℝ))
              ≤ (4 * Real.log (X : ℝ)) * (16000 * (θ / α) / Real.log (X : ℝ)) :=
                mul_le_mul_of_nonneg_right hsc_card (by positivity)
            _ = 64000 * (θ / α) := by field_simp; ring
  have hp3 : nuX X (fun n => ∃ a ∈ scales, 2 ^ a ≤ n ∧ n < 2 ^ (a + 1) ∧ (smoothPart W₀ (n + c)) ^ 2 < 2 ^ a ∧
        badW X s₀ θ (smoothPart W₀ (n + c))) ≤
      ENNReal.ofReal ((2359296 / c1Sec4) * Real.exp (-c1Sec4 * (s₀ : ℝ))) := by
    refine (nuX_exists_le _ _).trans ?_
    calc _ ≤ ∑ _a ∈ scales, ENNReal.ofReal (147456 / Real.log (X : ℝ)) *
            ENNReal.ofReal ((4 / c1Sec4) * Real.exp (-c1Sec4 * (s₀ : ℝ))) := by
          refine Finset.sum_le_sum fun a ha => ?_
          let H := 2 ^ a
          have hH_pos : 0 < H := pow_pos (by norm_num) a
          have hH_r : (0 : ℝ) < H := by exact_mod_cast hH_pos
          have h2H_eq : 2 ^ (a + 1) = 2 * H := by dsimp [H]; rw [pow_succ]; ring
          set Sset := (Finset.Icc 1 H).filter (fun s => IsSmooth (scalePrimes X θ 0) s ∧ badW X s₀ θ s ∧ s ^ 2 < H)
          have hcov_s : nuX X (fun n => H ≤ n ∧ n < 2 ^ (a + 1) ∧ (smoothPart W₀ (n + c)) ^ 2 < H ∧
                badW X s₀ θ (smoothPart W₀ (n + c))) ≤
              ∑ s ∈ Sset, nuX X (fun n => H ≤ n ∧ n < 2 * H ∧ smoothPart W₀ (n + c) = s) := by
            refine (nuX_mono fun n _ _ ⟨h1, h2, h3, h4⟩ => ?_).trans (nuX_exists_le _ _)
            set s := smoothPart W₀ (n + c)
            have hs_sm : IsSmooth (scalePrimes X θ 0) s := smoothPart_isSmooth W₀ (n + c)
            have hs_le : s ≤ H := by
              have : s ≤ s ^ 2 := by nlinarith [hs_sm.1]
              omega
            exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_sm.1, hs_le⟩, hs_sm, h4, h3⟩,
              h1, h2H_eq ▸ h2, rfl⟩
          refine hcov_s.trans ?_
          calc _ ≤ ∑ s ∈ Sset, ENNReal.ofReal (147456 / Real.log (X : ℝ)) * geoWeight (scalePrimes X θ 0) s := by
                refine Finset.sum_le_sum fun s hs => ?_
                rcases Finset.mem_filter.mp hs with ⟨_, hs_sm, _, hs2⟩
                set S₂ := (Finset.Ico H (2 * H)).filter (fun h => smoothPart W₀ (h + c) = s)
                have hsub : (Finset.Icc 1 X).filter (fun n => H ≤ n ∧ n < 2 * H ∧ smoothPart W₀ (n + c) = s) ⊆ S₂ :=
                  fun n hn => by
                    rcases Finset.mem_filter.mp hn with ⟨_, h1, h2, h3⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, h3⟩
                have hstep := nuX_le_card_mul (X := X)
                  (E := fun n => H ≤ n ∧ n < 2 * H ∧ smoothPart W₀ (n + c) = s)
                  (w := ENNReal.ofReal ((H : ℝ) * Real.log (X : ℝ))⁻¹) fun n _ _ h =>
                    ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) (by
                      have : (H : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.1
                      nlinarith))
                refine hstep.trans ((mul_le_mul_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) _).trans ?_)
                rw [geoWeight_eq_inv_mul_prod (fun _ hp => scalePrimes_prime hp) hs_sm, scalePrimes,
                  prod_one_sub_inv_primesLE, ← ENNReal.ofReal_natCast,
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                have hpt := smooth_part_pointwise H W₀ c s hW₀2 (hW₀10 a ha) hs_sm.1 (by omega)
                have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs_sm.1
                have hepy := (eulerProd_floor_bounds hy₀_ge2).2
                have hep_pos := eulerProd_pos W₀
                calc (S₂.card : ℝ) * ((H : ℝ) * Real.log (X : ℝ))⁻¹
                    ≤ (6 * (H : ℝ) / ((s : ℝ) * Real.log (W₀ : ℝ))) * ((H : ℝ) * Real.log (X : ℝ))⁻¹ :=
                      mul_le_mul_of_nonneg_right hpt (by positivity)
                  _ = 6 / ((s : ℝ) * Real.log (W₀ : ℝ) * Real.log (X : ℝ)) := by field_simp
                  _ ≤ 147456 / Real.log (X : ℝ) * ((s : ℝ)⁻¹ * (eulerProd W₀)⁻¹) := by
                      have hrhs : 147456 / Real.log (X : ℝ) * ((s : ℝ)⁻¹ * (eulerProd W₀)⁻¹) =
                          147456 / ((s : ℝ) * eulerProd W₀ * Real.log (X : ℝ)) := by ring
                      have hlogW₀_pos : 0 < Real.log (W₀ : ℝ) := by linarith
                      rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
                      change 6 * ((s : ℝ) * eulerProd ⌊y₀⌋₊ * Real.log (X : ℝ)) ≤
                        147456 * ((s : ℝ) * Real.log (W₀ : ℝ) * Real.log (X : ℝ))
                      have hfac : 0 ≤ (s : ℝ) * Real.log (X : ℝ) := by positivity
                      nlinarith
            _ = ENNReal.ofReal (147456 / Real.log (X : ℝ)) * ∑ s ∈ Sset, geoWeight (scalePrimes X θ 0) s :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ _ := by
                refine mul_le_mul_right ?_ _
                calc ∑ s ∈ Sset, geoWeight (scalePrimes X θ 0) s
                    = ∑ s ∈ Sset, if badW X s₀ θ s then geoWeight (scalePrimes X θ 0) s else 0 :=
                      Finset.sum_congr rfl fun s hs => by simp [(Finset.mem_filter.mp hs).2.2.1]
                  _ ≤ ∑' s : ℕ, if badW X s₀ θ s then geoWeight (scalePrimes X θ 0) s else 0 := sum_le_tsum Sset
                  _ ≤ _ := hgeo_badW
      _ = (scales.card : ℝ≥0∞) * (ENNReal.ofReal (147456 / Real.log (X : ℝ)) *
            ENNReal.ofReal ((4 / c1Sec4) * Real.exp (-c1Sec4 * (s₀ : ℝ)))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hrest : 0 ≤ (4 / c1Sec4) * Real.exp (-c1Sec4 * (s₀ : ℝ)) := by have := c1Sec4_pos; positivity
          have h1 : (scales.card : ℝ) * (147456 / Real.log (X : ℝ)) ≤ 4 * 147456 := by
            calc _ ≤ (4 * Real.log (X : ℝ)) * (147456 / Real.log (X : ℝ)) :=
                  mul_le_mul_of_nonneg_right hsc_card (by positivity)
              _ = 4 * 147456 := by field_simp
          calc (scales.card : ℝ) * (147456 / Real.log (X : ℝ) * ((4 / c1Sec4) * Real.exp (-c1Sec4 * (s₀ : ℝ))))
              = ((scales.card : ℝ) * (147456 / Real.log (X : ℝ))) * ((4 / c1Sec4) * Real.exp (-c1Sec4 * (s₀ : ℝ))) := by ring
            _ ≤ (4 * 147456) * ((4 / c1Sec4) * Real.exp (-c1Sec4 * (s₀ : ℝ))) := mul_le_mul_of_nonneg_right h1 hrest
            _ = _ := by ring
  refine hsplit.trans ((add_le_add (add_le_add hp1 hp2) hp3).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by have := c1Sec4_pos; positivity)]

end Erdos25SdnbeRegularity
