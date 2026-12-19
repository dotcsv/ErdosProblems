/-
Copyright 2026 Formalization of Erdős Problem 25 Submission 9sdnbe (Model & Parameters).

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

public import Erdos25Sdnbe.Arith
public import Erdos25Sdnbe.Smooth
public import Erdos25Sdnbe.Geo
public import Erdos25Sdnbe.Sieve
public import Erdos25Sdnbe.Density
public import Erdos25Sdnbe.Units
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Parameters, Scales, Unit Tuples, and Induction Hypothesis (`25/9sdnbe`)

Defines:
- Absolute constants `uConst = 2^50`, `RConst = uConst^4`, `D0Const = uConst^3`, `C1Const = 240`,
  `logR`, `kappaConst = logR / (196608 * RConst)`, `gammaConst = kappaConst / 4`,
  `etaConst k = 2^{-(k+2)}`.
- Scales `yScale X θ i = exp(θ * log X / R^i)`, `JBlocks X θ`, `blockPrimes X θ i`,
  `wScale X = ⌊exp(log (log X) / 4)⌋₊`, `precMax X p = max 1 ⌊5 * log (log X) / log p⌋₊`,
  `lowPrimes X`, `GMod X`.
- Bundled asymptotic predicate `GoodX k C α θ s₀ X` and `exists_goodX` (Gap 4 fix).
- `UnitTuple` (represented as `entries : Finset (ℕ × ℕ × ℕ × ℕ)`), validity `(1)`, `validTuples`,
  `restrict`, `Be`, `De`, `ue`, `Dplus`, `Dminus`, `UType X`, `unitMatches`, `IsValidTest`,
  `fTest`, `expF`, `hitsCond2`, and the induction statement `MainInd k` for equation `(3)`.
-/

@[expose] public section

open scoped BigOperators ENNReal Classical
open Finset Erdos25Arith Erdos25Smooth Erdos25Geo Erdos25SdnbeSieve Erdos25SdnbeDensity Erdos25SdnbeUnits

namespace Erdos25SdnbeModel

/-! ### 1. Absolute constants -/

def uConst : ℕ := 2 ^ 50
def RConst : ℕ := uConst ^ 4
def D0Const : ℕ := uConst ^ 3
def C1Const : ℕ := 240

noncomputable def logR : ℝ := Real.log (RConst : ℝ)
noncomputable def kappaConst : ℝ := logR / (196608 * (RConst : ℝ))
noncomputable def gammaConst : ℝ := kappaConst / 4
noncomputable def etaConst (k : ℕ) : ℝ := ((2 : ℝ) ^ (k + 2))⁻¹

lemma uConst_pos : 0 < uConst := by unfold uConst; positivity
lemma uConst_ge_16 : 16 ≤ uConst := by unfold uConst; norm_num
lemma RConst_ge_two : 2 ≤ RConst := by
  have : 2 ^ 4 ≤ uConst ^ 4 := Nat.pow_le_pow_left (by unfold uConst; norm_num) 4
  exact le_trans (by norm_num) this
lemma RConst_pos : 0 < RConst := by linarith [RConst_ge_two]
lemma D0Const_pos : 0 < D0Const := pow_pos uConst_pos 3
lemma D0Const_ge_16 : 16 ≤ D0Const :=
  le_trans (by norm_num) (Nat.pow_le_pow_left uConst_ge_16 3)
lemma D0Const_ge_B1 : B1Const ≤ D0Const :=
  le_trans (by unfold B1Const; norm_num) (Nat.pow_le_pow_left uConst_ge_16 3)
lemma D0Const_succ_le_RConst : D0Const + 1 ≤ RConst := by
  have h1 : D0Const * uConst = RConst := by unfold D0Const RConst; ring
  have h2 := uConst_ge_16
  have h3 := D0Const_pos
  nlinarith
lemma D0Const_le_RConst : D0Const ≤ RConst := by linarith [D0Const_succ_le_RConst]

lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
lemma log_two_le_three_quarters : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
lemma log_two_le_one : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
lemma log_two_pos : (0 : ℝ) < Real.log 2 := by linarith [half_le_log_two]

lemma logR_eq : logR = 200 * Real.log 2 := by
  have hR : (RConst : ℝ) = (2 : ℝ) ^ (200 : ℕ) := by unfold RConst uConst; norm_num
  rw [logR, hR, Real.log_pow]; norm_num

lemma logR_ge_100 : (100 : ℝ) ≤ logR := by rw [logR_eq]; linarith [half_le_log_two]
lemma logR_pos : 0 < logR := by linarith [logR_ge_100]
lemma kappaConst_pos : 0 < kappaConst := by
  unfold kappaConst
  have : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
  have := logR_pos; positivity
lemma kappaConst_le_one : kappaConst ≤ 1 := by
  unfold kappaConst
  have hR : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
  have hlog : logR ≤ 200 := by rw [logR_eq]; linarith [log_two_le_one]
  rw [div_le_one (by positivity)]; linarith
lemma gammaConst_pos : 0 < gammaConst := by unfold gammaConst; linarith [kappaConst_pos]
lemma etaConst_pos (k : ℕ) : 0 < etaConst k := by unfold etaConst; positivity
lemma etaConst_le_half_pow (k : ℕ) : etaConst k ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := by
  unfold etaConst
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

/-! ### 2. Scales, blocks, and low-prime precision -/

noncomputable def logX (X : ℕ) : ℝ := Real.log (X : ℝ)
noncomputable def loglogX (X : ℕ) : ℝ := Real.log (logX X)

/-- Block boundary `y_i = X^{θ R^{-i}} = exp(θ * log X / R^i)`. -/
noncomputable def yScale (X : ℕ) (θ : ℝ) (i : ℕ) : ℝ :=
  Real.exp (θ * logX X / (RConst : ℝ) ^ i)

/-- Number of blocks `J`: largest `j` with `R^j ≤ θ * √(log X)`, so `log y_J ≥ √(log X)`. -/
noncomputable def JBlocks (X : ℕ) (θ : ℝ) : ℕ :=
  if 0 < θ ∧ 1 ≤ θ ^ 2 * logX X then
    ⌊(Real.log θ + loglogX X / 2) / logR⌋₊
  else 0

/-- Prime block `I_i = (y_i, y_{i-1}] ∩ primes` for `i ≥ 1`. -/
noncomputable def blockPrimes (X : ℕ) (θ : ℝ) (i : ℕ) : Finset ℕ :=
  Nat.primesLE ⌊yScale X θ (i - 1)⌋₊ \ Nat.primesLE ⌊yScale X θ i⌋₊

/-- Low-prime cutoff `w = ⌊L^{1/4}⌋₊`. -/
noncomputable def wScale (X : ℕ) : ℕ := ⌊Real.exp (loglogX X / 4)⌋₊

/-- Primes through `w`. -/
noncomputable def lowPrimes (X : ℕ) : Finset ℕ := Nat.primesLE (wScale X)

/-- Maximum unit digit precision at prime `p` (`≥ 1`). -/
noncomputable def precMax (X p : ℕ) : ℕ := max 1 ⌊5 * loglogX X / Real.log (p : ℝ)⌋₊

/-- Low-prime modulus `G = ∏_{p ≤ w} p^{precMax X p}`. -/
noncomputable def GMod (X : ℕ) : ℕ := ∏ p ∈ lowPrimes X, p ^ precMax X p

lemma precMax_pos (X p : ℕ) : 1 ≤ precMax X p := le_max_left _ _

lemma log_yScale (X : ℕ) (θ : ℝ) (i : ℕ) :
    Real.log (yScale X θ i) = θ * logX X / (RConst : ℝ) ^ i := Real.log_exp _

lemma yScale_pos (X : ℕ) (θ : ℝ) (i : ℕ) : 0 < yScale X θ i := Real.exp_pos _

lemma yScale_eq_pow_R (X : ℕ) (θ : ℝ) (i : ℕ) :
    yScale X θ i = (yScale X θ (i + 1)) ^ RConst := by
  unfold yScale
  rw [← Real.exp_natCast_mul]
  congr 1
  have hR : (RConst : ℝ) ≠ 0 := by exact_mod_cast RConst_pos.ne'
  rw [pow_succ]; field_simp [hR]

lemma yScale_anti {X : ℕ} {θ : ℝ} (hX : 1 ≤ X) (hθ : 0 ≤ θ) {i j : ℕ} (hij : i ≤ j) :
    yScale X θ j ≤ yScale X θ i := by
  unfold yScale
  apply Real.exp_le_exp.mpr
  have hL : 0 ≤ logX X := Real.log_nonneg (by exact_mod_cast hX)
  have hR1 : (1 : ℝ) ≤ RConst := by exact_mod_cast RConst_pos
  have hRp : (RConst : ℝ) ^ i ≤ (RConst : ℝ) ^ j := pow_le_pow_right₀ hR1 hij
  exact div_le_div_of_nonneg_left (mul_nonneg hθ hL) (by positivity) hRp

lemma yScale_zero_le {X : ℕ} {θ : ℝ} (hX : 1 ≤ X) (hθ : θ ≤ 1) :
    yScale X θ 0 ≤ (X : ℝ) := by
  unfold yScale
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hL : 0 ≤ logX X := Real.log_nonneg (by exact_mod_cast hX)
  rw [pow_zero, div_one]
  calc Real.exp (θ * logX X) ≤ Real.exp (1 * logX X) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθ hL)
    _ = (X : ℝ) := by rw [one_mul, logX, Real.exp_log hXpos]

lemma log_yScale_sq_ge_logX {X i : ℕ} {θ : ℝ} (hθ : 0 < θ) (hcond : 1 ≤ θ ^ 2 * logX X)
    (hi : i ≤ JBlocks X θ) :
    logX X ≤ (Real.log (yScale X θ i)) ^ 2 := by
  have hL : 0 < logX X := by nlinarith [sq_pos_of_pos hθ]
  have hJ : JBlocks X θ = ⌊(Real.log θ + loglogX X / 2) / logR⌋₊ := by
    simp [JBlocks, hθ, hcond]
  have hi_r : (i : ℝ) ≤ (Real.log θ + loglogX X / 2) / logR := by
    rw [hJ] at hi
    have hnn : 0 ≤ (Real.log θ + loglogX X / 2) / logR := by
      refine div_nonneg ?_ logR_pos.le
      have hlog : 0 ≤ Real.log (θ ^ 2 * logX X) := Real.log_nonneg hcond
      rw [Real.log_mul (by positivity) hL.ne', Real.log_pow] at hlog
      push_cast at hlog; unfold loglogX; linarith
    exact (Nat.cast_le.mpr hi).trans (Nat.floor_le hnn)
  have hRi : (RConst : ℝ) ^ i ≤ θ * Real.exp (loglogX X / 2) := by
    have hmul : (i : ℝ) * logR ≤ Real.log θ + loglogX X / 2 := (le_div_iff₀ logR_pos).mp hi_r
    have hRpos : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
    calc (RConst : ℝ) ^ i = (Real.exp logR) ^ i := by rw [logR, Real.exp_log hRpos]
      _ = Real.exp ((i : ℝ) * logR) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp (Real.log θ + loglogX X / 2) := Real.exp_le_exp.mpr hmul
      _ = θ * Real.exp (loglogX X / 2) := by rw [Real.exp_add, Real.exp_log hθ]
  have hRi_sq : ((RConst : ℝ) ^ i) ^ 2 ≤ θ ^ 2 * logX X := by
    calc ((RConst : ℝ) ^ i) ^ 2 ≤ (θ * Real.exp (loglogX X / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hRi 2
      _ = θ ^ 2 * Real.exp (2 * (loglogX X / 2)) := by rw [mul_pow, ← Real.exp_natCast_mul]; norm_num
      _ = θ ^ 2 * logX X := by rw [show 2 * (loglogX X / 2) = loglogX X by ring, loglogX, Real.exp_log hL]
  have hRpos' : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
  rw [log_yScale, div_pow, le_div_iff₀ (by positivity)]
  rw [mul_pow]
  calc logX X * ((RConst : ℝ) ^ i) ^ 2 ≤ logX X * (θ ^ 2 * logX X) :=
        mul_le_mul_of_nonneg_left hRi_sq hL.le
    _ = θ ^ 2 * logX X ^ 2 := by ring

lemma blockPrimes_prime {X i p : ℕ} {θ : ℝ} (hp : p ∈ blockPrimes X θ i) : Nat.Prime p :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2

lemma blockPrimes_subset_primesLE {X i : ℕ} {θ : ℝ} (hX : 1 ≤ X) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    blockPrimes X θ i ⊆ Nat.primesLE X := fun p hp => by
  have h1 := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
  have hle : ⌊yScale X θ (i - 1)⌋₊ ≤ X :=
    Nat.floor_le_of_le ((yScale_anti hX hθ0 (Nat.zero_le _)).trans (yScale_zero_le hX hθ1))
  exact Nat.mem_primesLE.mpr ⟨h1.1.trans hle, h1.2⟩

lemma blockPrimes_pairwise_disjoint {X : ℕ} {θ : ℝ} (hX : 1 ≤ X) (hθ0 : 0 ≤ θ) :
    ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → Disjoint (blockPrimes X θ i) (blockPrimes X θ j) := by
  intro i j hi hj hij
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have a1 := Finset.mem_sdiff.mp hpi
  have a2 := Finset.mem_sdiff.mp hpj
  have hpr := (Nat.mem_primesLE.mp a1.1).2
  rcases lt_or_gt_of_ne hij with h | h
  · have hle : ⌊yScale X θ (j - 1)⌋₊ ≤ ⌊yScale X θ i⌋₊ :=
      Nat.floor_mono (yScale_anti hX hθ0 (by omega))
    exact a1.2 (Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp a2.1).1.trans hle, hpr⟩)
  · have hle : ⌊yScale X θ (i - 1)⌋₊ ≤ ⌊yScale X θ j⌋₊ :=
      Nat.floor_mono (yScale_anti hX hθ0 (by omega))
    exact a2.2 (Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp a1.1).1.trans hle, hpr⟩)

lemma wScale_pow_four_le {X : ℕ} (hL : 0 < logX X) :
    ((wScale X : ℝ)) ^ 4 ≤ logX X := by
  calc ((wScale X : ℝ)) ^ 4 ≤ (Real.exp (loglogX X / 4)) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos _).le) 4
    _ = Real.exp (4 * (loglogX X / 4)) := by rw [← Real.exp_natCast_mul]; norm_num
    _ = logX X := by rw [show 4 * (loglogX X / 4) = loglogX X by ring, loglogX, Real.exp_log hL]

lemma GMod_pos (X : ℕ) : 1 ≤ GMod X :=
  Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _p hp =>
    (pow_pos (Nat.mem_primesLE.mp hp).2.pos _).ne')

lemma log_GMod_le {X : ℕ} (hL : 16 ≤ logX X) :
    Real.log (GMod X : ℝ) ≤ 5 * (wScale X : ℝ) * loglogX X := by
  have hLpos : 0 < logX X := by linarith
  have hK_ge : (1 : ℝ) ≤ loglogX X := by
    have he : Real.exp 1 ≤ logX X := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hsum : Real.log (GMod X : ℝ) = ∑ p ∈ lowPrimes X, (precMax X p : ℝ) * Real.log (p : ℝ) := by
    unfold GMod
    have hne : ∀ p ∈ lowPrimes X, ((p ^ precMax X p : ℕ) : ℝ) ≠ 0 := fun p hp =>
      Nat.cast_ne_zero.mpr (pow_pos (Nat.mem_primesLE.mp (show p ∈ Nat.primesLE (wScale X) from hp)).2.pos _).ne'
    rw [Nat.cast_prod, Real.log_prod hne]
    exact Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
  rw [hsum]
  calc _ ≤ ∑ _p ∈ lowPrimes X, 5 * loglogX X := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpr := (Nat.mem_primesLE.mp hp).2
        have hpw : (p : ℝ) ≤ wScale X := by exact_mod_cast (Nat.mem_primesLE.mp hp).1
        have hlogp_pos : 0 < Real.log (p : ℝ) :=
          Real.log_pos (by exact_mod_cast hpr.one_lt)
        have hp_le_L5 : (p : ℝ) ≤ (logX X) ^ 5 := by
          have hw4 := wScale_pow_four_le hLpos
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
          have hp4 : (p : ℝ) ^ 4 ≤ logX X := (pow_le_pow_left₀ (by linarith) hpw 4).trans hw4
          have hpp : (p : ℝ) ≤ (p : ℝ) ^ 4 := le_self_pow₀ hp1 (by norm_num)
          have hL5 : logX X ≤ (logX X) ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
          linarith
        have hlogp_le : Real.log (p : ℝ) ≤ 5 * loglogX X := by
          have := Real.log_le_log (by exact_mod_cast hpr.pos) hp_le_L5
          rwa [Real.log_pow, Nat.cast_ofNat] at this
        have hpm_le : (precMax X p : ℝ) ≤ 5 * loglogX X / Real.log (p : ℝ) := by
          unfold precMax
          rcases max_cases 1 ⌊5 * loglogX X / Real.log (p : ℝ)⌋₊ with ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq, Nat.cast_one, one_le_div hlogp_pos]; exact hlogp_le
          · rw [heq]; exact Nat.floor_le (by positivity)
        exact (mul_le_mul_of_nonneg_right hpm_le hlogp_pos.le).trans
          (by rw [div_mul_cancel₀ _ hlogp_pos.ne'])
    _ = ((lowPrimes X).card : ℝ) * (5 * loglogX X) := by simp
    _ ≤ (wScale X : ℝ) * (5 * loglogX X) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        have hsub : lowPrimes X ⊆ Finset.Icc 1 (wScale X) := fun p hp =>
          Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le, (Nat.mem_primesLE.mp hp).1⟩
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    _ = 5 * (wScale X : ℝ) * loglogX X := by ring

lemma exp_one_sub_poly_helper (L : ℝ) (hL : 0 < L) : Real.log L ≤ L :=
  (Real.log_le_sub_one_of_pos hL).trans (by linarith)

lemma exists_large_X_log_ge (M : ℝ) : ∃ X₀ : ℕ, ∀ X ≥ X₀, M ≤ logX X := by
  refine ⟨⌈Real.exp M⌉₊ + 1, fun X hX => ?_⟩
  have h1 : Real.exp M ≤ (X : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp M⌉₊ ≤ X))
  have := Real.log_le_log (Real.exp_pos M) h1
  rwa [Real.log_exp] at this

/-- Elementary elementary power-vs-log bound: for large `L`, `A * log L ≤ L`? Better:
for any `A > 0` and `n : ℕ`, `A * (log L)^n ≤ L` eventually (via `log L = 2n * log(L^{1/(2n)})`). -/
lemma pow_log_le_of_large {n : ℕ} {A : ℝ} (hA : 0 < A) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, A * (Real.log L) ^ n ≤ L := by
  let m : ℕ := 2 * n + 2
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine ⟨max 1 (A * (m : ℝ) ^ n) ^ m, le_trans (by norm_num) (le_self_pow₀ (le_max_left _ _) (by omega)), ?_⟩
  intro L hL
  set t := Real.exp (Real.log L / (m : ℝ))
  have hM : (1 : ℝ) ≤ max 1 (A * (m : ℝ) ^ n) := le_max_left _ _
  have hL1 : 1 ≤ L := le_trans (one_le_pow₀ hM) hL
  have ht_pos : 0 < t := Real.exp_pos _
  have htm : t ^ m = L := by
    dsimp [t]; rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hm_pos.ne', Real.exp_log (by linarith)]
  have ht_ge : max 1 (A * (m : ℝ) ^ n) ≤ t := by
    by_contra hlt; push Not at hlt
    have : t ^ m < max 1 (A * (m : ℝ) ^ n) ^ m := pow_lt_pow_left₀ hlt ht_pos.le (by omega)
    linarith
  have hlogL : Real.log L ≤ (m : ℝ) * t := by
    have h1 := Real.add_one_le_exp (Real.log L / (m : ℝ))
    have h2 : Real.log L / (m : ℝ) ≤ t := by dsimp [t]; linarith
    linarith [(div_le_iff₀ hm_pos).mp h2]
  have hlog_nn : 0 ≤ Real.log L := Real.log_nonneg hL1
  calc A * (Real.log L) ^ n ≤ A * ((m : ℝ) * t) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlogL n) hA.le
    _ = (A * (m : ℝ) ^ n) * t ^ n := by rw [mul_pow]; ring
    _ ≤ t * t ^ n := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ht_ge) (by positivity)
    _ = t ^ (n + 1) := by rw [pow_succ']
    _ ≤ t ^ m := pow_le_pow_right₀ (hM.trans ht_ge) (by omega)
    _ = L := htm

/-- Bundled asymptotic thresholds on `X` independent of `c`, `b`, `β`, `λ` (Gap 4 fix). -/
structure GoodX (k C : ℕ) (α θ : ℝ) (s₀ X : ℕ) : Prop where
  hX : 16 ≤ X
  hC : 1 ≤ C
  hs0 : 1 ≤ s₀
  hα0 : 0 < α
  hα1 : α < 1 / 2
  hθ0 : 0 < θ
  hθ : θ < α / (4 * (B1Const : ℝ))
  hL_ge : (10000 : ℝ) ≤ logX X
  hK_ge : (4 : ℝ) ≤ loglogX X
  hθL : (1 : ℝ) ≤ θ ^ 2 * logX X
  hJ_ge : max 2 (max s₀ 1) ≤ JBlocks X θ
  hJ_lower : loglogX X / (4 * logR) ≤ (JBlocks X θ : ℝ)
  hw_ge : 2 ≤ wScale X
  hlogG_le : 4 * Real.log (GMod X : ℝ) ≤ Real.log (yScale X θ (JBlocks X θ))
  hL5k_log : 5 * ((k : ℝ) + 2) * loglogX X + (C : ℝ) + 1000 ≤ Real.log (yScale X θ (JBlocks X θ)) / (8 * (B0Const : ℝ))
  hL5_lt_yJ : (logX X) ^ 5 < yScale X θ (JBlocks X θ)
  hL5k_lt_yJ : (logX X) ^ (5 * k) * (C : ℝ) * 16 ≤ yScale X θ (JBlocks X θ)
  hw_lt_yJ : (wScale X : ℝ) + 2 < yScale X θ (JBlocks X θ)
  hyJ_ge : ((2 : ℕ) * 4 ^ B0Const + C + 100 : ℝ) ≤ yScale X θ (JBlocks X θ)
  hC_le_yJ : (C : ℝ) + 2 ≤ yScale X θ (JBlocks X θ)
  hXα_y0 : (yScale X θ 0) ^ (2 * B0Const + 10) * 16 ≤ Real.exp (α * logX X)
  hy0_log : (100 : ℝ) ≤ Real.log (yScale X θ 0)

theorem exists_goodX (k C s₀ : ℕ) (hC : 1 ≤ C) (hs0 : 1 ≤ s₀)
    {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hθ0 : 0 < θ) (hθ : θ < α / (4 * (B1Const : ℝ))) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, GoodX k C α θ s₀ X := by
  let Aval : ℝ := 16 * (B0Const : ℝ) * (5 * ((k : ℝ) + 2) + (C : ℝ) + 1000)
  have hA_pos : (0 : ℝ) < Aval := by dsimp [Aval]; unfold B0Const; positivity
  obtain ⟨L1, _, hL1⟩ := pow_log_le_of_large (n := 4) (A := 160000) (by norm_num)
  obtain ⟨L2, _, hL2⟩ := pow_log_le_of_large (n := 2) (A := 4 * Aval ^ 2) (by positivity)
  let M_K : ℝ := max 4 (max (4 * logR * ((max 2 s₀ + 2 : ℕ) : ℝ)) (-4 * Real.log θ + 8 * logR))
  let L₀ : ℝ := max (max 10000 (1 / θ ^ 2 + 100 / θ))
    (max (Real.exp M_K) (max (Real.exp 16)
      (max ((Real.log ((2 * 4 ^ B0Const + C + 100 : ℕ) : ℝ) + 10) ^ 2)
        (max L1 (max L2 (100 / (α - 2 * θ * (B0Const + 5))))))))
  obtain ⟨X₀, hX₀⟩ := exists_large_X_log_ge L₀
  refine ⟨max 16 X₀, fun X hX => ?_⟩
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hL : L₀ ≤ logX X := hX₀ X ((le_max_right _ _).trans hX)
  have hL_ge : (10000 : ℝ) ≤ logX X := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL_pos : 0 < logX X := by linarith
  have hθ2_pos : 0 < θ ^ 2 := sq_pos_of_pos hθ0
  have hL_θ : 1 / θ ^ 2 + 100 / θ ≤ logX X :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hθL : (1 : ℝ) ≤ θ ^ 2 * logX X := by
    have : 1 / θ ^ 2 ≤ logX X := by linarith [show 0 < 100 / θ by positivity]
    rwa [div_le_iff₀ hθ2_pos, mul_comm] at this
  have hrest1 := (le_max_right _ _).trans hL
  have hL_MK : Real.exp M_K ≤ logX X := (le_max_left _ _).trans hrest1
  have hK_MK : M_K ≤ loglogX X := by
    have := Real.log_le_log (Real.exp_pos M_K) hL_MK; rwa [Real.log_exp] at this
  have hK_ge : (4 : ℝ) ≤ loglogX X := (le_max_left _ _).trans hK_MK
  have hrest2 := (le_max_right _ _).trans hrest1
  have hL_e16 : Real.exp 16 ≤ logX X := (le_max_left _ _).trans hrest2
  have _hK_ge16 : (16 : ℝ) ≤ loglogX X := by
    have := Real.log_le_log (Real.exp_pos 16) hL_e16; rwa [Real.log_exp] at this
  have hrest3 := (le_max_right _ _).trans hrest2
  have hL_hyJ : (Real.log ((2 * 4 ^ B0Const + C + 100 : ℕ) : ℝ) + 10) ^ 2 ≤ logX X := (le_max_left _ _).trans hrest3
  have hrest4 := (le_max_right _ _).trans hrest3
  have hL_L1 : L1 ≤ logX X := (le_max_left _ _).trans hrest4
  have hrest5 := (le_max_right _ _).trans hrest4
  have hL_L2 : L2 ≤ logX X := (le_max_left _ _).trans hrest5
  have hrest6 := (le_max_right _ _).trans hrest5
  have hL_α : 100 / (α - 2 * θ * (B0Const + 5)) ≤ logX X := hrest6
  clear hL hrest1 hrest2 hrest3 hrest4 hrest5 hrest6 hL_MK hL_e16 _hK_ge16 hX₀ L₀
  have hJ_eq : JBlocks X θ = ⌊(Real.log θ + loglogX X / 2) / logR⌋₊ := by simp [JBlocks, hθ0, hθL]
  have hK_r1 : 4 * logR * ((max 2 s₀ + 2 : ℕ) : ℝ) ≤ loglogX X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hK_MK)
  have hK_r2 : -4 * Real.log θ + 8 * logR ≤ loglogX X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hK_MK)
  have hJ_lower : loglogX X / (4 * logR) ≤ (JBlocks X θ : ℝ) := by
    rw [hJ_eq]
    have hfl := Nat.lt_floor_add_one ((Real.log θ + loglogX X / 2) / logR)
    have hstep : loglogX X / (4 * logR) + 1 ≤ (Real.log θ + loglogX X / 2) / logR := by
      rw [show loglogX X / (4 * logR) + 1 = (loglogX X / 4 + logR) / logR by
        field_simp [logR_pos.ne']]
      exact div_le_div_of_nonneg_right (by linarith [logR_pos]) logR_pos.le
    linarith
  have hJ_ge : max 2 (max s₀ 1) ≤ JBlocks X θ := by
    have h1 : max 2 (max s₀ 1) = max 2 s₀ := by omega
    rw [h1]
    have h2 : ((max 2 s₀ + 2 : ℕ) : ℝ) ≤ (JBlocks X θ : ℝ) := by
      have : ((max 2 s₀ + 2 : ℕ) : ℝ) ≤ loglogX X / (4 * logR) :=
        (le_div_iff₀ (by linarith [logR_pos])).mpr (by linarith)
      linarith
    have h3 : max 2 s₀ + 2 ≤ JBlocks X θ := by exact_mod_cast h2
    omega
  have hw_ge : 2 ≤ wScale X := by
    unfold wScale
    apply Nat.le_floor
    calc ((2 : ℕ) : ℝ) ≤ Real.exp 1 := by norm_num; linarith [Real.add_one_le_exp (1 : ℝ)]
      _ ≤ Real.exp (loglogX X / 4) := Real.exp_le_exp.mpr (by linarith)
  set LyJ := Real.log (yScale X θ (JBlocks X θ))
  have hLyJ_pos : 0 < LyJ := by
    dsimp [LyJ]; rw [log_yScale]
    exact div_pos (mul_pos hθ0 hL_pos) (pow_pos (by exact_mod_cast RConst_pos) _)
  have hLyJ_sq : logX X ≤ LyJ ^ 2 := log_yScale_sq_ge_logX hθ0 hθL le_rfl
  have hlogG_le : 4 * Real.log (GMod X : ℝ) ≤ LyJ := by
    have hg := log_GMod_le (by linarith : (16 : ℝ) ≤ logX X)
    have hw4 := wScale_pow_four_le hL_pos
    have hK4 : 160000 * (loglogX X) ^ 4 ≤ logX X := hL1 (logX X) hL_L1
    have h4 : (20 * (wScale X : ℝ) * loglogX X) ^ 4 ≤ (logX X) ^ 2 := by
      calc _ = (wScale X : ℝ) ^ 4 * (160000 * (loglogX X) ^ 4) := by ring
        _ ≤ logX X * logX X := mul_le_mul hw4 hK4 (by positivity) hL_pos.le
        _ = (logX X) ^ 2 := (sq _).symm
    have hLyJ4 : (logX X) ^ 2 ≤ LyJ ^ 4 := by nlinarith [sq_nonneg LyJ]
    by_contra hgt; push Not at hgt
    have hgt' : LyJ < 20 * (wScale X : ℝ) * loglogX X := by linarith
    have : LyJ ^ 4 < (20 * (wScale X : ℝ) * loglogX X) ^ 4 := pow_lt_pow_left₀ hgt' hLyJ_pos.le (by norm_num)
    linarith
  have hL5k_log : 5 * ((k : ℝ) + 2) * loglogX X + (C : ℝ) + 1000 ≤ LyJ / (8 * (B0Const : ℝ)) := by
    rw [le_div_iff₀ (by unfold B0Const; norm_num)]
    have hK1 : (1 : ℝ) ≤ loglogX X := by linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    have h1 : 5 * ((k : ℝ) + 2) * loglogX X + (C : ℝ) + 1000 ≤ (5 * ((k : ℝ) + 2) + (C : ℝ) + 1000) * loglogX X := by
      nlinarith
    have hB : (8 * (B0Const : ℝ)) = 800 := by unfold B0Const; norm_num
    have hB2 : (16 * (B0Const : ℝ)) = 1600 := by unfold B0Const; norm_num
    have hA_eq : Aval = 1600 * (5 * ((k : ℝ) + 2) + (C : ℝ) + 1000) := by dsimp [Aval]; rw [hB2]
    have hlhs : (5 * ((k : ℝ) + 2) * loglogX X + (C : ℝ) + 1000) * (8 * (B0Const : ℝ)) ≤ Aval * loglogX X := by
      rw [hB, hA_eq]; nlinarith
    have hsq : (Aval * loglogX X) ^ 2 ≤ logX X := by
      have h2 := hL2 (logX X) hL_L2
      have h2' : 4 * (Aval * loglogX X) ^ 2 ≤ logX X := by unfold loglogX; linarith
      linarith [sq_nonneg (Aval * loglogX X)]
    set lhs := (5 * ((k : ℝ) + 2) * loglogX X + (C : ℝ) + 1000) * (8 * (B0Const : ℝ))
    have hprod_nn : 0 ≤ lhs := by dsimp [lhs]; rw [hB]; positivity
    have hlhs_sq : lhs ^ 2 ≤ LyJ ^ 2 := (pow_le_pow_left₀ hprod_nn hlhs 2).trans (hsq.trans hLyJ_sq)
    by_contra hgt; push Not at hgt
    have : LyJ ^ 2 < lhs ^ 2 := pow_lt_pow_left₀ hgt hLyJ_pos.le (by norm_num)
    linarith
  have hL5_lt_yJ : (logX X) ^ 5 < yScale X θ (JBlocks X θ) := by
    have h1 : Real.log ((logX X) ^ 5) < LyJ := by
      rw [Real.log_pow, Nat.cast_ofNat]
      have hmul := (le_div_iff₀ (by unfold B0Const; norm_num)).mp hL5k_log
      have hB : (8 * (B0Const : ℝ)) = 800 := by unfold B0Const; norm_num
      have h800 : (1 : ℝ) ≤ 800 := by norm_num
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
      have hkK : 0 ≤ (k : ℝ) * Real.log (logX X) := mul_nonneg hk0 (by unfold loglogX at hK_ge; linarith)
      unfold loglogX at hmul hK_ge
      rw [hB] at hmul
      linarith
    have := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_log (by positivity), Real.exp_log (yScale_pos _ _ _)] at this
  have hL5k_lt_yJ : (logX X) ^ (5 * k) * (C : ℝ) * 16 ≤ yScale X θ (JBlocks X θ) := by
    have hmul := (le_div_iff₀ (by unfold B0Const; norm_num)).mp hL5k_log
    have hB : (8 * (B0Const : ℝ)) = 800 := by unfold B0Const; norm_num
    have hlogC : Real.log (C : ℝ) ≤ (C : ℝ) := exp_one_sub_poly_helper (C : ℝ) (by exact_mod_cast hC)
    have hlog16 : Real.log (16 : ℝ) ≤ 100 := (exp_one_sub_poly_helper 16 (by norm_num)).trans (by norm_num)
    have h1 : Real.log ((logX X) ^ (5 * k) * (C : ℝ) * 16) ≤ LyJ := by
      rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by exact_mod_cast (by omega : C ≠ 0)),
        Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
      have hkK : 0 ≤ (k : ℝ) * Real.log (logX X) := mul_nonneg hk0 (by unfold loglogX at hK_ge; linarith)
      unfold loglogX at hmul hK_ge
      rw [hB] at hmul
      linarith
    have := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (by positivity), Real.exp_log (yScale_pos _ _ _)] at this
  have hyJ_ge : ((2 : ℕ) * 4 ^ B0Const + C + 100 : ℝ) ≤ yScale X θ (JBlocks X θ) := by
    let bN : ℕ := 2 * 4 ^ B0Const + C + 100
    have hbN1 : (1 : ℝ) ≤ (bN : ℝ) := by exact_mod_cast (Nat.le_add_left 1 _ : 1 ≤ 2 * 4 ^ B0Const + C + 99 + 1)
    have hlog_nn : 0 ≤ Real.log (bN : ℝ) := Real.log_nonneg hbN1
    have h1 : Real.log (bN : ℝ) ≤ LyJ := by
      by_contra hgt; push Not at hgt
      have hlt : LyJ ^ 2 < (Real.log (bN : ℝ) + 10) ^ 2 :=
        pow_lt_pow_left₀ (by linarith only [hgt]) hLyJ_pos.le (by norm_num)
      have hsq : (Real.log (bN : ℝ) + 10) ^ 2 ≤ LyJ ^ 2 := hL_hyJ.trans hLyJ_sq
      linarith only [hlt, hsq]
    have hexp := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by linarith), Real.exp_log (yScale_pos _ _ _)] at hexp
    dsimp only [bN] at hexp; push_cast at hexp ⊢; exact hexp
  clear hL_hyJ
  have hw_lt_yJ : (wScale X : ℝ) + 2 < yScale X θ (JBlocks X θ) := by
    have hw4 := wScale_pow_four_le hL_pos
    have hw1 : (2 : ℝ) ≤ wScale X := by exact_mod_cast hw_ge
    have hw_le_L : (wScale X : ℝ) ≤ logX X := (le_self_pow₀ (by linarith only [hw1]) (by norm_num)).trans hw4
    have hL_le : logX X + 2 ≤ (logX X) ^ 5 := by
      have hsq : logX X * 10000 ≤ (logX X) ^ 2 := by nlinarith only [hL_ge]
      have h25 : (logX X) ^ 2 ≤ (logX X) ^ 5 := pow_le_pow_right₀ (by linarith only [hL_ge]) (by norm_num)
      linarith only [hL_ge, hsq, h25]
    linarith only [hw_le_L, hL_le, hL5_lt_yJ]
  have hC_le_yJ : (C : ℝ) + 2 ≤ yScale X θ (JBlocks X θ) := by
    have h0 : (0 : ℝ) ≤ (2 : ℕ) * 4 ^ B0Const := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
    linarith only [h0, hyJ_ge]
  have hXα_y0 : (yScale X θ 0) ^ (2 * B0Const + 10) * 16 ≤ Real.exp (α * logX X) := by
    have hdiff_pos : 0 < α - 2 * θ * (B0Const + 5) := by
      have h1 : θ * (4 * (B1Const : ℝ)) < α := (lt_div_iff₀ (by unfold B1Const; norm_num)).mp hθ
      have hB0 : (B0Const : ℝ) = 100 := by unfold B0Const; norm_num
      have hB1 : (B1Const : ℝ) = 640 := by unfold B1Const; norm_num
      rw [hB1] at h1; rw [hB0]; linarith only [h1, hθ0]
    have h100 : (100 : ℝ) ≤ (α - 2 * θ * (B0Const + 5)) * logX X := by
      rw [mul_comm]; exact (div_le_iff₀ hdiff_pos).mp hL_α
    have hlog16 : Real.log (16 : ℝ) ≤ 100 :=
      (exp_one_sub_poly_helper 16 (by norm_num)).trans (by norm_num)
    calc (yScale X θ 0) ^ (2 * B0Const + 10) * 16
        = Real.exp (((2 * B0Const + 10 : ℕ) : ℝ) * (θ * logX X) + Real.log 16) := by
          unfold yScale; rw [pow_zero, div_one, ← Real.exp_natCast_mul, Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (α * logX X) := by
          apply Real.exp_le_exp.mpr; push_cast; linarith only [h100, hlog16]
  have hy0_log : (100 : ℝ) ≤ Real.log (yScale X θ 0) := by
    rw [log_yScale, pow_zero, div_one]
    have : 100 / θ ≤ logX X := by linarith only [hL_θ, show 0 < 1 / θ ^ 2 by positivity]
    rwa [div_le_iff₀ hθ0, mul_comm] at this
  exact ⟨hX16, hC, hs0, hα0, hα1, hθ0, hθ, hL_ge, hK_ge, hθL, hJ_ge, hJ_lower, hw_ge,
    hlogG_le, hL5k_log, hL5_lt_yJ, hL5k_lt_yJ, hw_lt_yJ, hyJ_ge, hC_le_yJ, hXα_y0, hy0_log⟩

/-! ### 3. Unit tuples, validity `(1)`, tests, and equation `(2)` -/

/-- A unit tuple `e` stored as a finite set of `(p, r, d, c)` quadruples. -/
structure UnitTuple where
  entries : Finset (ℕ × ℕ × ℕ × ℕ)
  deriving DecidableEq

/-- Empty unit tuple. -/
def UnitTuple.empty : UnitTuple := ⟨∅⟩

/-- Support primes `E` of `e`. -/
def UnitTuple.supp (e : UnitTuple) : Finset ℕ := e.entries.image Prod.fst

/-- Valuation `r_p` (0 if `p ∉ e.supp`). -/
def UnitTuple.rOf (e : UnitTuple) (p : ℕ) : ℕ :=
  (e.entries.filter fun q => q.1 = p).sum fun q => q.2.1

/-- Precision `d_p` (0 if `p ∉ e.supp`). -/
def UnitTuple.dOf (e : UnitTuple) (p : ℕ) : ℕ :=
  (e.entries.filter fun q => q.1 = p).sum fun q => q.2.2.1

/-- Unit digit `c_p` (0 if `p ∉ e.supp`). -/
def UnitTuple.cOf (e : UnitTuple) (p : ℕ) : ℕ :=
  (e.entries.filter fun q => q.1 = p).sum fun q => q.2.2.2

/-- Restrict a tuple to a subset `D` of primes (deleting primes outside `D`). -/
def UnitTuple.restrict (e : UnitTuple) (D : Finset ℕ) : UnitTuple :=
  ⟨e.entries.filter fun q => q.1 ∈ D⟩

def UnitTuple.Be (e : UnitTuple) : ℕ := ∏ p ∈ e.supp, p ^ e.rOf p
def UnitTuple.De (e : UnitTuple) : ℕ := ∏ p ∈ e.supp, p ^ e.dOf p
def UnitTuple.ue (e : UnitTuple) : ℕ := e.Be * e.De

noncomputable def UnitTuple.Dplus (X : ℕ) (e : UnitTuple) : ℕ :=
  ∏ p ∈ e.supp.filter (fun p => wScale X < p), p ^ e.dOf p

noncomputable def UnitTuple.Dminus (X : ℕ) (e : UnitTuple) : ℕ :=
  ∏ p ∈ e.supp.filter (fun p => p ≤ wScale X), p ^ e.dOf p

/-- Validity condition `(1)` for a tuple `e` of size `≤ k` at scale `X`. -/
def IsValidTuple (X k : ℕ) (e : UnitTuple) : Prop :=
  e.entries.card ≤ k ∧
  (e.entries : Set (ℕ × ℕ × ℕ × ℕ)).InjOn Prod.fst ∧
  ∀ q ∈ e.entries,
    q.1 ∈ Nat.primesLE X ∧
    1 ≤ q.2.2.1 ∧
    q.2.2.2 ∈ unitSet q.1 q.2.2.1 ∧
    (q.2.1 + q.2.2.1 = 1 ∨ ((q.1 ^ (q.2.1 + q.2.2.1) : ℕ) : ℝ) ≤ (logX X) ^ 5)

/-- Finite bounding box for all entries of valid tuples at scale `X`. -/
noncomputable def validEntryBox (X : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  let P := Nat.log 2 (⌊(logX X) ^ 5⌋₊ + 2) + 2
  let M := max X (⌊(logX X) ^ 5⌋₊ + 2)
  Nat.primesLE X ×ˢ (Finset.range P ×ˢ (Finset.range P ×ˢ Finset.range (M + 1)))

/-- Finset of all valid tuples of size `≤ k` at scale `X`. -/
noncomputable def validTuples (X k : ℕ) : Finset UnitTuple :=
  (((validEntryBox X).powerset).filter (fun S => S.card ≤ k)).image UnitTuple.mk
    |>.filter (IsValidTuple X k)

lemma IsValidTuple.entries_subset_box {X k : ℕ} {e : UnitTuple} (he : IsValidTuple X k e) :
    e.entries ⊆ validEntryBox X := by
  intro ⟨p, r, d, c⟩ hq
  rcases he.2.2 _ hq with ⟨hpX, hd1, hc, hcond⟩
  dsimp only at hpX hd1 hc hcond
  have hp_le := (Nat.mem_primesLE.mp hpX).1
  have hpr := (Nat.mem_primesLE.mp hpX).2
  have hc_lt : c < p ^ d := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
  have hrd_lt : r + d < Nat.log 2 (⌊(logX X) ^ 5⌋₊ + 2) + 2 := by
    rcases hcond with h1 | h5
    · omega
    · have hfl : p ^ (r + d) ≤ ⌊(logX X) ^ 5⌋₊ := Nat.le_floor h5
      have h2 : 2 ^ (r + d) ≤ ⌊(logX X) ^ 5⌋₊ + 2 :=
        (Nat.pow_le_pow_left hpr.two_le _).trans (by omega)
      have := Nat.le_log_of_pow_le (by norm_num) h2
      omega
  have hc_le : c ≤ max X (⌊(logX X) ^ 5⌋₊ + 2) := by
    rcases hcond with h1 | h5
    · have : d = 1 := by omega
      rw [this, pow_one] at hc_lt; omega
    · have hfl : p ^ (r + d) ≤ ⌊(logX X) ^ 5⌋₊ := Nat.le_floor h5
      have : p ^ d ≤ p ^ (r + d) := Nat.pow_le_pow_right hpr.pos (by omega)
      omega
  simp only [validEntryBox, Finset.mem_product, Finset.mem_range]
  exact ⟨hpX, by omega, by omega, by omega⟩

lemma mem_validTuples_iff {X k : ℕ} {e : UnitTuple} :
    e ∈ validTuples X k ↔ IsValidTuple X k e := by
  unfold validTuples
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
  constructor
  · exact fun h => h.2
  · intro he
    refine ⟨⟨e.entries, ⟨he.entries_subset_box, he.1⟩, ?_⟩, he⟩
    cases e; rfl

lemma IsValidTuple.filter_eq_singleton {X k p r d c : ℕ} {e : UnitTuple}
    (he : IsValidTuple X k e) (hq : (p, r, d, c) ∈ e.entries) :
    e.entries.filter (fun q => q.1 = p) = {(p, r, d, c)} := by
  ext q; simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ => he.2.1 h1 hq h2, fun h => ⟨h ▸ hq, h ▸ rfl⟩⟩

lemma IsValidTuple.entries_eq_of_mem_supp {X k p : ℕ} {e : UnitTuple}
    (he : IsValidTuple X k e) (hp : p ∈ e.supp) :
    (p, e.rOf p, e.dOf p, e.cOf p) ∈ e.entries := by
  rcases Finset.mem_image.mp hp with ⟨⟨p', r, d, c⟩, hq, rfl⟩
  have hf := he.filter_eq_singleton hq
  simpa [UnitTuple.rOf, UnitTuple.dOf, UnitTuple.cOf, hf] using hq

lemma IsValidTuple.ext_of_valid {X k₁ k₂ : ℕ} {e₁ e₂ : UnitTuple}
    (h1 : IsValidTuple X k₁ e₁) (h2 : IsValidTuple X k₂ e₂)
    (hs : e₁.supp = e₂.supp)
    (hr : ∀ p ∈ e₁.supp, e₁.rOf p = e₂.rOf p)
    (hd : ∀ p ∈ e₁.supp, e₁.dOf p = e₂.dOf p)
    (hc : ∀ p ∈ e₁.supp, e₁.cOf p = e₂.cOf p) : e₁ = e₂ := by
  cases e₁ with | mk s₁ =>
  cases e₂ with | mk s₂ =>
  congr 1; ext ⟨p, r, d, c⟩
  constructor
  · intro hq
    have hp : p ∈ (UnitTuple.mk s₁).supp := Finset.mem_image.mpr ⟨_, hq, rfl⟩
    have hf := h1.filter_eq_singleton hq
    have hrv : (UnitTuple.mk s₁).rOf p = r := by simp [UnitTuple.rOf, hf]
    have hdv : (UnitTuple.mk s₁).dOf p = d := by simp [UnitTuple.dOf, hf]
    have hcv : (UnitTuple.mk s₁).cOf p = c := by simp [UnitTuple.cOf, hf]
    have hp2 : p ∈ (UnitTuple.mk s₂).supp := hs ▸ hp
    rw [← hrv, ← hdv, ← hcv, hr p hp, hd p hp, hc p hp]
    exact h2.entries_eq_of_mem_supp hp2
  · intro hq
    have hp2 : p ∈ (UnitTuple.mk s₂).supp := Finset.mem_image.mpr ⟨_, hq, rfl⟩
    have hp : p ∈ (UnitTuple.mk s₁).supp := hs ▸ hp2
    have hf := h2.filter_eq_singleton hq
    have hrv : (UnitTuple.mk s₂).rOf p = r := by simp [UnitTuple.rOf, hf]
    have hdv : (UnitTuple.mk s₂).dOf p = d := by simp [UnitTuple.dOf, hf]
    have hcv : (UnitTuple.mk s₂).cOf p = c := by simp [UnitTuple.cOf, hf]
    rw [← hrv, ← hdv, ← hcv, ← hr p hp, ← hd p hp, ← hc p hp]
    exact h1.entries_eq_of_mem_supp hp

lemma IsValidTuple.supp_card_eq {X k : ℕ} {e : UnitTuple} (he : IsValidTuple X k e) :
    e.supp.card = e.entries.card := Finset.card_image_of_injOn he.2.1

lemma IsValidTuple.supp_card_le {X k : ℕ} {e : UnitTuple} (he : IsValidTuple X k e) :
    e.supp.card ≤ k := he.supp_card_eq ▸ he.1

lemma IsValidTuple.supp_subset {X k : ℕ} {e : UnitTuple} (he : IsValidTuple X k e) :
    e.supp ⊆ Nat.primesLE X := fun _p hp =>
  (he.2.2 _ (he.entries_eq_of_mem_supp hp)).1

lemma IsValidTuple.spec_of_mem {X k p : ℕ} {e : UnitTuple} (he : IsValidTuple X k e)
    (hp : p ∈ e.supp) :
    p ∈ Nat.primesLE X ∧ 1 ≤ e.dOf p ∧ e.cOf p ∈ unitSet p (e.dOf p) ∧
    (e.rOf p + e.dOf p = 1 ∨ ((p ^ (e.rOf p + e.dOf p) : ℕ) : ℝ) ≤ (logX X) ^ 5) :=
  he.2.2 _ (he.entries_eq_of_mem_supp hp)

lemma IsValidTuple.dOf_le_precMax {X k p : ℕ} {e : UnitTuple} (he : IsValidTuple X k e)
    (hp : p ∈ e.supp) (_hL : 1 ≤ logX X) : e.dOf p ≤ precMax X p := by
  rcases he.spec_of_mem hp with ⟨hpX, hd1, _, h1 | h5⟩
  · have : e.dOf p = 1 := by omega
    rw [this]; exact le_max_left _ _
  · have hpr := (Nat.mem_primesLE.mp hpX).2
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    refine le_trans ?_ (le_max_right 1 _)
    apply Nat.le_floor
    rw [le_div_iff₀ hlogp]
    have hlog := Real.log_le_log (by exact_mod_cast pow_pos hpr.pos _) h5
    rw [Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
    have hd_le : (e.dOf p : ℝ) ≤ ((e.rOf p + e.dOf p : ℕ) : ℝ) := by exact_mod_cast (by omega : e.dOf p ≤ e.rOf p + e.dOf p)
    unfold loglogX; nlinarith

lemma IsValidTuple.rOf_eq_zero_of_gt_L5 {X k p : ℕ} {e : UnitTuple} (he : IsValidTuple X k e)
    (hp : p ∈ e.supp) (hgt : (logX X) ^ 5 < (p : ℝ)) : e.rOf p = 0 ∧ e.dOf p = 1 := by
  rcases he.spec_of_mem hp with ⟨hpX, hd1, _, h1 | h5⟩
  · omega
  · have hpr := (Nat.mem_primesLE.mp hpX).2
    have : (p : ℝ) ≤ ((p ^ (e.rOf p + e.dOf p) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_self_pow (by omega) p
    linarith

lemma IsValidTuple.restrict_valid {X k k' : ℕ} {e : UnitTuple} (he : IsValidTuple X k e)
    {D : Finset ℕ} (hD : D ⊆ e.supp) (hDk : D.card ≤ k') :
    IsValidTuple X k' (e.restrict D) := by
  have hsub : (e.restrict D).entries ⊆ e.entries := Finset.filter_subset _ _
  have hsupp : (e.restrict D).supp = D := by
    ext p; simp only [UnitTuple.restrict, UnitTuple.supp, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨q, ⟨_, hqD⟩, rfl⟩; exact hqD
    · intro hpD; exact ⟨_, ⟨he.entries_eq_of_mem_supp (hD hpD), hpD⟩, rfl⟩
  have hinj := he.2.1.mono (by exact_mod_cast hsub)
  refine ⟨?_, hinj, fun q hq => he.2.2 q (hsub hq)⟩
  rw [← Finset.card_image_of_injOn hinj]; change (e.restrict D).supp.card ≤ k'
  rwa [hsupp]

lemma IsValidTuple.restrict_fields {X k : ℕ} {e : UnitTuple} (he : IsValidTuple X k e)
    (D : Finset ℕ) {p : ℕ} (hp : p ∈ D) (hpe : p ∈ e.supp) :
    (e.restrict D).rOf p = e.rOf p ∧ (e.restrict D).dOf p = e.dOf p ∧ (e.restrict D).cOf p = e.cOf p := by
  have hf : (e.restrict D).entries.filter (fun q => q.1 = p) = e.entries.filter (fun q => q.1 = p) := by
    ext q; simp only [UnitTuple.restrict, Finset.mem_filter]; constructor
    · exact fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩
    · exact fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hp⟩, h2⟩
  have _ := he; have _ := hpe
  simp [UnitTuple.rOf, UnitTuple.dOf, UnitTuple.cOf, hf]

lemma IsValidTuple.Be_pos {X k : ℕ} {e : UnitTuple} (he : IsValidTuple X k e) : 0 < e.Be :=
  Finset.prod_pos fun _p hp => pow_pos (Nat.mem_primesLE.mp (he.supp_subset hp)).2.pos _

lemma IsValidTuple.De_pos {X k : ℕ} {e : UnitTuple} (he : IsValidTuple X k e) : 0 < e.De :=
  Finset.prod_pos fun _p hp => pow_pos (Nat.mem_primesLE.mp (he.supp_subset hp)).2.pos _

lemma IsValidTuple.ue_pos {X k : ℕ} {e : UnitTuple} (he : IsValidTuple X k e) : 0 < e.ue :=
  Nat.mul_pos he.Be_pos he.De_pos

lemma UnitTuple.De_eq_Dminus_mul_Dplus (X : ℕ) (e : UnitTuple) :
    e.De = e.Dminus X * e.Dplus X := by
  unfold De Dminus Dplus
  rw [← Finset.prod_filter_mul_prod_filter_not e.supp (fun p => p ≤ wScale X)]
  congr 1; apply Finset.prod_congr _ (fun _ _ => rfl); ext p; simp [not_le]

lemma real_prod_le {α : Type*} {s : Finset α} {f g : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul (hfg a (mem_insert_self _ _))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))
      ((hf a (mem_insert_self _ _)).trans (hfg a (mem_insert_self _ _)))

lemma IsValidTuple.Dminus_le_L5k {X k : ℕ} {e : UnitTuple} (he : IsValidTuple X k e)
    (hL : 2 ≤ logX X) : ((e.Dminus X : ℕ) : ℝ) ≤ (logX X) ^ (5 * k) := by
  have hw4 := wScale_pow_four_le (by linarith : 0 < logX X)
  have h1 : ((e.Dminus X : ℕ) : ℝ) ≤ ∏ _p ∈ e.supp.filter (fun p => p ≤ wScale X), (logX X) ^ 5 := by
    unfold UnitTuple.Dminus; rw [Nat.cast_prod]
    refine real_prod_le (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hpe, hpw⟩
    rcases he.spec_of_mem hpe with ⟨hpX, hd1, _, h1 | h5⟩
    · have hd_eq : e.dOf p = 1 := by omega
      rw [hd_eq, pow_one]
      have hpw_r : (p : ℝ) ≤ wScale X := by exact_mod_cast hpw
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hpX).2.one_le
      calc (p : ℝ) ≤ (p : ℝ) ^ 4 := le_self_pow₀ hp1 (by norm_num)
        _ ≤ (wScale X : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hpw_r 4
        _ ≤ logX X := hw4
        _ ≤ (logX X) ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    · have hle : p ^ e.dOf p ≤ p ^ (e.rOf p + e.dOf p) :=
        Nat.pow_le_pow_right (Nat.mem_primesLE.mp hpX).2.pos (by omega)
      exact (Nat.cast_le.mpr hle).trans h5
  calc ((e.Dminus X : ℕ) : ℝ) ≤ ∏ _p ∈ e.supp.filter (fun p => p ≤ wScale X), (logX X) ^ 5 := h1
    _ = ((logX X) ^ 5) ^ (e.supp.filter (fun p => p ≤ wScale X)).card := by simp
    _ ≤ ((logX X) ^ 5) ^ k := pow_le_pow_right₀ (one_le_pow₀ (by linarith))
        ((Finset.card_filter_le _ _).trans he.supp_card_le)
    _ = (logX X) ^ (5 * k) := by rw [← pow_mul]

/-- The prime type `p ≤ X` and the finite unit product space `∏_{p ≤ X} (ℤ / p^{precMax X p} ℤ)ˣ`. -/
abbrev PrimeX (X : ℕ) := {p : ℕ // p ∈ Nat.primesLE X}
abbrev UType (X : ℕ) := ∀ p : PrimeX X, {u : ℕ // u ∈ unitSet p.val (precMax X p.val)}

instance instNonemptyUCoord (X : ℕ) (p : PrimeX X) :
    Nonempty {u : ℕ // u ∈ unitSet p.val (precMax X p.val)} :=
  unitSet_nonempty (Nat.mem_primesLE.mp p.property).2 (precMax_pos X p.val)

noncomputable def uFilt (X : ℕ) (p : PrimeX X) :
    TreeFilt {u : ℕ // u ∈ unitSet p.val (precMax X p.val)} :=
  unitFilt p.val (precMax X p.val)

/-- Unit matching `ξ ∼ e`: for every `p ∈ e.supp`, `ξ_p ≡ c_p (mod p^{d_p})`. -/
def unitMatches (X : ℕ) (e : UnitTuple) (ξ : UType X) : Prop :=
  ∀ p : PrimeX X, p.val ∈ e.supp → (ξ p).val % p.val ^ e.dOf p.val = e.cOf p.val

/-- Valid test family `b_e`: increasing under divisibility on `ℕ_{≥ 1}` and ignoring primes outside
`[2, X] \ e.supp`. -/
def IsValidTest (X k : ℕ) (b : UnitTuple → ℕ → Bool) : Prop :=
  (∀ e, IsValidTuple X k e → ∀ m₁ m₂, 1 ≤ m₁ → 1 ≤ m₂ → m₁ ∣ m₂ →
      b e m₁ = true → b e m₂ = true) ∧
  (∀ e, IsValidTuple X k e → ∀ m, 1 ≤ m →
      b e m = b e (restrictSmooth (Nat.primesLE X \ e.supp) m))

/-- Indicator predicate `f(T, ξ) = 1_{∃ e ∈ validTuples X k : B_e ∣ T, b_e(T) = 1, ξ ∼ e}`. -/
def fTest (X k : ℕ) (b : UnitTuple → ℕ → Bool) (T : ℕ) (ξ : UType X) : Prop :=
  ∃ e ∈ validTuples X k, e.Be ∣ T ∧ b e T = true ∧ unitMatches X e ξ

noncomputable def fTestReal (X k : ℕ) (b : UnitTuple → ℕ → Bool) (T : ℕ) (ξ : UType X) : ℝ :=
  if fTest X k b T ξ then 1 else 0

/-- Joint expectation `E_{T, ξ} f(T, ξ)` in `ℝ≥0∞`. -/
noncomputable def expF (X k : ℕ) (b : UnitTuple → ℕ → Bool) : ℝ≥0∞ :=
  ∑' T : ℕ, geoWeight (Nat.primesLE X) T * ENNReal.ofReal (prodAvg (fTestReal X k b T))

/-- Conditional unit expectation `H_D(T) = E_ξ(f(T, ξ) | ξ ∼ D)`. -/
noncomputable def condHD (X k : ℕ) (b : UnitTuple → ℕ → Bool) (D : UnitTuple) (T : ℕ) : ℝ :=
  let S := (Finset.univ : Finset (UType X)).filter (unitMatches X D)
  (∑ ξ ∈ S, fTestReal X k b T ξ) / (S.card : ℝ)

lemma fTest_mono {X k : ℕ} {b : UnitTuple → ℕ → Bool} (hb : IsValidTest X k b)
    {T₁ T₂ : ℕ} (h1 : 1 ≤ T₁) (h2 : 1 ≤ T₂) (hdvd : T₁ ∣ T₂) {ξ : UType X}
    (hf : fTest X k b T₁ ξ) : fTest X k b T₂ ξ := by
  rcases hf with ⟨e, he, hBe, hb1, hm⟩
  exact ⟨e, he, hBe.trans hdvd, hb.1 e (mem_validTuples_iff.mp he) T₁ T₂ h1 h2 hdvd hb1, hm⟩

lemma condHD_mono {X k : ℕ} {b : UnitTuple → ℕ → Bool} (hb : IsValidTest X k b)
    (D : UnitTuple) {T₁ T₂ : ℕ} (h1 : 1 ≤ T₁) (h2 : 1 ≤ T₂) (hdvd : T₁ ∣ T₂) :
    condHD X k b D T₁ ≤ condHD X k b D T₂ := by
  unfold condHD
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ξ _ => ?_) (Nat.cast_nonneg _)
  unfold fTestReal
  by_cases h : fTest X k b T₁ ξ
  · simp [h, fTest_mono hb h1 h2 hdvd h]
  · simp [h]; split_ifs <;> norm_num

/-- Equation `(2)` hit predicate (with negative-integer center `-c`, so `n - h = n + c ≥ 1`). -/
def hitsCond2 (X k C c : ℕ) (b : UnitTuple → ℕ → Bool) (n : ℕ) : Prop :=
  1 ≤ n ∧ n ≤ X ∧
  ∃ e ∈ validTuples X k, ∃ m : ℕ,
    IsSmooth (Nat.primesLE X) m ∧
    Nat.Coprime m e.ue ∧
    m ∣ n + c ∧
    m * e.ue ≤ C * n ∧
    b e m = true ∧
    ∀ p ∈ e.supp, (n + c) % p ^ (e.rOf p + e.dOf p) = p ^ e.rOf p * e.cOf p

/-- Quantifier-exact induction statement for equation `(3)`: `M_k(β) → 0` as `β ↓ 0`. -/
def MainInd (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ β : ℝ, 0 < β ∧
    ∀ C : ℕ, 1 ≤ C → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∀ (c : ℕ) (b : UnitTuple → ℕ → Bool),
        1 ≤ c → IsValidTest X k b →
        expF X k b ≤ ENNReal.ofReal β →
        nuX X (hitsCond2 X k C c b) ≤ ENNReal.ofReal ε

/-! ### 4. Small helper relating `geoWeight` to `1 / (V * Z_X)` and arithmetic residue lemma -/

lemma cong_prime_pow_iff {n r d c p : ℕ} (hp : Nat.Prime p) (hd : 1 ≤ d) (hc : c ∈ unitSet p d) :
    n % p ^ (r + d) = p ^ r * c ↔
      n ≠ 0 ∧ n.factorization p = r ∧ (n / p ^ r) % p ^ d = c := by
  have hc_lt : c < p ^ d := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
  have hc_cop : Nat.Coprime c p := (Finset.mem_filter.mp hc).2
  have hc_pos : 0 < c := by
    by_contra h0; push Not at h0
    have : c = 0 := by omega
    rw [this, Nat.coprime_zero_left] at hc_cop; exact hp.ne_one hc_cop
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hpd_pos : 0 < p ^ d := pow_pos hp.pos d
  constructor
  · intro hmod
    have hn_ne : n ≠ 0 := by
      intro h0; rw [h0, Nat.zero_mod] at hmod
      exact (Nat.mul_pos hpr_pos hc_pos).ne' hmod.symm
    have hdiv_eq : n = p ^ (r + d) * (n / p ^ (r + d)) + p ^ r * c := by
      rw [← hmod, Nat.div_add_mod]
    have hq_eq : n / p ^ r = p ^ d * (n / p ^ (r + d)) + c := by
      apply Nat.eq_of_mul_eq_mul_left hpr_pos
      have hdvd_r : p ^ r ∣ n := ⟨p ^ d * (n / p ^ (r + d)) + c, by rw [mul_add, ← mul_assoc, ← pow_add]; exact hdiv_eq⟩
      rw [Nat.mul_div_cancel' hdvd_r, mul_add, ← mul_assoc, ← pow_add]; exact hdiv_eq
    have hmod_d : (n / p ^ r) % p ^ d = c := by
      rw [hq_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hc_lt]
    have hdvd_r : p ^ r ∣ n := ⟨p ^ d * (n / p ^ (r + d)) + c, by rw [mul_add, ← mul_assoc, ← pow_add]; exact hdiv_eq⟩
    have hndvd : ¬ p ^ (r + 1) ∣ n := by
      intro h
      rcases h with ⟨t, ht⟩
      have hqt : n / p ^ r = p * t := by
        apply Nat.eq_of_mul_eq_mul_left hpr_pos
        rw [Nat.mul_div_cancel' hdvd_r, ← mul_assoc, ← pow_succ]; exact ht
      have hp_dvd_q : p ∣ n / p ^ r := ⟨t, hqt⟩
      have hp_dvd_c : p ∣ c := by
        rw [hq_eq] at hp_dvd_q
        exact (Nat.dvd_add_right ((dvd_pow_self p (by omega)).mul_right _)).mp hp_dvd_q
      exact (Nat.Prime.coprime_iff_not_dvd hp).mp hc_cop.symm hp_dvd_c
    have hge := (hp.pow_dvd_iff_le_factorization hn_ne).mp hdvd_r
    have hlt : ¬ r + 1 ≤ n.factorization p := fun h => hndvd ((hp.pow_dvd_iff_le_factorization hn_ne).mpr h)
    exact ⟨hn_ne, by omega, hmod_d⟩
  · rintro ⟨hn_ne, hfac, hmod_d⟩
    have hdvd_r : p ^ r ∣ n := (hp.pow_dvd_iff_le_factorization hn_ne).mpr hfac.ge
    have h1 := (Nat.mul_div_cancel' hdvd_r).symm
    have h2 := (Nat.div_add_mod (n / p ^ r) (p ^ d)).symm
    rw [hmod_d] at h2
    have h3 : n = p ^ (r + d) * ((n / p ^ r) / p ^ d) + p ^ r * c := by
      conv_lhs => rw [h1, h2]
      rw [mul_add, ← mul_assoc, ← pow_add]
    rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt]
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hc_lt hpr_pos

/-- Low-unit projection from `n + c ≥ 1` onto `unitSet p (precMax X p)`. -/
def unitPartOf (m p prec : ℕ) : ℕ := (m / p ^ (m.factorization p)) % p ^ prec

lemma unitPartOf_mem {m p prec : ℕ} (hm : m ≠ 0) (hp : Nat.Prime p) (hprec : 1 ≤ prec) :
    unitPartOf m p prec ∈ unitSet p prec := by
  unfold unitPartOf unitSet
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)), ?_⟩
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  have hdiv := Nat.div_add_mod (m / p ^ m.factorization p) (p ^ prec)
  have hp_q : p ∣ m / p ^ m.factorization p := by
    rw [← hdiv]; exact dvd_add ((dvd_pow_self p (by omega)).mul_right _) h
  rcases hp_q with ⟨t, ht⟩
  have hpow : p ^ (m.factorization p + 1) ∣ m := ⟨t, by
    rw [pow_succ, mul_assoc, ← ht, Nat.mul_div_cancel' (Nat.ordProj_dvd m p)]⟩
  have := (hp.pow_dvd_iff_le_factorization hm).mp hpow
  omega

/-- Lower bound on `geoWeight S v` when `v` is `S`-smooth (`S ⊆ primesLE X`):
`1 / (v * eulerProd X) ≤ geoWeight S v`. -/
lemma inv_mul_eulerProd_le_geoWeight {X : ℕ} {S : Finset ℕ} (hSX : S ⊆ Nat.primesLE X)
    {v : ℕ} (hv : IsSmooth S v) :
    ENNReal.ofReal (((v : ℝ) * eulerProd X)⁻¹) ≤ geoWeight S v := by
  have hSp : ∀ p ∈ S, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp (hSX hp)).2
  rw [geoWeight_eq_inv_mul_prod hSp hv]
  have heq : ∏ p ∈ S, (1 - (p : ℝ)⁻¹) = (eulerProdOf S)⁻¹ := by
    unfold eulerProdOf; rw [Finset.prod_inv_distrib]; simp
  have hle : eulerProdOf S ≤ eulerProd X :=
    eulerProdOf_mono hSX fun p hp => (Nat.mem_primesLE.mp hp).2
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast hv.1
  have hprod_le : (v : ℝ) * eulerProdOf S ≤ (v : ℝ) * eulerProd X :=
    mul_le_mul_of_nonneg_left hle hv_pos.le
  rw [heq, ← mul_inv]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ (mul_pos hv_pos (eulerProdOf_pos hSp)) hprod_le)

end Erdos25SdnbeModel
