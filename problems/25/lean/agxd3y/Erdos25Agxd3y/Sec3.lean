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

public import Erdos25Agxd3y.Sec2
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 3: Scales, Preliminary Discards, Proposals, and Bounded-`s` `L²` Bound

This module formalizes Section 3 of `25/agxd3y`:
1. The scale tower `D_i`, `y_i`, `z_i = y_i^2`, `w_i = y_{i-1}`, gaps `I_i = (z_i, w_i]`,
   tops `T_i = (z_i^{D_i}, w_i]`, stopping index `J`, `M(s) = C_0 (1 + s)^{1/4}`, and `j(w)`.
2. Preliminary discards: `n < X^α`, `S_{y_0}(n) > n^{1/3}`, square divisors `p^2 ∣ n(n-1)`
   for `p > Y_*`, and `S_v(n) > v^{D_i/4}` at `v = y_i, z_i`.
3. Comparisons `Cmp` (`win i`, `mark m`, `term`), verification of equation `(2)` and the
   terminal bound `d ≤ n ≤ d Y_*^{M(J)}`.
4. Gap proposals `PropState`, `propDom`, `propW`, collision discard `≤ 16 cDom2 / Y_*`,
   filling blanks / overwriting, `testPat`, and selection of the first successful regular
   window (defaulting to the mark).
5. The bounded-`s` `L²` density-ratio + Cauchy–Schwarz bound: every valid non-terminal
   comparison has expected success weight `≤ C * cDom2 * (1 + M(s)) * exp 5 * √τ`.
-/

@[expose] public section

open scoped BigOperators Classical
open Finset Erdos25Arith Erdos25Agxd3y.Mertens Erdos25Agxd3y.Sec2

namespace Erdos25Agxd3y.Sec3

/-! ### 1. Scale tower and asymptotic estimates -/

/-- `D_i = D_0 + i^{1/10}`. -/
noncomputable def Dscale (D0 : ℝ) (i : ℕ) : ℝ :=
  D0 + (i : ℝ) ^ ((1 : ℝ) / 10)

lemma Dscale_zero (D0 : ℝ) : Dscale D0 0 = D0 := by
  simp [Dscale]

lemma Dscale_ge (D0 : ℝ) (i : ℕ) : D0 ≤ Dscale D0 i := by
  unfold Dscale
  linarith only [Real.rpow_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℝ)) ((1 : ℝ) / 10)]

lemma Dscale_mono (D0 : ℝ) {i k : ℕ} (h : i ≤ k) : Dscale D0 i ≤ Dscale D0 k := by
  unfold Dscale
  have h1 : (i : ℝ) ^ ((1 : ℝ) / 10) ≤ (k : ℝ) ^ ((1 : ℝ) / 10) :=
    Real.rpow_le_rpow (Nat.cast_nonneg i) (Nat.cast_le.mpr h) (by norm_num)
  linarith only [h1]

lemma Dscale_le_mul (D0 : ℝ) (hD0 : 1 ≤ D0) (i : ℕ) :
    Dscale D0 i ≤ (D0 + 1) * (1 + (i : ℝ)) ^ ((1 : ℝ) / 10) := by
  unfold Dscale
  have h1 : (1 : ℝ) ≤ 1 + (i : ℝ) := by have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; linarith only [hi0]
  have h2 : (1 : ℝ) ≤ (1 + (i : ℝ)) ^ ((1 : ℝ) / 10) := Real.one_le_rpow h1 (by norm_num)
  have h3 : (i : ℝ) ^ ((1 : ℝ) / 10) ≤ (1 + (i : ℝ)) ^ ((1 : ℝ) / 10) :=
    Real.rpow_le_rpow (Nat.cast_nonneg i) (by linarith only []) (by norm_num)
  nlinarith only [hD0, h2, h3]

lemma Dscale_succ_le_mul (D0 : ℝ) (hD0 : 1 ≤ D0) (i : ℕ) :
    Dscale D0 (i + 1) ≤ (D0 + 1) * (1 + (i : ℝ)) ^ ((1 : ℝ) / 10) := by
  unfold Dscale
  have h1 : (1 : ℝ) ≤ 1 + (i : ℝ) := by have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; linarith only [hi0]
  have h2 : (1 : ℝ) ≤ (1 + (i : ℝ)) ^ ((1 : ℝ) / 10) := Real.one_le_rpow h1 (by norm_num)
  have h3 : ((i + 1 : ℕ) : ℝ) = 1 + (i : ℝ) := by push_cast; ring
  rw [h3]; nlinarith only [hD0, h2]

/-- Logarithms of the scale tower: `logY 0 = θ * L`, `logY (i+1) = logY i / (4 * D_{i+1})`. -/
noncomputable def logY (θ L D0 : ℝ) : ℕ → ℝ
  | 0 => θ * L
  | i + 1 => logY θ L D0 i / (4 * Dscale D0 (i + 1))

lemma logY_pos {θ L D0 : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hD0 : 1 ≤ D0) :
    ∀ i, 0 < logY θ L D0 i
  | 0 => mul_pos hθ hL
  | i + 1 => div_pos (logY_pos hθ hL hD0 i) (by linarith only [hD0, Dscale_ge D0 (i + 1)])

lemma logY_eq_div_prod (θ L D0 : ℝ) (i : ℕ) :
    logY θ L D0 i = θ * L / ∏ t ∈ Icc 1 i, (4 * Dscale D0 t) := by
  induction i with
  | zero => simp [logY]
  | succ i ih =>
    rw [logY, ih, div_div, show Icc 1 (i + 1) = insert (i + 1) (Icc 1 i) by ext x; simp; omega,
      Finset.prod_insert (by simp), mul_comm (4 * Dscale D0 (i + 1))]

lemma logY_antitone {θ L D0 : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hD0 : 1 ≤ D0)
    {i k : ℕ} (h : i ≤ k) : logY θ L D0 k ≤ logY θ L D0 i := by
  induction k with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact le_rfl
  | succ k ih =>
    by_cases hik : i = k + 1
    · subst hik; exact le_rfl
    · have h1 := ih (by omega)
      have h2 : logY θ L D0 (k + 1) ≤ logY θ L D0 k := by
        rw [logY]; exact div_le_self (logY_pos hθ hL hD0 k).le (by linarith only [hD0, Dscale_ge D0 (k + 1)])
      exact h2.trans h1

lemma logY_le_div_four_pow {θ L D0 : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hD0 : 1 ≤ D0) :
    ∀ i : ℕ, logY θ L D0 i ≤ θ * L / (4 : ℝ) ^ i
  | 0 => by simp [logY]
  | i + 1 => by
    rw [logY, pow_succ, ← div_div (θ * L)]
    have h4 : (4 : ℝ) ≤ 4 * Dscale D0 (i + 1) := by linarith only [hD0, Dscale_ge D0 (i + 1)]
    exact (div_le_div_of_nonneg_right (logY_le_div_four_pow hθ hL hD0 i) (by linarith only [h4])).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) h4)

lemma exists_logY_lt {θ L D0 v : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hD0 : 1 ≤ D0) (hv : 0 < v) :
    ∃ i : ℕ, logY θ L D0 i < v := by
  let k := Nat.ceil (θ * L / v) + 1
  refine ⟨k, (logY_le_div_four_pow hθ hL hD0 k).trans_lt ?_⟩
  rw [div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 4) k)]
  have h1 : (k : ℝ) ≤ (4 : ℝ) ^ k :=
    ((by exact_mod_cast Nat.lt_two_pow_self.le : (k : ℝ) ≤ (2 : ℝ) ^ k)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
  have h2 : θ * L / v < (k : ℝ) := by
    dsimp [k]; push_cast; linarith only [Nat.le_ceil (θ * L / v)]
  have h3 : θ * L < (k : ℝ) * v := (div_lt_iff₀ hv).mp h2
  nlinarith only [h1, h3, hv]

/-- Scale `y_i = exp (logY θ (log X) D0 i)`. -/
noncomputable def yScale (θ X D0 : ℝ) (i : ℕ) : ℝ :=
  Real.exp (logY θ (Real.log X) D0 i)

/-- Lower gap endpoint `z_i = y_i^2`. -/
noncomputable def zScale (θ X D0 : ℝ) (i : ℕ) : ℝ :=
  yScale θ X D0 i ^ 2

/-- Upper gap endpoint `w_i = y_{i-1}`. -/
noncomputable def wScale (θ X D0 : ℝ) (i : ℕ) : ℝ :=
  yScale θ X D0 (i - 1)

/-- Gap `I_i = (z_i, w_i]`. -/
noncomputable def Igap (θ X D0 : ℝ) (i : ℕ) : Finset ℕ :=
  primesIoc (zScale θ X D0 i) (wScale θ X D0 i)

/-- Gap top `T_i = (z_i^{D_i}, w_i]`. -/
noncomputable def Ttop (θ X D0 : ℝ) (i : ℕ) : Finset ℕ :=
  primesIoc (zScale θ X D0 i ^ Dscale D0 i) (wScale θ X D0 i)

/-- Sum of `1 / (p - 1)` over the gap top `T_i`. -/
noncomputable def Vgap (θ X D0 : ℝ) (i : ℕ) : ℝ :=
  ∑ p ∈ Ttop θ X D0 i, ((p : ℝ) - 1)⁻¹

/-- Stopping index `J = max {i : y_i ≥ Y_*}` (when `Y_* ≤ y_0`). -/
noncomputable def Jmax (θ X D0 : ℝ) (Ystar : ℕ) : ℕ :=
  if h : ∃ i : ℕ, logY θ (Real.log X) D0 i < Real.log (Ystar : ℝ) then Nat.find h - 1 else 0

lemma yScale_pos (θ X D0 : ℝ) (i : ℕ) : 0 < yScale θ X D0 i := Real.exp_pos _

lemma log_yScale (θ X D0 : ℝ) (i : ℕ) :
    Real.log (yScale θ X D0 i) = logY θ (Real.log X) D0 i := Real.log_exp _

lemma yScale_zero {θ X D0 : ℝ} (hX : 0 < X) : yScale θ X D0 0 = X ^ θ := by
  rw [yScale, logY, Real.rpow_def_of_pos hX, mul_comm]

lemma zScale_pos (θ X D0 : ℝ) (i : ℕ) : 0 < zScale θ X D0 i := sq_pos_of_pos (yScale_pos θ X D0 i)

lemma log_zScale (θ X D0 : ℝ) (i : ℕ) :
    Real.log (zScale θ X D0 i) = 2 * logY θ (Real.log X) D0 i := by
  rw [zScale, Real.log_pow, log_yScale]; push_cast; rfl

lemma yScale_antitone {θ X D0 : ℝ} (hθ : 0 < θ) (hX : 1 < X) (hD0 : 1 ≤ D0)
    {i k : ℕ} (h : i ≤ k) : yScale θ X D0 k ≤ yScale θ X D0 i :=
  Real.exp_le_exp.mpr (logY_antitone hθ (Real.log_pos hX) hD0 h)

lemma zScale_rpow_D_sq {θ X D0 : ℝ} {i : ℕ} (hi : 1 ≤ i) (hD0 : 1 ≤ D0) :
    (zScale θ X D0 i ^ Dscale D0 i) ^ 2 = wScale θ X D0 i := by
  have h1 : Real.log ((zScale θ X D0 i ^ Dscale D0 i) ^ 2) = Real.log (wScale θ X D0 i) := by
    rw [Real.log_pow, Real.log_rpow (zScale_pos θ X D0 i), log_zScale, wScale, log_yScale]
    have heq : i - 1 + 1 = i := by omega
    have hly : logY θ (Real.log X) D0 i = logY θ (Real.log X) D0 (i - 1) / (4 * Dscale D0 i) := by
      conv_lhs => rw [← heq, logY, heq]
    rw [hly]
    have hDp : Dscale D0 i ≠ 0 := by linarith only [hD0, Dscale_ge D0 i]
    push_cast; field_simp [hDp]; ring
  exact Real.log_injOn_pos (sq_pos_of_pos (Real.rpow_pos_of_pos (zScale_pos ..) _)) (yScale_pos ..) h1

lemma yScale_succ_rpow {θ X D0 : ℝ} (hD0 : 1 ≤ D0) (i : ℕ) :
    yScale θ X D0 (i + 1) ^ (4 * Dscale D0 (i + 1)) = yScale θ X D0 i := by
  have hl : Real.log (yScale θ X D0 (i + 1) ^ (4 * Dscale D0 (i + 1))) = Real.log (yScale θ X D0 i) := by
    rw [Real.log_rpow (yScale_pos ..), log_yScale, log_yScale, logY]
    have hDp : Dscale D0 (i + 1) ≠ 0 := by linarith only [hD0, Dscale_ge D0 (i + 1)]
    field_simp [hDp]
  exact Real.log_injOn_pos (Real.rpow_pos_of_pos (yScale_pos ..) _) (yScale_pos ..) hl

lemma gap_chain {θ X D0 : ℝ} (hθ : 0 < θ) (hX : 1 < X) (hD0 : 1 ≤ D0) {i : ℕ} (hi : 1 ≤ i) :
    yScale θ X D0 i ≤ zScale θ X D0 i ∧
    zScale θ X D0 i ≤ zScale θ X D0 i ^ Dscale D0 i ∧
    zScale θ X D0 i ^ Dscale D0 i ≤ wScale θ X D0 i := by
  have hy1 : 1 ≤ yScale θ X D0 i := Real.one_le_exp (logY_pos hθ (Real.log_pos hX) hD0 i).le
  have hz1 : 1 ≤ zScale θ X D0 i := one_le_pow₀ hy1
  refine ⟨by rw [zScale]; nlinarith only [hy1], (by simpa using Real.rpow_le_rpow_of_exponent_le hz1 (hD0.trans (Dscale_ge D0 i))), ?_⟩
  rw [← zScale_rpow_D_sq hi hD0]
  have h1 : 1 ≤ zScale θ X D0 i ^ Dscale D0 i := Real.one_le_rpow hz1 (by linarith only [hD0, Dscale_ge D0 i])
  nlinarith only [h1]

lemma Ttop_subset_Igap {θ X D0 : ℝ} (hθ : 0 < θ) (hX : 1 < X) (hD0 : 1 ≤ D0) {i : ℕ} (hi : 1 ≤ i) :
    Ttop θ X D0 i ⊆ Igap θ X D0 i :=
  primesIoc_mono (gap_chain hθ hX hD0 hi).2.1 le_rfl

lemma Igap_disjoint {θ X D0 : ℝ} (hθ : 0 < θ) (hX : 1 < X) (hD0 : 1 ≤ D0)
    {i k : ℕ} (hi : 1 ≤ i) (hik : i < k) :
    Disjoint (Igap θ X D0 k) (Igap θ X D0 i) :=
  primesIoc_disjoint ((yScale_antitone hθ hX hD0 (show i ≤ k - 1 by omega)).trans (gap_chain hθ hX hD0 hi).1)

lemma Igap_disjoint_ne {θ X D0 : ℝ} (hθ : 0 < θ) (hX : 1 < X) (hD0 : 1 ≤ D0)
    {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) (hne : i ≠ k) :
    Disjoint (Igap θ X D0 i) (Igap θ X D0 k) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (Igap_disjoint hθ hX hD0 hi h).symm
  · exact Igap_disjoint hθ hX hD0 hk h

lemma Vgap_bounds {θ X D0 : ℝ} (hθ : 0 < θ) (hX : 1 < X) (hD0 : 1 ≤ D0)
    {i : ℕ} (hi : 1 ≤ i) (hy24 : Real.exp 24 ≤ yScale θ X D0 i) :
    (1 : ℝ) / 4 ≤ Vgap θ X D0 i ∧ Vgap θ X D0 i ≤ 4 := by
  have hc := gap_chain hθ hX hD0 hi
  unfold Vgap Ttop
  rw [← zScale_rpow_D_sq hi hD0]
  exact sum_inv_primes_Ioc_sq_bounds (hy24.trans (hc.1.trans hc.2.1))

lemma Jmax_spec {θ X D0 : ℝ} {Ystar : ℕ} (hθ : 0 < θ) (hX : 1 < X) (hD0 : 1 ≤ D0)
    (hYs : 2 ≤ Ystar) (hYs_y0 : (Ystar : ℝ) ≤ yScale θ X D0 0) :
    (∀ i ≤ Jmax θ X D0 Ystar, (Ystar : ℝ) ≤ yScale θ X D0 i) ∧
    yScale θ X D0 (Jmax θ X D0 Ystar + 1) < (Ystar : ℝ) := by
  have hL : 0 < Real.log X := Real.log_pos hX
  have hlY : 0 < Real.log (Ystar : ℝ) := Real.log_pos (by exact_mod_cast hYs)
  have hex := exists_logY_lt hθ hL hD0 hlY
  set k := Nat.find hex
  have hk_lt : logY θ (Real.log X) D0 k < Real.log (Ystar : ℝ) := Nat.find_spec hex
  have hk_min : ∀ m < k, Real.log (Ystar : ℝ) ≤ logY θ (Real.log X) D0 m := fun m hm =>
    not_lt.mp (Nat.find_min hex hm)
  have h0_ge : Real.log (Ystar : ℝ) ≤ logY θ (Real.log X) D0 0 := by
    have := Real.log_le_log (by exact_mod_cast (show 0 < Ystar by omega)) hYs_y0
    rwa [log_yScale] at this
  have hk_pos : 1 ≤ k := by
    by_contra h; push Not at h
    have hk0 : k = 0 := by omega
    rw [hk0] at hk_lt; linarith only [hk_lt, h0_ge]
  have hJ_eq : Jmax θ X D0 Ystar = k - 1 := by simp [Jmax, hex, k]
  refine ⟨fun i hi => ?_, ?_⟩
  · have := Real.exp_le_exp.mpr (hk_min i (by omega))
    rwa [Real.exp_log (by exact_mod_cast (show 0 < Ystar by omega))] at this
  · rw [hJ_eq, show k - 1 + 1 = k by omega, yScale]
    have := Real.exp_lt_exp.mpr hk_lt
    rwa [Real.exp_log (by exact_mod_cast (show 0 < Ystar by omega))] at this

lemma yScale_Jmax_lt_rpow {θ X D0 : ℝ} {Ystar : ℕ} (hθ : 0 < θ) (hX : 1 < X) (hD0 : 1 ≤ D0)
    (hYs : 2 ≤ Ystar) (hYs_y0 : (Ystar : ℝ) ≤ yScale θ X D0 0) :
    yScale θ X D0 (Jmax θ X D0 Ystar) <
      (Ystar : ℝ) ^ (4 * Dscale D0 (Jmax θ X D0 Ystar + 1)) := by
  rw [← yScale_succ_rpow hD0 (Jmax θ X D0 Ystar)]
  exact Real.rpow_lt_rpow (yScale_pos ..).le (Jmax_spec hθ hX hD0 hYs hYs_y0).2
    (by linarith only [hD0, Dscale_ge D0 (Jmax θ X D0 Ystar + 1)])

lemma le_Jmax_of_log_ge {θ X D0 : ℝ} {Ystar K : ℕ} (hθ : 0 < θ) (hX : 1 < X) (hD0 : 1 ≤ D0)
    (hYs : 2 ≤ Ystar)
    (hK : Real.log (Ystar : ℝ) * ∏ t ∈ Icc 1 K, (4 * Dscale D0 t) ≤ θ * Real.log X) :
    K ≤ Jmax θ X D0 Ystar := by
  have hL : 0 < Real.log X := Real.log_pos hX
  have hprod : 0 < ∏ t ∈ Icc 1 K, (4 * Dscale D0 t) :=
    Finset.prod_pos fun t _ => by linarith only [hD0, Dscale_ge D0 t]
  have hK_ge : Real.log (Ystar : ℝ) ≤ logY θ (Real.log X) D0 K := by
    rw [logY_eq_div_prod]; exact (le_div_iff₀ hprod).mpr hK
  have h0_ge : (Ystar : ℝ) ≤ yScale θ X D0 0 := by
    have := Real.exp_le_exp.mpr (hK_ge.trans (logY_antitone hθ hL hD0 (Nat.zero_le K)))
    rwa [Real.exp_log (by exact_mod_cast (show 0 < Ystar by omega))] at this
  have hlt := (Jmax_spec hθ hX hD0 hYs h0_ge).2
  by_contra hc; push Not at hc
  have hle := yScale_antitone hθ hX hD0 (show Jmax θ X D0 Ystar + 1 ≤ K by omega)
  have hKY : (Ystar : ℝ) ≤ yScale θ X D0 K := by
    have := Real.exp_le_exp.mpr hK_ge
    rwa [Real.exp_log (by exact_mod_cast (show 0 < Ystar by omega))] at this
  linarith only [hlt, hle, hKY]

/-- Uniform multiplier `C_0(θ, D_0)` in `M(s) = C_0 (1 + s)^{1/4}`. -/
noncomputable def C0scale (θ D0 : ℝ) : ℝ :=
  max (1 / θ) (100 * (D0 + 1) ^ 2)

/-- Cutoff exponent `M(s) = C_0 (1 + s)^{1/4}`. -/
noncomputable def Mscale (θ D0 : ℝ) (s : ℕ) : ℝ :=
  C0scale θ D0 * (1 + (s : ℝ)) ^ ((1 : ℝ) / 4)

lemma C0scale_pos {θ D0 : ℝ} (hD0 : 1 ≤ D0) : 0 < C0scale θ D0 := by
  unfold C0scale
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

lemma Mscale_nonneg {θ D0 : ℝ} (hD0 : 1 ≤ D0) (s : ℕ) : 0 ≤ Mscale θ D0 s :=
  mul_nonneg (C0scale_pos hD0).le (Real.rpow_nonneg (by positivity) _)

/-- Doubly-logarithmic scale parameter `j(X, w) = log (log X / log w)`. -/
noncomputable def jParam (X w : ℝ) : ℝ :=
  Real.log (Real.log X / Real.log w)

lemma jParam_yScale_eq {θ X D0 : ℝ} (hθ : 0 < θ) (hX : 1 < X) (hD0 : 1 ≤ D0) (s : ℕ) :
    jParam X (yScale θ X D0 s) = Real.log (1 / θ) + ∑ t ∈ Icc 1 s, Real.log (4 * Dscale D0 t) := by
  have hL := Real.log_pos hX
  have hprod : 0 < ∏ t ∈ Icc 1 s, (4 * Dscale D0 t) :=
    Finset.prod_pos fun t _ => by linarith only [hD0, Dscale_ge D0 t]
  rw [jParam, log_yScale, logY_eq_div_prod]
  have hrat : Real.log X / (θ * Real.log X / ∏ t ∈ Icc 1 s, (4 * Dscale D0 t)) =
      (1 / θ) * ∏ t ∈ Icc 1 s, (4 * Dscale D0 t) := by
    field_simp [hθ.ne', hL.ne', hprod.ne']
  rw [hrat, Real.log_mul (by positivity) hprod.ne',
    Real.log_prod fun t _ => (by linarith only [hD0, Dscale_ge D0 t] : 4 * Dscale D0 t ≠ 0)]

lemma jParam_ge_step {θ X D0 w : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hX : 1 < X) (hD0 : 1 ≤ D0)
    (s : ℕ) (hw1 : 1 < w) (hw : w ≤ yScale θ X D0 s) :
    (s : ℝ) ≤ jParam X w := by
  have hL := Real.log_pos hX
  have hlw := Real.log_pos hw1
  have hmono : jParam X (yScale θ X D0 s) ≤ jParam X w :=
    Real.log_le_log (div_pos hL (Real.log_pos (hw1.trans_le hw)))
      (div_le_div_of_nonneg_left hL.le hlw (Real.log_le_log (by linarith only [hw1]) hw))
  refine le_trans ?_ hmono
  rw [jParam_yScale_eq hθ hX hD0 s]
  have h1 : 0 ≤ Real.log (1 / θ) := Real.log_nonneg ((one_le_div hθ).mpr hθ1)
  have h2 : (s : ℝ) ≤ ∑ t ∈ Icc 1 s, Real.log (4 * Dscale D0 t) := by
    calc (s : ℝ) = ∑ _t ∈ Icc 1 s, (1 : ℝ) := by simp
      _ ≤ ∑ t ∈ Icc 1 s, Real.log (4 * Dscale D0 t) := Finset.sum_le_sum fun t _ => by
          have : Real.exp 1 ≤ 4 * Dscale D0 t := by
            linarith only [Real.exp_one_lt_d9, hD0, Dscale_ge D0 t]
          exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) this)
  linarith only [h1, h2]

lemma jParam_le_poly {θ X D0 w : ℝ} (hθ : 0 < θ) (hX : 1 < X) (hD0 : 1 ≤ D0)
    (s : ℕ) (hw : yScale θ X D0 (s + 1) ≤ w) :
    jParam X w ≤ Real.log (1 / θ) + 4 * (D0 + 1) * ((s : ℝ) + 2) ^ 2 := by
  have hL := Real.log_pos hX
  have hy1 : 1 < yScale θ X D0 (s + 1) := Real.one_lt_exp_iff.mpr (logY_pos hθ hL hD0 (s + 1))
  have hmono : jParam X w ≤ jParam X (yScale θ X D0 (s + 1)) :=
    Real.log_le_log (div_pos hL (Real.log_pos (hy1.trans_le hw)))
      (div_le_div_of_nonneg_left hL.le (Real.log_pos hy1) (Real.log_le_log (by linarith only [hy1]) hw))
  refine hmono.trans ?_
  rw [jParam_yScale_eq hθ hX hD0 (s + 1)]
  have hsum : ∑ t ∈ Icc 1 (s + 1), Real.log (4 * Dscale D0 t) ≤ 4 * (D0 + 1) * ((s : ℝ) + 2) ^ 2 := by
    calc ∑ t ∈ Icc 1 (s + 1), Real.log (4 * Dscale D0 t)
        ≤ ∑ _t ∈ Icc 1 (s + 1), (4 * (D0 + 1) * ((s : ℝ) + 2)) := Finset.sum_le_sum fun t ht => by
          have hDt : 0 < 4 * Dscale D0 t := by linarith only [hD0, Dscale_ge D0 t]
          have hle1 := Real.log_le_sub_one_of_pos hDt
          have hts : t ≤ s + 1 := (mem_Icc.mp ht).2
          have h1 : (1 + (t : ℝ)) ^ ((1 : ℝ) / 10) ≤ (s : ℝ) + 2 := by
            refine (Real.rpow_le_self_of_one_le (by have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t; linarith only [ht0]) (by norm_num)).trans ?_
            have : (t : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast hts
            linarith only [this]
          have h2 := Dscale_le_mul D0 hD0 t
          nlinarith only [hle1, h1, h2, hD0]
      _ = ((s + 1 : ℕ) : ℝ) * (4 * (D0 + 1) * ((s : ℝ) + 2)) := by simp
      _ ≤ 4 * (D0 + 1) * ((s : ℝ) + 2) ^ 2 := by have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; push_cast; nlinarith only [hD0, hs0]
  linarith only [hsum]

lemma w_rpow_exp_j_le_zScale_half {θ X D0 w : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hX : 1 < X) (hD0 : 1 ≤ D0) {s : ℕ} (hs : 4 ≤ s)
    (hw1 : 1 < w) (hw_hi : w ≤ yScale θ X D0 s)
    (hj_s : jParam X w ≤ ((s : ℝ) / 2) ^ 10) :
    w ^ Real.exp (jParam X w ^ ((1 : ℝ) / 10)) ≤ zScale θ X D0 (s / 2) := by
  have hL := Real.log_pos hX
  have hw0 : 0 < w := by linarith only [hw1]
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hsp : (0 : ℝ) < (s : ℝ) / 2 := by
    have hs4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith only [hs4]
  have hj_nn : 0 ≤ jParam X w := (Nat.cast_nonneg s).trans (jParam_ge_step hθ hθ1 hX hD0 s hw1 hw_hi)
  have hj10 : jParam X w ^ ((1 : ℝ) / 10) ≤ (s : ℝ) / 2 := by
    calc jParam X w ^ ((1 : ℝ) / 10)
        ≤ (((s : ℝ) / 2) ^ 10) ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow hj_nn hj_s (by norm_num)
      _ = (s : ℝ) / 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hsp.le]; norm_num
  have hprod_ge : Real.exp ((s : ℝ) / 2) ≤ ∏ t ∈ Icc (s / 2 + 1) s, (4 * Dscale D0 t) := by
    have hcard : (s : ℝ) / 2 ≤ ((s - s / 2 : ℕ) : ℝ) := by
      have : s ≤ 2 * (s - s / 2) := by omega
      have h' : (s : ℝ) ≤ 2 * ((s - s / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith only [h']
    calc Real.exp ((s : ℝ) / 2) ≤ Real.exp (((s - s / 2 : ℕ) : ℝ) * 1) := Real.exp_le_exp.mpr (by linarith only [hcard])
      _ = Real.exp 1 ^ (s - s / 2) := by rw [Real.exp_natCast_mul]
      _ = ∏ _t ∈ Icc (s / 2 + 1) s, Real.exp 1 := by simp [show s + 1 - (s / 2 + 1) = s - s / 2 by omega]
      _ ≤ ∏ t ∈ Icc (s / 2 + 1) s, (4 * Dscale D0 t) := prod_le_prod_real (fun _ _ => (Real.exp_pos 1).le)
          fun t _ => by linarith only [Real.exp_one_lt_d9, hD0, Dscale_ge D0 t]
  have hsplit : ∏ t ∈ Icc 1 s, (4 * Dscale D0 t) =
      (∏ t ∈ Icc 1 (s / 2), (4 * Dscale D0 t)) * ∏ t ∈ Icc (s / 2 + 1) s, (4 * Dscale D0 t) := by
    rw [← Finset.prod_union (by simp [Finset.disjoint_left]; omega)]
    congr 1; ext t; simp; omega
  have hlog_rel : logY θ (Real.log X) D0 (s / 2) =
      logY θ (Real.log X) D0 s * ∏ t ∈ Icc (s / 2 + 1) s, (4 * Dscale D0 t) := by
    rw [logY_eq_div_prod, logY_eq_div_prod, hsplit]
    have hp1 : 0 < ∏ t ∈ Icc 1 (s / 2), (4 * Dscale D0 t) :=
      Finset.prod_pos fun t _ => by linarith only [hD0, Dscale_ge D0 t]
    have hp2 : 0 < ∏ t ∈ Icc (s / 2 + 1) s, (4 * Dscale D0 t) :=
      Finset.prod_pos fun t _ => by linarith only [hD0, Dscale_ge D0 t]
    field_simp [hp1.ne', hp2.ne']
  have hlw_le : Real.log w ≤ logY θ (Real.log X) D0 s :=
    (Real.log_le_log hw0 hw_hi).trans_eq (log_yScale ..)
  have hlys_pos := logY_pos hθ hL hD0 s
  have hlog_ineq : Real.log (w ^ Real.exp (jParam X w ^ ((1 : ℝ) / 10))) ≤ Real.log (zScale θ X D0 (s / 2)) := by
    rw [Real.log_rpow hw0, log_zScale, hlog_rel]
    have h1 : Real.exp (jParam X w ^ ((1 : ℝ) / 10)) ≤ Real.exp ((s : ℝ) / 2) := Real.exp_le_exp.mpr hj10
    have h2 : Real.exp ((s : ℝ) / 2) * Real.log w ≤
        (∏ t ∈ Icc (s / 2 + 1) s, (4 * Dscale D0 t)) * logY θ (Real.log X) D0 s :=
      mul_le_mul hprod_ge hlw_le hlw.le (by linarith only [Real.exp_pos ((s : ℝ) / 2), hprod_ge])
    have h1' := mul_le_mul_of_nonneg_right h1 hlw.le
    have h12 : Real.exp (jParam X w ^ ((1 : ℝ) / 10)) * Real.log w ≤
        (∏ t ∈ Icc (s / 2 + 1) s, (4 * Dscale D0 t)) * logY θ (Real.log X) D0 s := h1'.trans h2
    have hpr_nn : 0 ≤ (∏ t ∈ Icc (s / 2 + 1) s, (4 * Dscale D0 t)) * logY θ (Real.log X) D0 s :=
      mul_nonneg (by linarith only [Real.exp_pos ((s : ℝ) / 2), hprod_ge]) hlys_pos.le
    nlinarith only [h12, hpr_nn]
  exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hw0 _) (zScale_pos ..)).mp hlog_ineq

/-- `M(s) ≤ s` for all sufficiently large `s`. -/
lemma Mscale_le_step {θ D0 : ℝ} (hD0 : 1 ≤ D0) {s : ℕ}
    (hs : (C0scale θ D0 + 1) ^ 2 + 4 ≤ (s : ℝ)) :
    Mscale θ D0 s ≤ (s : ℝ) := by
  have hC := C0scale_pos (θ := θ) hD0
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by nlinarith only [hs, hC]
  have h1 : 1 + (s : ℝ) ≤ ((s : ℝ) ^ 2) := by nlinarith only [hs, hC]
  have h2 : (1 + (s : ℝ)) ^ ((1 : ℝ) / 4) ≤ (s : ℝ) ^ ((1 : ℝ) / 2) := by
    calc (1 + (s : ℝ)) ^ ((1 : ℝ) / 4) ≤ ((s : ℝ) ^ 2) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by linarith only [hs1]) h1 (by norm_num)
      _ = (s : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hs1])]; norm_num
  have h3 : C0scale θ D0 ≤ (s : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : C0scale θ D0 ^ 2 ≤ (s : ℝ) := by nlinarith only [hs, hC]
    calc C0scale θ D0 = (C0scale θ D0 ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le]; norm_num
      _ ≤ (s : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)
  have h4 := mul_le_mul h3 h2 (Real.rpow_nonneg (by linarith only [hs1]) _) (Real.rpow_nonneg (by linarith only [hs1]) _)
  rw [← Real.rpow_add (by linarith only [hs1])] at h4
  norm_num at h4; exact h4

/-- `jParam X w ≤ (s / 2)^10` for all sufficiently large `s`. -/
lemma jParam_le_half_pow_ten {θ X D0 w : ℝ} (hθ : 0 < θ) (hX : 1 < X) (hD0 : 1 ≤ D0)
    {s : ℕ} (hw : yScale θ X D0 (s + 1) ≤ w)
    (hs : max (Real.log (1 / θ)) 1 + 100 * (D0 + 1) + 100 ≤ (s : ℝ)) :
    jParam X w ≤ ((s : ℝ) / 2) ^ 10 := by
  refine (jParam_le_poly hθ hX hD0 s hw).trans ?_
  have hs100 : (100 : ℝ) ≤ (s : ℝ) := by
    have := le_max_right (Real.log (1 / θ)) 1
    linarith only [hs, this, hD0]
  have hsp : (50 : ℝ) ≤ (s : ℝ) / 2 := by linarith only [hs100]
  have hpow : ((s : ℝ) / 2) ^ 4 ≤ ((s : ℝ) / 2) ^ 10 :=
    pow_le_pow_right₀ (by linarith only [hsp]) (by norm_num)
  have h1 : (s : ℝ) + 2 ≤ 2 * (s : ℝ) := by linarith only [hs100]
  have h2 : ((s : ℝ) + 2) ^ 2 ≤ 4 * (s : ℝ) ^ 2 := by nlinarith only [h1, hs100]
  have h3 : 4 * (D0 + 1) ≤ (s : ℝ) / 25 := by
    have := le_max_right (Real.log (1 / θ)) 1; linarith only [hs, this, hD0]
  have h4 : Real.log (1 / θ) ≤ (s : ℝ) ^ 3 / 100 := by
    have hlog := le_max_left (Real.log (1 / θ)) 1
    have hls : Real.log (1 / θ) ≤ (s : ℝ) := by linarith only [hs, hlog, hD0]
    have : 100 ≤ (s : ℝ) ^ 2 := by nlinarith only [hs100]
    nlinarith only [hls, this, hs100]
  have h5 : 4 * (D0 + 1) * ((s : ℝ) + 2) ^ 2 ≤ (s : ℝ) ^ 3 := by
    nlinarith only [h2, h3, hD0, hs100]
  have h6 : (s : ℝ) ^ 3 + (s : ℝ) ^ 3 / 100 ≤ ((s : ℝ) / 2) ^ 4 := by
    have : (s : ℝ) ^ 3 * (101 / 100 : ℝ) ≤ (s : ℝ) ^ 3 * ((s : ℝ) / 16) := by
      have : 0 ≤ (s : ℝ) ^ 3 := by positivity
      nlinarith only [hs100, this]
    linarith only [this]
  linarith only [h4, h5, h6, hpow]

/-! ### 2. Preliminary discards -/

/-- Helper: logarithmic sum of integers in `[2, X]` with `m ∣ n ∨ m ∣ n - 1` is `≤ (2 / m) (1 + log X)`. -/
private lemma sum_inv_dvd_or_pred_le {m X : ℕ} (hm : 1 ≤ m) (hX : 1 ≤ X) :
    ∑ n ∈ (Icc 2 X).filter (fun n : ℕ => m ∣ n ∨ m ∣ n - 1), (n : ℝ)⁻¹ ≤
      (2 / (m : ℝ)) * (1 + Real.log (X : ℝ)) := by
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcov : (Icc 2 X).filter (fun n : ℕ => m ∣ n ∨ m ∣ n - 1) ⊆
      (Icc 1 X).image (fun k => m * k) ∪ (Icc 1 X).image (fun k => m * k + 1) := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnI, hd | hd⟩
    · rcases hd with ⟨k, rfl⟩
      refine mem_union_left _ (mem_image.mpr ⟨k, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩)
      · by_contra h
        have hk0 : k = 0 := by omega
        subst hk0; simp at hnI
      · exact (Nat.le_mul_of_pos_left k hm).trans (mem_Icc.mp hnI).2
    · rcases hd with ⟨k, hk⟩
      have hn2 := (mem_Icc.mp hnI).1
      refine mem_union_right _ (mem_image.mpr ⟨k, mem_Icc.mpr ⟨?_, ?_⟩, by omega⟩)
      · by_contra h
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk; omega
      · have hnX := (mem_Icc.mp hnI).2
        exact (Nat.le_mul_of_pos_left k hm).trans (by omega)
  have h1 : ∑ n ∈ (Icc 1 X).image (fun k => m * k), (n : ℝ)⁻¹ ≤
      (m : ℝ)⁻¹ * ∑ k ∈ Icc 1 X, (k : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_image_le_of_nonneg (fun _ _ => by positivity) |>.trans_eq ?_
    refine Finset.sum_congr rfl fun k _ => ?_; push_cast; rw [mul_inv]
  have h2 : ∑ n ∈ (Icc 1 X).image (fun k => m * k + 1), (n : ℝ)⁻¹ ≤
      (m : ℝ)⁻¹ * ∑ k ∈ Icc 1 X, (k : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine (Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_pos : (0 : ℝ) < (m : ℝ) * (k : ℝ) := mul_pos hm_r (Nat.cast_pos.mpr (mem_Icc.mp hk).1)
    rw [← mul_inv]; push_cast
    exact inv_anti₀ hk_pos (by linarith only [])
  have h3 := sum_union_le_of_nonneg (s := (Icc 1 X).image (fun k => m * k))
    (t := (Icc 1 X).image (fun k => m * k + 1)) (f := fun n : ℕ => (n : ℝ)⁻¹) (fun _ _ => by positivity)
  have h4 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) hcov (fun _ _ _ => by positivity)
  have h5 := sum_inv_Icc_one_le X hX
  rw [div_eq_mul_inv]
  have h6 : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_r.le
  nlinarith only [h1, h2, h3, h4, h5, h6]

/-- Discard 1: `n < X^α` has weight `≤ α + 2 / log X`. -/
lemma discard_small_n {α : ℝ} {X : ℕ} (_hα : 0 < α) (hX : 3 ≤ X)
    (hXa : 1 ≤ (X : ℝ) ^ α) :
    (Real.log (X : ℝ))⁻¹ * ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => (n : ℝ) < (X : ℝ) ^ α), (n : ℝ)⁻¹ ≤
      α + (Real.log (X : ℝ))⁻¹ := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hsub : (Icc 1 X).filter (fun n : ℕ => (n : ℝ) < (X : ℝ) ^ α) ⊆ Icc 1 (Nat.floor ((X : ℝ) ^ α)) := by
    intro n hn; rcases mem_filter.mp hn with ⟨hnI, hlt⟩
    exact mem_Icc.mpr ⟨(mem_Icc.mp hnI).1, Nat.le_floor hlt.le⟩
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (sum_inv_Icc_one_le_of_nonneg _ hXa (Nat.floor_le (by linarith only [hXa])))
  rw [Real.log_rpow hX_pos] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL.le)
  have heq : (Real.log (X : ℝ))⁻¹ * (1 + α * Real.log (X : ℝ)) = α + (Real.log (X : ℝ))⁻¹ := by
    field_simp [hL.ne']; ring
  linarith only [h2, heq]

/-- Discard 2: `X^α ≤ n` and `n^{1/3} < S_{y_0}(n)` has weight `≤ (12 / α) * (θ + 12 / log X)`. -/
lemma discard_large_Sy0 {α θ : ℝ} {Y X : ℕ} (hα : 0 < α) (hθ : 0 < θ) (hY : 3 ≤ Y)
    (hX : 3 ≤ X) (hXa : 2 ≤ (X : ℝ) ^ α) (hYy0 : (Y : ℝ) ≤ (X : ℝ) ^ θ) :
    (Real.log (X : ℝ))⁻¹ *
        ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => (X : ℝ) ^ α ≤ (n : ℝ) ∧
            (n : ℝ) ^ ((1 : ℝ) / 3) < (Sprod (primesIoc (Y : ℝ) ((X : ℝ) ^ θ)) n : ℝ)), (n : ℝ)⁻¹ ≤
      (12 / α) * (θ + 12 / Real.log (X : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hL : 1 ≤ Real.log (X : ℝ) := by
    have hXr : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have : Real.exp 1 ≤ (X : ℝ) := by linarith only [Real.exp_one_lt_d9, hXr]
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) this)
  let P0 := primesIoc (Y : ℝ) ((X : ℝ) ^ θ)
  let E := (Icc 1 X).filter (fun n : ℕ => (X : ℝ) ^ α ≤ (n : ℝ) ∧
    (n : ℝ) ^ ((1 : ℝ) / 3) < (Sprod P0 n : ℝ))
  have hE2 : E ⊆ Icc 2 X := by
    intro n hn; rcases mem_filter.mp hn with ⟨hnI, hna, _⟩
    exact mem_Icc.mpr ⟨by exact_mod_cast (hXa.trans hna), (mem_Icc.mp hnI).2⟩
  have hmark : (α / 3 * Real.log (X : ℝ)) * ∑ n ∈ E, (n : ℝ)⁻¹ ≤
      ∑ n ∈ E, (n : ℝ)⁻¹ * ∑ p ∈ (natPat P0 n).1 ∪ (natPat P0 n).2, Real.log (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn => ?_
    rcases mem_filter.mp hn with ⟨_, hna, hlt⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hXa, hna]
    have hlog1 : α / 3 * Real.log (X : ℝ) ≤ Real.log ((n : ℝ) ^ ((1 : ℝ) / 3)) := by
      rw [Real.log_rpow hn_pos]
      have := Real.log_le_log (by positivity) hna
      rw [Real.log_rpow hX_pos] at this; linarith only [this]
    have hlog2 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 3)) < Real.log (Sprod P0 n : ℝ) :=
      Real.log_lt_log (Real.rpow_pos_of_pos hn_pos _) hlt
    have hlogS : Real.log (Sprod P0 n : ℝ) = ∑ p ∈ (natPat P0 n).1 ∪ (natPat P0 n).2, Real.log (p : ℝ) := by
      unfold Sprod; push_cast
      have hm := mem_patSpace.mp (natPat_mem (P := P0) (fun _ hq => primesIoc_prime hq) n)
      exact Real.log_prod fun p hp => (Nat.cast_pos.mpr (primesIoc_prime
        ((mem_union.mp hp).elim (fun h => hm.1 h) (fun h => hm.2.1 h))).pos).ne'
    nlinarith only [hlog1, hlog2, hlogS, inv_nonneg.mpr hn_pos.le]
  have hswap : ∑ n ∈ E, (n : ℝ)⁻¹ * ∑ p ∈ (natPat P0 n).1 ∪ (natPat P0 n).2, Real.log (p : ℝ) ≤
      ∑ p ∈ P0, Real.log (p : ℝ) * ∑ n ∈ (Icc 2 X).filter (fun n => p ∣ n ∨ p ∣ n - 1), (n : ℝ)⁻¹ := by
    calc _ = ∑ n ∈ E, ∑ p ∈ P0, if p ∈ (natPat P0 n).1 ∪ (natPat P0 n).2 then (n : ℝ)⁻¹ * Real.log (p : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          have hm := mem_patSpace.mp (natPat_mem (P := P0) (fun _ hq => primesIoc_prime hq) n)
          ext p; simp only [mem_filter, iff_and_self]; intro hp
          exact (mem_union.mp hp).elim (fun h => hm.1 h) (fun h => hm.2.1 h)
      _ = ∑ p ∈ P0, ∑ n ∈ E, if p ∈ (natPat P0 n).1 ∪ (natPat P0 n).2 then (n : ℝ)⁻¹ * Real.log (p : ℝ) else 0 :=
          Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun p hp => by
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hsub : E.filter (fun n => p ∈ (natPat P0 n).1 ∪ (natPat P0 n).2) ⊆
              (Icc 2 X).filter (fun n => p ∣ n ∨ p ∣ n - 1) := by
            intro n hn
            have hn2 := hE2 (mem_filter.mp hn).1
            have hd := ((natPat_nonblank_iff (fun _ hq => primesIoc_prime hq) n p (by have := (mem_Icc.mp hn2).1; omega)).mp
              (mem_filter.mp hn).2).2
            exact mem_filter.mpr ⟨hn2, (primesIoc_prime hp).dvd_mul.mp hd⟩
          have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (primesIoc_prime hp).one_le)
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)).trans_eq ?_
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hmert : ∑ p ∈ P0, Real.log (p : ℝ) / (p : ℝ) ≤ θ * Real.log (X : ℝ) + 12 := by
    have h1 := mertens1_interval (by exact_mod_cast (show 1 ≤ Y by omega)) hYy0
    have h2 : Real.log ((X : ℝ) ^ θ / (Y : ℝ)) ≤ θ * Real.log (X : ℝ) := by
      rw [Real.log_div (by positivity) (by exact_mod_cast (show Y ≠ 0 by omega)), Real.log_rpow hX_pos]
      linarith only [Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega) : (1 : ℝ) ≤ (Y : ℝ))]
    linarith only [h1, h2]
  have hbound : ∑ p ∈ P0, Real.log (p : ℝ) *
      ∑ n ∈ (Icc 2 X).filter (fun n => p ∣ n ∨ p ∣ n - 1), (n : ℝ)⁻¹ ≤
      2 * (1 + Real.log (X : ℝ)) * (θ * Real.log (X : ℝ) + 12) := by
    calc _ ≤ ∑ p ∈ P0, Real.log (p : ℝ) * ((2 / (p : ℝ)) * (1 + Real.log (X : ℝ))) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
            (sum_inv_dvd_or_pred_le (primesIoc_prime hp).one_le (by omega))
            (Real.log_nonneg (by exact_mod_cast (primesIoc_prime hp).one_le))
      _ = 2 * (1 + Real.log (X : ℝ)) * ∑ p ∈ P0, Real.log (p : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmert (by positivity)
  have h1L : 1 + Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith only [hL]
  have htot : (α / 3 * Real.log (X : ℝ)) * ∑ n ∈ E, (n : ℝ)⁻¹ ≤
      4 * Real.log (X : ℝ) * (θ * Real.log (X : ℝ) + 12) := by
    have hθL : 0 ≤ θ * Real.log (X : ℝ) + 12 := by positivity
    nlinarith only [hmark, hswap, hbound, h1L, hθL]
  have hsum_le : ∑ n ∈ E, (n : ℝ)⁻¹ ≤ (12 / α) * (θ * Real.log (X : ℝ) + 12) := by
    have hcoef : 0 < α / 3 * Real.log (X : ℝ) := by positivity
    rw [← mul_le_mul_iff_right₀ hcoef]
    have heq : α / 3 * Real.log (X : ℝ) * ((12 / α) * (θ * Real.log (X : ℝ) + 12)) =
        4 * Real.log (X : ℝ) * (θ * Real.log (X : ℝ) + 12) := by
      have hLne : Real.log (X : ℝ) ≠ 0 := by linarith only [hL]
      field_simp [hα.ne', hLne]; ring
    linarith only [htot, heq]
  calc (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E, (n : ℝ)⁻¹
      ≤ (Real.log (X : ℝ))⁻¹ * ((12 / α) * (θ * Real.log (X : ℝ) + 12)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (12 / α) * (θ + 12 / Real.log (X : ℝ)) := by
      have hLne : Real.log (X : ℝ) ≠ 0 := by linarith only [hL]
      field_simp [hLne]

/-- Discard 3: `n ∈ [2, X]` divisible by `p^2` in `n(n-1)` for some prime `p > Y_*` costs `≤ 4 / Y_*`. -/
lemma discard_sq_divisors {Ystar X : ℕ} (hYs : 2 ≤ Ystar) (hX : 3 ≤ X) :
    (Real.log (X : ℝ))⁻¹ *
        ∑ n ∈ (Icc 2 X).filter (fun n : ℕ => ∃ p : ℕ, Nat.Prime p ∧ Ystar < p ∧ p ^ 2 ∣ n * (n - 1)),
          (n : ℝ)⁻¹ ≤
      4 / (Ystar : ℝ) := by
  have hL : 1 ≤ Real.log (X : ℝ) := by
    have hXr : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have : Real.exp 1 ≤ (X : ℝ) := by linarith only [Real.exp_one_lt_d9, hXr]
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) this)
  have hcov : (Icc 2 X).filter (fun n : ℕ => ∃ p : ℕ, Nat.Prime p ∧ Ystar < p ∧ p ^ 2 ∣ n * (n - 1)) ⊆
      (Icc (Ystar + 1) X).biUnion fun p => (Icc 2 X).filter (fun n => p ^ 2 ∣ n ∨ p ^ 2 ∣ n - 1) := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnI, p, hp, hpY, hpd⟩
    have hn2 := (mem_Icc.mp hnI).1
    have hcop : Nat.Coprime (n - 1) n := by
      rw [show n = n - 1 + 1 by omega]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have hsplit : p ^ 2 ∣ n ∨ p ^ 2 ∣ n - 1 := by
      by_cases hpn : p ∣ n
      · refine Or.inl ?_
        have hc : Nat.Coprime (p ^ 2) (n - 1) :=
          (Nat.Coprime.pow_left 2 ((hp.coprime_iff_not_dvd).mpr fun h =>
            by have := Nat.dvd_gcd h hpn; rw [hcop.gcd_eq_one] at this; exact hp.ne_one (Nat.dvd_one.mp this)))
        exact hc.dvd_of_dvd_mul_right hpd
      · refine Or.inr ?_
        have hc : Nat.Coprime (p ^ 2) n := Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr hpn)
        exact hc.dvd_of_dvd_mul_left hpd
    have hpX : p ≤ X := by
      rcases hsplit with h | h
      · exact (Nat.le_self_pow (by omega) p).trans ((Nat.le_of_dvd (by omega) h).trans (mem_Icc.mp hnI).2)
      · have hnX := (mem_Icc.mp hnI).2
        exact (Nat.le_self_pow (by omega) p).trans ((Nat.le_of_dvd (by omega) h).trans (by omega))
    exact mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨by omega, hpX⟩, mem_filter.mpr ⟨hnI, hsplit⟩⟩
  have h1 : ∑ n ∈ (Icc 2 X).filter (fun n : ℕ => ∃ p : ℕ, Nat.Prime p ∧ Ystar < p ∧ p ^ 2 ∣ n * (n - 1)), (n : ℝ)⁻¹ ≤
      ∑ p ∈ Icc (Ystar + 1) X, (2 / ((p : ℝ) ^ 2)) * (1 + Real.log (X : ℝ)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)).trans ?_
    refine (sum_biUnion_le_of_nonneg (fun _ => by positivity)).trans (Finset.sum_le_sum fun p hp => ?_)
    have hp1 : 1 ≤ p ^ 2 := one_le_pow₀ (by have := (mem_Icc.mp hp).1; omega)
    simpa [Nat.cast_pow] using sum_inv_dvd_or_pred_le hp1 (by omega)
  have h2 : ∑ p ∈ Icc (Ystar + 1) X, ((p : ℝ) ^ 2)⁻¹ ≤ (Ystar : ℝ)⁻¹ := by
    simpa using sum_inv_sq_Icc_le (a := Ystar + 1) (b := X) (by omega)
  have h3 : ∑ p ∈ Icc (Ystar + 1) X, (2 / ((p : ℝ) ^ 2)) * (1 + Real.log (X : ℝ)) ≤
      (2 * (1 + Real.log (X : ℝ))) * (Ystar : ℝ)⁻¹ := by
    rw [show (∑ p ∈ Icc (Ystar + 1) X, (2 / ((p : ℝ) ^ 2)) * (1 + Real.log (X : ℝ))) =
        2 * (1 + Real.log (X : ℝ)) * ∑ p ∈ Icc (Ystar + 1) X, ((p : ℝ) ^ 2)⁻¹ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) (inv_nonneg.mpr (by linarith only [hL]))
  have hYs_pos : (0 : ℝ) < (Ystar : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1L : (Real.log (X : ℝ))⁻¹ * (2 * (1 + Real.log (X : ℝ))) ≤ 4 := by
    rw [inv_mul_le_iff₀ (by linarith only [hL])]; linarith only [hL]
  rw [div_eq_mul_inv]
  nlinarith only [h4, h1L, inv_nonneg.mpr hYs_pos.le]

/-- Discard 4 (single scale `v`): `S_v(n) > v^{D/4}` among low-dominated `n` costs
`≤ 2 * cDom2 * exp (52 - D / 4)`. -/
lemma discard_Sv_single {Y X : ℕ} (hY : 3 ≤ Y) {v y0 D : ℝ}
    (hYv : (Y : ℝ) ≤ v) (hvy0 : v ≤ y0) (hy0X : y0 ≤ (X : ℝ)) :
    (Real.log (X : ℝ))⁻¹ *
        ∑ n ∈ (Icc 1 X).filter (fun n : ℕ =>
            y0 ^ B1 ≤ (n : ℝ) ∧
            ((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ) *
              (((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ)) ≤ (n : ℝ) ∧
            v ^ (D / 4) < (Sprod (primesIoc (Y : ℝ) v) n : ℝ)), (n : ℝ)⁻¹ ≤
      2 * cDom2 * Real.exp (52 - D / 4) := by
  let F := ∏ p ∈ Nat.primesLE Y, p
  let P0 := primesIoc (Y : ℝ) y0
  let Pv := primesIoc (Y : ℝ) v
  have hF_pos : 1 ≤ F := prod_primes_pos _ fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hPv_sub : Pv ⊆ P0 := primesIoc_mono le_rfl hvy0
  have hP0_pr : ∀ p ∈ P0, Nat.Prime p ∧ 3 ≤ p := fun p hp =>
    ⟨primesIoc_prime hp, by
      have : (Y : ℝ) < (p : ℝ) := (mem_primesIoc.mp hp).2.1
      have : Y < p := by exact_mod_cast this
      omega⟩
  let badU := (patSpace P0).filter (fun u => v ^ (D / 4) < ∏ p ∈ (patRestrict Pv u).1 ∪ (patRestrict Pv u).2, (p : ℝ))
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by
    have : (3 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    linarith only [this, hYv, hvy0, hy0X])
  let Ev := (Icc 1 X).filter (fun n : ℕ =>
        y0 ^ B1 ≤ (n : ℝ) ∧
        (F : ℝ) * (Sprod P0 n : ℝ) * ((F : ℝ) * (Sprod P0 n : ℝ)) ≤ (n : ℝ) ∧
        v ^ (D / 4) < (Sprod Pv n : ℝ))
  have hcov : Ev ⊆
      (range F).biUnion fun rF => badU.biUnion fun u =>
        (Icc 1 X).filter (fun n => n % F = rF ∧ natPat P0 n = u ∧ y0 ^ B1 ≤ (n : ℝ) ∧
          (F : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ)) * ((F : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ))) ≤ (n : ℝ)) := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnI, hny, hnS, hSv⟩
    have hrest : patRestrict Pv (natPat P0 n) = natPat Pv n := by
      refine Prod.ext (Finset.ext fun p => ?_) (Finset.ext fun p => ?_) <;>
        simp only [patRestrict, natPat, mem_inter, mem_filter] <;>
        exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hPv_sub h1, h2⟩, h1⟩⟩
    have hSu : (Sprod P0 n : ℝ) = ∏ p ∈ (natPat P0 n).1 ∪ (natPat P0 n).2, (p : ℝ) := by
      unfold Sprod; push_cast; rfl
    have hSv' : (Sprod Pv n : ℝ) = ∏ p ∈ (patRestrict Pv (natPat P0 n)).1 ∪ (patRestrict Pv (natPat P0 n)).2, (p : ℝ) := by
      rw [hrest]; unfold Sprod; push_cast; rfl
    refine mem_biUnion.mpr ⟨n % F, mem_range.mpr (Nat.mod_lt n hF_pos),
      mem_biUnion.mpr ⟨natPat P0 n, mem_filter.mpr ⟨natPat_mem (fun p hp => (hP0_pr p hp).1) n, by rwa [← hSv']⟩,
        mem_filter.mpr ⟨hnI, rfl, rfl, hny, by rwa [← hSu]⟩⟩⟩
  have hstep : (Real.log (X : ℝ))⁻¹ * ∑ n ∈ Ev, (n : ℝ)⁻¹ ≤
      (Real.log (X : ℝ))⁻¹ * ∑ rF ∈ range F, ∑ u ∈ badU, ∑ n ∈
        (Icc 1 X).filter (fun n => n % F = rF ∧ natPat P0 n = u ∧ y0 ^ B1 ≤ (n : ℝ) ∧
          (F : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ)) * ((F : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ))) ≤ (n : ℝ)), (n : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)).trans
      ((sum_biUnion_le_of_nonneg (fun _ => by positivity)).trans
        (Finset.sum_le_sum fun _ _ => sum_biUnion_le_of_nonneg (fun _ => by positivity)))) (by positivity)
  conv at hstep => rhs; rw [Finset.mul_sum]
  have hdom : ∑ rF ∈ range F, (Real.log (X : ℝ))⁻¹ * ∑ u ∈ badU, ∑ n ∈
        (Icc 1 X).filter (fun n => n % F = rF ∧ natPat P0 n = u ∧ y0 ^ B1 ≤ (n : ℝ) ∧
          (F : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ)) * ((F : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ))) ≤ (n : ℝ)), (n : ℝ)⁻¹ ≤
      2 * cDom2 * ∑ u ∈ badU, nuWeight P0 u := by
    have hF_cast : (F : ℝ) = ∏ p ∈ Nat.primesLE Y, (p : ℝ) := by dsimp [F]; push_cast; rfl
    calc _ ≤ ∑ _rF ∈ range F, ∑ u ∈ badU, (2 * cDom2) * (∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight P0 u :=
          Finset.sum_le_sum fun rF _ => by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu =>
              low_domination_y0 hY (hYv.trans hvy0) hy0X rF u (mem_filter.mp hu).1
      _ = (F : ℝ) * ((2 * cDom2) * (F : ℝ)⁻¹ * ∑ u ∈ badU, nuWeight P0 u) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, hF_cast]
      _ = _ := by field_simp [(Nat.cast_pos.mpr hF_pos).ne']
  have hnu : ∑ u ∈ badU, nuWeight P0 u ≤ Real.exp (52 - D / 4) := by
    have h1 := sum_nuWeight_restrict hPv_sub (fun u => if v ^ (D / 4) < ∏ p ∈ u.1 ∪ u.2, (p : ℝ) then (1 : ℝ) else 0)
    have hlhs : ∑ u ∈ badU, nuWeight P0 u =
        ∑ u ∈ patSpace P0, nuWeight P0 u * (if v ^ (D / 4) < ∏ p ∈ (patRestrict Pv u).1 ∪ (patRestrict Pv u).2, (p : ℝ) then (1 : ℝ) else 0) := by
      simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]; rfl
    have hrhs : (∑ u ∈ patSpace Pv, nuWeight Pv u * (if v ^ (D / 4) < ∏ p ∈ u.1 ∪ u.2, (p : ℝ) then (1 : ℝ) else 0)) =
        ∑ u ∈ (patSpace Pv).filter (fun u : Finset ℕ × Finset ℕ => v ^ (D / 4) < ∏ p ∈ u.1 ∪ u.2, (p : ℝ)), nuWeight Pv u := by
      simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rw [hlhs, h1, hrhs]
    exact nuWeight_Sprod_tail (fun p hp => hP0_pr p (hPv_sub hp))
      ((by exact_mod_cast hY : (3 : ℝ) ≤ Y).trans hYv) (fun p hp => (mem_primesIoc.mp hp).2.2)
  refine hstep.trans ?_
  convert hdom.trans (mul_le_mul_of_nonneg_left hnu (by linarith only [cDom2_pos]))

/-- Explicit absolute constant bounding `∑_{i ≥ 0} exp (-i^{1/10} / 4)`. -/
noncomputable def cDsum : ℝ := 1 + 2 * ((Nat.factorial 20 : ℕ) : ℝ) * (4 : ℝ) ^ 20

lemma sum_exp_neg_Dscale_le (D0 : ℝ) (J : ℕ) :
    ∑ i ∈ Icc 0 J, Real.exp (52 - Dscale D0 i / 4) ≤ cDsum * Real.exp (52 - D0 / 4) := by
  have hsplit : Icc 0 J = insert 0 (Icc 1 J) := by ext i; simp; omega
  rw [hsplit, Finset.sum_insert (by simp), Dscale_zero]
  have htail : ∑ i ∈ Icc 1 J, Real.exp (52 - Dscale D0 i / 4) ≤
      2 * ((Nat.factorial 20 : ℕ) : ℝ) * (4 : ℝ) ^ 20 * Real.exp (52 - D0 / 4) := by
    calc _ ≤ ∑ i ∈ Icc 1 J, (((Nat.factorial 20 : ℕ) : ℝ) * (4 : ℝ) ^ 20 * Real.exp (52 - D0 / 4)) * ((i : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun i hi => by
            have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hi).1
            have hx_pos : 0 < (i : ℝ) ^ ((1 : ℝ) / 10) / 4 := by positivity
            have he := exp_neg_le_factorial_div hx_pos 20
            have hpow : ((i : ℝ) ^ ((1 : ℝ) / 10) / 4) ^ 20 = (i : ℝ) ^ 2 / (4 : ℝ) ^ 20 := by
              rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hi_pos.le]; norm_num
            rw [hpow, div_div_eq_mul_div] at he
            conv at he => rhs; rw [div_eq_mul_inv]
            have hrew : Real.exp (52 - Dscale D0 i / 4) =
                Real.exp (52 - D0 / 4) * Real.exp (-((i : ℝ) ^ ((1 : ℝ) / 10) / 4)) := by
              rw [← Real.exp_add]; congr 1; unfold Dscale; ring
            rw [hrew]
            have h1 := mul_le_mul_of_nonneg_left he (Real.exp_pos (52 - D0 / 4)).le
            have h2 : Real.exp (52 - D0 / 4) * (((Nat.factorial 20 : ℕ) : ℝ) * (4 : ℝ) ^ 20 * ((i : ℝ) ^ 2)⁻¹) =
                ((Nat.factorial 20 : ℕ) : ℝ) * (4 : ℝ) ^ 20 * Real.exp (52 - D0 / 4) * ((i : ℝ) ^ 2)⁻¹ := by ring
            linarith only [h1, h2]
      _ = (((Nat.factorial 20 : ℕ) : ℝ) * (4 : ℝ) ^ 20 * Real.exp (52 - D0 / 4)) *
            ∑ i ∈ Icc 1 J, ((i : ℝ) ^ 2)⁻¹ := (Finset.mul_sum ..).symm
      _ ≤ _ := by
          have hnn : 0 ≤ ((Nat.factorial 20 : ℕ) : ℝ) * (4 : ℝ) ^ 20 * Real.exp (52 - D0 / 4) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (Real.exp_pos _).le
          have h1 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_one_le J) hnn
          linarith only [h1]
  unfold cDsum; linarith only [htail]

/-! ### 3. Comparisons, regularity, and equation `(2)` -/

/-- The high prime support of `q` strictly above `⌊w⌋₊`. -/
noncomputable def highSupp (w : ℝ) (q : ℕ) : Finset ℕ :=
  q.primeFactors.filter (fun p => Nat.floor w < p)

lemma highSupp_subset_primesIoc {w : ℝ} (hw : 0 ≤ w) {q X : ℕ} (hq : q ≤ X) :
    highSupp w q ⊆ primesIoc w (X : ℝ) := by
  intro p hp
  rcases mem_filter.mp hp with ⟨hpf, hpw⟩
  have hpr := Nat.prime_of_mem_primeFactors hpf
  refine mem_primesIoc.mpr ⟨hpr, ?_, by exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero ((Nat.mem_primeFactors.mp hpf).2.2)) (Nat.dvd_of_mem_primeFactors hpf)).trans hq⟩
  exact (Nat.floor_lt hw).mp hpw

lemma prod_highSupp_eq (w : ℝ) (q : ℕ) : ∏ p ∈ highSupp w q, p = highPart (Nat.floor w) q := rfl

/-- Elementary ratio bound `n / q ≤ n / d ≤ (n / q) * F * S_w(n)`. -/
lemma q_le_F_mul_Sprod_mul_highPart {Y n q : ℕ} {w : ℝ} {a : ℤ}
    (_hY : 1 ≤ Y) (hYw : (Y : ℝ) ≤ w) (hn : 1 ≤ n)
    (_hq1 : 1 ≤ q) (hqsf : Squarefree q) (hmod : (n : ℤ) ≡ a [ZMOD (q : ℤ)])
    (hbin : ∀ p ∈ q.primeFactors, a ≡ 0 [ZMOD (p : ℤ)] ∨ a ≡ 1 [ZMOD (p : ℤ)]) :
    q ≤ (∏ p ∈ Nat.primesLE Y, p) * Sprod (primesIoc (Y : ℝ) w) n * highPart (Nat.floor w) q := by
  let S1 := q.primeFactors.filter (fun p => p ≤ Y)
  let S2 := q.primeFactors.filter (fun p => Y < p ∧ p ≤ Nat.floor w)
  let S3 := highSupp w q
  have hpart : q.primeFactors = S1 ∪ (S2 ∪ S3) := by
    ext p; simp only [S1, S2, S3, highSupp, mem_union, mem_filter]; constructor
    · intro hp; by_cases h1 : p ≤ Y
      · exact Or.inl ⟨hp, h1⟩
      · by_cases h2 : p ≤ Nat.floor w
        · exact Or.inr (Or.inl ⟨hp, by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨hp, by omega⟩)
    · rintro (h | h | h) <;> exact h.1
  have hq_eq : q = (∏ p ∈ S1, p) * (∏ p ∈ S2, p) * ∏ p ∈ S3, p := by
    conv_lhs => rw [← prod_primeFactors_eq_of_squarefree hqsf, hpart]
    have hYf : Y ≤ Nat.floor w := Nat.le_floor hYw
    have hd1 : Disjoint S1 (S2 ∪ S3) := Finset.disjoint_left.mpr fun p hp1 hp2 => by simp only [S1, S2, S3, highSupp, mem_filter, mem_union] at hp1 hp2; omega
    have hd2 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun p hp1 hp2 => by simp only [S2, S3, highSupp, mem_filter] at hp1 hp2; omega
    rw [Finset.prod_union hd1, Finset.prod_union hd2, mul_assoc]
  have h1 : ∏ p ∈ S1, p ≤ ∏ p ∈ Nat.primesLE Y, p :=
    Finset.prod_le_prod_of_subset_of_one_le (fun p hp => Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2, Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩)
      fun p hp _ => (Nat.mem_primesLE.mp hp).2.one_le
  have h2 : ∏ p ∈ S2, p ≤ Sprod (primesIoc (Y : ℝ) w) n := by
    unfold Sprod
    refine Finset.prod_le_prod_of_subset_of_one_le (fun p hp => ?_) fun p hp _ => ?_
    · rcases mem_filter.mp hp with ⟨hpf, hpY, hpw⟩
      have hpr := Nat.prime_of_mem_primeFactors hpf
      have hpI : p ∈ primesIoc (Y : ℝ) w := mem_primesIoc.mpr ⟨hpr, by exact_mod_cast hpY,
        (by exact_mod_cast hpw : (p : ℝ) ≤ Nat.floor w).trans (Nat.floor_le ((by exact_mod_cast (show 0 ≤ Y by omega) : (0 : ℝ) ≤ Y).trans hYw))⟩
      have hmp : (n : ℤ) ≡ a [ZMOD (p : ℤ)] := hmod.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hpf))
      rcases hbin p hpf with h0 | h1
      · exact mem_union_left _ (by simp [natPat, hpI, hmp.trans h0])
      · exact mem_union_right _ (by simp [natPat, hpI, hmp.trans h1])
    · have hm := mem_patSpace.mp (natPat_mem (P := primesIoc (Y : ℝ) w) (fun _ h => primesIoc_prime h) n)
      rcases mem_union.mp hp with h | h
      · exact (primesIoc_prime (hm.1 h)).one_le
      · exact (primesIoc_prime (hm.2.1 h)).one_le
  conv_lhs => rw [hq_eq, prod_highSupp_eq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)

/-- First `m ∈ [0, J]` with `y_m^{D_m} ≤ n / q`, or `J + 1` if none exists. -/
noncomputable def markIdx (θ X D0 : ℝ) (J n q : ℕ) : ℕ :=
  if h : ((Icc 0 J).filter (fun i => yScale θ X D0 i ^ Dscale D0 i ≤ (n : ℝ) / (q : ℝ))).Nonempty
  then ((Icc 0 J).filter (fun i => yScale θ X D0 i ^ Dscale D0 i ≤ (n : ℝ) / (q : ℝ))).min' h
  else J + 1

lemma markIdx_spec (θ X D0 : ℝ) (J n q : ℕ) :
    markIdx θ X D0 J n q ≤ J + 1 ∧
    (markIdx θ X D0 J n q ≤ J →
      yScale θ X D0 (markIdx θ X D0 J n q) ^ Dscale D0 (markIdx θ X D0 J n q) ≤ (n : ℝ) / (q : ℝ)) ∧
    (∀ i, i < markIdx θ X D0 J n q → (n : ℝ) / (q : ℝ) < yScale θ X D0 i ^ Dscale D0 i) := by
  set S := (Icc 0 J).filter (fun i => yScale θ X D0 i ^ Dscale D0 i ≤ (n : ℝ) / (q : ℝ))
  by_cases h : S.Nonempty
  · have hm : markIdx θ X D0 J n q = S.min' h := by simp only [markIdx, h, ↓reduceDIte, S]
    have hmem := mem_filter.mp (S.min'_mem h)
    have hleJ : S.min' h ≤ J := (mem_Icc.mp hmem.1).2
    refine ⟨by omega, fun _ => by rw [hm]; exact hmem.2, fun i hi => ?_⟩
    by_contra hc; push Not at hc
    have := S.min'_le i (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hc⟩)
    omega
  · have hm : markIdx θ X D0 J n q = J + 1 := dite_eq_right_iff.mpr fun hc => absurd hc h
    refine ⟨by omega, fun h' => by omega, fun i hi => ?_⟩
    by_contra hc; push Not at hc
    exact h ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hc⟩⟩

/-- Regularity of window `i`: `z_i^{D_i} * d ≤ n` where `d = q_{> w_i}`. -/
def isRegular (θ X D0 : ℝ) (i n q : ℕ) : Prop :=
  zScale θ X D0 i ^ Dscale D0 i * (highPart (Nat.floor (wScale θ X D0 i)) q : ℝ) ≤ (n : ℝ)

lemma isRegular_of_mem_Ttop {θ X D0 : ℝ} {i n q p : ℕ}
    (hqsf : Squarefree q) (hqn : q ≤ n) (hpq : p ∣ q) (hpT : p ∈ Ttop θ X D0 i) :
    isRegular θ X D0 i n q := by
  have hpm := mem_primesIoc.mp hpT
  have hp_le_f : p ≤ Nat.floor (wScale θ X D0 i) := Nat.le_floor hpm.2.2
  have hcop : Nat.Coprime p (highPart (Nat.floor (wScale θ X D0 i)) q) :=
    (coprime_prod_primes_iff fun t ht => Nat.prime_of_mem_primeFactors (mem_filter.mp ht).1).mpr
      fun t ht hpt => by
        have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp ht).1
        have := (Nat.prime_dvd_prime_iff_eq hpr hpm.1).mp hpt
        have := (mem_filter.mp ht).2; omega
  have hdvd : p * highPart (Nat.floor (wScale θ X D0 i)) q ∣ q :=
    hcop.mul_dvd_of_dvd_of_dvd hpq (highPart_dvd hqsf)
  have hle : p * highPart (Nat.floor (wScale θ X D0 i)) q ≤ n :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hqsf.ne_zero) hdvd).trans hqn
  have hle_r : (p : ℝ) * (highPart (Nat.floor (wScale θ X D0 i)) q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
  unfold isRegular
  have hd_nn : (0 : ℝ) ≤ (highPart (Nat.floor (wScale θ X D0 i)) q : ℝ) := Nat.cast_nonneg _
  nlinarith only [hpm.2.1, hle_r, hd_nn]

/-- A comparison point in Section 3: window `i ∈ [1, J]`, mark `m ∈ [0, J]`, or terminal mark. -/
inductive Cmp
  | win (i : ℕ)
  | mark (m : ℕ)
  | term
  deriving DecidableEq

/-- The step index `s` attached to a comparison. -/
def Cmp.stepOf (J : ℕ) : Cmp → ℕ
  | .win i => i - 1
  | .mark m => m
  | .term => J

/-- The high cutoff `w` attached to a comparison. -/
noncomputable def Cmp.wOf (θ X D0 : ℝ) (Ystar : ℕ) : Cmp → ℝ
  | .win i => wScale θ X D0 i
  | .mark m => yScale θ X D0 m
  | .term => (Ystar : ℝ)

/-- The low cutoff `z` attached to a comparison. -/
noncomputable def Cmp.zOf (θ X D0 : ℝ) (Ystar : ℕ) : Cmp → ℝ
  | .win i => zScale θ X D0 i
  | .mark m => yScale θ X D0 m
  | .term => (Ystar : ℝ)

/-- Validity of a comparison relative to stopping index `J`. -/
def Cmp.valid (J : ℕ) : Cmp → Prop
  | .win i => 1 ≤ i ∧ i ≤ J
  | .mark m => m ≤ J
  | .term => True

/-- The finset of valid comparisons at step `s` (size at most 3, and at most 2 if `s < J`). -/
def cmpsAtStep (J s : ℕ) : Finset Cmp :=
  let base : Finset Cmp := if s + 1 ≤ J then {.win (s + 1), .mark s} else {.mark s}
  if s = J then insert .term base else base

lemma mem_cmpsAtStep_of_valid {J : ℕ} {c : Cmp} (hv : c.valid J) :
    c ∈ cmpsAtStep J (c.stepOf J) := by
  cases c with
  | win i =>
    rcases hv with ⟨h1, h2⟩
    have : i - 1 + 1 = i := by omega
    have hne : i - 1 ≠ J := by omega
    simp [cmpsAtStep, Cmp.stepOf, this, h2, hne]
  | mark m =>
    dsimp only [cmpsAtStep, Cmp.stepOf]; split_ifs <;> simp
  | term =>
    simp [cmpsAtStep, Cmp.stepOf]

lemma card_cmpsAtStep_le (J s : ℕ) : (cmpsAtStep J s).card ≤ 3 := by
  unfold cmpsAtStep; dsimp only; split_ifs
  · omega
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp

lemma cmpsAtStep_valid {J s : ℕ} (hs : s ≤ J) {c : Cmp} (hc : c ∈ cmpsAtStep J s) :
    c.valid J ∧ c.stepOf J = s := by
  unfold cmpsAtStep at hc; split_ifs at hc <;> simp only [mem_insert, mem_singleton] at hc
  · omega
  · rcases hc with rfl | rfl <;> simp [Cmp.valid, Cmp.stepOf, hs] <;> omega
  · rcases hc with rfl | rfl <;> simp [Cmp.valid, Cmp.stepOf, hs, *]
  · rcases hc with rfl; simp [Cmp.valid, Cmp.stepOf, hs]

/-- Pre-filtered arithmetic goodness predicate on `n ∈ [1, X]`. -/
def isGoodN (α θ D0 : ℝ) (Y Ystar X : ℕ) (n : ℕ) : Prop :=
  let J := Jmax θ (X : ℝ) D0 Ystar
  (X : ℝ) ^ α ≤ (n : ℝ) ∧
  (Sprod (primesIoc (Y : ℝ) (yScale θ (X : ℝ) D0 0)) n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) ∧
  (∀ i ≤ J, (Sprod (primesIoc (Y : ℝ) (yScale θ (X : ℝ) D0 i)) n : ℝ) ≤
    yScale θ (X : ℝ) D0 i ^ (Dscale D0 i / 4)) ∧
  (∀ i ∈ Icc 1 J, (Sprod (primesIoc (Y : ℝ) (zScale θ (X : ℝ) D0 i)) n : ℝ) ≤
    zScale θ (X : ℝ) D0 i ^ (Dscale D0 i / 4)) ∧
  (∀ p : ℕ, Nat.Prime p → Ystar < p → ¬ p ^ 2 ∣ n * (n - 1))

/-- Bundled parameter hypothesis for Section 3–5. -/
structure ScaleHyp (α θ D0 : ℝ) (Y Ystar X : ℕ) : Prop where
  hα : 0 < α
  hα1 : α ≤ 1
  hθ : 0 < θ
  hθ_ub : θ ≤ α / (4 * (B1 : ℝ) + 16)
  hD0 : max (4 * (B1 : ℝ) + 16) 100 ≤ D0
  hY : 3 ≤ Y
  hYY : Y ≤ Ystar
  hF_Ys : ∏ p ∈ Nat.primesLE Y, p ≤ Ystar
  hYs24 : Real.exp 24 ≤ (Ystar : ℝ)
  hX3 : 3 ≤ X
  hXa2 : 2 ≤ (X : ℝ) ^ α
  hF6 : ((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) ^ 6 ≤ (X : ℝ) ^ α
  hYs_y0 : (Ystar : ℝ) ≤ yScale θ (X : ℝ) D0 0

lemma ScaleHyp.hθ1 {α θ D0 Y Ystar X} (h : ScaleHyp α θ D0 Y Ystar X) : θ ≤ 1 := by
  have : (0 : ℝ) ≤ (B1 : ℝ) := Nat.cast_nonneg _
  have : α / (4 * (B1 : ℝ) + 16) ≤ 1 := (div_le_one (by linarith only [this])).mpr (by linarith only [h.hα1, this])
  exact h.hθ_ub.trans this

lemma ScaleHyp.hD0_100 {α θ D0 Y Ystar X} (h : ScaleHyp α θ D0 Y Ystar X) : 100 ≤ D0 :=
  (le_max_right _ _).trans h.hD0

lemma ScaleHyp.hX1 {α θ D0 Y Ystar X} (h : ScaleHyp α θ D0 Y Ystar X) : (1 : ℝ) < (X : ℝ) := by
  exact_mod_cast (show 1 < X by have := h.hX3; omega)

lemma ScaleHyp.hYs2 {α θ D0 Y Ystar X} (h : ScaleHyp α θ D0 Y Ystar X) : 2 ≤ Ystar := by
  have := h.hY; have := h.hYY; omega

lemma ScaleHyp.y0_le_X {α θ D0 Y Ystar X} (h : ScaleHyp α θ D0 Y Ystar X) :
    yScale θ (X : ℝ) D0 0 ≤ (X : ℝ) := by
  rw [yScale_zero (by linarith only [h.hX1])]
  exact Real.rpow_le_self_of_one_le h.hX1.le h.hθ1

lemma ScaleHyp.goodN_y0_B1 {α θ D0 Y Ystar X n} (h : ScaleHyp α θ D0 Y Ystar X)
    (hn : isGoodN α θ D0 Y Ystar X n) :
    ((X : ℝ) ^ θ) ^ B1 ≤ (n : ℝ) := by
  have h1 : θ * (B1 : ℝ) ≤ α := by
    have hBp : 0 < 4 * (B1 : ℝ) + 16 := by positivity
    have h2 := (le_div_iff₀ hBp).mp h.hθ_ub
    nlinarith only [h2, h.hθ]
  calc ((X : ℝ) ^ θ) ^ B1 = (X : ℝ) ^ (θ * (B1 : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [h.hX1])]
    _ ≤ (X : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le h.hX1.le h1
    _ ≤ (n : ℝ) := hn.1

lemma ScaleHyp.goodN_FS_sq {α θ D0 Y Ystar X n} (h : ScaleHyp α θ D0 Y Ystar X)
    (hn : isGoodN α θ D0 Y Ystar X n) :
    let F := ∏ p ∈ Nat.primesLE Y, p
    (F : ℝ) * (Sprod (primesIoc (Y : ℝ) ((X : ℝ) ^ θ)) n : ℝ) *
      ((F : ℝ) * (Sprod (primesIoc (Y : ℝ) ((X : ℝ) ^ θ)) n : ℝ)) ≤ (n : ℝ) := by
  intro F
  have hF_nn : (0 : ℝ) ≤ (F : ℝ) := Nat.cast_nonneg _
  have hS_le : (Sprod (primesIoc (Y : ℝ) ((X : ℝ) ^ θ)) n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    simpa [yScale_zero (by linarith only [h.hX1])] using hn.2.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [h.hXa2, hn.1]
  have hF_le : (F : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
    calc (F : ℝ) = ((F : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hF_nn]; norm_num
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (pow_nonneg hF_nn 6) (h.hF6.trans hn.1) (by norm_num)
  have hFS : (F : ℝ) * (Sprod (primesIoc (Y : ℝ) ((X : ℝ) ^ θ)) n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    calc _ ≤ (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 3) :=
          mul_le_mul hF_le hS_le (Nat.cast_nonneg _) (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hsq := mul_le_mul hFS hFS (by positivity) (Real.rpow_nonneg hn_pos.le _)
  rw [← Real.rpow_add hn_pos] at hsq; norm_num at hsq; exact hsq

/-- Total logarithmic weight of all `n ∈ [1, X]` failing `isGoodN`. -/
lemma discard_not_goodN {α θ D0 : ℝ} {Y Ystar X : ℕ} (h : ScaleHyp α θ D0 Y Ystar X) :
    (Real.log (X : ℝ))⁻¹ *
        ∑ n ∈ (Icc 1 X).filter (fun n => ¬ isGoodN α θ D0 Y Ystar X n), (n : ℝ)⁻¹ ≤
      α + (Real.log (X : ℝ))⁻¹ + (12 / α) * (θ + 12 / Real.log (X : ℝ)) +
        4 / (Ystar : ℝ) + 4 * cDom2 * cDsum * Real.exp (52 - D0 / 4) := by
  let J := Jmax θ (X : ℝ) D0 Ystar
  let y0 := (X : ℝ) ^ θ
  let F := ∏ p ∈ Nat.primesLE Y, p
  have hJs := Jmax_spec h.hθ h.hX1 (by linarith only [h.hD0_100]) h.hYs2 h.hYs_y0
  have hy0_eq : yScale θ (X : ℝ) D0 0 = y0 := yScale_zero (by linarith only [h.hX1])
  let E1 := (Icc 1 X).filter (fun n : ℕ => (n : ℝ) < (X : ℝ) ^ α)
  let E2 := (Icc 1 X).filter (fun n : ℕ => (X : ℝ) ^ α ≤ (n : ℝ) ∧
    (n : ℝ) ^ ((1 : ℝ) / 3) < (Sprod (primesIoc (Y : ℝ) y0) n : ℝ))
  let E3 := (Icc 2 X).filter (fun n : ℕ => ∃ p : ℕ, Nat.Prime p ∧ Ystar < p ∧ p ^ 2 ∣ n * (n - 1))
  let Ey := fun i => (Icc 1 X).filter (fun n : ℕ => y0 ^ B1 ≤ (n : ℝ) ∧
    (F : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ) * ((F : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ)) ≤ (n : ℝ) ∧
    yScale θ (X : ℝ) D0 i ^ (Dscale D0 i / 4) < (Sprod (primesIoc (Y : ℝ) (yScale θ (X : ℝ) D0 i)) n : ℝ))
  let Ez := fun i => (Icc 1 X).filter (fun n : ℕ => y0 ^ B1 ≤ (n : ℝ) ∧
    (F : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ) * ((F : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ)) ≤ (n : ℝ) ∧
    zScale θ (X : ℝ) D0 i ^ (Dscale D0 i / 4) < (Sprod (primesIoc (Y : ℝ) (zScale θ (X : ℝ) D0 i)) n : ℝ))
  have hcov : (Icc 1 X).filter (fun n => ¬ isGoodN α θ D0 Y Ystar X n) ⊆
      E1 ∪ (E2 ∪ (E3 ∪ ((Icc 0 J).biUnion Ey ∪ (Icc 1 J).biUnion Ez))) := by
    intro n hn; rcases mem_filter.mp hn with ⟨hnI, hng⟩
    by_cases h1 : (n : ℝ) < (X : ℝ) ^ α
    · exact mem_union_left _ (mem_filter.mpr ⟨hnI, h1⟩)
    push Not at h1
    by_cases h2 : (n : ℝ) ^ ((1 : ℝ) / 3) < (Sprod (primesIoc (Y : ℝ) y0) n : ℝ)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hnI, h1, h2⟩))
    push Not at h2
    by_cases h3 : ∃ p : ℕ, Nat.Prime p ∧ Ystar < p ∧ p ^ 2 ∣ n * (n - 1)
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _
        (mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast (h.hXa2.trans h1), (mem_Icc.mp hnI).2⟩, h3⟩)))
    push Not at h3
    have hyB : y0 ^ B1 ≤ (n : ℝ) := by
      have hBp : 0 < 4 * (B1 : ℝ) + 16 := by positivity
      have hm := (le_div_iff₀ hBp).mp h.hθ_ub
      calc y0 ^ B1 = (X : ℝ) ^ (θ * (B1 : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [h.hX1])]
        _ ≤ (X : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le h.hX1.le (by nlinarith only [hm, h.hθ])
        _ ≤ (n : ℝ) := h1
    have hFS : (F : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ) *
        ((F : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ)) ≤ (n : ℝ) := by
      have hF_nn : (0 : ℝ) ≤ (F : ℝ) := Nat.cast_nonneg _
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [h.hXa2, h1]
      have hF_le : (F : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (F : ℝ) = ((F : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hF_nn]; norm_num
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (pow_nonneg hF_nn 6) (h.hF6.trans h1) (by norm_num)
      have hp := mul_le_mul hF_le h2 (Nat.cast_nonneg _) (Real.rpow_nonneg hn_pos.le _)
      rw [← Real.rpow_add hn_pos] at hp
      have hp2 := mul_le_mul hp hp (by positivity) (Real.rpow_nonneg hn_pos.le _)
      rw [← Real.rpow_add hn_pos] at hp2; norm_num at hp2; exact hp2
    by_cases h4 : ∀ i ≤ J, (Sprod (primesIoc (Y : ℝ) (yScale θ (X : ℝ) D0 i)) n : ℝ) ≤
        yScale θ (X : ℝ) D0 i ^ (Dscale D0 i / 4)
    · have h5 : ¬ ∀ i ∈ Icc 1 J, (Sprod (primesIoc (Y : ℝ) (zScale θ (X : ℝ) D0 i)) n : ℝ) ≤
          zScale θ (X : ℝ) D0 i ^ (Dscale D0 i / 4) := fun h5 =>
        hng ⟨h1, by rwa [hy0_eq], h4, h5, h3⟩
      push Not at h5; rcases h5 with ⟨i, hi, hlt⟩
      exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _
        (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hnI, hyB, hFS, hlt⟩⟩))))
    · push Not at h4; rcases h4 with ⟨i, hi, hlt⟩
      exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_left _
        (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨by omega, hi⟩, mem_filter.mpr ⟨hnI, hyB, hFS, hlt⟩⟩))))
  have hL_nn : 0 ≤ (Real.log (X : ℝ))⁻¹ := inv_nonneg.mpr (Real.log_pos h.hX1).le
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ)⁻¹ := fun _ => by positivity
  have hs0 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) hcov (fun _ _ _ => by positivity)
  have hu1 := sum_union_le_of_nonneg (s := E1) (t := E2 ∪ (E3 ∪ ((Icc 0 J).biUnion Ey ∪ (Icc 1 J).biUnion Ez))) (fun n _ => hnn n)
  have hu2 := sum_union_le_of_nonneg (s := E2) (t := E3 ∪ ((Icc 0 J).biUnion Ey ∪ (Icc 1 J).biUnion Ez)) (fun n _ => hnn n)
  have hu3 := sum_union_le_of_nonneg (s := E3) (t := (Icc 0 J).biUnion Ey ∪ (Icc 1 J).biUnion Ez) (fun n _ => hnn n)
  have hu4 := sum_union_le_of_nonneg (s := (Icc 0 J).biUnion Ey) (t := (Icc 1 J).biUnion Ez) (fun n _ => hnn n)
  have hby := sum_biUnion_le_of_nonneg (s := Icc 0 J) (t := Ey) hnn
  have hbz := sum_biUnion_le_of_nonneg (s := Icc 1 J) (t := Ez) hnn
  have hb1 := discard_small_n h.hα h.hX3 (by linarith only [h.hXa2])
  have hb2 := discard_large_Sy0 h.hα h.hθ h.hY h.hX3 h.hXa2
    ((by exact_mod_cast h.hYY : (Y : ℝ) ≤ Ystar).trans (h.hYs_y0.trans_eq hy0_eq))
  have hb3 := discard_sq_divisors h.hYs2 h.hX3
  have hb4 : (Real.log (X : ℝ))⁻¹ * ∑ i ∈ Icc 0 J, ∑ n ∈ Ey i, (n : ℝ)⁻¹ ≤
      2 * cDom2 * cDsum * Real.exp (52 - D0 / 4) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ i ∈ Icc 0 J, 2 * cDom2 * Real.exp (52 - Dscale D0 i / 4) :=
          Finset.sum_le_sum fun i hi => discard_Sv_single h.hY
            ((by exact_mod_cast h.hYY : (Y : ℝ) ≤ Ystar).trans (hJs.1 i (mem_Icc.mp hi).2))
            ((yScale_antitone h.hθ h.hX1 (by linarith only [h.hD0_100]) (Nat.zero_le i)).trans_eq hy0_eq)
            (hy0_eq ▸ h.y0_le_X)
      _ = 2 * cDom2 * ∑ i ∈ Icc 0 J, Real.exp (52 - Dscale D0 i / 4) := (Finset.mul_sum ..).symm
      _ ≤ _ := by have := mul_le_mul_of_nonneg_left (sum_exp_neg_Dscale_le D0 J) (by linarith only [cDom2_pos]); linarith only [this]
  have hb5 : (Real.log (X : ℝ))⁻¹ * ∑ i ∈ Icc 1 J, ∑ n ∈ Ez i, (n : ℝ)⁻¹ ≤
      2 * cDom2 * cDsum * Real.exp (52 - D0 / 4) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ i ∈ Icc 1 J, 2 * cDom2 * Real.exp (52 - Dscale D0 i / 4) :=
          Finset.sum_le_sum fun i hi => by
            have hc := gap_chain h.hθ h.hX1 (by linarith only [h.hD0_100]) (mem_Icc.mp hi).1
            exact discard_Sv_single h.hY
              ((by exact_mod_cast h.hYY : (Y : ℝ) ≤ Ystar).trans ((hJs.1 i (mem_Icc.mp hi).2).trans hc.1))
              ((hc.2.1.trans hc.2.2).trans ((yScale_antitone h.hθ h.hX1 (by linarith only [h.hD0_100]) (Nat.zero_le _)).trans_eq hy0_eq))
              (hy0_eq ▸ h.y0_le_X)
      _ ≤ ∑ i ∈ Icc 0 J, 2 * cDom2 * Real.exp (52 - Dscale D0 i / 4) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => mem_Icc.mpr ⟨by omega, (mem_Icc.mp hi).2⟩)
            fun _ _ _ => mul_nonneg (by linarith only [cDom2_pos]) (Real.exp_pos _).le
      _ = 2 * cDom2 * ∑ i ∈ Icc 0 J, Real.exp (52 - Dscale D0 i / 4) := (Finset.mul_sum ..).symm
      _ ≤ _ := by have := mul_le_mul_of_nonneg_left (sum_exp_neg_Dscale_le D0 J) (by linarith only [cDom2_pos]); linarith only [this]
  have hmul := mul_le_mul_of_nonneg_left (by linarith only [hs0, hu1, hu2, hu3, hu4, hby, hbz] :
    ∑ n ∈ (Icc 1 X).filter (fun n => ¬ isGoodN α θ D0 Y Ystar X n), (n : ℝ)⁻¹ ≤
      (∑ n ∈ E1, (n : ℝ)⁻¹) + (∑ n ∈ E2, (n : ℝ)⁻¹) + (∑ n ∈ E3, (n : ℝ)⁻¹) +
      (∑ i ∈ Icc 0 J, ∑ n ∈ Ey i, (n : ℝ)⁻¹) + ∑ i ∈ Icc 1 J, ∑ n ∈ Ez i, (n : ℝ)⁻¹) hL_nn
  linarith only [hmul, hb1, hb2, hb3, hb4, hb5]

/-- Helper bounding `5 * D_{s+1}^2 + 1 ≤ M(s)`. -/
private lemma five_D_sq_add_one_le_Mscale {θ D0 : ℝ} (hD0 : 1 ≤ D0) (s : ℕ) :
    5 * Dscale D0 (s + 1) ^ 2 + 1 ≤ Mscale θ D0 s := by
  have h1s : (1 : ℝ) ≤ 1 + (s : ℝ) := by have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; linarith only [hs0]
  have hD := Dscale_succ_le_mul D0 hD0 s
  have hsq : Dscale D0 (s + 1) ^ 2 ≤ (D0 + 1) ^ 2 * (1 + (s : ℝ)) ^ ((1 : ℝ) / 5) := by
    have hD_nn : 0 ≤ Dscale D0 (s + 1) := by linarith only [hD0, Dscale_ge D0 (s + 1)]
    calc Dscale D0 (s + 1) ^ 2 ≤ ((D0 + 1) * (1 + (s : ℝ)) ^ ((1 : ℝ) / 10)) ^ 2 :=
          pow_le_pow_left₀ hD_nn hD 2
      _ = (D0 + 1) ^ 2 * ((1 + (s : ℝ)) ^ ((1 : ℝ) / 10)) ^ 2 := by ring
      _ = (D0 + 1) ^ 2 * (1 + (s : ℝ)) ^ ((1 : ℝ) / 5) := by
          rw [← Real.rpow_natCast ((1 + (s : ℝ)) ^ ((1 : ℝ) / 10)), ← Real.rpow_mul (by linarith only [h1s])]; norm_num
  have hr : (1 + (s : ℝ)) ^ ((1 : ℝ) / 5) ≤ (1 + (s : ℝ)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le h1s (by norm_num)
  have hr1 : (1 : ℝ) ≤ (1 + (s : ℝ)) ^ ((1 : ℝ) / 4) := Real.one_le_rpow h1s (by norm_num)
  have hC0 : 100 * (D0 + 1) ^ 2 ≤ C0scale θ D0 := le_max_right _ _
  have hD2 : (4 : ℝ) ≤ (D0 + 1) ^ 2 := by nlinarith only [hD0]
  unfold Mscale; nlinarith only [hsq, hr, hr1, hC0, hD2]

/-- Verification of equation `(2)` at every active comparison (and `d ≤ n ≤ d Y_*^M` at `term`). -/
lemma comparison_bounds {α θ D0 : ℝ} {Y Ystar X n q : ℕ} {a : ℤ}
    (h : ScaleHyp α θ D0 Y Ystar X) (hnI : n ∈ Icc 1 X)
    (hgood : isGoodN α θ D0 Y Ystar X n)
    (hq1 : 1 ≤ q) (hqsf : Squarefree q) (hqn : q ≤ n)
    (hmod : (n : ℤ) ≡ a [ZMOD (q : ℤ)])
    (hbin : ∀ p ∈ q.primeFactors, a ≡ 0 [ZMOD (p : ℤ)] ∨ a ≡ 1 [ZMOD (p : ℤ)])
    (c : Cmp) (hc_act : match c with
      | .win i => 1 ≤ i ∧ i ≤ min (markIdx θ (X : ℝ) D0 (Jmax θ (X : ℝ) D0 Ystar) n q) (Jmax θ (X : ℝ) D0 Ystar) ∧
          isRegular θ (X : ℝ) D0 i n q
      | .mark m => m = markIdx θ (X : ℝ) D0 (Jmax θ (X : ℝ) D0 Ystar) n q ∧ m ≤ Jmax θ (X : ℝ) D0 Ystar
      | .term => markIdx θ (X : ℝ) D0 (Jmax θ (X : ℝ) D0 Ystar) n q = Jmax θ (X : ℝ) D0 Ystar + 1) :
    let J := Jmax θ (X : ℝ) D0 Ystar
    let w := c.wOf θ (X : ℝ) D0 Ystar
    let z := c.zOf θ (X : ℝ) D0 Ystar
    let s := c.stepOf J
    let M := Mscale θ D0 s
    let d := highPart (Nat.floor w) q
    let F := ∏ p ∈ Nat.primesLE Y, p
    (n : ℝ) ≤ (d : ℝ) * w ^ M ∧
    (c ≠ .term →
      z ^ B1 * (d : ℝ) ≤ (n : ℝ) ∧
      (F : ℝ) * (Sprod (primesIoc (Y : ℝ) z) n : ℝ) *
        ((F : ℝ) * (Sprod (primesIoc (Y : ℝ) z) n : ℝ)) * (d : ℝ) ≤ (n : ℝ)) := by
  intro J w z s M d F
  have hD0_1 : 1 ≤ D0 := by linarith only [h.hD0_100]
  have hD0_B : 4 * (B1 : ℝ) + 16 ≤ D0 := (le_max_left _ _).trans h.hD0
  have hJs := Jmax_spec h.hθ h.hX1 hD0_1 h.hYs2 h.hYs_y0
  have hms := markIdx_spec θ (X : ℝ) D0 J n q
  have hn1 : 1 ≤ n := (mem_Icc.mp hnI).1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (highPart_pos _ _)
  have hd_le_q : (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hq1 (highPart_dvd hqsf)
  have hq_bd : ∀ w' : ℝ, (Ystar : ℝ) ≤ w' →
      (n : ℝ) ≤ ((n : ℝ) / (q : ℝ)) * w' * (Sprod (primesIoc (Y : ℝ) w') n : ℝ) * (highPart (Nat.floor w') q : ℝ) := by
    intro w' hw'
    have h1 : (q : ℝ) ≤ (F : ℝ) * (Sprod (primesIoc (Y : ℝ) w') n : ℝ) * (highPart (Nat.floor w') q : ℝ) := by
      exact_mod_cast q_le_F_mul_Sprod_mul_highPart (by have := h.hY; omega)
        ((by exact_mod_cast h.hYY : (Y : ℝ) ≤ Ystar).trans hw') hn1 hq1 hqsf hmod hbin
    have hFw : (F : ℝ) ≤ w' := (by exact_mod_cast h.hF_Ys : (F : ℝ) ≤ Ystar).trans hw'
    have h2 : (F : ℝ) * (Sprod (primesIoc (Y : ℝ) w') n : ℝ) * (highPart (Nat.floor w') q : ℝ) ≤
        w' * (Sprod (primesIoc (Y : ℝ) w') n : ℝ) * (highPart (Nat.floor w') q : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFw (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hnq : 0 ≤ (n : ℝ) / (q : ℝ) := by positivity
    calc (n : ℝ) = ((n : ℝ) / (q : ℝ)) * (q : ℝ) := by field_simp [hq_pos.ne']
      _ ≤ _ := by have := mul_le_mul_of_nonneg_left (h1.trans h2) hnq; linarith only [this]
  have hFS_of_v : ∀ (v Di : ℝ), (Ystar : ℝ) ≤ v → 4 * (B1 : ℝ) + 16 ≤ Di →
      (Sprod (primesIoc (Y : ℝ) v) n : ℝ) ≤ v ^ (Di / 4) → v ^ Di * (d : ℝ) ≤ (n : ℝ) →
      v ^ B1 * (d : ℝ) ≤ (n : ℝ) ∧
      (F : ℝ) * (Sprod (primesIoc (Y : ℝ) v) n : ℝ) *
        ((F : ℝ) * (Sprod (primesIoc (Y : ℝ) v) n : ℝ)) * (d : ℝ) ≤ (n : ℝ) := by
    intro v Di hv hDi hSv hvd
    have hv1 : 1 ≤ v := (by exact_mod_cast (show 1 ≤ Ystar by have := h.hYs2; omega) : (1 : ℝ) ≤ Ystar).trans hv
    have hv0 : 0 < v := by linarith only [hv1]
    refine ⟨?_, ?_⟩
    · have : v ^ B1 ≤ v ^ Di := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hv1 (by linarith only [hDi])
      nlinarith only [this, hvd, hd_pos]
    · have hFv : (F : ℝ) ≤ v := (by exact_mod_cast h.hF_Ys : (F : ℝ) ≤ Ystar).trans hv
      have hp : (F : ℝ) * (Sprod (primesIoc (Y : ℝ) v) n : ℝ) ≤ v ^ (1 + Di / 4) := by
        rw [Real.rpow_add hv0, Real.rpow_one]
        exact mul_le_mul hFv hSv (Nat.cast_nonneg _) hv0.le
      have hsq : (F : ℝ) * (Sprod (primesIoc (Y : ℝ) v) n : ℝ) *
          ((F : ℝ) * (Sprod (primesIoc (Y : ℝ) v) n : ℝ)) ≤ v ^ Di := by
        calc _ ≤ v ^ (1 + Di / 4) * v ^ (1 + Di / 4) := mul_le_mul hp hp (by positivity) (by positivity)
          _ = v ^ (2 + Di / 2) := by rw [← Real.rpow_add hv0]; congr 1; ring
          _ ≤ v ^ Di := Real.rpow_le_rpow_of_exponent_le hv1 (by linarith only [hDi])
      nlinarith only [hsq, hvd, hd_pos]
  cases c with
  | win i =>
    rcases hc_act with ⟨hi1, himJ, hreg⟩
    have hiJ : i ≤ J := himJ.trans (min_le_right _ _)
    have him : i - 1 < markIdx θ (X : ℝ) D0 J n q := by
      have h1 := himJ.trans (min_le_left _ _)
      dsimp only [J] at h1 ⊢; omega
    have hw_eq : w = yScale θ (X : ℝ) D0 (i - 1) := rfl
    have hw_Ys : (Ystar : ℝ) ≤ w := hJs.1 (i - 1) (by omega)
    have hw1 : 1 ≤ w := (by exact_mod_cast (show 1 ≤ Ystar by have := h.hYs2; omega) : (1 : ℝ) ≤ Ystar).trans hw_Ys
    have hw0 : 0 < w := by linarith only [hw1]
    have hnq := (hms.2.2 (i - 1) him).le
    have hSw := hgood.2.2.1 (i - 1) (by omega)
    have hub : (n : ℝ) ≤ (d : ℝ) * w ^ M := by
      have h1 := hq_bd w hw_Ys
      have hprod : ((n : ℝ) / (q : ℝ)) * w * (Sprod (primesIoc (Y : ℝ) w) n : ℝ) ≤ w ^ M := by
        calc _ ≤ w ^ Dscale D0 (i - 1) * w * w ^ (Dscale D0 (i - 1) / 4) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hnq hw0.le) hSw (Nat.cast_nonneg _) (by positivity)
          _ = w ^ (Dscale D0 (i - 1) + 1 + Dscale D0 (i - 1) / 4) := by
              rw [Real.rpow_add hw0, Real.rpow_add hw0, Real.rpow_one]
          _ ≤ w ^ M := Real.rpow_le_rpow_of_exponent_le hw1 (by
              have h5 := five_D_sq_add_one_le_Mscale (θ := θ) hD0_1 (i - 1)
              have hDm := Dscale_mono D0 (show i - 1 ≤ i - 1 + 1 by omega)
              have hD1 : 1 ≤ Dscale D0 (i - 1 + 1) := hD0_1.trans (Dscale_ge D0 _)
              dsimp [M, s, Cmp.stepOf]; nlinarith only [h5, hDm, hD1])
      exact h1.trans ((mul_le_mul_of_nonneg_right hprod hd_pos.le).trans_eq (mul_comm _ _))
    refine ⟨hub, fun _ => hFS_of_v z (Dscale D0 i)
      ((hJs.1 i hiJ).trans (gap_chain h.hθ h.hX1 hD0_1 hi1).1) (hD0_B.trans (Dscale_ge D0 i))
      (hgood.2.2.2.1 i (mem_Icc.mpr ⟨hi1, hiJ⟩)) hreg⟩
  | mark m =>
    rcases hc_act with ⟨hm_eq, hmJ⟩
    have hw_Ys : (Ystar : ℝ) ≤ w := hJs.1 m hmJ
    have hw1 : 1 ≤ w := (by exact_mod_cast (show 1 ≤ Ystar by have := h.hYs2; omega) : (1 : ℝ) ≤ Ystar).trans hw_Ys
    have hw0 : 0 < w := by linarith only [hw1]
    have hwd : w ^ Dscale D0 m * (d : ℝ) ≤ (n : ℝ) := by
      have h1 := hms.2.1 (by dsimp only [J] at *; omega)
      have hm_eq' : m = markIdx θ (X : ℝ) D0 J n q := hm_eq
      rw [← hm_eq', le_div_iff₀ hq_pos] at h1
      have hw_eq : w = yScale θ (X : ℝ) D0 m := rfl
      rw [hw_eq] at hw0 ⊢
      nlinarith only [h1, hd_le_q, Real.rpow_nonneg hw0.le (Dscale D0 m)]
    have hub : (n : ℝ) ≤ (d : ℝ) * w ^ M := by
      cases m with
      | zero =>
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast highPart_pos (Nat.floor w) q
        have hX_eq : (X : ℝ) = w ^ (1 / θ) := by
          change (X : ℝ) = yScale θ (X : ℝ) D0 0 ^ (1 / θ)
          rw [yScale_zero (by linarith only [h.hX1]), ← Real.rpow_mul (by linarith only [h.hX1]),
            mul_one_div_cancel h.hθ.ne', Real.rpow_one]
        have h1 : (X : ℝ) ≤ w ^ M := by
          rw [hX_eq]; refine Real.rpow_le_rpow_of_exponent_le hw1 ?_
          dsimp [M, s, Cmp.stepOf, Mscale]; simp [C0scale]
        have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (mem_Icc.mp hnI).2
        nlinarith only [hnX, h1, hd1, Real.rpow_nonneg hw0.le M]
      | succ m' =>
        have hnq : (n : ℝ) / (q : ℝ) ≤ yScale θ (X : ℝ) D0 m' ^ Dscale D0 m' :=
          (hms.2.2 m' (by dsimp only [J] at *; omega)).le
        have hy_rew : yScale θ (X : ℝ) D0 m' ^ Dscale D0 m' = w ^ (4 * Dscale D0 (m' + 1) * Dscale D0 m') := by
          change _ = yScale θ (X : ℝ) D0 (m' + 1) ^ _
          conv_rhs => rw [Real.rpow_mul (yScale_pos ..).le, yScale_succ_rpow hD0_1 m']
        rw [hy_rew] at hnq
        have hSw := hgood.2.2.1 (m' + 1) hmJ
        have h1 := hq_bd w hw_Ys
        have hprod : ((n : ℝ) / (q : ℝ)) * w * (Sprod (primesIoc (Y : ℝ) w) n : ℝ) ≤ w ^ M := by
          calc _ ≤ w ^ (4 * Dscale D0 (m' + 1) * Dscale D0 m') * w * w ^ (Dscale D0 (m' + 1) / 4) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hnq hw0.le) hSw (Nat.cast_nonneg _) (by positivity)
            _ = w ^ (4 * Dscale D0 (m' + 1) * Dscale D0 m' + 1 + Dscale D0 (m' + 1) / 4) := by
                rw [Real.rpow_add hw0, Real.rpow_add hw0, Real.rpow_one]
            _ ≤ w ^ M := Real.rpow_le_rpow_of_exponent_le hw1 (by
                have h5 := five_D_sq_add_one_le_Mscale (θ := θ) hD0_1 (m' + 1)
                have hDm1 := Dscale_mono D0 (show m' ≤ m' + 1 + 1 by omega)
                have hDm2 := Dscale_mono D0 (show m' + 1 ≤ m' + 1 + 1 by omega)
                have hD1 : 1 ≤ Dscale D0 (m' + 1 + 1) := hD0_1.trans (Dscale_ge D0 _)
                have hDp : 0 ≤ Dscale D0 (m' + 1) := by linarith only [hD0_1, Dscale_ge D0 (m' + 1)]
                have hmul : Dscale D0 (m' + 1) * Dscale D0 m' ≤ Dscale D0 (m' + 1 + 1) ^ 2 := by
                  nlinarith only [hDm1, hDm2, hDp, hD1]
                dsimp [M, s, Cmp.stepOf]; nlinarith only [h5, hmul, hDm2, hD1])
        exact h1.trans ((mul_le_mul_of_nonneg_right hprod hd_pos.le).trans_eq (mul_comm _ _))
    exact ⟨hub, fun _ => hFS_of_v w (Dscale D0 m) hw_Ys (hD0_B.trans (Dscale_ge D0 m)) (hgood.2.2.1 m hmJ) hwd⟩
  | term =>
    have hw_eq : w = (Ystar : ℝ) := rfl
    have hw1 : 1 ≤ w := by rw [hw_eq]; exact_mod_cast (show 1 ≤ Ystar by have := h.hYs2; omega)
    have hw0 : 0 < w := by linarith only [hw1]
    have hnq : (n : ℝ) / (q : ℝ) ≤ yScale θ (X : ℝ) D0 J ^ Dscale D0 J := (hms.2.2 J (by dsimp only [J] at *; omega)).le
    have hyJ_lt := (yScale_Jmax_lt_rpow h.hθ h.hX1 hD0_1 h.hYs2 h.hYs_y0).le
    have hnq2 : (n : ℝ) / (q : ℝ) ≤ w ^ (4 * Dscale D0 (J + 1) * Dscale D0 J) := by
      calc (n : ℝ) / (q : ℝ) ≤ (w ^ (4 * Dscale D0 (J + 1))) ^ Dscale D0 J :=
            hnq.trans (Real.rpow_le_rpow (yScale_pos ..).le hyJ_lt (by linarith only [hD0_1, Dscale_ge D0 J]))
        _ = _ := by rw [← Real.rpow_mul hw0.le]
    have hSw : (Sprod (primesIoc (Y : ℝ) w) n : ℝ) ≤ w ^ (Dscale D0 (J + 1) * Dscale D0 J) := by
      have hsub : (Sprod (primesIoc (Y : ℝ) w) n : ℝ) ≤ (Sprod (primesIoc (Y : ℝ) (yScale θ (X : ℝ) D0 J)) n : ℝ) := by
        exact_mod_cast Finset.prod_le_prod_of_subset_of_one_le
          (fun p hp => by
            have hI := primesIoc_mono (u₁ := (Y : ℝ)) (v₁ := w) (u₂ := (Y : ℝ)) (v₂ := yScale θ (X : ℝ) D0 J) le_rfl (hJs.1 J le_rfl)
            simp only [natPat, mem_union, mem_filter] at hp ⊢
            rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨hI h1, h2⟩; exact Or.inr ⟨hI h1, h2⟩)
          (fun p hp _ => by
            simp only [natPat, mem_union, mem_filter] at hp
            rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (primesIoc_prime h1).one_le)
      calc _ ≤ yScale θ (X : ℝ) D0 J ^ (Dscale D0 J / 4) := hsub.trans (hgood.2.2.1 J le_rfl)
        _ ≤ (w ^ (4 * Dscale D0 (J + 1))) ^ (Dscale D0 J / 4) :=
            Real.rpow_le_rpow (yScale_pos ..).le hyJ_lt (by linarith only [hD0_1, Dscale_ge D0 J])
        _ = _ := by rw [← Real.rpow_mul hw0.le]; congr 1; ring
    have h1 := hq_bd w le_rfl
    have hprod : ((n : ℝ) / (q : ℝ)) * w * (Sprod (primesIoc (Y : ℝ) w) n : ℝ) ≤ w ^ M := by
      calc _ ≤ w ^ (4 * Dscale D0 (J + 1) * Dscale D0 J) * w * w ^ (Dscale D0 (J + 1) * Dscale D0 J) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hnq2 hw0.le) hSw (Nat.cast_nonneg _) (by positivity)
        _ = w ^ (5 * (Dscale D0 (J + 1) * Dscale D0 J) + 1) := by
            conv_rhs => rw [Real.rpow_add hw0, Real.rpow_one]
            rw [mul_right_comm, ← Real.rpow_add hw0]; congr 2; ring
        _ ≤ w ^ M := Real.rpow_le_rpow_of_exponent_le hw1 (by
            have h5 := five_D_sq_add_one_le_Mscale (θ := θ) hD0_1 J
            have hDm := Dscale_mono D0 (show J ≤ J + 1 by omega)
            have hDp : 0 ≤ Dscale D0 (J + 1) := by linarith only [hD0_1, Dscale_ge D0 (J + 1)]
            dsimp [M, s, Cmp.stepOf]; nlinarith only [h5, hDm, hDp])
    exact ⟨h1.trans ((mul_le_mul_of_nonneg_right hprod hd_pos.le).trans_eq (mul_comm _ _)), fun hf => absurd rfl hf⟩

/-! ### 4. Proposals, collision discard, test patterns, and selection -/

/-- A proposal in one gap: `none` or `some (p, b)` (prime `p`, bit `b`). -/
abbrev PropState := Option (ℕ × Bool)

/-- Finite support of the proposal distribution in a gap with top `T`. -/
def propDom (T : Finset ℕ) : Finset PropState :=
  insert none (T.biUnion fun p => {some (p, false), some (p, true)})

lemma sum_propDom (T : Finset ℕ) (g : PropState → ℝ) :
    ∑ s ∈ propDom T, g s = g none + ∑ p ∈ T, (g (some (p, false)) + g (some (p, true))) := by
  unfold propDom
  rw [Finset.sum_insert (by simp), Finset.sum_biUnion]
  · refine congrArg (g none + ·) (Finset.sum_congr rfl fun p _ => by
      rw [Finset.sum_insert (by simp), Finset.sum_singleton])
  · intro p _ q _ hpq; simp [Finset.disjoint_left, hpq]

lemma mem_propDom_some {T : Finset ℕ} {p : ℕ} {b : Bool} :
    some (p, b) ∈ propDom T ↔ p ∈ T := by
  cases b <;> simp [propDom]

/-- Proposal probability in gap `k` with top `T`. -/
noncomputable def propW (k : ℕ) (T : Finset ℕ) (s : PropState) : ℝ :=
  let rk : ℝ := (k : ℝ) ^ (-(2 / 3 : ℝ))
  let V : ℝ := ∑ p ∈ T, ((p : ℝ) - 1)⁻¹
  match s with
  | none => 1 - rk
  | some (p, _) => if p ∈ T then rk * ((p : ℝ) - 1)⁻¹ / (2 * V) else 0

lemma propW_nonneg {k : ℕ} (hk : 1 ≤ k) {T : Finset ℕ}
    (hT : ∀ p ∈ T, 2 ≤ p) (s : PropState) : 0 ≤ propW k T s := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hrk : (k : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : -(2 / 3 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero _)
  have hV : 0 ≤ ∑ p ∈ T, ((p : ℝ) - 1)⁻¹ := Finset.sum_nonneg fun p hp => by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hT p hp
    exact inv_nonneg.mpr (by linarith only [this])
  cases s with
  | none => dsimp [propW]; linarith only [hrk]
  | some pb =>
    dsimp [propW]; split_ifs with hp
    · have : (2 : ℝ) ≤ (pb.1 : ℝ) := by exact_mod_cast hT pb.1 hp
      have : 0 ≤ ((pb.1 : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by linarith only [this])
      positivity
    · exact le_rfl

lemma sum_propW {k : ℕ} {T : Finset ℕ} (hV : 0 < ∑ p ∈ T, ((p : ℝ) - 1)⁻¹) :
    ∑ s ∈ propDom T, propW k T s = 1 := by
  rw [sum_propDom]
  dsimp [propW]
  have hsum : ∑ p ∈ T, ((if p ∈ T then (k : ℝ) ^ (-(2 / 3 : ℝ)) * ((p : ℝ) - 1)⁻¹ / (2 * ∑ q ∈ T, ((q : ℝ) - 1)⁻¹) else 0) +
      (if p ∈ T then (k : ℝ) ^ (-(2 / 3 : ℝ)) * ((p : ℝ) - 1)⁻¹ / (2 * ∑ q ∈ T, ((q : ℝ) - 1)⁻¹) else 0)) =
      (k : ℝ) ^ (-(2 / 3 : ℝ)) := by
    calc _ = ∑ p ∈ T, (k : ℝ) ^ (-(2 / 3 : ℝ)) / (∑ q ∈ T, ((q : ℝ) - 1)⁻¹) * ((p : ℝ) - 1)⁻¹ :=
          Finset.sum_congr rfl fun p hp => by simp [hp]; ring
      _ = (k : ℝ) ^ (-(2 / 3 : ℝ)) / (∑ q ∈ T, ((q : ℝ) - 1)⁻¹) * ∑ p ∈ T, ((p : ℝ) - 1)⁻¹ := (Finset.mul_sum ..).symm
      _ = _ := div_mul_cancel₀ _ hV.ne'
  linarith only [hsum]

/-- Product proposal domain over gaps `1, ..., J` (indexed by `Fin J` via `i ↦ i.1 + 1`). -/
def omegaDom (J : ℕ) (Tfn : ℕ → Finset ℕ) : Finset (Fin J → PropState) :=
  Fintype.piFinset fun i : Fin J => propDom (Tfn (i.1 + 1))

/-- Product proposal probability over gaps `1, ..., J`. -/
noncomputable def omegaW (J : ℕ) (Tfn : ℕ → Finset ℕ) (ω : Fin J → PropState) : ℝ :=
  ∏ i : Fin J, propW (i.1 + 1) (Tfn (i.1 + 1)) (ω i)

lemma omegaW_nonneg {J : ℕ} {Tfn : ℕ → Finset ℕ}
    (hT : ∀ i : Fin J, ∀ p ∈ Tfn (i.1 + 1), 2 ≤ p) (ω : Fin J → PropState) :
    0 ≤ omegaW J Tfn ω :=
  Finset.prod_nonneg fun i _ => propW_nonneg (by omega) (hT i) (ω i)

lemma sum_omegaW {J : ℕ} {Tfn : ℕ → Finset ℕ}
    (hV : ∀ i : Fin J, 0 < ∑ p ∈ Tfn (i.1 + 1), ((p : ℝ) - 1)⁻¹) :
    ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω = 1 := by
  have aux : ∀ (n : ℕ) (S : Fin n → Finset PropState) (f : ∀ i : Fin n, PropState → ℝ),
      (∀ i, ∑ s ∈ S i, f i s = 1) →
      ∑ ω ∈ Fintype.piFinset S, ∏ i : Fin n, f i (ω i) = 1 := by
    intro n; induction n with
    | zero =>
      intro S f _
      have : Fintype.piFinset S = {Fin.elim0} := by
        ext ω; simp only [Fintype.mem_piFinset, mem_singleton]
        exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
      rw [this]; simp
    | succ n ih =>
      intro S f hf
      let e : PropState × (Fin n → PropState) ≃ (Fin (n + 1) → PropState) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => PropState)
      have hsum : ∑ ω ∈ Fintype.piFinset S, ∏ i : Fin (n + 1), f i (ω i) =
          ∑ p ∈ S 0 ×ˢ Fintype.piFinset (fun i : Fin n => S i.succ),
            f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
        symm
        refine Finset.sum_equiv e (fun ⟨s, ω⟩ => ?_) (fun ⟨s, ω⟩ _ => ?_)
        · simp [e, Fintype.mem_piFinset, Fin.forall_fin_succ]
        · simp [e, Fin.prod_univ_succ]
      rw [hsum, Finset.sum_product]
      simp_rw [← Finset.mul_sum, ih _ _ (fun i => hf i.succ), mul_one, hf 0]
  exact aux J (fun i => propDom (Tfn (i.1 + 1))) (fun i s => propW (i.1 + 1) (Tfn (i.1 + 1)) s)
    fun i => sum_propW (hV i)

/-- Coordinate-splitting identity on `omegaDom` via involution `(ω, t) ↦ (update ω a t, ω a)`. -/
lemma sum_omegaDom_split_at {J : ℕ} {Tfn : ℕ → Finset ℕ}
    (a : Fin J) (hVa : 0 < ∑ p ∈ Tfn (a.1 + 1), ((p : ℝ) - 1)⁻¹)
    (g : PropState → (Fin J → PropState) → ℝ)
    (hinv : ∀ s ω t, g s (Function.update ω a t) = g s ω) :
    ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω * g (ω a) ω =
      ∑ s ∈ propDom (Tfn (a.1 + 1)), propW (a.1 + 1) (Tfn (a.1 + 1)) s *
        ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω * g s ω := by
  have h1 : ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω * g (ω a) ω =
      ∑ ω ∈ omegaDom J Tfn, ∑ s ∈ propDom (Tfn (a.1 + 1)),
        propW (a.1 + 1) (Tfn (a.1 + 1)) s * omegaW J Tfn ω * g (ω a) ω := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [show (∑ s ∈ propDom (Tfn (a.1 + 1)), propW (a.1 + 1) (Tfn (a.1 + 1)) s * omegaW J Tfn ω * g (ω a) ω) =
        (∑ s ∈ propDom (Tfn (a.1 + 1)), propW (a.1 + 1) (Tfn (a.1 + 1)) s) * (omegaW J Tfn ω * g (ω a) ω) by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring]
    rw [sum_propW hVa, one_mul]
  rw [h1, ← Finset.sum_product']
  let e : (Fin J → PropState) × PropState ≃ (Fin J → PropState) × PropState :=
    { toFun := fun p => (Function.update p.1 a p.2, p.1 a)
      invFun := fun p => (Function.update p.1 a p.2, p.1 a)
      left_inv := fun ⟨ω, s⟩ => Prod.ext (funext fun i => by by_cases h : i = a <;> simp [h]) (by simp)
      right_inv := fun ⟨ω, s⟩ => Prod.ext (funext fun i => by by_cases h : i = a <;> simp [h]) (by simp) }
  rw [Finset.sum_equiv e]
  · rw [Finset.sum_product', Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
  · rintro ⟨ω, s⟩
    simp only [e, omegaDom, mem_product, Fintype.mem_piFinset, Equiv.coe_fn_mk, Function.update_apply]
    constructor
    · rintro ⟨hω, hs⟩; refine ⟨fun i => by split_ifs <;> simp [*], hω a⟩
    · rintro ⟨hω, ha⟩
      refine ⟨fun i => ?_, by simpa using hω a⟩
      by_cases hia : i = a
      · subst hia; exact ha
      · simpa [hia] using hω i
  · rintro ⟨ω, s⟩ _
    simp only [e, Equiv.coe_fn_mk, Function.update_self, hinv]
    have hprod : propW (a.1 + 1) (Tfn (a.1 + 1)) s * omegaW J Tfn ω =
        propW (a.1 + 1) (Tfn (a.1 + 1)) (ω a) * omegaW J Tfn (Function.update ω a s) := by
      unfold omegaW
      rw [← Finset.mul_prod_erase univ _ (mem_univ a), ← Finset.mul_prod_erase univ _ (mem_univ a),
        Function.update_self]
      have hrest : ∏ x ∈ univ.erase a, propW (x.1 + 1) (Tfn (x.1 + 1)) (Function.update ω a s x) =
          ∏ x ∈ univ.erase a, propW (x.1 + 1) (Tfn (x.1 + 1)) (ω x) :=
        Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]
      rw [hrest]; ring
    rw [hprod]; ring

lemma sum_omegaDom_coord {J : ℕ} {Tfn : ℕ → Finset ℕ}
    (a : Fin J) (hV : ∀ i : Fin J, 0 < ∑ p ∈ Tfn (i.1 + 1), ((p : ℝ) - 1)⁻¹)
    (f : PropState → ℝ) :
    ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω * f (ω a) =
      ∑ s ∈ propDom (Tfn (a.1 + 1)), propW (a.1 + 1) (Tfn (a.1 + 1)) s * f s := by
  have := sum_omegaDom_split_at a (hV a) (fun s _ => f s) (fun _ _ _ => rfl)
  rw [this]; refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_mul, sum_omegaW hV, one_mul]

/-- Read proposal at 1-based gap index `k`. -/
def omegaAt {J : ℕ} (ω : Fin J → PropState) (k : ℕ) : PropState :=
  if h : 1 ≤ k ∧ k ≤ J then ω ⟨k - 1, by omega⟩ else none

/-- Collision event: some proposal lands on a prime already nonblank in `u`. -/
def hasCollision {J : ℕ} (ω : Fin J → PropState) (u : Finset ℕ × Finset ℕ) : Prop :=
  ∃ i : Fin J, ∃ p b, ω i = some (p, b) ∧ p ∈ u.1 ∪ u.2

/-- Single-prime pattern from a proposal. -/
def singlePropPat : PropState → Finset ℕ × Finset ℕ
  | none => (∅, ∅)
  | some (p, false) => ({p}, ∅)
  | some (p, true) => (∅, {p})

/-- Fill a single blank with a proposal. -/
def fillOne (s : PropState) (u : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
  match s with
  | none => u
  | some (p, false) => if p ∈ u.2 then u else (insert p u.1, u.2)
  | some (p, true) => if p ∈ u.1 then u else (u.1, insert p u.2)

/-- Overwrite a single coordinate with a proposal. -/
def overOne (s : PropState) (u : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
  match s with
  | none => u
  | some (p, false) => (insert p u.1, u.2.erase p)
  | some (p, true) => (u.1.erase p, insert p u.2)

/-- Combined step operator (`ov = false` fills blanks, `ov = true` overwrites). -/
def stepOp (ov : Bool) (s : PropState) (u : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
  if ov then overOne s u else fillOne s u

/-- Collect all proposals from `ω` falling inside prime set `P`. -/
noncomputable def propSet {J : ℕ} (ω : Fin J → PropState) (P : Finset ℕ) : Finset ℕ × Finset ℕ :=
  (P.filter (fun p => ∃ i : Fin J, ω i = some (p, false)),
   P.filter (fun p => ∃ i : Fin J, ω i = some (p, true)))

/-- Fill blanks of `u` using `v`. -/
def fillPat (u v : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
  (u.1 ∪ (v.1 \ (u.1 ∪ u.2)), u.2 ∪ (v.2 \ (u.1 ∪ u.2)))

/-- Test pattern at comparison `c` given low pattern `u_lo`, proposals `ω`, and high pattern `u_hi`. -/
noncomputable def testPat (Y J : ℕ) (θ X D0 : ℝ) (Ystar : ℕ) (c : Cmp)
    (u_lo : Finset ℕ × Finset ℕ) (ω : Fin J → PropState) (u_hi : Finset ℕ × Finset ℕ) :
    Finset ℕ × Finset ℕ :=
  let lo := fillPat u_lo (propSet ω (primesIoc (Y : ℝ) (c.zOf θ X D0 Ystar)))
  match c with
  | .win i => patUnion lo (patUnion (singlePropPat (omegaAt ω i)) u_hi)
  | .mark _ => patUnion lo u_hi
  | .term => patUnion lo u_hi

lemma testPat_mono_hi {Y J : ℕ} {θ X D0 : ℝ} {Ystar : ℕ} {c : Cmp}
    {u_lo : Finset ℕ × Finset ℕ} {ω : Fin J → PropState} {u₁ u₂ : Finset ℕ × Finset ℕ}
    (h : patLe u₁ u₂) :
    patLe (testPat Y J θ X D0 Ystar c u_lo ω u₁) (testPat Y J θ X D0 Ystar c u_lo ω u₂) := by
  cases c <;> simp only [testPat, patLe, patUnion]
  · exact ⟨Finset.union_subset_union Subset.rfl (Finset.union_subset_union Subset.rfl h.1),
      Finset.union_subset_union Subset.rfl (Finset.union_subset_union Subset.rfl h.2)⟩
  · exact ⟨Finset.union_subset_union Subset.rfl h.1, Finset.union_subset_union Subset.rfl h.2⟩
  · exact ⟨Finset.union_subset_union Subset.rfl h.1, Finset.union_subset_union Subset.rfl h.2⟩

/-- At the actual mark (or terminal mark), `testF` succeeds on the assigned digits. -/
lemma testF_at_mark {α θ D0 : ℝ} {Y Ystar X n q : ℕ} {Q_X Q₀ : Finset ℕ} {a : ℕ → ℤ}
    (_h : ScaleHyp α θ D0 Y Ystar X) (hqQ : q ∈ Q_X) (hqn : q ≤ n) (hnX : n ≤ X)
    (hn1 : 1 ≤ n) (hnQ0 : n ∉ fullCong Q₀ a) (hQ0Y : ∀ q₀ ∈ Q₀, q₀ ≤ Y ∧ Squarefree q₀)
    (hmod : (n : ℤ) ≡ a q [ZMOD (q : ℤ)])
    (c : Cmp) (hc : c = .mark (markIdx θ (X : ℝ) D0 (Jmax θ (X : ℝ) D0 Ystar) n q) ∨ c = .term)
    (ω : Fin (Jmax θ (X : ℝ) D0 Ystar) → PropState) :
    let J := Jmax θ (X : ℝ) D0 Ystar
    let w := c.wOf θ (X : ℝ) D0 Ystar
    let F := ∏ p ∈ Nat.primesLE Y, p
    testF Y Q_X Q₀ a (n % F)
      (testPat Y J θ (X : ℝ) D0 Ystar c (natPat (primesIoc (Y : ℝ) w) n) ω (resPat (highSupp w q) (a q))) := by
  intro J w F
  have hhit := testF_of_hit hqQ (hqn.trans hnX) hnQ0 hQ0Y hmod
  have htest_eq : testPat Y J θ (X : ℝ) D0 Ystar c (natPat (primesIoc (Y : ℝ) w) n) ω (resPat (highSupp w q) (a q)) =
      patUnion (fillPat (natPat (primesIoc (Y : ℝ) w) n) (propSet ω (primesIoc (Y : ℝ) w)))
        (resPat (highSupp w q) (a q)) := by
    rcases hc with rfl | rfl <;> rfl
  have hw_nn : 0 ≤ w := by
    rcases hc with rfl | rfl
    · exact (yScale_pos ..).le
    · exact Nat.cast_nonneg _
  rw [htest_eq]
  refine ⟨hhit.1, q, hqQ, fun p hp hpY => ?_, fun p hp hpY => ?_⟩
  · have hpr := Nat.prime_of_mem_primeFactors hp
    have hd : p ∣ F := Finset.dvd_prod_of_mem (fun x => x) (Nat.mem_primesLE.mpr ⟨hpY, hpr⟩)
    have h1 : ((n % F : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD (p : ℤ)] := by exact_mod_cast (Nat.mod_modEq n F).of_dvd hd
    exact h1.trans (hmod.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)))
  · have hpr := Nat.prime_of_mem_primeFactors hp
    have hmp : (n : ℤ) ≡ a q [ZMOD (p : ℤ)] := hmod.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp))
    by_cases hpw : p ≤ Nat.floor w
    · have hpI : p ∈ primesIoc (Y : ℝ) w := mem_primesIoc.mpr ⟨hpr, by exact_mod_cast hpY,
        (by exact_mod_cast hpw : (p : ℝ) ≤ Nat.floor w).trans (Nat.floor_le hw_nn)⟩
      constructor
      · intro h0; exact mem_union_left _ (mem_union_left _ (by simp [natPat, hpI, hmp.trans h0]))
      · intro h1; exact mem_union_left _ (mem_union_left _ (by simp [natPat, hpI, hmp.trans h1]))
    · have hpH : p ∈ highSupp w q := mem_filter.mpr ⟨hp, by omega⟩
      constructor
      · intro h0; exact mem_union_right _ (by simp [resPat, hpH, h0])
      · intro h1; exact mem_union_right _ (by simp [resPat, hpH, h1])

/-- Collision discard: expected logarithmic weight of good `n` colliding with `ω` is `≤ 16 * cDom2 / Y_*`. -/
lemma discard_collisions {α θ D0 : ℝ} {Y Ystar X : ℕ} (h : ScaleHyp α θ D0 Y Ystar X) :
    let J := Jmax θ (X : ℝ) D0 Ystar
    let Tfn := Ttop θ (X : ℝ) D0
    let y0 := (X : ℝ) ^ θ
    let F := ∏ p ∈ Nat.primesLE Y, p
    (Real.log (X : ℝ))⁻¹ *
        ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
          ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => y0 ^ B1 ≤ (n : ℝ) ∧
              (F : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ) *
                ((F : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ)) ≤ (n : ℝ) ∧
              hasCollision ω (natPat (primesIoc (Y : ℝ) y0) n)), (n : ℝ)⁻¹ ≤
      16 * cDom2 / (Ystar : ℝ) := by
  intro J Tfn y0 F
  have hD0_1 : 1 ≤ D0 := by linarith only [h.hD0_100]
  have hJs := Jmax_spec h.hθ h.hX1 hD0_1 h.hYs2 h.hYs_y0
  have hy0_eq : yScale θ (X : ℝ) D0 0 = y0 := yScale_zero (by linarith only [h.hX1])
  let P0 := primesIoc (Y : ℝ) y0
  have hP0_pr : ∀ p ∈ P0, Nat.Prime p ∧ 3 ≤ p := fun p hp =>
    ⟨primesIoc_prime hp, by
      have hYp : Y < p := by exact_mod_cast (mem_primesIoc.mp hp).2.1
      have := h.hY; omega⟩
  have hTi_sub : ∀ i : Fin J, Tfn (i.1 + 1) ⊆ primesIoc (Ystar : ℝ) y0 := fun i => by
    have hc := gap_chain h.hθ h.hX1 hD0_1 (show 1 ≤ i.1 + 1 by omega)
    exact primesIoc_mono ((hJs.1 (i.1 + 1) (by omega)).trans (hc.1.trans hc.2.1))
      ((yScale_antitone h.hθ h.hX1 hD0_1 (Nat.zero_le _)).trans_eq hy0_eq)
  have hTi_P0 : ∀ i : Fin J, Tfn (i.1 + 1) ⊆ P0 := fun i =>
    (hTi_sub i).trans (primesIoc_mono (by exact_mod_cast h.hYY) le_rfl)
  have hTi_disj : ∀ i j : Fin J, i ≠ j → Disjoint (Tfn (i.1 + 1)) (Tfn (j.1 + 1)) := fun i j hij =>
    (Igap_disjoint_ne h.hθ h.hX1 hD0_1 (by omega) (by omega) (by omega)).mono
      (Ttop_subset_Igap h.hθ h.hX1 hD0_1 (by omega)) (Ttop_subset_Igap h.hθ h.hX1 hD0_1 (by omega))
  have hTi_V : ∀ i : Fin J, (1 : ℝ) / 4 ≤ ∑ p ∈ Tfn (i.1 + 1), ((p : ℝ) - 1)⁻¹ := fun i =>
    (Vgap_bounds h.hθ h.hX1 hD0_1 (by omega) (h.hYs24.trans (hJs.1 (i.1 + 1) (by omega)))).1
  have hF_pos : 1 ≤ F := prod_primes_pos _ fun _ hp => (Nat.mem_primesLE.mp hp).2
  let Ecol : (Fin J → PropState) → Finset ℕ := fun ω => (Icc 1 X).filter (fun n : ℕ => y0 ^ B1 ≤ (n : ℝ) ∧
          (F : ℝ) * (Sprod P0 n : ℝ) * ((F : ℝ) * (Sprod P0 n : ℝ)) ≤ (n : ℝ) ∧
          hasCollision ω (natPat P0 n))
  have hdom_u : ∀ ω ∈ omegaDom J Tfn,
      (Real.log (X : ℝ))⁻¹ * ∑ n ∈ Ecol ω, (n : ℝ)⁻¹ ≤
        2 * cDom2 * ∑ u ∈ (patSpace P0).filter (hasCollision ω), nuWeight P0 u := by
    intro ω _
    have hcov : Ecol ω ⊆ (range F).biUnion fun rF => ((patSpace P0).filter (hasCollision ω)).biUnion fun u =>
        (Icc 1 X).filter (fun n => n % F = rF ∧ natPat P0 n = u ∧ y0 ^ B1 ≤ (n : ℝ) ∧
          (F : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ)) * ((F : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ))) ≤ (n : ℝ)) := by
      intro n hn; rcases mem_filter.mp hn with ⟨hnI, hny, hnS, hcol⟩
      have hSu : (Sprod P0 n : ℝ) = ∏ p ∈ (natPat P0 n).1 ∪ (natPat P0 n).2, (p : ℝ) := by unfold Sprod; push_cast; rfl
      exact mem_biUnion.mpr ⟨n % F, mem_range.mpr (Nat.mod_lt n hF_pos),
        mem_biUnion.mpr ⟨natPat P0 n, mem_filter.mpr ⟨natPat_mem (fun p hp => (hP0_pr p hp).1) n, hcol⟩,
          mem_filter.mpr ⟨hnI, rfl, rfl, hny, by rwa [← hSu]⟩⟩⟩
    have h1 := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) hcov (fun _ _ _ => by positivity)).trans
      ((sum_biUnion_le_of_nonneg (fun _ => by positivity)).trans
        (Finset.sum_le_sum fun _ _ => sum_biUnion_le_of_nonneg (fun _ => by positivity)))) (inv_nonneg.mpr (Real.log_pos h.hX1).le)
    conv at h1 => rhs; rw [Finset.mul_sum]
    have hF_cast : (F : ℝ) = ∏ p ∈ Nat.primesLE Y, (p : ℝ) := by dsimp [F]; push_cast; rfl
    refine h1.trans ?_
    calc _ ≤ ∑ _rF ∈ range F, ∑ u ∈ (patSpace P0).filter (hasCollision ω),
            (2 * cDom2) * (∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight P0 u :=
          Finset.sum_le_sum fun rF _ => by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu =>
              low_domination_y0 h.hY ((by exact_mod_cast h.hYY : (Y : ℝ) ≤ Ystar).trans (h.hYs_y0.trans_eq hy0_eq))
                (hy0_eq ▸ h.y0_le_X) rF u (mem_filter.mp hu).1
      _ = (F : ℝ) * ((2 * cDom2) * (F : ℝ)⁻¹ * ∑ u ∈ (patSpace P0).filter (hasCollision ω), nuWeight P0 u) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, hF_cast]
      _ = _ := by field_simp [(Nat.cast_pos.mpr hF_pos).ne']
  rw [Finset.mul_sum]
  have hprob_p : ∀ p ∈ P0, ∑ u ∈ patSpace P0, nuWeight P0 u * (if p ∈ u.1 ∪ u.2 then (1 : ℝ) else 0) = 2 / (p : ℝ) := by
    intro p hp
    conv_lhs => rw [← Finset.insert_erase hp]
    rw [sum_patSpace_insert (notMem_erase p P0)]
    have hterm : ∑ w ∈ patSpace (P0.erase p),
        (nuWeight (insert p (P0.erase p)) w * (if p ∈ w.1 ∪ w.2 then 1 else 0) +
         nuWeight (insert p (P0.erase p)) (insert p w.1, w.2) * (if p ∈ insert p w.1 ∪ w.2 then 1 else 0) +
         nuWeight (insert p (P0.erase p)) (w.1, insert p w.2) * (if p ∈ w.1 ∪ insert p w.2 then 1 else 0)) =
        (2 / (p : ℝ)) * ∑ w ∈ patSpace (P0.erase p), nuWeight (P0.erase p) w := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w hw => ?_
      have hnp : p ∉ w.1 ∪ w.2 := by
        have hm := mem_patSpace.mp hw; intro hc; rcases mem_union.mp hc with h1 | h1
        exact notMem_erase p P0 (hm.1 h1); exact notMem_erase p P0 (hm.2.1 h1)
      rw [nuWeight_insert_blank (notMem_erase p P0) hw, nuWeight_insert_zero (notMem_erase p P0) hw,
        nuWeight_insert_one (notMem_erase p P0) hw]
      simp [hnp]; ring
    rw [hterm, sum_nuWeight, mul_one]
  have hnu_col : ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
      ∑ u ∈ (patSpace P0).filter (hasCollision ω), nuWeight P0 u ≤ 8 / (Ystar : ℝ) := by
    have h1 : ∀ ω ∈ omegaDom J Tfn,
        ∑ u ∈ (patSpace P0).filter (hasCollision ω), nuWeight P0 u ≤
          ∑ i : Fin J, ∑ p ∈ Tfn (i.1 + 1),
            (if ω i = some (p, false) ∨ ω i = some (p, true) then (1 : ℝ) else 0) * (2 / (p : ℝ)) := by
      intro ω hω
      calc _ = ∑ u ∈ patSpace P0, nuWeight P0 u * (if hasCollision ω u then 1 else 0) := by
            simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        _ ≤ ∑ u ∈ patSpace P0, nuWeight P0 u * ∑ i : Fin J, ∑ p ∈ Tfn (i.1 + 1),
              (if ω i = some (p, false) ∨ ω i = some (p, true) then (1 : ℝ) else 0) *
                (if p ∈ u.1 ∪ u.2 then 1 else 0) := by
            refine Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (nuWeight_nonneg hP0_pr hu)
            split_ifs with hc
            · rcases hc with ⟨i, p, b, hwi, hpu⟩
              have hpT : p ∈ Tfn (i.1 + 1) := mem_propDom_some.mp (hwi ▸ Fintype.mem_piFinset.mp hω i)
              refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun _ _ => by positivity) (mem_univ i))
              refine le_trans ?_ (Finset.single_le_sum (fun q _ => by positivity) hpT)
              cases b <;> simp [hwi, hpu]
            · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
        _ = ∑ i : Fin J, ∑ p ∈ Tfn (i.1 + 1),
              (if ω i = some (p, false) ∨ ω i = some (p, true) then (1 : ℝ) else 0) *
                ∑ u ∈ patSpace P0, nuWeight P0 u * (if p ∈ u.1 ∪ u.2 then 1 else 0) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => by
                refine Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p hp => by rw [hprob_p p (hTi_P0 i hp)]
    have hVpos : ∀ i : Fin J, 0 < ∑ p ∈ Tfn (i.1 + 1), ((p : ℝ) - 1)⁻¹ := fun i => by linarith only [hTi_V i]
    have hT2 : ∀ i : Fin J, ∀ p ∈ Tfn (i.1 + 1), 2 ≤ p := fun i p hp => (hP0_pr p (hTi_P0 i hp)).1.two_le
    calc _ ≤ ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω * ∑ i : Fin J, ∑ p ∈ Tfn (i.1 + 1),
              (if ω i = some (p, false) ∨ ω i = some (p, true) then (1 : ℝ) else 0) * (2 / (p : ℝ)) :=
          Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (h1 ω hω) (omegaW_nonneg hT2 ω)
      _ = ∑ i : Fin J, ∑ p ∈ Tfn (i.1 + 1),
            (∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω * (if ω i = some (p, false) ∨ ω i = some (p, true) then (1 : ℝ) else 0)) *
              (2 / (p : ℝ)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ i : Fin J, ∑ p ∈ Tfn (i.1 + 1), 8 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p hp => ?_
          rw [sum_omegaDom_coord i hVpos (fun s => if s = some (p, false) ∨ s = some (p, true) then (1 : ℝ) else 0), sum_propDom]
          simp only [reduceCtorEq, or_self, ↓reduceIte, mul_zero, zero_add]
          have hpick : ∑ q ∈ Tfn (i.1 + 1),
              (propW (i.1 + 1) (Tfn (i.1 + 1)) (some (q, false)) * (if some (q, false) = some (p, false) ∨ some (q, false) = some (p, true) then (1 : ℝ) else 0) +
               propW (i.1 + 1) (Tfn (i.1 + 1)) (some (q, true)) * (if some (q, true) = some (p, false) ∨ some (q, true) = some (p, true) then (1 : ℝ) else 0)) =
              ((i.1 + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) * ((p : ℝ) - 1)⁻¹ / (∑ q ∈ Tfn (i.1 + 1), ((q : ℝ) - 1)⁻¹) := by
            rw [Finset.sum_eq_single p]
            · simp [propW, hp]; ring
            · intro q _ hqp; simp [hqp]
            · intro hc; exact absurd hp hc
          rw [hpick]
          have hrk : ((i.1 + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 :=
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ i.1 + 1 by omega)) (by norm_num : -(2 / 3 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero _)
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hT2 i p hp
          have hVi := hTi_V i
          have hle4 : ((i.1 + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) * ((p : ℝ) - 1)⁻¹ / (∑ q ∈ Tfn (i.1 + 1), ((q : ℝ) - 1)⁻¹) ≤
              4 * ((p : ℝ) - 1)⁻¹ := by
            rw [div_le_iff₀ (hVpos i)]
            nlinarith only [hrk, hVi, inv_nonneg.mpr (by linarith only [hp2] : 0 ≤ (p : ℝ) - 1)]
          calc _ ≤ 4 * ((p : ℝ) - 1)⁻¹ * (2 / (p : ℝ)) := mul_le_mul_of_nonneg_right hle4 (by positivity)
            _ = _ := by rw [mul_inv]; ring
      _ = 8 * ∑ p ∈ (univ : Finset (Fin J)).biUnion (fun i => Tfn (i.1 + 1)), ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
          rw [Finset.sum_biUnion (fun i _ j _ hij => hTi_disj i j hij), Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
      _ ≤ 8 * ∑ p ∈ Icc (Ystar + 1) X, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hpi _ => ?_)) (by norm_num)
          · rcases mem_biUnion.mp hp with ⟨i, _, hpi⟩
            have hm := mem_primesIoc.mp (hTi_sub i hpi)
            have hYp : Ystar < p := by exact_mod_cast hm.2.1
            have hpX : p ≤ X := by exact_mod_cast hm.2.2.trans (hy0_eq ▸ h.y0_le_X)
            exact mem_Icc.mpr ⟨by omega, hpX⟩
          · have h1 : (2 : ℝ) ≤ (p : ℝ) := by
              have hpa := (mem_Icc.mp hpi).1
              have hYs2 := h.hYs2
              exact_mod_cast (show 2 ≤ p by omega)
            exact inv_nonneg.mpr (by nlinarith only [h1])
      _ ≤ 8 / (Ystar : ℝ) := by
          have h1 := sum_inv_mul_pred_Icc_le (a := Ystar + 1) (b := X) (by have := h.hYs2; omega)
          simp only [Nat.add_sub_cancel] at h1; rw [div_eq_mul_inv]; linarith only [h1]
  have hT2 : ∀ i : Fin J, ∀ p ∈ Tfn (i.1 + 1), 2 ≤ p := fun i p hp => (hP0_pr p (hTi_P0 i hp)).1.two_le
  calc _ = ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω * ((Real.log (X : ℝ))⁻¹ * ∑ n ∈ Ecol ω, (n : ℝ)⁻¹) :=
        Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω * (2 * cDom2 * ∑ u ∈ (patSpace P0).filter (hasCollision ω), nuWeight P0 u) :=
        Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hdom_u ω hω) (omegaW_nonneg hT2 ω)
    _ = 2 * cDom2 * ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω * ∑ u ∈ (patSpace P0).filter (hasCollision ω), nuWeight P0 u := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_left hnu_col (by linarith only [cDom2_pos])
        have h2 : 2 * cDom2 * (8 / (Ystar : ℝ)) = 16 * cDom2 / (Ystar : ℝ) := by ring
        linarith only [h1, h2]

/-! ### 5. Bounded-`s` `L²` density-ratio and Cauchy–Schwarz bound -/

/-- Centered indicator `ψ_p(v) = p/2 - 1` if `p` is nonblank in `v`, else `-1`. -/
noncomputable def psiPrime (p : ℕ) (v : Finset ℕ × Finset ℕ) : ℝ :=
  if p ∈ v.1 ∪ v.2 then (p : ℝ) / 2 - 1 else -1

/-- Single-gap pushforward density `ρ_k(v) = 1 + ∑_{p ∈ T} q_p ψ_p(v)`. -/
noncomputable def rhoGap (k : ℕ) (T : Finset ℕ) (v : Finset ℕ × Finset ℕ) : ℝ :=
  let rk : ℝ := (k : ℝ) ^ (-(2 / 3 : ℝ))
  let V : ℝ := ∑ p ∈ T, ((p : ℝ) - 1)⁻¹
  1 + ∑ p ∈ T, (rk * ((p : ℝ) - 1)⁻¹ / V) * psiPrime p v

/-- Apply a list of gap proposals sequentially using `ov`. -/
def applyProps {J : ℕ} (l : List (Fin J)) (ov : Fin J → Bool) (ω : Fin J → PropState)
    (u : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
  l.foldr (fun i acc => stepOp (ov i) (ω i) acc) u

private lemma sum_nuWeight_stepOp_pair {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) (hp2 : 2 ≤ p)
    (ov : Bool) (H : Finset ℕ × Finset ℕ → ℝ) :
    ∑ u ∈ patSpace P, nuWeight P u * (H (stepOp ov (some (p, false)) u) + H (stepOp ov (some (p, true)) u)) =
      ∑ v ∈ patSpace P, nuWeight P v * (if p ∈ v.1 ∪ v.2 then (p : ℝ) else 0) * H v := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  conv_lhs => rw [← Finset.insert_erase hp]
  conv_rhs => rw [← Finset.insert_erase hp]
  rw [sum_patSpace_insert (notMem_erase p P), sum_patSpace_insert (notMem_erase p P)]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hm := mem_patSpace.mp hw
  have hp1 : p ∉ w.1 := fun h => notMem_erase p P (hm.1 h)
  have hp2' : p ∉ w.2 := fun h => notMem_erase p P (hm.2.1 h)
  rw [nuWeight_insert_blank (notMem_erase p P) hw, nuWeight_insert_zero (notMem_erase p P) hw,
    nuWeight_insert_one (notMem_erase p P) hw]
  cases ov
  · simp only [stepOp, Bool.false_eq_true, ↓reduceIte, fillOne, hp1, hp2',
      mem_insert_self, insert_idem, mem_union, or_self, or_true, true_or]
    field_simp [hp0]; ring
  · simp only [stepOp, ↓reduceIte, overOne, hp1, hp2', mem_insert_self, insert_idem,
      Finset.erase_insert hp1, Finset.erase_insert hp2', Finset.erase_eq_of_notMem hp1,
      Finset.erase_eq_of_notMem hp2', mem_union, or_self, or_true, true_or]
    field_simp [hp0]; ring

lemma single_gap_pushforward {P T : Finset ℕ} (hTP : T ⊆ P) (hP : ∀ p ∈ P, 2 ≤ p)
    (k : ℕ) (hV : 0 < ∑ p ∈ T, ((p : ℝ) - 1)⁻¹) (ov : Bool) (H : Finset ℕ × Finset ℕ → ℝ) :
    ∑ s ∈ propDom T, ∑ u ∈ patSpace P, propW k T s * nuWeight P u * H (stepOp ov s u) =
      ∑ v ∈ patSpace P, nuWeight P v * rhoGap k T v * H v := by
  rw [sum_propDom]
  have hnone : stepOp ov none = id := by cases ov <;> rfl
  simp only [hnone, id_eq]
  have hp_eq : ∀ p ∈ T,
      ∑ u ∈ patSpace P, propW k T (some (p, false)) * nuWeight P u * H (stepOp ov (some (p, false)) u) +
      ∑ u ∈ patSpace P, propW k T (some (p, true)) * nuWeight P u * H (stepOp ov (some (p, true)) u) =
      ∑ v ∈ patSpace P, ((k : ℝ) ^ (-(2 / 3 : ℝ)) * ((p : ℝ) - 1)⁻¹ / (∑ q ∈ T, ((q : ℝ) - 1)⁻¹)) *
        (if p ∈ v.1 ∪ v.2 then (p : ℝ) / 2 else 0) * (nuWeight P v * H v) := by
    intro p hp
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ u, propW k T (some (p, false)) * nuWeight P u * H (stepOp ov (some (p, false)) u) +
        propW k T (some (p, true)) * nuWeight P u * H (stepOp ov (some (p, true)) u) =
        ((k : ℝ) ^ (-(2 / 3 : ℝ)) * ((p : ℝ) - 1)⁻¹ / (2 * ∑ q ∈ T, ((q : ℝ) - 1)⁻¹)) *
          (nuWeight P u * (H (stepOp ov (some (p, false)) u) + H (stepOp ov (some (p, true)) u))) := by
      intro u; simp [propW, hp]; ring
    simp_rw [h1, ← Finset.mul_sum, sum_nuWeight_stepOp_pair (hTP hp) (hP p (hTP hp)) ov H]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by
      split_ifs
      · simp only [div_eq_mul_inv, mul_inv]; ring
      · ring
  rw [Finset.sum_congr rfl hp_eq, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hsum_q : ∑ p ∈ T, (k : ℝ) ^ (-(2 / 3 : ℝ)) * ((p : ℝ) - 1)⁻¹ / (∑ q ∈ T, ((q : ℝ) - 1)⁻¹) =
      (k : ℝ) ^ (-(2 / 3 : ℝ)) := by
    rw [show (∑ p ∈ T, (k : ℝ) ^ (-(2 / 3 : ℝ)) * ((p : ℝ) - 1)⁻¹ / (∑ q ∈ T, ((q : ℝ) - 1)⁻¹)) =
        (k : ℝ) ^ (-(2 / 3 : ℝ)) / (∑ q ∈ T, ((q : ℝ) - 1)⁻¹) * ∑ p ∈ T, ((p : ℝ) - 1)⁻¹ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring, div_mul_cancel₀ _ hV.ne']
  have hrew : propW k T none + ∑ p ∈ T,
      (k : ℝ) ^ (-(2 / 3 : ℝ)) * ((p : ℝ) - 1)⁻¹ / (∑ q ∈ T, ((q : ℝ) - 1)⁻¹) *
        (if p ∈ v.1 ∪ v.2 then (p : ℝ) / 2 else 0) = rhoGap k T v := by
    dsimp only [propW, rhoGap, psiPrime]
    have hpt : ∀ p : ℕ, (k : ℝ) ^ (-(2 / 3 : ℝ)) * ((p : ℝ) - 1)⁻¹ / (∑ q ∈ T, ((q : ℝ) - 1)⁻¹) *
        (if p ∈ v.1 ∪ v.2 then (p : ℝ) / 2 else 0) -
        (k : ℝ) ^ (-(2 / 3 : ℝ)) * ((p : ℝ) - 1)⁻¹ / (∑ q ∈ T, ((q : ℝ) - 1)⁻¹) =
        (k : ℝ) ^ (-(2 / 3 : ℝ)) * ((p : ℝ) - 1)⁻¹ / (∑ q ∈ T, ((q : ℝ) - 1)⁻¹) *
        (if p ∈ v.1 ∪ v.2 then (p : ℝ) / 2 - 1 else -1) := fun p => by split_ifs <;> ring
    rw [show (∑ p ∈ T, (k : ℝ) ^ (-(2 / 3 : ℝ)) * ((p : ℝ) - 1)⁻¹ / (∑ q ∈ T, ((q : ℝ) - 1)⁻¹) *
        (if p ∈ v.1 ∪ v.2 then (p : ℝ) / 2 - 1 else -1)) =
        (∑ p ∈ T, (k : ℝ) ^ (-(2 / 3 : ℝ)) * ((p : ℝ) - 1)⁻¹ / (∑ q ∈ T, ((q : ℝ) - 1)⁻¹) *
        (if p ∈ v.1 ∪ v.2 then (p : ℝ) / 2 else 0)) -
        ∑ p ∈ T, (k : ℝ) ^ (-(2 / 3 : ℝ)) * ((p : ℝ) - 1)⁻¹ / (∑ q ∈ T, ((q : ℝ) - 1)⁻¹) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ => (hpt p).symm]
    rw [hsum_q]; ring
  rw [← hrew, ← Finset.sum_mul]; ring

private lemma rhoGap_stepOp_eq_of_disjoint {k : ℕ} {T S : Finset ℕ} (hd : Disjoint T S)
    {ov : Bool} {s : PropState} (hs : s ∈ propDom S) (u : Finset ℕ × Finset ℕ) :
    rhoGap k T (stepOp ov s u) = rhoGap k T u := by
  dsimp only [rhoGap]; congr 1; refine Finset.sum_congr rfl fun p hp => ?_; congr 1
  unfold psiPrime; congr 1; refine propext ?_
  cases s with
  | none => cases ov <;> simp [stepOp, fillOne, overOne]
  | some qb =>
    rcases qb with ⟨q, b⟩
    have hqS : q ∈ S := mem_propDom_some.mp hs
    have hne : p ≠ q := fun h => Finset.disjoint_left.mp hd hp (h ▸ hqS)
    cases ov <;> cases b <;> simp only [stepOp, Bool.false_eq_true, ↓reduceIte, fillOne, overOne]
    · split_ifs <;> simp [hne]
    · split_ifs <;> simp [hne]
    · simp [hne]
    · simp [hne]

lemma multi_gap_pushforward {J : ℕ} {P : Finset ℕ} {Tfn : ℕ → Finset ℕ}
    (hP : ∀ p ∈ P, 2 ≤ p) (hT_sub : ∀ i : Fin J, Tfn (i.1 + 1) ⊆ P)
    (hT_disj : ∀ i j : Fin J, i ≠ j → Disjoint (Tfn (i.1 + 1)) (Tfn (j.1 + 1)))
    (hV : ∀ i : Fin J, 0 < ∑ p ∈ Tfn (i.1 + 1), ((p : ℝ) - 1)⁻¹)
    (l : List (Fin J)) (hl : l.Nodup) (ov : Fin J → Bool) (H : Finset ℕ × Finset ℕ → ℝ) :
    ∑ ω ∈ omegaDom J Tfn, ∑ u ∈ patSpace P, omegaW J Tfn ω * nuWeight P u * H (applyProps l ov ω u) =
      ∑ v ∈ patSpace P, nuWeight P v * (∏ i ∈ l.toFinset, rhoGap (i.1 + 1) (Tfn (i.1 + 1)) v) * H v := by
  induction l generalizing H with
  | nil =>
    simp only [applyProps, List.foldr_nil, List.toFinset_nil, Finset.prod_empty, mul_one]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [show (∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω * nuWeight P u * H u) =
        (∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω) * (nuWeight P u * H u) by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring, sum_omegaW hV, one_mul]
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    have hinv : ∀ s ω t, (∑ u ∈ patSpace P, nuWeight P u * H (stepOp (ov a) s (applyProps rest ov (Function.update ω a t) u))) =
        ∑ u ∈ patSpace P, nuWeight P u * H (stepOp (ov a) s (applyProps rest ov ω u)) := by
      intro s ω t
      have hfold : ∀ u, applyProps rest ov (Function.update ω a t) u = applyProps rest ov ω u := fun u => by
        unfold applyProps; clear hP hT_sub hT_disj hV ih
        induction rest with
        | nil => rfl
        | cons b bs ihb =>
          have hba : b ≠ a := fun h => hl.1 (h ▸ List.mem_cons_self)
          simp only [List.foldr_cons, Function.update_of_ne hba, ihb ⟨fun hc => hl.1 (List.mem_cons_of_mem b hc), (List.nodup_cons.mp hl.2).2⟩]
      exact Finset.sum_congr rfl fun u _ => by rw [hfold u]
    calc ∑ ω ∈ omegaDom J Tfn, ∑ u ∈ patSpace P, omegaW J Tfn ω * nuWeight P u * H (applyProps (a :: rest) ov ω u)
        = ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
            ∑ u ∈ patSpace P, nuWeight P u * H (stepOp (ov a) (ω a) (applyProps rest ov ω u)) :=
          Finset.sum_congr rfl fun ω _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by simp [applyProps]; ring
      _ = ∑ s ∈ propDom (Tfn (a.1 + 1)), propW (a.1 + 1) (Tfn (a.1 + 1)) s *
            ∑ ω ∈ omegaDom J Tfn, ∑ u ∈ patSpace P, omegaW J Tfn ω * nuWeight P u *
              H (stepOp (ov a) s (applyProps rest ov ω u)) := by
          rw [sum_omegaDom_split_at a (hV a) (fun s ω => ∑ u ∈ patSpace P, nuWeight P u * H (stepOp (ov a) s (applyProps rest ov ω u))) hinv]
          refine Finset.sum_congr rfl fun s _ => congrArg _ (Finset.sum_congr rfl fun ω _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring)
      _ = ∑ s ∈ propDom (Tfn (a.1 + 1)), ∑ w ∈ patSpace P,
            propW (a.1 + 1) (Tfn (a.1 + 1)) s * nuWeight P w *
              ((∏ i ∈ rest.toFinset, rhoGap (i.1 + 1) (Tfn (i.1 + 1)) (stepOp (ov a) s w)) * H (stepOp (ov a) s w)) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [ih hl.2 (fun z => H (stepOp (ov a) s z)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hprod : ∏ i ∈ rest.toFinset, rhoGap (i.1 + 1) (Tfn (i.1 + 1)) (stepOp (ov a) s w) =
              ∏ i ∈ rest.toFinset, rhoGap (i.1 + 1) (Tfn (i.1 + 1)) w :=
            Finset.prod_congr rfl fun i hi => rhoGap_stepOp_eq_of_disjoint
              (hT_disj i a fun h => hl.1 (h ▸ List.mem_toFinset.mp hi)) hs w
          rw [hprod]; ring
      _ = ∑ v ∈ patSpace P, nuWeight P v * rhoGap (a.1 + 1) (Tfn (a.1 + 1)) v *
            ((∏ i ∈ rest.toFinset, rhoGap (i.1 + 1) (Tfn (i.1 + 1)) v) * H v) :=
          by
            let H' : Finset ℕ × Finset ℕ → ℝ := fun z => (∏ i ∈ rest.toFinset, rhoGap (i.1 + 1) (Tfn (i.1 + 1)) z) * H z
            exact single_gap_pushforward (hT_sub a) hP (a.1 + 1) (hV a) (ov a) H'
      _ = _ := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [List.toFinset_cons, Finset.prod_insert (by simp [hl.1])]; ring

private lemma sum_nuWeight_psi_mul {T : Finset ℕ} {p : ℕ} (hp : p ∈ T) (hp2 : 2 ≤ p)
    (f : Finset ℕ × Finset ℕ → ℝ)
    (hinv : ∀ w ∈ patSpace (T.erase p), f (insert p w.1, w.2) = f w ∧ f (w.1, insert p w.2) = f w) :
    ∑ v ∈ patSpace T, nuWeight T v * (psiPrime p v * f v) = 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  conv_lhs => rw [← Finset.insert_erase hp]
  rw [sum_patSpace_insert (notMem_erase p T)]
  refine Finset.sum_eq_zero fun w hw => ?_
  have hm := mem_patSpace.mp hw
  have hnp : p ∉ w.1 ∪ w.2 := fun hc => (mem_union.mp hc).elim (fun h => notMem_erase p T (hm.1 h)) (fun h => notMem_erase p T (hm.2.1 h))
  rw [nuWeight_insert_blank (notMem_erase p T) hw, nuWeight_insert_zero (notMem_erase p T) hw,
    nuWeight_insert_one (notMem_erase p T) hw, (hinv w hw).1, (hinv w hw).2]
  simp only [psiPrime, hnp, ↓reduceIte, mem_union, mem_insert_self, true_or, or_true]
  field_simp [hp0]; ring

lemma single_gap_rho_sq_le {T : Finset ℕ} (hT : ∀ p ∈ T, 2 ≤ p)
    {k : ℕ} (hV : (1 : ℝ) / 4 ≤ ∑ p ∈ T, ((p : ℝ) - 1)⁻¹) :
    ∑ v ∈ patSpace T, nuWeight T v * rhoGap k T v ^ 2 ≤ 1 + 2 * (k : ℝ) ^ (-(4 / 3 : ℝ)) := by
  let rk : ℝ := (k : ℝ) ^ (-(2 / 3 : ℝ))
  let V : ℝ := ∑ p ∈ T, ((p : ℝ) - 1)⁻¹
  have hVp : 0 < V := by linarith only [hV]
  let q : ℕ → ℝ := fun p => rk * ((p : ℝ) - 1)⁻¹ / V
  have hexp : ∀ v, rhoGap k T v ^ 2 = 1 + 2 * ∑ p ∈ T, q p * psiPrime p v +
      ∑ p ∈ T, ∑ r ∈ T, q p * q r * (psiPrime p v * psiPrime r v) := fun v => by
    unfold rhoGap; dsimp [q, rk, V]
    rw [add_sq, one_pow, mul_one, sq, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun p _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hexp, mul_add, Finset.sum_add_distrib, mul_one, sum_nuWeight]
  have hlin : ∑ v ∈ patSpace T, nuWeight T v * (2 * ∑ p ∈ T, q p * psiPrime p v) = 0 := by
    have heq : ∑ v ∈ patSpace T, nuWeight T v * (2 * ∑ p ∈ T, q p * psiPrime p v) = 2 * ∑ p ∈ T, q p * ∑ v ∈ patSpace T, nuWeight T v * (psiPrime p v * 1) := by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [heq, Finset.sum_eq_zero fun p hp => by rw [sum_nuWeight_psi_mul hp (hT p hp) (fun _ => 1) (fun _ _ => ⟨rfl, rfl⟩), mul_zero], mul_zero]
  have hquad : ∑ v ∈ patSpace T, nuWeight T v * ∑ p ∈ T, ∑ r ∈ T, q p * q r * (psiPrime p v * psiPrime r v) =
      ∑ p ∈ T, q p ^ 2 * (((p : ℝ) - 2) / 2) := by
    have heq : ∑ v ∈ patSpace T, nuWeight T v * ∑ p ∈ T, ∑ r ∈ T, q p * q r * (psiPrime p v * psiPrime r v) = ∑ p ∈ T, ∑ r ∈ T, q p * q r * ∑ v ∈ patSpace T, nuWeight T v * (psiPrime p v * psiPrime r v) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]; refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_eq_single p]
    · rw [← sq]; congr 1
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by have := hT p hp; omega)
      conv_lhs => rw [← Finset.insert_erase hp]
      rw [sum_patSpace_insert (notMem_erase p T)]
      have hterm : ∑ w ∈ patSpace (T.erase p), (nuWeight (insert p (T.erase p)) w * psiPrime p w ^ 2 + nuWeight (insert p (T.erase p)) (insert p w.1, w.2) * psiPrime p (insert p w.1, w.2) ^ 2 + nuWeight (insert p (T.erase p)) (w.1, insert p w.2) * psiPrime p (w.1, insert p w.2) ^ 2) = (((p : ℝ) - 2) / 2) * ∑ w ∈ patSpace (T.erase p), nuWeight (T.erase p) w := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w hw => ?_
        have hm := mem_patSpace.mp hw
        have hnp : p ∉ w.1 ∪ w.2 := fun hc => (mem_union.mp hc).elim (fun h => notMem_erase p T (hm.1 h)) (fun h => notMem_erase p T (hm.2.1 h))
        rw [nuWeight_insert_blank (notMem_erase p T) hw, nuWeight_insert_zero (notMem_erase p T) hw,
          nuWeight_insert_one (notMem_erase p T) hw]
        simp only [psiPrime, hnp, ↓reduceIte, mem_union, mem_insert_self, true_or, or_true]
        field_simp [hp0]; ring
      simp_rw [← sq]; rw [hterm, sum_nuWeight, mul_one]
    · intro r _ hrp
      have h0 := sum_nuWeight_psi_mul hp (hT p hp) (psiPrime r) fun w _ => by
        simp [psiPrime, hrp]
      rw [h0, mul_zero]
    · intro hc; exact absurd hp hc
  rw [hlin, add_zero, hquad]
  have hbound : ∑ p ∈ T, q p ^ 2 * (((p : ℝ) - 2) / 2) ≤ 2 * (k : ℝ) ^ (-(4 / 3 : ℝ)) := by
    calc _ ≤ ∑ p ∈ T, (rk ^ 2 / (2 * V ^ 2)) * ((p : ℝ) - 1)⁻¹ := Finset.sum_le_sum fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hT p hp
          have hp1 : 0 < (p : ℝ) - 1 := by linarith only [hp2]
          dsimp [q]
          rw [show (rk * ((p : ℝ) - 1)⁻¹ / V) ^ 2 * (((p : ℝ) - 2) / 2) =
              (rk ^ 2 / (2 * V ^ 2)) * ((p : ℝ) - 1)⁻¹ * (((p : ℝ) - 2) / ((p : ℝ) - 1)) by ring]
          exact mul_le_of_le_one_right (by positivity) ((div_le_one hp1).mpr (by linarith only []))
      _ = rk ^ 2 / (2 * V ^ 2) * V := (Finset.mul_sum ..).symm
      _ = rk ^ 2 / (2 * V) := by field_simp [hVp.ne']
      _ ≤ 2 * rk ^ 2 := by rw [div_le_iff₀ (by linarith only [hVp])]; nlinarith only [hV, sq_nonneg rk]
      _ = 2 * (k : ℝ) ^ (-(4 / 3 : ℝ)) := by
          congr 1; dsimp [rk]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]; norm_num
  linarith only [hbound]

private lemma rhoGap_restrict_of_disjoint {k : ℕ} {T S : Finset ℕ} (hd : Disjoint T S)
    {u v : Finset ℕ × Finset ℕ} (hu : u ∈ patSpace S) :
    rhoGap k T (patUnion u v) = rhoGap k T v := by
  dsimp only [rhoGap]; congr 1; refine Finset.sum_congr rfl fun p hp => ?_; congr 1
  unfold psiPrime; congr 1; refine propext ?_
  have hm := mem_patSpace.mp hu
  have h1 : p ∉ u.1 := fun h => Finset.disjoint_left.mp hd hp (hm.1 h)
  have h2 : p ∉ u.2 := fun h => Finset.disjoint_left.mp hd hp (hm.2.1 h)
  simp [patUnion, h1, h2]

lemma multi_gap_rho_sq_le {J : ℕ} {Tfn : ℕ → Finset ℕ}
    (hT_disj : ∀ i j : Fin J, i ≠ j → Disjoint (Tfn (i.1 + 1)) (Tfn (j.1 + 1)))
    (hV : ∀ i : Fin J, (1 : ℝ) / 4 ≤ ∑ p ∈ Tfn (i.1 + 1), ((p : ℝ) - 1)⁻¹)
    (K : Finset (Fin J)) :
    ∀ {P : Finset ℕ}, (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p) → (∀ i ∈ K, Tfn (i.1 + 1) ⊆ P) →
      ∑ v ∈ patSpace P, nuWeight P v * (∏ i ∈ K, rhoGap (i.1 + 1) (Tfn (i.1 + 1)) v) ^ 2 ≤
        Real.exp 10 := by
  have hprod_le : ∀ (K : Finset (Fin J)) {P : Finset ℕ},
      (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p) → (∀ i ∈ K, Tfn (i.1 + 1) ⊆ P) →
      ∑ v ∈ patSpace P, nuWeight P v * (∏ i ∈ K, rhoGap (i.1 + 1) (Tfn (i.1 + 1)) v) ^ 2 ≤
        ∏ i ∈ K, (1 + 2 * ((i.1 + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ))) := by
    intro K; induction K using Finset.induction_on with
    | empty => intro P _ _; simp [sum_nuWeight]
    | @insert a K ha ih =>
      intro P hP hKP
      have haP := hKP a (mem_insert_self a K)
      conv_lhs => rw [← Finset.union_sdiff_of_subset haP]
      rw [sum_patSpace_disjoint_union disjoint_sdiff_self_right]
      have hfac : ∑ u ∈ patSpace (Tfn (a.1 + 1)), ∑ w ∈ patSpace (P \ Tfn (a.1 + 1)),
            nuWeight (Tfn (a.1 + 1) ∪ P \ Tfn (a.1 + 1)) (patUnion u w) *
              (∏ i ∈ insert a K, rhoGap (i.1 + 1) (Tfn (i.1 + 1)) (patUnion u w)) ^ 2 =
          (∑ u ∈ patSpace (Tfn (a.1 + 1)), nuWeight (Tfn (a.1 + 1)) u * rhoGap (a.1 + 1) (Tfn (a.1 + 1)) u ^ 2) *
          (∑ w ∈ patSpace (P \ Tfn (a.1 + 1)), nuWeight (P \ Tfn (a.1 + 1)) w *
            (∏ i ∈ K, rhoGap (i.1 + 1) (Tfn (i.1 + 1)) w) ^ 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w hw => ?_
        have hcomm : patUnion u w = patUnion w u := by
          unfold patUnion; exact Prod.ext (Finset.union_comm ..) (Finset.union_comm ..)
        rw [nuWeight_disjoint_union disjoint_sdiff_self_right hu hw, Finset.prod_insert ha,
          hcomm, rhoGap_restrict_of_disjoint disjoint_sdiff_self_right hw, ← hcomm]
        have hKeq : ∏ i ∈ K, rhoGap (i.1 + 1) (Tfn (i.1 + 1)) (patUnion u w) =
            ∏ i ∈ K, rhoGap (i.1 + 1) (Tfn (i.1 + 1)) w :=
          Finset.prod_congr rfl fun i hi => rhoGap_restrict_of_disjoint (hT_disj i a fun h => ha (h ▸ hi)) hu
        rw [hKeq]; ring
      rw [hfac, Finset.prod_insert ha]
      have hPs : ∀ p ∈ P \ Tfn (a.1 + 1), Nat.Prime p ∧ 3 ≤ p := fun p hp => hP p (sdiff_subset hp)
      have h1 := single_gap_rho_sq_le (k := a.1 + 1) (fun p hp => (hP p (haP hp)).1.two_le) (hV a)
      have h2 := ih hPs fun i hi => Finset.subset_sdiff.mpr
        ⟨hKP i (mem_insert_of_mem hi), hT_disj i a fun h => ha (h ▸ hi)⟩
      exact mul_le_mul h1 h2 (Finset.sum_nonneg fun w hw => mul_nonneg (nuWeight_nonneg hPs hw) (sq_nonneg _)) (by positivity)
  intro P hP hKP
  refine (hprod_le K hP hKP).trans ?_
  calc ∏ i ∈ K, (1 + 2 * ((i.1 + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)))
      ≤ ∏ i ∈ K, Real.exp (2 * ((i.1 + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ))) :=
        prod_le_prod_real (fun _ _ => by positivity) (fun i _ => by linarith only [Real.add_one_le_exp (2 * ((i.1 + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)))])
    _ = Real.exp (∑ i ∈ K, 2 * ((i.1 + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ))) := (Real.exp_sum ..).symm
    _ ≤ Real.exp 10 := by
        refine Real.exp_le_exp.mpr ?_
        rw [← Finset.mul_sum]
        have hinj : ∑ i ∈ K, ((i.1 + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) ≤ ∑ k ∈ Icc 1 J, (k : ℝ) ^ (-(4 / 3 : ℝ)) := by
          have h1 : ∑ i ∈ K, ((i.1 + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) =
              ∑ k ∈ K.image (fun i : Fin J => i.1 + 1), (k : ℝ) ^ (-(4 / 3 : ℝ)) :=
            (Finset.sum_image (f := fun k : ℕ => (k : ℝ) ^ (-(4 / 3 : ℝ))) (g := fun i : Fin J => i.1 + 1) fun i _ j _ hij => Fin.ext (by dsimp only at hij; omega)).symm
          rw [h1]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
            rcases mem_image.mp hk with ⟨i, _, rfl⟩; exact mem_Icc.mpr ⟨by omega, by omega⟩)
            fun _ _ _ => by positivity
        linarith only [hinj, sum_inv_rpow_four_thirds_le J]

/-- Membership characterization for `applyProps` on pairwise-disjoint gap tops. -/
lemma mem_applyProps_iff {J : ℕ} {Tfn : ℕ → Finset ℕ}
    (hT_disj : ∀ i j : Fin J, i ≠ j → Disjoint (Tfn (i.1 + 1)) (Tfn (j.1 + 1)))
    {ω : Fin J → PropState} (hω : ∀ i : Fin J, ω i ∈ propDom (Tfn (i.1 + 1)))
    (ov : Fin J → Bool) (l : List (Fin J)) (hl : l.Nodup) (u : Finset ℕ × Finset ℕ) (p : ℕ) :
    (p ∈ (applyProps l ov ω u).1 ↔
      (∃ i ∈ l, ω i = some (p, false) ∧ (ov i = true ∨ p ∉ u.2)) ∨
      (p ∈ u.1 ∧ ¬ ∃ i ∈ l, ω i = some (p, true) ∧ ov i = true)) ∧
    (p ∈ (applyProps l ov ω u).2 ↔
      (∃ i ∈ l, ω i = some (p, true) ∧ (ov i = true ∨ p ∉ u.1)) ∨
      (p ∈ u.2 ∧ ¬ ∃ i ∈ l, ω i = some (p, false) ∧ ov i = true)) := by
  induction l with
  | nil => simp [applyProps]
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ih1, ih2⟩ := ih hl.2
    have hnone_other : ∀ {b1 b2 : Bool}, ω a = some (p, b1) → ∀ i ∈ rest, ω i ≠ some (p, b2) := by
      intro b1 b2 hwa i hi hwi
      exact Finset.disjoint_left.mp (hT_disj a i fun h => hl.1 (h ▸ hi))
        (mem_propDom_some.mp (hwa ▸ hω a)) (mem_propDom_some.mp (hwi ▸ hω i))
    have hstep : applyProps (a :: rest) ov ω u = stepOp (ov a) (ω a) (applyProps rest ov ω u) := rfl
    rw [hstep]
    have hex_cons : ∀ (Q : Fin J → Prop), ¬ Q a → ((∃ i ∈ a :: rest, Q i) ↔ ∃ i ∈ rest, Q i) :=
      fun Q hQ => ⟨by rintro ⟨i, hi, hQi⟩; rcases List.mem_cons.mp hi with rfl | hi'; exact absurd hQi hQ; exact ⟨i, hi', hQi⟩,
        fun ⟨i, hi, hQi⟩ => ⟨i, List.mem_cons_of_mem a hi, hQi⟩⟩
    cases hwa : ω a with
    | none =>
      have hnone_op : stepOp (ov a) none (applyProps rest ov ω u) = applyProps rest ov ω u := by cases ov a <;> rfl
      rw [hnone_op, ih1, ih2]
      refine ⟨by rw [hex_cons _ (by simp [hwa]), hex_cons _ (by simp [hwa])],
        by rw [hex_cons _ (by simp [hwa]), hex_cons _ (by simp [hwa])]⟩
    | some qb =>
      rcases qb with ⟨q, b⟩
      by_cases hpq : p = q
      · subst hpq
        have hno0 : ∀ i ∈ rest, ω i ≠ some (p, false) := fun i hi => hnone_other hwa i hi
        have hno1 : ∀ i ∈ rest, ω i ≠ some (p, true) := fun i hi => hnone_other hwa i hi
        have hr1 : p ∈ (applyProps rest ov ω u).1 ↔ p ∈ u.1 := by
          rw [ih1]
          have h1 : ¬ ∃ i ∈ rest, ω i = some (p, false) ∧ (ov i = true ∨ p ∉ u.2) := fun ⟨i, hi, h, _⟩ => hno0 i hi h
          have h2 : ¬ ∃ i ∈ rest, ω i = some (p, true) ∧ ov i = true := fun ⟨i, hi, h, _⟩ => hno1 i hi h
          simp only [h1, h2, false_or, not_false_eq_true, and_true]
        have hr2 : p ∈ (applyProps rest ov ω u).2 ↔ p ∈ u.2 := by
          rw [ih2]
          have h1 : ¬ ∃ i ∈ rest, ω i = some (p, true) ∧ (ov i = true ∨ p ∉ u.1) := fun ⟨i, hi, h, _⟩ => hno1 i hi h
          have h2 : ¬ ∃ i ∈ rest, ω i = some (p, false) ∧ ov i = true := fun ⟨i, hi, h, _⟩ => hno0 i hi h
          simp only [h1, h2, false_or, not_false_eq_true, and_true]
        have hex_f : ∀ R : Fin J → Prop, (∃ i ∈ a :: rest, ω i = some (p, false) ∧ R i) ↔ (b = false ∧ R a) := fun R =>
          ⟨by rintro ⟨i, hi, hwi, hRi⟩; rcases List.mem_cons.mp hi with rfl | hi'; rw [hwa] at hwi; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hwi; exact ⟨hwi, hRi⟩; exact absurd hwi (hno0 i hi'),
           by rintro ⟨rfl, hRa⟩; exact ⟨a, List.mem_cons_self, hwa, hRa⟩⟩
        have hex_t : ∀ R : Fin J → Prop, (∃ i ∈ a :: rest, ω i = some (p, true) ∧ R i) ↔ (b = true ∧ R a) := fun R =>
          ⟨by rintro ⟨i, hi, hwi, hRi⟩; rcases List.mem_cons.mp hi with rfl | hi'; rw [hwa] at hwi; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hwi; exact ⟨hwi, hRi⟩; exact absurd hwi (hno1 i hi'),
           by rintro ⟨rfl, hRa⟩; exact ⟨a, List.mem_cons_self, hwa, hRa⟩⟩
        cases hoa : ov a <;> cases b
        · simp only [stepOp, Bool.false_eq_true, ↓reduceIte, fillOne, hex_f, hex_t, hoa, true_and, false_and, false_or, not_false_eq_true, and_true, or_false]
          by_cases h2 : p ∈ u.2
          · have h2' : p ∈ (applyProps rest ov ω u).2 := hr2.mpr h2
            simp [h2, h2', hr1]
          · have h2' : p ∉ (applyProps rest ov ω u).2 := fun hc => h2 (hr2.mp hc)
            simp [h2, h2']
        · simp only [stepOp, Bool.false_eq_true, ↓reduceIte, fillOne, hex_f, hex_t, hoa, true_and, false_and, false_or, not_false_eq_true, and_true, or_false]
          by_cases h1 : p ∈ u.1
          · have h1' : p ∈ (applyProps rest ov ω u).1 := hr1.mpr h1
            simp [h1, h1', hr2]
          · have h1' : p ∉ (applyProps rest ov ω u).1 := fun hc => h1 (hr1.mp hc)
            simp [h1, h1']
        · simp only [stepOp, ↓reduceIte, overOne, hex_f, hex_t, hoa, true_and, false_and, false_or, not_false_eq_true, and_true, true_or, not_true_eq_false, and_false, mem_insert_self, notMem_erase]
          simp
        · simp only [stepOp, ↓reduceIte, overOne, hex_f, hex_t, hoa, true_and, false_and, false_or, not_false_eq_true, and_true, true_or, not_true_eq_false, and_false, mem_insert_self, notMem_erase]
          simp
      · have hne0 : ¬ ω a = some (p, false) := by rw [hwa]; simp [Ne.symm hpq]
        have hne1 : ¬ ω a = some (p, true) := by rw [hwa]; simp [Ne.symm hpq]
        have hf1 := hex_cons (fun i => ω i = some (p, false) ∧ (ov i = true ∨ p ∉ u.2)) (fun h => hne0 h.1)
        have hf2 := hex_cons (fun i => ω i = some (p, true) ∧ ov i = true) (fun h => hne1 h.1)
        have ht1 := hex_cons (fun i => ω i = some (p, true) ∧ (ov i = true ∨ p ∉ u.1)) (fun h => hne1 h.1)
        have ht2 := hex_cons (fun i => ω i = some (p, false) ∧ ov i = true) (fun h => hne0 h.1)
        cases hoa : ov a <;> cases b <;> simp only [stepOp, Bool.false_eq_true, ↓reduceIte, fillOne, overOne, hf1, hf2, ht1, ht2]
        · split_ifs <;> simp [hpq, ih1, ih2]
        · split_ifs <;> simp [hpq, ih1, ih2]
        · simp [hpq, ih1, ih2]
        · simp [hpq, ih1, ih2]

/-- Select the first successful regular window `1 ≤ i ≤ min m J`, or the mark `m` (resp. `term`). -/
noncomputable def selectedCmp (Y J : ℕ) (θ X D0 : ℝ) (Ystar : ℕ)
    (Q_X Q₀ : Finset ℕ) (a : ℕ → ℤ) (n q : ℕ) (ω : Fin J → PropState) : Cmp :=
  let m := markIdx θ X D0 J n q
  let F := ∏ p ∈ Nat.primesLE Y, p
  let okW := (Icc 1 (min m J)).filter (fun i => isRegular θ X D0 i n q ∧
    testF Y Q_X Q₀ a (n % F) (testPat Y J θ X D0 Ystar (.win i)
      (natPat (primesIoc (Y : ℝ) (zScale θ X D0 i)) n) ω (resPat (highSupp (wScale θ X D0 i) q) (a q))))
  if h : okW.Nonempty then .win (okW.min' h)
  else if m ≤ J then .mark m
  else .term

lemma selectedCmp_spec {α θ D0 : ℝ} {Y Ystar X n q : ℕ} {Q_X Q₀ : Finset ℕ} {a : ℕ → ℤ}
    (h : ScaleHyp α θ D0 Y Ystar X) (hqQ : q ∈ Q_X) (hqn : q ≤ n) (hnX : n ≤ X)
    (hn1 : 1 ≤ n) (hnQ0 : n ∉ fullCong Q₀ a) (hQ0Y : ∀ q₀ ∈ Q₀, q₀ ≤ Y ∧ Squarefree q₀)
    (hmod : (n : ℤ) ≡ a q [ZMOD (q : ℤ)])
    (ω : Fin (Jmax θ (X : ℝ) D0 Ystar) → PropState) :
    let J := Jmax θ (X : ℝ) D0 Ystar
    let m := markIdx θ (X : ℝ) D0 J n q
    let F := ∏ p ∈ Nat.primesLE Y, p
    let c := selectedCmp Y J θ (X : ℝ) D0 Ystar Q_X Q₀ a n q ω
    c.valid J ∧ c.stepOf J ≤ J ∧
    (match c with
      | .win i => 1 ≤ i ∧ i ≤ min m J ∧ isRegular θ (X : ℝ) D0 i n q
      | .mark m' => m' = m ∧ m' ≤ J
      | .term => m = J + 1) ∧
    testF Y Q_X Q₀ a (n % F) (testPat Y J θ (X : ℝ) D0 Ystar c
      (natPat (primesIoc (Y : ℝ) (c.zOf θ (X : ℝ) D0 Ystar)) n) ω
      (resPat (highSupp (c.wOf θ (X : ℝ) D0 Ystar) q) (a q))) ∧
    (∀ k ∈ Icc 1 (c.stepOf J), isRegular θ (X : ℝ) D0 k n q →
      ¬ testF Y Q_X Q₀ a (n % F) (testPat Y J θ (X : ℝ) D0 Ystar (.win k)
        (natPat (primesIoc (Y : ℝ) (zScale θ (X : ℝ) D0 k)) n) ω
        (resPat (highSupp (wScale θ (X : ℝ) D0 k) q) (a q)))) := by
  intro J m F c
  set okW := (Icc 1 (min m J)).filter (fun i => isRegular θ (X : ℝ) D0 i n q ∧
    testF Y Q_X Q₀ a (n % F) (testPat Y J θ (X : ℝ) D0 Ystar (.win i)
      (natPat (primesIoc (Y : ℝ) (zScale θ (X : ℝ) D0 i)) n) ω (resPat (highSupp (wScale θ (X : ℝ) D0 i) q) (a q))))
  have hms := markIdx_spec θ (X : ℝ) D0 J n q
  by_cases hne : okW.Nonempty
  · have hc : c = .win (okW.min' hne) := by simp only [c, selectedCmp, hne, ↓reduceDIte, okW, m, F]
    have hmem := mem_filter.mp (okW.min'_mem hne)
    have hI := mem_Icc.mp hmem.1
    rw [hc]
    refine ⟨⟨hI.1, hI.2.trans (min_le_right _ _)⟩, by simp [Cmp.stepOf]; have := hI.2.trans (min_le_right _ _); omega,
      ⟨hI.1, hI.2, hmem.2.1⟩, hmem.2.2, fun k hk hreg ht => ?_⟩
    have hle := okW.min'_le k (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hk).1, by simp [Cmp.stepOf] at hk; omega⟩, hreg, ht⟩)
    simp [Cmp.stepOf] at hk; omega
  · have hc' : c = if m ≤ J then .mark m else .term := dite_eq_right_iff.mpr fun hc => absurd hc hne
    by_cases hmJ : m ≤ J
    · have hc : c = .mark m := hc'.trans (ite_eq_left_iff.mpr fun h' => absurd hmJ h')
      rw [hc]
      refine ⟨hmJ, hmJ, ⟨rfl, hmJ⟩,
        testF_at_mark h hqQ hqn hnX hn1 hnQ0 hQ0Y hmod (.mark m) (Or.inl rfl) ω,
        fun k hk hreg ht => hne ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hk).1, by simp [Cmp.stepOf] at hk; omega⟩, hreg, ht⟩⟩⟩
    · have hc : c = .term := hc'.trans (ite_eq_right_iff.mpr fun h' => absurd h' hmJ)
      rw [hc]
      refine ⟨trivial, le_rfl, by omega,
        testF_at_mark h hqQ hqn hnX hn1 hnQ0 hQ0Y hmod .term (Or.inr rfl) ω,
        fun k hk hreg ht => hne ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hk).1, by simp [Cmp.stepOf] at hk; omega⟩, hreg, ht⟩⟩⟩

/-- Abstract `L²` Cauchy–Schwarz bound for a fixed valid comparison `c`:
combining `fiber_shift_high_domination`, `multi_gap_pushforward`, `multi_gap_rho_sq_le`,
and `sum_nuWeight_testF_le_periodic` gives `≤ exp 5 * √(tailHaar)`. -/
lemma comparison_model_L2_le {α θ D0 : ℝ} {Y Ystar X : ℕ} {Q_X Q₀ : Finset ℕ} {a : ℕ → ℤ}
    (h : ScaleHyp α θ D0 Y Ystar X)
    (hQsf : ∀ q ∈ Q_X, 1 ≤ q ∧ Squarefree q ∧ q ≤ X)
    (hQbin : ∀ q ∈ Q_X, ∀ p ∈ q.primeFactors, a q ≡ 0 [ZMOD (p : ℤ)] ∨ a q ≡ 1 [ZMOD (p : ℤ)])
    (hQ0 : ∀ q₀ ∈ Q₀, 1 ≤ q₀ ∧ Squarefree q₀ ∧ q₀ ≤ Y)
    (c : Cmp) (hc : c.valid (Jmax θ (X : ℝ) D0 Ystar))
    (col0 : Finset ℕ → Finset ℕ)
    (hcol : ∀ S ∈ (primesIoc (c.wOf θ (X : ℝ) D0 Ystar) (X : ℝ)).powerset, col0 S ⊆ S) :
    let J := Jmax θ (X : ℝ) D0 Ystar
    let Tfn := Ttop θ (X : ℝ) D0
    let w := c.wOf θ (X : ℝ) D0 Ystar
    let z := c.zOf θ (X : ℝ) D0 Ystar
    let F := ∏ p ∈ Nat.primesLE Y, p
    (F : ℝ)⁻¹ * ∑ rF ∈ range F,
      ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
        ∑ u_lo ∈ patSpace (primesIoc (Y : ℝ) z), nuWeight (primesIoc (Y : ℝ) z) u_lo *
          ∑ S_d ∈ (primesIoc w (X : ℝ)).powerset,
            (if testF Y Q_X Q₀ a rF (testPat Y J θ (X : ℝ) D0 Ystar c u_lo ω (col0 S_d, S_d \ col0 S_d))
             then piWeight (primesIoc w (X : ℝ)) S_d else 0) ≤
      Real.exp 5 * Real.sqrt (periodicDensityOf (∏ p ∈ Nat.primesLE X, p) (fullCong Q_X a \ fullCong Q₀ a)) := by
  intro J Tfn w z F
  have hD0_1 : 1 ≤ D0 := by linarith only [h.hD0_100]
  have hJs := Jmax_spec h.hθ h.hX1 hD0_1 h.hYs2 h.hYs_y0
  let Pall := primesIoc (Y : ℝ) (X : ℝ)
  let Plo := primesIoc (Y : ℝ) z
  let Pgap := primesIoc z w
  let Phi := primesIoc w (X : ℝ)
  have hPall_pr : ∀ p ∈ Pall, Nat.Prime p ∧ 3 ≤ p := fun p hp =>
    ⟨primesIoc_prime hp, by
      have hYp : Y < p := by exact_mod_cast (mem_primesIoc.mp hp).2.1
      have := h.hY; omega⟩
  have hT_disj : ∀ i j : Fin J, i ≠ j → Disjoint (Tfn (i.1 + 1)) (Tfn (j.1 + 1)) := fun i j hij =>
    (Igap_disjoint_ne h.hθ h.hX1 hD0_1 (by omega) (by omega) (by omega)).mono
      (Ttop_subset_Igap h.hθ h.hX1 hD0_1 (by omega)) (Ttop_subset_Igap h.hθ h.hX1 hD0_1 (by omega))
  have hT_sub : ∀ i : Fin J, Tfn (i.1 + 1) ⊆ Pall := fun i => by
    have hch := gap_chain h.hθ h.hX1 hD0_1 (show 1 ≤ i.1 + 1 by omega)
    exact primesIoc_mono ((by exact_mod_cast h.hYY : (Y : ℝ) ≤ Ystar).trans ((hJs.1 (i.1 + 1) (by omega)).trans (hch.1.trans hch.2.1)))
      ((yScale_antitone h.hθ h.hX1 hD0_1 (Nat.zero_le _)).trans h.y0_le_X)
  have hV_lo : ∀ i : Fin J, (1 : ℝ) / 4 ≤ ∑ p ∈ Tfn (i.1 + 1), ((p : ℝ) - 1)⁻¹ := fun i =>
    (Vgap_bounds h.hθ h.hX1 hD0_1 (by omega) (h.hYs24.trans (hJs.1 (i.1 + 1) (by omega)))).1
  have hV_pos : ∀ i : Fin J, 0 < ∑ p ∈ Tfn (i.1 + 1), ((p : ℝ) - 1)⁻¹ := fun i => by linarith only [hV_lo i]
  have hT2 : ∀ i : Fin J, ∀ p ∈ Tfn (i.1 + 1), 2 ≤ p := fun i p hp => (hPall_pr p (hT_sub i hp)).1.two_le
  have hYz : (Y : ℝ) ≤ z := by
    have hYYr : (Y : ℝ) ≤ (Ystar : ℝ) := by exact_mod_cast h.hYY
    cases c with
    | win i => exact hYYr.trans ((hJs.1 i hc.2).trans (gap_chain h.hθ h.hX1 hD0_1 hc.1).1)
    | mark m => exact hYYr.trans (hJs.1 m hc)
    | term => exact hYYr
  have hzw : z ≤ w := by
    cases c with
    | win i => have hch := gap_chain h.hθ h.hX1 hD0_1 hc.1; exact hch.2.1.trans hch.2.2
    | mark _ => exact le_rfl
    | term => exact le_rfl
  have hwX : w ≤ (X : ℝ) := by
    cases c with
    | win i => exact (yScale_antitone h.hθ h.hX1 hD0_1 (Nat.zero_le _)).trans h.y0_le_X
    | mark m => exact (yScale_antitone h.hθ h.hX1 hD0_1 (Nat.zero_le _)).trans h.y0_le_X
    | term => exact h.hYs_y0.trans h.y0_le_X
  have hPlo_pr : ∀ p ∈ Plo, Nat.Prime p ∧ 3 ≤ p := fun p hp => hPall_pr p (primesIoc_mono le_rfl (hzw.trans hwX) hp)
  have hPgap_pr : ∀ p ∈ Pgap, Nat.Prime p ∧ 3 ≤ p := fun p hp => hPall_pr p (primesIoc_mono hYz hwX hp)
  have hPhi_pr : ∀ p ∈ Phi, Nat.Prime p ∧ 3 ≤ p := fun p hp => hPall_pr p (primesIoc_mono (hYz.trans hzw) le_rfl hp)
  have hF_pos : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr (prod_primes_pos _ fun _ hp => (Nat.mem_primesLE.mp hp).2)
  let K : Finset (Fin J) := match c with
    | .win i => univ.filter (fun j : Fin J => i ≤ j.1 + 1)
    | .mark m => univ.filter (fun j : Fin J => m + 1 ≤ j.1 + 1)
    | .term => ∅
  let ov : Fin J → Bool := match c with
    | .win i => fun j => decide (j.1 + 1 = i)
    | .mark _ => fun _ => false
    | .term => fun _ => false
  have hdom_pat : ∀ ω ∈ omegaDom J Tfn, ∀ u_lo ∈ patSpace Plo, ∀ u_gap ∈ patSpace Pgap, ∀ u_hi ∈ patSpace Phi,
      patLe (testPat Y J θ (X : ℝ) D0 Ystar c u_lo ω u_hi)
        (applyProps K.toList ov ω (patUnion u_lo (patUnion u_gap u_hi))) := by
    intro ω hω u_lo hulo u_gap hugap u_hi huhi
    have hml := mem_patSpace.mp hulo
    have hmg := mem_patSpace.mp hugap
    have hmh := mem_patSpace.mp huhi
    have hω_mem := Fintype.mem_piFinset.mp hω
    have hmem := fun p => mem_applyProps_iff hT_disj hω_mem ov K.toList K.nodup_toList (patUnion u_lo (patUnion u_gap u_hi)) p
    have hdisj_lg : Disjoint Plo Pgap := primesIoc_disjoint le_rfl
    have hdisj_lh : Disjoint Plo Phi := primesIoc_disjoint hzw
    have hdisj_gh : Disjoint Pgap Phi := primesIoc_disjoint le_rfl
    have hov_K : ∀ j ∈ K, ov j = true → Tfn (j.1 + 1) ⊆ Pgap := by
      intro j _ hoj
      cases c with
      | win i =>
        have hji : j.1 + 1 = i := of_decide_eq_true hoj
        rw [hji]; exact Ttop_subset_Igap h.hθ h.hX1 hD0_1 hc.1
      | mark _ => simp [ov] at hoj
      | term => simp [ov] at hoj
    have hT_in_K_of_Plo : ∀ (j : Fin J) {p : ℕ}, p ∈ Tfn (j.1 + 1) → p ∈ Plo → j ∈ K := by
      intro j p hpT hpPlo
      have hpl := (mem_primesIoc.mp hpPlo).2.2
      have hpT_lo := (mem_primesIoc.mp (Ttop_subset_Igap h.hθ h.hX1 hD0_1 (by omega) hpT)).2.1
      cases c with
      | win i =>
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_contra hlt; push Not at hlt
        have h2 : wScale θ (X : ℝ) D0 i ≤ zScale θ (X : ℝ) D0 (j.1 + 1) := by
          have := (gap_chain h.hθ h.hX1 hD0_1 (show 1 ≤ j.1 + 1 by omega)).1
          exact (yScale_antitone h.hθ h.hX1 hD0_1 (show j.1 + 1 ≤ i - 1 by omega)).trans this
        dsimp only [z, w, Cmp.zOf, Cmp.wOf] at hpl hzw; linarith only [hpl, hpT_lo, h2, hzw]
      | mark m =>
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_contra hlt; push Not at hlt
        have h2 : yScale θ (X : ℝ) D0 m ≤ zScale θ (X : ℝ) D0 (j.1 + 1) :=
          (yScale_antitone h.hθ h.hX1 hD0_1 (show j.1 + 1 ≤ m by omega)).trans
            (gap_chain h.hθ h.hX1 hD0_1 (show 1 ≤ j.1 + 1 by omega)).1
        dsimp only [z, Cmp.zOf] at hpl
        linarith only [hpl, hpT_lo, h2]
      | term =>
        exfalso
        have h2 : (Ystar : ℝ) ≤ zScale θ (X : ℝ) D0 (j.1 + 1) :=
          (hJs.1 (j.1 + 1) (by omega)).trans (gap_chain h.hθ h.hX1 hD0_1 (show 1 ≤ j.1 + 1 by omega)).1
        dsimp only [z, Cmp.zOf] at hpl
        linarith only [hpl, hpT_lo, h2]
    have hno_ov_of_notin_gap : ∀ {p : ℕ} (b : Bool), p ∉ Pgap → ¬ ∃ j ∈ K.toList, ω j = some (p, b) ∧ ov j = true := by
      rintro p b hpg ⟨j, hj, hwj, hoj⟩
      exact hpg (hov_K j (Finset.mem_toList.mp hj) hoj (mem_propDom_some.mp (hwj ▸ hω_mem j)))
    constructor <;> intro p hp
    · rw [(hmem p).1]
      have hcase_lo : p ∈ (fillPat u_lo (propSet ω Plo)).1 →
          (∃ i ∈ K.toList, ω i = some (p, false) ∧ (ov i = true ∨ p ∉ (patUnion u_lo (patUnion u_gap u_hi)).2)) ∨
          (p ∈ (patUnion u_lo (patUnion u_gap u_hi)).1 ∧ ¬ ∃ i ∈ K.toList, ω i = some (p, true) ∧ ov i = true) := by
        intro hpl; rcases mem_union.mp hpl with h1 | h1
        · exact Or.inr ⟨mem_union_left _ h1, hno_ov_of_notin_gap true fun hc => Finset.disjoint_left.mp hdisj_lg (hml.1 h1) hc⟩
        · rcases mem_sdiff.mp h1 with ⟨hpP, hpU⟩
          rcases mem_filter.mp hpP with ⟨hpPlo, j, hwj⟩
          refine Or.inl ⟨j, Finset.mem_toList.mpr (hT_in_K_of_Plo j (mem_propDom_some.mp (hwj ▸ hω_mem j)) hpPlo), hwj, Or.inr fun hc => ?_⟩
          rcases mem_union.mp hc with h2 | h2
          · exact hpU (mem_union_right _ h2)
          · rcases mem_union.mp h2 with h3 | h3
            · exact Finset.disjoint_left.mp hdisj_lg hpPlo (hmg.2.1 h3)
            · exact Finset.disjoint_left.mp hdisj_lh hpPlo (hmh.2.1 h3)
      cases c with
      | win i =>
        rcases mem_union.mp hp with h1 | h1
        · exact hcase_lo h1
        · rcases mem_union.mp h1 with h2 | h2
          · have hci : 1 ≤ i ∧ i ≤ J := hc
            let j0 : Fin J := ⟨i - 1, by omega⟩
            have hwat : omegaAt ω i = ω j0 := by simp only [omegaAt, hci.1, hci.2, and_self, ↓reduceDIte, j0]
            rw [hwat] at h2
            cases hwj : ω j0 with
            | none => rw [hwj] at h2; simp [singlePropPat] at h2
            | some qb =>
              rcases qb with ⟨q, b⟩; rw [hwj] at h2
              cases b
              · simp only [singlePropPat, mem_singleton] at h2; subst h2
                exact Or.inl ⟨j0, Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, by dsimp [j0]; omega⟩),
                  hwj, Or.inl (by simp only [ov, j0, decide_eq_true_eq]; omega)⟩
              · simp [singlePropPat] at h2
          · exact Or.inr ⟨mem_union_right _ (mem_union_right _ h2),
              hno_ov_of_notin_gap true fun hc' => Finset.disjoint_left.mp hdisj_gh hc' (hmh.1 h2)⟩
      | mark m =>
        rcases mem_union.mp hp with h1 | h1
        · exact hcase_lo h1
        · exact Or.inr ⟨mem_union_right _ (mem_union_right _ h1),
            hno_ov_of_notin_gap true fun hc' => Finset.disjoint_left.mp hdisj_gh hc' (hmh.1 h1)⟩
      | term =>
        rcases mem_union.mp hp with h1 | h1
        · exact hcase_lo h1
        · exact Or.inr ⟨mem_union_right _ (mem_union_right _ h1),
            hno_ov_of_notin_gap true fun hc' => Finset.disjoint_left.mp hdisj_gh hc' (hmh.1 h1)⟩
    · rw [(hmem p).2]
      have hcase_lo : p ∈ (fillPat u_lo (propSet ω Plo)).2 →
          (∃ i ∈ K.toList, ω i = some (p, true) ∧ (ov i = true ∨ p ∉ (patUnion u_lo (patUnion u_gap u_hi)).1)) ∨
          (p ∈ (patUnion u_lo (patUnion u_gap u_hi)).2 ∧ ¬ ∃ i ∈ K.toList, ω i = some (p, false) ∧ ov i = true) := by
        intro hpl; rcases mem_union.mp hpl with h1 | h1
        · exact Or.inr ⟨mem_union_left _ h1, hno_ov_of_notin_gap false fun hc' => Finset.disjoint_left.mp hdisj_lg (hml.2.1 h1) hc'⟩
        · rcases mem_sdiff.mp h1 with ⟨hpP, hpU⟩
          rcases mem_filter.mp hpP with ⟨hpPlo, j, hwj⟩
          refine Or.inl ⟨j, Finset.mem_toList.mpr (hT_in_K_of_Plo j (mem_propDom_some.mp (hwj ▸ hω_mem j)) hpPlo), hwj, Or.inr fun hc' => ?_⟩
          rcases mem_union.mp hc' with h2 | h2
          · exact hpU (mem_union_left _ h2)
          · rcases mem_union.mp h2 with h3 | h3
            · exact Finset.disjoint_left.mp hdisj_lg hpPlo (hmg.1 h3)
            · exact Finset.disjoint_left.mp hdisj_lh hpPlo (hmh.1 h3)
      cases c with
      | win i =>
        rcases mem_union.mp hp with h1 | h1
        · exact hcase_lo h1
        · rcases mem_union.mp h1 with h2 | h2
          · have hci : 1 ≤ i ∧ i ≤ J := hc
            let j0 : Fin J := ⟨i - 1, by omega⟩
            have hwat : omegaAt ω i = ω j0 := by simp only [omegaAt, hci.1, hci.2, and_self, ↓reduceDIte, j0]
            rw [hwat] at h2
            cases hwj : ω j0 with
            | none => rw [hwj] at h2; simp [singlePropPat] at h2
            | some qb =>
              rcases qb with ⟨q, b⟩; rw [hwj] at h2
              cases b
              · simp [singlePropPat] at h2
              · simp only [singlePropPat, mem_singleton] at h2; subst h2
                exact Or.inl ⟨j0, Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, by dsimp [j0]; omega⟩),
                  hwj, Or.inl (by simp only [ov, j0, decide_eq_true_eq]; omega)⟩
          · exact Or.inr ⟨mem_union_right _ (mem_union_right _ h2),
              hno_ov_of_notin_gap false fun hc' => Finset.disjoint_left.mp hdisj_gh hc' (hmh.2.1 h2)⟩
      | mark m =>
        rcases mem_union.mp hp with h1 | h1
        · exact hcase_lo h1
        · exact Or.inr ⟨mem_union_right _ (mem_union_right _ h1),
            hno_ov_of_notin_gap false fun hc' => Finset.disjoint_left.mp hdisj_gh hc' (hmh.2.1 h1)⟩
      | term =>
        rcases mem_union.mp hp with h1 | h1
        · exact hcase_lo h1
        · exact Or.inr ⟨mem_union_right _ (mem_union_right _ h1),
            hno_ov_of_notin_gap false fun hc' => Finset.disjoint_left.mp hdisj_gh hc' (hmh.2.1 h1)⟩
  let R : Finset ℕ × Finset ℕ → ℝ := fun v => ∏ i ∈ K, rhoGap (i.1 + 1) (Tfn (i.1 + 1)) v
  have hstep_r : ∀ rF : ℕ,
      ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
        ∑ u_lo ∈ patSpace Plo, nuWeight Plo u_lo *
          ∑ S_d ∈ Phi.powerset,
            (if testF Y Q_X Q₀ a rF (testPat Y J θ (X : ℝ) D0 Ystar c u_lo ω (col0 S_d, S_d \ col0 S_d))
             then piWeight Phi S_d else 0) ≤
      ∑ v ∈ patSpace Pall, nuWeight Pall v * R v * (if testF Y Q_X Q₀ a rF v then 1 else 0) := by
    intro rF
    have h1 : ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
          ∑ u_lo ∈ patSpace Plo, nuWeight Plo u_lo *
            ∑ S_d ∈ Phi.powerset,
              (if testF Y Q_X Q₀ a rF (testPat Y J θ (X : ℝ) D0 Ystar c u_lo ω (col0 S_d, S_d \ col0 S_d))
               then piWeight Phi S_d else 0) ≤
        ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
          ∑ u_lo ∈ patSpace Plo, nuWeight Plo u_lo *
            ∑ u_gap ∈ patSpace Pgap, nuWeight Pgap u_gap *
              ∑ u_hi ∈ patSpace Phi, nuWeight Phi u_hi *
                (if testF Y Q_X Q₀ a rF (applyProps K.toList ov ω (patUnion u_lo (patUnion u_gap u_hi))) then 1 else 0) := by
      refine Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u_lo hulo =>
        mul_le_mul_of_nonneg_left ?_ (nuWeight_nonneg hPlo_pr hulo)) (omegaW_nonneg hT2 ω)
      have hfib := fiber_shift_high_domination hPhi_pr
        (fun u_hi => testF Y Q_X Q₀ a rF (testPat Y J θ (X : ℝ) D0 Ystar c u_lo ω u_hi))
        (fun _ _ huv ht => testF_mono (testPat_mono_hi huv) ht) col0 hcol
      refine hfib.trans ?_
      conv_lhs => rw [← one_mul (∑ u_hi ∈ patSpace Phi, _), ← sum_nuWeight Pgap, Finset.sum_mul]
      refine Finset.sum_le_sum fun u_gap hugap => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun u_hi huhi => ?_
      refine mul_le_mul_of_nonneg_left ?_ (nuWeight_nonneg hPgap_pr hugap)
      split_ifs with h1' h2' h2'
      · linarith only []
      · exact absurd (testF_mono (hdom_pat ω hω u_lo hulo u_gap hugap u_hi huhi) h1') h2'
      · exact mul_nonneg (nuWeight_nonneg hPhi_pr huhi) (by norm_num)
      · linarith only []
    have hsplit_u : ∀ ω : Fin J → PropState,
        ∑ u_lo ∈ patSpace Plo, nuWeight Plo u_lo *
          ∑ u_gap ∈ patSpace Pgap, nuWeight Pgap u_gap *
            ∑ u_hi ∈ patSpace Phi, nuWeight Phi u_hi *
              (if testF Y Q_X Q₀ a rF (applyProps K.toList ov ω (patUnion u_lo (patUnion u_gap u_hi))) then 1 else 0) =
        ∑ u ∈ patSpace Pall, nuWeight Pall u *
          (if testF Y Q_X Q₀ a rF (applyProps K.toList ov ω u) then 1 else 0) := by
      intro ω
      have hP1 : Pall = Plo ∪ (Pgap ∪ Phi) := by
        dsimp [Pall, Plo, Pgap, Phi]; rw [← primesIoc_union hzw hwX, ← primesIoc_union hYz (hzw.trans hwX)]
      have hd1 : Disjoint Plo (Pgap ∪ Phi) := by
        dsimp [Plo, Pgap, Phi]; rw [← primesIoc_union hzw hwX]; exact primesIoc_disjoint le_rfl
      have hd2 : Disjoint Pgap Phi := primesIoc_disjoint le_rfl
      conv_rhs => rw [hP1, sum_patSpace_disjoint_union hd1]
      refine Finset.sum_congr rfl fun u_lo hulo => ?_
      rw [Finset.mul_sum, sum_patSpace_disjoint_union hd2]
      refine Finset.sum_congr rfl fun u_gap hugap => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u_hi huhi => ?_
      have hgh : patUnion u_gap u_hi ∈ patSpace (Pgap ∪ Phi) := by
        have m1 := mem_patSpace.mp hugap; have m2 := mem_patSpace.mp huhi
        refine mem_patSpace.mpr ⟨union_subset_union m1.1 m2.1, union_subset_union m1.2.1 m2.2.1, ?_⟩
        exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨m1.2.2, hd2.mono m1.1 m2.2.1⟩,
          Finset.disjoint_union_right.mpr ⟨hd2.symm.mono m2.1 m1.2.1, m2.2.2⟩⟩
      rw [nuWeight_disjoint_union hd1 hulo hgh, nuWeight_disjoint_union hd2 hugap huhi]; ring
    refine h1.trans_eq ?_
    simp_rw [hsplit_u, Finset.mul_sum, ← mul_assoc]
    have hpf := multi_gap_pushforward (fun p hp => (hPall_pr p hp).1.two_le) hT_sub hT_disj hV_pos
      K.toList K.nodup_toList ov (fun v => if testF Y Q_X Q₀ a rF v then (1 : ℝ) else 0)
    rwa [Finset.toList_toFinset] at hpf
  have hsum_all := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := range F) fun rF _ => hstep_r rF) (inv_nonneg.mpr hF_pos.le)
  have hL : (F : ℝ)⁻¹ * ∑ rF ∈ range F, ∑ v ∈ patSpace Pall, nuWeight Pall v * R v * (if testF Y Q_X Q₀ a rF v then 1 else 0) ≤
      Real.sqrt ((Real.exp 10) * periodicDensityOf (∏ p ∈ Nat.primesLE X, p) (fullCong Q_X a \ fullCong Q₀ a)) := by
    let S := (range F) ×ˢ (patSpace Pall)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun x => Real.sqrt ((F : ℝ)⁻¹ * nuWeight Pall x.2) * R x.2)
      (fun x => Real.sqrt ((F : ℝ)⁻¹ * nuWeight Pall x.2) * (if testF Y Q_X Q₀ a x.1 x.2 then 1 else 0))
    have hwnn : ∀ x ∈ S, 0 ≤ (F : ℝ)⁻¹ * nuWeight Pall x.2 := fun x hx =>
      mul_nonneg (inv_nonneg.mpr hF_pos.le) (nuWeight_nonneg hPall_pr (mem_product.mp hx).2)
    have hlhs : ∑ x ∈ S, (Real.sqrt ((F : ℝ)⁻¹ * nuWeight Pall x.2) * R x.2) *
        (Real.sqrt ((F : ℝ)⁻¹ * nuWeight Pall x.2) * (if testF Y Q_X Q₀ a x.1 x.2 then 1 else 0)) =
        (F : ℝ)⁻¹ * ∑ rF ∈ range F, ∑ v ∈ patSpace Pall, nuWeight Pall v * R v * (if testF Y Q_X Q₀ a rF v then 1 else 0) := by
      rw [show S = (range F) ×ˢ (patSpace Pall) from rfl, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun rF hrF => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv => ?_
        have hsq := Real.mul_self_sqrt (hwnn (rF, v) (mem_product.mpr ⟨hrF, hv⟩))
        dsimp only at hsq ⊢
        calc Real.sqrt ((F : ℝ)⁻¹ * nuWeight Pall v) * R v *
              (Real.sqrt ((F : ℝ)⁻¹ * nuWeight Pall v) * (if testF Y Q_X Q₀ a rF v then 1 else 0))
            = (Real.sqrt ((F : ℝ)⁻¹ * nuWeight Pall v) * Real.sqrt ((F : ℝ)⁻¹ * nuWeight Pall v)) *
              (R v * (if testF Y Q_X Q₀ a rF v then 1 else 0)) := by ring
          _ = _ := by rw [hsq]; ring
    have hrhs1 : ∑ x ∈ S, (Real.sqrt ((F : ℝ)⁻¹ * nuWeight Pall x.2) * R x.2) ^ 2 ≤ Real.exp 10 := by
      have heq : ∑ x ∈ S, (Real.sqrt ((F : ℝ)⁻¹ * nuWeight Pall x.2) * R x.2) ^ 2 =
          ∑ v ∈ patSpace Pall, nuWeight Pall v * R v ^ 2 := by
        rw [show S = (range F) ×ˢ (patSpace Pall) from rfl, Finset.sum_product]
        have h1 : ∀ rF ∈ range F, ∑ v ∈ patSpace Pall, (Real.sqrt ((F : ℝ)⁻¹ * nuWeight Pall v) * R v) ^ 2 =
            (F : ℝ)⁻¹ * ∑ v ∈ patSpace Pall, nuWeight Pall v * R v ^ 2 := fun rF hrF => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv => ?_
          rw [mul_pow, Real.sq_sqrt (hwnn (rF, v) (mem_product.mpr ⟨hrF, hv⟩))]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hF_pos.ne', one_mul]
      rw [heq]; exact multi_gap_rho_sq_le hT_disj hV_lo K hPall_pr fun i _ => hT_sub i
    have hrhs2 : ∑ x ∈ S, (Real.sqrt ((F : ℝ)⁻¹ * nuWeight Pall x.2) * (if testF Y Q_X Q₀ a x.1 x.2 then 1 else 0)) ^ 2 ≤
        periodicDensityOf (∏ p ∈ Nat.primesLE X, p) (fullCong Q_X a \ fullCong Q₀ a) := by
      have heq : ∑ x ∈ S, (Real.sqrt ((F : ℝ)⁻¹ * nuWeight Pall x.2) * (if testF Y Q_X Q₀ a x.1 x.2 then 1 else 0)) ^ 2 =
          (∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * ∑ rF ∈ range F, ∑ v ∈ patSpace Pall,
            (if testF Y Q_X Q₀ a rF v then nuWeight Pall v else 0) := by
        have hFc : (F : ℝ) = ∏ p ∈ Nat.primesLE Y, (p : ℝ) := by dsimp [F]; push_cast; rfl
        rw [← hFc, show S = (range F) ×ˢ (patSpace Pall) from rfl, Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun rF hrF => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv => ?_
          rw [mul_pow, Real.sq_sqrt (hwnn (rF, v) (mem_product.mpr ⟨hrF, hv⟩))]
          split_ifs <;> ring
      rw [heq]
      exact sum_nuWeight_testF_le_periodic h.hY (h.hYY.trans (by exact_mod_cast h.hYs_y0.trans h.y0_le_X)) hQsf hQbin hQ0
    rw [hlhs] at hcs
    have hprod := mul_le_mul hrhs1 hrhs2 (Finset.sum_nonneg (s := S) fun x _ => sq_nonneg (Real.sqrt ((F : ℝ)⁻¹ * nuWeight Pall x.2) * (if testF Y Q_X Q₀ a x.1 x.2 then 1 else 0))) (Real.exp_pos 10).le
    exact Real.le_sqrt_of_sq_le (hcs.trans hprod)
  refine hsum_all.trans (hL.trans_eq ?_)
  rw [Real.sqrt_mul (Real.exp_pos 10).le, show (10 : ℝ) = 5 + 5 by norm_num, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos 5).le]

lemma cmp_zw_bounds {α θ D0 : ℝ} {Y Ystar X : ℕ} (h : ScaleHyp α θ D0 Y Ystar X)
    {c : Cmp} (hc : c.valid (Jmax θ (X : ℝ) D0 Ystar)) :
    (Ystar : ℝ) ≤ c.zOf θ (X : ℝ) D0 Ystar ∧
    c.zOf θ (X : ℝ) D0 Ystar ≤ c.wOf θ (X : ℝ) D0 Ystar ∧
    c.wOf θ (X : ℝ) D0 Ystar ≤ yScale θ (X : ℝ) D0 0 ∧
    c.wOf θ (X : ℝ) D0 Ystar ≤ yScale θ (X : ℝ) D0 (c.stepOf (Jmax θ (X : ℝ) D0 Ystar)) := by
  have hD0_1 : 1 ≤ D0 := by linarith only [h.hD0_100]
  have hJs := Jmax_spec h.hθ h.hX1 hD0_1 h.hYs2 h.hYs_y0
  cases c with
  | win i =>
    have hgc := gap_chain h.hθ h.hX1 hD0_1 hc.1
    exact ⟨(hJs.1 i hc.2).trans hgc.1, hgc.2.1.trans hgc.2.2,
      yScale_antitone h.hθ h.hX1 hD0_1 (Nat.zero_le _), le_rfl⟩
  | mark m =>
    exact ⟨hJs.1 m hc, le_rfl, yScale_antitone h.hθ h.hX1 hD0_1 (Nat.zero_le _), le_rfl⟩
  | term =>
    exact ⟨le_rfl, le_rfl, h.hYs_y0, hJs.1 _ le_rfl⟩

lemma resPat_eq_col0_pair {S : Finset ℕ} {aq r : ℤ}
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hbin : ∀ p ∈ S, aq ≡ 0 [ZMOD (p : ℤ)] ∨ aq ≡ 1 [ZMOD (p : ℤ)])
    (hmod : aq ≡ r [ZMOD ((∏ p ∈ S, p : ℕ) : ℤ)]) :
    resPat S aq = (S.filter (fun p : ℕ => r ≡ 0 [ZMOD (p : ℤ)]),
      S \ S.filter (fun p : ℕ => r ≡ 0 [ZMOD (p : ℤ)])) := by
  have hp_mod : ∀ p ∈ S, aq ≡ r [ZMOD (p : ℤ)] := fun p hp =>
    hmod.of_dvd (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun x => x) hp))
  refine Prod.ext (Finset.ext fun p => ?_) (Finset.ext fun p => ?_)
  · simp only [resPat, mem_filter]
    exact ⟨fun ⟨hp, h0⟩ => ⟨hp, (hp_mod p hp).symm.trans h0⟩,
      fun ⟨hp, h0⟩ => ⟨hp, (hp_mod p hp).trans h0⟩⟩
  · simp only [resPat, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hp, h1⟩
      refine ⟨hp, fun ⟨_, h0⟩ => ?_⟩
      have h01 : (0 : ℤ) ≡ 1 [ZMOD (p : ℤ)] := ((hp_mod p hp).trans h0).symm.trans h1
      have hd : (p : ℤ) ∣ 1 := by simpa using Int.modEq_iff_dvd.mp h01.symm
      have hp2 := (hS p hp).two_le
      have := Int.le_of_dvd (by norm_num) hd
      omega
    · rintro ⟨hp, hnot⟩
      refine ⟨hp, ?_⟩
      rcases hbin p hp with h0 | h1
      · exact absurd ⟨hp, (hp_mod p hp).symm.trans h0⟩ hnot
      · exact h1

/-- Arithmetic hit event for a fixed comparison `c` at proposal draw `ω` (on collision-free good `n`). -/
def cmpHitEvent (α θ D0 : ℝ) (Y Ystar X : ℕ) (Q_X Q₀ : Finset ℕ) (a : ℕ → ℤ)
    (c : Cmp) (ω : Fin (Jmax θ (X : ℝ) D0 Ystar) → PropState) (n : ℕ) : Prop :=
  let J := Jmax θ (X : ℝ) D0 Ystar
  isGoodN α θ D0 Y Ystar X n ∧ n ∉ fullCong Q₀ a ∧
  ¬ hasCollision ω (natPat (primesIoc (Y : ℝ) ((X : ℝ) ^ θ)) n) ∧
  ∃ q ∈ Q_X, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
    selectedCmp Y J θ (X : ℝ) D0 Ystar Q_X Q₀ a n q ω = c

/-- Combined Section 3 bound for a single valid non-terminal comparison `c`:
expected weighted mass of `cmpHitEvent` is `≤ C * cDom2 * (1 + M(s)) * exp 5 * √(tailHaar)`. -/
lemma sec3_bounded_comparison_bound {α θ D0 : ℝ} {C Y Ystar X : ℕ} {Q_X Q₀ : Finset ℕ} {a : ℕ → ℤ}
    (h : ScaleHyp α θ D0 Y Ystar X) (hC : 1 ≤ C)
    (hQsf : ∀ q ∈ Q_X, 1 ≤ q ∧ Squarefree q ∧ q ≤ X)
    (hQbin : ∀ q ∈ Q_X, ∀ p ∈ q.primeFactors, a q ≡ 0 [ZMOD (p : ℤ)] ∨ a q ≡ 1 [ZMOD (p : ℤ)])
    (hQbdd : HasBoundedHighTuples C (Q_X : Set ℕ) a)
    (hQ0 : ∀ q₀ ∈ Q₀, 1 ≤ q₀ ∧ Squarefree q₀ ∧ q₀ ≤ Y)
    (c : Cmp) (hc : c.valid (Jmax θ (X : ℝ) D0 Ystar)) (hc_nt : c ≠ .term) :
    let J := Jmax θ (X : ℝ) D0 Ystar
    let Tfn := Ttop θ (X : ℝ) D0
    let M := Mscale θ D0 (c.stepOf J)
    ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
      ((Real.log (X : ℝ))⁻¹ * ∑ n ∈ (Icc 1 X).filter (cmpHitEvent α θ D0 Y Ystar X Q_X Q₀ a c ω), (n : ℝ)⁻¹) ≤
      (C : ℝ) * cDom2 * (1 + M) * Real.exp 5 *
        Real.sqrt (periodicDensityOf (∏ p ∈ Nat.primesLE X, p) (fullCong Q_X a \ fullCong Q₀ a)) := by
  intro J Tfn M
  have hD0_1 : 1 ≤ D0 := by linarith only [h.hD0_100]
  have hJs := Jmax_spec h.hθ h.hX1 hD0_1 h.hYs2 h.hYs_y0
  let w := c.wOf θ (X : ℝ) D0 Ystar
  let z := c.zOf θ (X : ℝ) D0 Ystar
  let F := ∏ p ∈ Nat.primesLE Y, p
  let Plo := primesIoc (Y : ℝ) z
  let Phi := primesIoc w (X : ℝ)
  have hzw := cmp_zw_bounds h hc
  have hYz : (Y : ℝ) ≤ z := (by exact_mod_cast h.hYY : (Y : ℝ) ≤ Ystar).trans hzw.1
  have hwX : w ≤ (X : ℝ) := hzw.2.2.1.trans h.y0_le_X
  have hw2 : 2 ≤ w := (by exact_mod_cast h.hYs2 : (2 : ℝ) ≤ Ystar).trans (hzw.1.trans hzw.2.1)
  have hM0 : 0 ≤ M := by
    have h1 := five_D_sq_add_one_le_Mscale (θ := θ) hD0_1 (c.stepOf J)
    dsimp only [M]
    nlinarith only [h1, sq_nonneg (Dscale D0 (c.stepOf J + 1))]
  have hF_pos : 1 ≤ F := prod_primes_pos _ fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hF_cast : (F : ℝ) = ∏ p ∈ Nat.primesLE Y, (p : ℝ) := by dsimp [F]; push_cast; rfl
  obtain ⟨rfn, hrfn⟩ := exists_indexed_high_tuples hC hQbdd (Nat.floor w) (Nat.le_floor hw2)
  let col0 : Fin C → Finset ℕ → Finset ℕ := fun idx S => S.filter (fun p => rfn idx S ≡ 0 [ZMOD (p : ℤ)])
  have hω_bd : ∀ ω : Fin J → PropState,
      (Real.log (X : ℝ))⁻¹ * ∑ n ∈ (Icc 1 X).filter (cmpHitEvent α θ D0 Y Ystar X Q_X Q₀ a c ω), (n : ℝ)⁻¹ ≤
        cDom2 * (1 + M) * ∑ idx : Fin C, (F : ℝ)⁻¹ * ∑ rF ∈ range F,
          ∑ u_lo ∈ patSpace Plo, nuWeight Plo u_lo *
            ∑ S_d ∈ Phi.powerset,
              (if testF Y Q_X Q₀ a rF (testPat Y J θ (X : ℝ) D0 Ystar c u_lo ω (col0 idx S_d, S_d \ col0 idx S_d))
               then piWeight Phi S_d else 0) := by
    intro ω
    let E := (Icc 1 X).filter (cmpHitEvent α θ D0 Y Ystar X Q_X Q₀ a c ω)
    let box := fun (idx : Fin C) (rF : ℕ) (u_lo : Finset ℕ × Finset ℕ) (S_d : Finset ℕ) =>
      if testF Y Q_X Q₀ a rF (testPat Y J θ (X : ℝ) D0 Ystar c u_lo ω (col0 idx S_d, S_d \ col0 idx S_d)) then
        (Icc 1 X).filter (fun n : ℕ =>
          n % F = rF ∧ natPat Plo n = u_lo ∧
          (n : ℤ) ≡ rfn idx S_d [ZMOD ((∏ p ∈ S_d, p : ℕ) : ℤ)] ∧
          z ^ B1 * ((∏ p ∈ S_d, p : ℕ) : ℝ) ≤ (n : ℝ) ∧
          (n : ℝ) ≤ ((∏ p ∈ S_d, p : ℕ) : ℝ) * w ^ M ∧
          (F : ℝ) * (∏ p ∈ u_lo.1 ∪ u_lo.2, (p : ℝ)) *
            ((F : ℝ) * (∏ p ∈ u_lo.1 ∪ u_lo.2, (p : ℝ))) * ((∏ p ∈ S_d, p : ℕ) : ℝ) ≤ (n : ℝ))
      else ∅
    have hcov : E ⊆ univ.biUnion fun idx => (range F).biUnion fun rF =>
        (patSpace Plo).biUnion fun u_lo => Phi.powerset.biUnion fun S_d => box idx rF u_lo S_d := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hnI, hgood, hnQ0, _, q, hqQ, hqn, hmod, hsel⟩
      have hqsf' := hQsf q hqQ
      have hspec := selectedCmp_spec h hqQ hqn (mem_Icc.mp hnI).2 (mem_Icc.mp hnI).1 hnQ0
        (fun q₀ hq₀ => ⟨(hQ0 q₀ hq₀).2.2, (hQ0 q₀ hq₀).2.1⟩) hmod ω
      dsimp only at hspec
      rw [hsel] at hspec
      have hcb := comparison_bounds h hnI hgood hqsf'.1 hqsf'.2.1 hqn hmod (hQbin q hqQ) c hspec.2.2.1
      dsimp only at hcb
      obtain ⟨idx, hidx⟩ := hrfn q hqQ
      have hSd_sub : highSupp w q ⊆ Phi := highSupp_subset_primesIoc (by linarith only [hw2]) hqsf'.2.2
      have hSd_pr : ∀ p ∈ highSupp w q, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      have hSd_eq : highSupp w q = q.primeFactors.filter (fun p => Nat.floor w < p) := rfl
      have hmod_r : a q ≡ rfn idx (highSupp w q) [ZMOD ((∏ p ∈ highSupp w q, p : ℕ) : ℤ)] := hidx
      have hres : resPat (highSupp w q) (a q) = (col0 idx (highSupp w q), highSupp w q \ col0 idx (highSupp w q)) :=
        resPat_eq_col0_pair hSd_pr (fun p hp => hQbin q hqQ p (mem_filter.mp hp).1) hmod_r
      have htest : testF Y Q_X Q₀ a (n % F) (testPat Y J θ (X : ℝ) D0 Ystar c (natPat Plo n) ω
          (col0 idx (highSupp w q), highSupp w q \ col0 idx (highSupp w q))) := by
        rw [← hres]; exact hspec.2.2.2.1
      have hnr : (n : ℤ) ≡ rfn idx (highSupp w q) [ZMOD ((∏ p ∈ highSupp w q, p : ℕ) : ℤ)] :=
        (hmod.of_dvd (Int.natCast_dvd_natCast.mpr (highPart_dvd hqsf'.2.1))).trans hmod_r
      have hnt := hcb.2 hc_nt
      have hSu : (Sprod Plo n : ℝ) = ∏ p ∈ (natPat Plo n).1 ∪ (natPat Plo n).2, (p : ℝ) := by unfold Sprod; push_cast; rfl
      refine mem_biUnion.mpr ⟨idx, mem_univ _, mem_biUnion.mpr ⟨n % F, mem_range.mpr (Nat.mod_lt n hF_pos),
        mem_biUnion.mpr ⟨natPat Plo n, natPat_mem (fun _ hp => primesIoc_prime hp) n,
          mem_biUnion.mpr ⟨highSupp w q, mem_powerset.mpr hSd_sub, ?_⟩⟩⟩⟩
      simp only [box, htest, ↓reduceIte]
      exact mem_filter.mpr ⟨hnI, rfl, rfl, hnr, hnt.1, hcb.1, by rw [← hSu]; convert hnt.2 using 2; exact_mod_cast prod_highSupp_eq w q⟩
    have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ)⁻¹ := fun _ => by positivity
    have hsum_cov : ∑ n ∈ E, (n : ℝ)⁻¹ ≤
        ∑ idx : Fin C, ∑ rF ∈ range F, ∑ u_lo ∈ patSpace Plo, ∑ S_d ∈ Phi.powerset,
          ∑ n ∈ box idx rF u_lo S_d, (n : ℝ)⁻¹ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcov fun n _ _ => hnn n).trans
        ((sum_biUnion_le_of_nonneg hnn).trans (Finset.sum_le_sum fun _ _ =>
          (sum_biUnion_le_of_nonneg hnn).trans (Finset.sum_le_sum fun _ _ =>
            (sum_biUnion_le_of_nonneg hnn).trans (Finset.sum_le_sum fun _ _ =>
              sum_biUnion_le_of_nonneg hnn))))
    have hL_nn : 0 ≤ (Real.log (X : ℝ))⁻¹ := inv_nonneg.mpr (Real.log_pos h.hX1).le
    calc (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E, (n : ℝ)⁻¹
        ≤ ∑ idx : Fin C, ∑ rF ∈ range F, ∑ u_lo ∈ patSpace Plo, ∑ S_d ∈ Phi.powerset,
            (Real.log (X : ℝ))⁻¹ * ∑ n ∈ box idx rF u_lo S_d, (n : ℝ)⁻¹ := by
          refine (mul_le_mul_of_nonneg_left hsum_cov hL_nn).trans_eq ?_
          simp only [Finset.mul_sum]
      _ ≤ ∑ idx : Fin C, ∑ rF ∈ range F, ∑ u_lo ∈ patSpace Plo, ∑ S_d ∈ Phi.powerset,
            (if testF Y Q_X Q₀ a rF (testPat Y J θ (X : ℝ) D0 Ystar c u_lo ω (col0 idx S_d, S_d \ col0 idx S_d))
             then cDom2 * (1 + M) * piWeight Phi S_d * (F : ℝ)⁻¹ * nuWeight Plo u_lo else 0) := by
          refine Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun rF _ =>
            Finset.sum_le_sum fun u_lo hulo => Finset.sum_le_sum fun S_d hSd => ?_
          dsimp only [box]
          split_ifs
          · exact (joint_domination_fixed_res h.hY hYz hzw.2.1 hwX hM0 (mem_powerset.mp hSd) (rfn idx S_d) rF u_lo hulo).trans_eq (by rw [← hF_cast])
          · simp
      _ = _ := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun rF _ =>
            Finset.sum_congr rfl fun u_lo _ => Finset.sum_congr rfl fun S_d _ => by
              split_ifs <;> ring
  have hT2 : ∀ i : Fin J, ∀ p ∈ Tfn (i.1 + 1), 2 ≤ p := fun i p hp => (primesIoc_prime hp).two_le
  have hcoef_nn : 0 ≤ cDom2 * (1 + M) := mul_nonneg (by linarith only [cDom2_pos]) (by linarith only [hM0])
  calc _ ≤ ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω * (cDom2 * (1 + M) * ∑ idx : Fin C, (F : ℝ)⁻¹ * ∑ rF ∈ range F,
            ∑ u_lo ∈ patSpace Plo, nuWeight Plo u_lo * ∑ S_d ∈ Phi.powerset,
              (if testF Y Q_X Q₀ a rF (testPat Y J θ (X : ℝ) D0 Ystar c u_lo ω (col0 idx S_d, S_d \ col0 idx S_d))
               then piWeight Phi S_d else 0)) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hω_bd ω) (omegaW_nonneg hT2 ω)
    _ = cDom2 * (1 + M) * ∑ idx : Fin C, (F : ℝ)⁻¹ * ∑ rF ∈ range F,
          ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
            ∑ u_lo ∈ patSpace Plo, nuWeight Plo u_lo * ∑ S_d ∈ Phi.powerset,
              (if testF Y Q_X Q₀ a rF (testPat Y J θ (X : ℝ) D0 Ystar c u_lo ω (col0 idx S_d, S_d \ col0 idx S_d))
               then piWeight Phi S_d else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun rF _ => Finset.sum_congr rfl fun ω _ =>
          Finset.sum_congr rfl fun u_lo _ => Finset.sum_congr rfl fun S_d _ => by ring
    _ ≤ cDom2 * (1 + M) * ∑ _idx : Fin C,
          Real.exp 5 * Real.sqrt (periodicDensityOf (∏ p ∈ Nat.primesLE X, p) (fullCong Q_X a \ fullCong Q₀ a)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ =>
          comparison_model_L2_le h hQsf hQbin hQ0 c hc (col0 idx) fun _ _ => Finset.filter_subset _ _) hcoef_nn
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Erdos25Agxd3y.Sec3
