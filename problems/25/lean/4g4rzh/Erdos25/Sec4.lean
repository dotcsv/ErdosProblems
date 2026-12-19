/-
Copyright 2026 Formalization of Erdős Problem 25 (Section 4: Many Usable Blocks).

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

public import Erdos25.Arith
public import Erdos25.Smooth
public import Erdos25.Geo
public import Erdos25.Sec3
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Real.Basic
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
# Section 4: Many Usable Blocks Simultaneously

Formalizes `x_{>w}`-domination, the singleton-in-block lower bound `≥ κ`, exponential-moment
and Chernoff bounds under `geoWeight`, the regularity estimate `(5)` transferred to `ν_X`,
and the main simultaneous usability bound `(4)`.
-/

@[expose] public section

open scoped BigOperators ENNReal
open Erdos25Arith Erdos25Smooth Erdos25Geo Erdos25Sec3

namespace Erdos25Sec4

/-! ### 1. Constants and elementary series helpers -/

noncomputable def c1Sec4 : ℝ := kappaConst / 64

lemma c1Sec4_pos : 0 < c1Sec4 := by unfold c1Sec4; linarith [kappaConst_pos]

lemma c1Sec4_le_one : c1Sec4 ≤ 1 := by
  unfold c1Sec4 kappaConst
  have hlog : logR ≤ 200 := by rw [logR_eq]; linarith [log_two_le_one]
  have hR : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
  have h1 : logR / (98304 * (RConst : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  linarith

lemma DConst_le_RConst : DConst ≤ RConst := by
  unfold DConst RConst
  exact Nat.pow_le_pow_right uConst_pos (by norm_num)

lemma sum_inv_sq_Icc_le {a₀ B : ℕ} (ha₀ : 1 ≤ a₀) :
    ∑ a ∈ Finset.Icc a₀ B, ((a : ℝ) ^ 2)⁻¹ ≤ 2 / (a₀ : ℝ) := by
  by_cases hle : a₀ ≤ B
  · have hstrong : ∑ a ∈ Finset.Icc a₀ B, ((a : ℝ) ^ 2)⁻¹ ≤ 2 / (a₀ : ℝ) - 2 / ((B + 1 : ℕ) : ℝ) := by
      induction B, hle using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton]
        have ha_r : (1 : ℝ) ≤ a₀ := by exact_mod_cast ha₀
        push_cast
        have hdiff : 2 / (a₀ : ℝ) - 2 / ((a₀ : ℝ) + 1) = 2 / ((a₀ : ℝ) * ((a₀ : ℝ) + 1)) := by
          field_simp; ring
        rw [hdiff, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
        have hstep : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
            2 / ((m + 1 : ℕ) : ℝ) - 2 / ((m + 1 + 1 : ℕ) : ℝ) := by
          push_cast
          have hdiff : 2 / ((m : ℝ) + 1) - 2 / ((m : ℝ) + 1 + 1) =
              2 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by field_simp; ring
          rw [hdiff, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    have hpos : (0 : ℝ) ≤ 2 / ((B + 1 : ℕ) : ℝ) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]; positivity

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

lemma log_two_le_three_quarters : Real.log 2 ≤ 3 / 4 := by
  linarith [Real.log_two_lt_d9]

lemma kappa_bound_ratio :
    (4 : ℝ) * (C1Const : ℝ) / ((RConst : ℝ) * (DConst : ℝ)) ≤ kappaConst / 32 := by
  unfold C1Const kappaConst
  have hR_pos : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
  have hD_pos : (0 : ℝ) < DConst := by exact_mod_cast DConst_pos
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hu : (2 ^ 50 : ℝ) = (uConst : ℝ) := by unfold uConst; push_cast; norm_num
  have hD_ge : (10 ^ 12 : ℝ) ≤ (DConst : ℝ) := by
    have h1 : (2 ^ 50 : ℕ) ≥ 10 ^ 4 := by norm_num
    have h2 : (10 ^ 4) ^ 3 ≤ uConst ^ 3 := Nat.pow_le_pow_left h1 3
    have h3 : (10 ^ 12 : ℕ) ≤ DConst := le_trans (by norm_num) h2
    exact_mod_cast h3
  have hlog : (100 : ℝ) ≤ logR := logR_ge_100
  push_cast
  have hstep : 4 * (240 : ℝ) * (98304 * 32) ≤ logR * (DConst : ℝ) := by nlinarith
  nlinarith

lemma exp_tail_le_kappa_div :
    Real.exp 6 * Real.exp (-((DConst : ℝ) / 16)) ≤ kappaConst / 2048 := by
  rw [← Real.exp_add]
  unfold kappaConst
  have hR_pos : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
  have hlog : (100 : ℝ) ≤ logR := logR_ge_100
  rw [div_div, le_div_iff₀ (by positivity)]
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hD_ge : (250 : ℝ) * 16 ≤ (DConst : ℝ) := by
    have h1 : 16 ≤ uConst := by unfold uConst; norm_num
    have h2 : 16 ^ 3 ≤ uConst ^ 3 := Nat.pow_le_pow_left h1 3
    have h3 : 4000 ≤ DConst := le_trans (by norm_num) h2
    have h4 : (4000 : ℝ) ≤ DConst := by exact_mod_cast h3
    linarith
  have hexp_ge : (2 : ℝ) ^ 240 ≤ Real.exp ((DConst : ℝ) / 16 - 6) := by
    calc (2 : ℝ) ^ 240 ≤ (Real.exp 1) ^ 240 := pow_le_pow_left₀ (by norm_num) h2_le_e 240
      _ = Real.exp 240 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ Real.exp ((DConst : ℝ) / 16 - 6) := Real.exp_le_exp.mpr (by linarith)
  have hR_eq : (RConst : ℝ) = (2 : ℝ) ^ 200 := by unfold RConst uConst; push_cast; norm_num
  have hprod_le : 98304 * 2048 * (RConst : ℝ) ≤ (2 : ℝ) ^ 240 := by
    rw [hR_eq]
    have : (98304 * 2048 : ℝ) ≤ (2 : ℝ) ^ 40 := by norm_num
    calc 98304 * 2048 * (2 : ℝ) ^ 200 ≤ (2 : ℝ) ^ 40 * (2 : ℝ) ^ 200 := by linarith
      _ = (2 : ℝ) ^ 240 := by rw [← pow_add]
  have hinv : Real.exp (6 + -((DConst : ℝ) / 16)) * Real.exp ((DConst : ℝ) / 16 - 6) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have he_pos : 0 < Real.exp (6 + -((DConst : ℝ) / 16)) := Real.exp_pos _
  nlinarith

/-! ### 2. `x_{>w}` domination on `k ≤ j` -/

noncomputable def cHighConst : ℝ := 12288 * (4 * (RConst : ℝ) + 32024)

set_option maxHeartbeats 800000 in
theorem nuX_high_pointwise_le {X Y c k d : ℕ} {Q Q₀ : Finset ℕ} {τ : ℝ}
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 100)
    (hk1 : 1 ≤ k) (hkK : k ≤ KBlocks X Y τ)
    (hd : IsSmooth (highPrimes X τ k) d) :
    nuX X (fun n => inTail Q Q₀ c n ∧ k ≤ marker X Y τ (maxMatch Q c n) n ∧
        restrictSmooth (highPrimes X τ k) (maxMatch Q c n) = d) ≤
      ENNReal.ofReal cHighConst * geoWeight (highPrimes X τ k) d := by
  classical
  set w := yScale X τ k
  have hK1 : 1 ≤ KBlocks X Y τ := hk1.trans hkK
  have hw_ge2 : (2 : ℝ) ≤ w := yScale_ge_two_of_le_KBlocks hY (by omega) hτ0.le hK1 hkK
  have hw_le_X : w ≤ (X : ℝ) :=
    (yScale_anti (by omega) hτ0.le (Nat.zero_le _)).trans (yScale_zero_le (by omega) hτ0.le (by linarith))
  let W := ⌊w⌋₊
  have hW2 : 2 ≤ W := Nat.le_floor hw_ge2
  have hW_le_X : W ≤ X := Nat.floor_le_of_le hw_le_X
  have hlogw_lo : (1 : ℝ) / 2 ≤ Real.log w := half_le_log_two.trans (Real.log_le_log (by norm_num) hw_ge2)
  have hlogX_pos : (0 : ℝ) < Real.log (X : ℝ) :=
    lt_of_lt_of_le (by norm_num) (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hX)))
  have hlog2_lo := half_le_log_two
  have hlog2_hi := log_two_le_one
  have hR_pos : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd.1
  have hd_gt : ∀ p ∈ d.primeFactors, W < p := fun p hp => by
    have h1 := Finset.mem_sdiff.mp (hd.2 p hp)
    have hpr := (Nat.mem_primesLE.mp h1.1).2
    by_contra hle; push Not at hle
    exact h1.2 (Nat.mem_primesLE.mpr ⟨hle, hpr⟩)
  let r := (d - c % d) % d
  let c' := (r + c) / d
  -- Fact: any `n` in the event has `n % d = r`, `1 ≤ n / d`, `n / d ≤ X`,
  -- and `(n / d : ℝ) ≤ smoothPart W (n / d + c') * w ^ RConst`.
  have hprop : ∀ n : ℕ, 1 ≤ n → n ≤ X →
      inTail Q Q₀ c n → k ≤ marker X Y τ (maxMatch Q c n) n →
      restrictSmooth (highPrimes X τ k) (maxMatch Q c n) = d →
      n % d = r ∧ 1 ≤ n / d ∧ n / d ≤ X ∧
      ((n / d : ℕ) : ℝ) ≤ (smoothPart W (n / d + c') : ℝ) * w ^ RConst := by
    intro n _ hnX ht hkj hdeq
    set m := maxMatch Q c n
    have hsp := maxMatch_spec ht
    have hm_sm : IsSmooth (Nat.primesLE X) m := isSmooth_of_le hsp.1 (hsp.2.1.trans hnX)
    have hsubW : Nat.primesLE W ⊆ Nat.primesLE X := fun p hp =>
      Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hW_le_X, (Nat.mem_primesLE.mp hp).2⟩
    have hun : highPrimes X τ k ∪ Nat.primesLE W = Nat.primesLE X := Finset.sdiff_union_of_subset hsubW
    have hm_fac : d * smoothPart W m = m := by
      rw [← hdeq]
      change restrictSmooth (highPrimes X τ k) m * restrictSmooth (Nat.primesLE W) m = m
      have hdisjW : Disjoint (highPrimes X τ k) (Nat.primesLE W) := Finset.sdiff_disjoint
      rw [← restrictSmooth_union hdisjW, hun,
        restrictSmooth_eq_self (fun _ hp => (Nat.mem_primesLE.mp hp).2) hm_sm]
    have hd_dvd : d ∣ n + c := by
      have : d ∣ m := ⟨smoothPart W m, hm_fac.symm⟩
      exact this.trans hsp.2.2.1
    have hmod : n % d = r := by
      have hnr := Nat.mod_lt n hd.1
      have hcr := Nat.mod_lt c hd.1
      have hm0 : (n % d + c % d) % d = 0 := by
        rw [Nat.add_mod_mod, Nat.mod_add_mod]; exact Nat.mod_eq_zero_of_dvd hd_dvd
      dsimp only [r]
      by_cases hc0 : c % d = 0
      · rw [hc0, add_zero, Nat.mod_eq_of_lt hnr] at hm0; rw [hc0, Nat.sub_zero, Nat.mod_self, hm0]
      · rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨q, hq⟩
        have hq0 : q ≠ 0 := by intro h0; subst h0; omega
        have hq2 : q < 2 := by by_contra hge; push Not at hge; nlinarith
        have : q = 1 := by omega
        subst this; rw [mul_one] at hq
        rw [Nat.mod_eq_of_lt (by omega : d - c % d < d)]; omega
    have hrd_dvd : d ∣ r + c := by
      rw [show n + c = d * (n / d) + (r + c) by have := Nat.div_add_mod n d; omega] at hd_dvd
      exact (Nat.dvd_add_right (dvd_mul_right d _)).mp hd_dvd
    have hnc_eq : n + c = d * (n / d + c') := by
      have := Nat.div_add_mod n d
      have : d * c' = r + c := Nat.mul_div_cancel' hrd_dvd
      linarith
    have hs_dvd : smoothPart W m ∣ smoothPart W (n / d + c') := by
      have h1 : d * smoothPart W m ∣ d * (n / d + c') := by rw [hm_fac, ← hnc_eq]; exact hsp.2.2.1
      have h2 : smoothPart W m ∣ n / d + c' := (Nat.mul_dvd_mul_iff_left hd.1).mp h1
      have hhc_pos : 0 < n / d + c' := by
        by_contra h0; push Not at h0
        have h0' : n / d + c' = 0 := Nat.eq_zero_of_le_zero h0
        rw [h0', mul_zero] at hnc_eq; omega
      rw [← Nat.factorization_le_iff_dvd (smoothPart_pos W m).ne' (smoothPart_pos W _).ne']
      intro p
      rw [factorization_smoothPart, factorization_smoothPart]
      by_cases hp : p ∈ Nat.primesLE W
      · simp only [hp, ↓reduceIte]
        have := (Nat.factorization_le_iff_dvd (smoothPart_pos W m).ne' hhc_pos.ne').mpr h2 p
        simpa [factorization_smoothPart, hp] using this
      · simp [hp]
    have hs_le : smoothPart W m ≤ smoothPart W (n / d + c') := Nat.le_of_dvd (smoothPart_pos W _) hs_dvd
    have hd_le_m : d ≤ m := by rw [← hm_fac]; exact Nat.le_mul_of_pos_right d (smoothPart_pos W m)
    have hh1 : 1 ≤ n / d := Nat.div_pos (hd_le_m.trans hsp.2.1) hd.1
    have hmb := (marker_pos_bounds (by omega : 1 ≤ marker X Y τ m n)).1
    have hy_le : yScale X τ (marker X Y τ m n - 1) ≤ yScale X τ (k - 1) :=
      yScale_anti (by omega) hτ0.le (by omega)
    have hy_eq : yScale X τ (k - 1) = w ^ RConst := by
      have := yScale_eq_pow_R X τ (k - 1); rwa [show k - 1 + 1 = k by omega] at this
    have hn_le : (n : ℝ) ≤ (m : ℝ) * w ^ RConst := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hdh_le : (d : ℝ) * ((n / d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n d
    have hm_r : (m : ℝ) = (d : ℝ) * (smoothPart W m : ℝ) := by exact_mod_cast hm_fac.symm
    have hs_r : (smoothPart W m : ℝ) ≤ (smoothPart W (n / d + c') : ℝ) := by exact_mod_cast hs_le
    refine ⟨hmod, hh1, (Nat.div_le_self n d).trans hnX, ?_⟩
    have hwR_nn : 0 ≤ w ^ RConst := by positivity
    have hmul : (smoothPart W m : ℝ) * w ^ RConst ≤ (smoothPart W (n / d + c') : ℝ) * w ^ RConst :=
      mul_le_mul_of_nonneg_right hs_r hwR_nn
    have hmul2 : (d : ℝ) * ((n / d : ℕ) : ℝ) ≤ (d : ℝ) * ((smoothPart W (n / d + c') : ℝ) * w ^ RConst) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul2 hd_pos
  let a₀ : ℕ := Nat.floor ((2 * (RConst : ℝ) + 10) * Real.log w / Real.log 2) + 1
  have ha₀_pos : 1 ≤ a₀ := by omega
  have h2a₀_gt : w ^ (2 * RConst + 10) < ((2 ^ a₀ : ℕ) : ℝ) := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity)]
    have h1 : Real.log (w ^ (2 * RConst + 10)) = (2 * (RConst : ℝ) + 10) * Real.log w := by
      rw [Real.log_pow]; push_cast; ring
    have h2 : Real.log ((2 ^ a₀ : ℕ) : ℝ) = (a₀ : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have h3 : (2 * (RConst : ℝ) + 10) * Real.log w / Real.log 2 < (a₀ : ℝ) := by
      dsimp [a₀]; push_cast; exact Nat.lt_floor_add_one _
    rw [h1, h2]
    exact (div_lt_iff₀ (by linarith)).mp h3
  have ha₀_le : (a₀ : ℝ) ≤ (4 * (RConst : ℝ) + 22) * Real.log w := by
    dsimp [a₀]; push_cast
    have hfl : (⌊(2 * (RConst : ℝ) + 10) * Real.log w / Real.log 2⌋₊ : ℝ) ≤
        (2 * (RConst : ℝ) + 10) * Real.log w / Real.log 2 := Nat.floor_le (by positivity)
    have hdiv : (2 * (RConst : ℝ) + 10) * Real.log w / Real.log 2 ≤
        2 * (2 * (RConst : ℝ) + 10) * Real.log w := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ (2 * (RConst : ℝ) + 10) * Real.log w := by positivity
      nlinarith
    nlinarith
  have ha₀_ge_logw : Real.log w ≤ (a₀ : ℝ) := by
    have h3 : (2 * (RConst : ℝ) + 10) * Real.log w / Real.log 2 < (a₀ : ℝ) := by
      dsimp [a₀]; push_cast; exact Nat.lt_floor_add_one _
    have hdiv : (2 * (RConst : ℝ) + 10) * Real.log w ≤
        (2 * (RConst : ℝ) + 10) * Real.log w / Real.log 2 :=
      (le_div_iff₀ (by linarith)).mpr (by
        have : 0 ≤ (2 * (RConst : ℝ) + 10) * Real.log w := by positivity
        nlinarith)
    nlinarith
  -- Split `n` into `n / d < 2^a₀` (capped by `X`) and dyadic `a ∈ Icc a₀ (Nat.log 2 X)`
  have hsplit : nuX X (fun n => inTail Q Q₀ c n ∧ k ≤ marker X Y τ (maxMatch Q c n) n ∧
        restrictSmooth (highPrimes X τ k) (maxMatch Q c n) = d) ≤
      nuX X (fun n => ∃ h ∈ Finset.Icc 1 (min X (2 ^ a₀)), n = d * h + r) +
      nuX X (fun n => ∃ a ∈ Finset.Icc a₀ (Nat.log 2 X),
        n % d = r ∧ 2 ^ a ≤ n / d ∧ n / d < 2 ^ (a + 1) ∧ 2 ^ a ≤ (smoothPart W (n / d + c')) ^ 2) := by
    refine (nuX_mono fun n hn1 hnX ⟨ht, hkj, hdeq⟩ => ?_).trans (nuX_or_le _ _)
    rcases hprop n hn1 hnX ht hkj hdeq with ⟨hmod, hh1, hhX, hhb⟩
    by_cases hsm : n / d < 2 ^ a₀
    · refine Or.inl ⟨n / d, Finset.mem_Icc.mpr ⟨hh1, le_min hhX hsm.le⟩, ?_⟩
      rw [← hmod, Nat.div_add_mod]
    · push Not at hsm
      let a := Nat.log 2 (n / d)
      have ha_lo : 2 ^ a ≤ n / d := Nat.pow_log_le_self 2 (by omega)
      have ha_hi : n / d < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have ha_ge : a₀ ≤ a := by
        have hlt : 2 ^ a₀ < 2 ^ (a + 1) := hsm.trans_lt ha_hi
        exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt)
      have ha_le : a ≤ Nat.log 2 X := Nat.log_mono_right hhX
      refine Or.inr ⟨a, Finset.mem_Icc.mpr ⟨ha_ge, ha_le⟩, hmod, ha_lo, ha_hi, ?_⟩
      -- Show `2^a ≤ (smoothPart W (n / d + c'))^2`
      set s := smoothPart W (n / d + c')
      have hH_gt : w ^ (2 * RConst + 10) < ((2 ^ a : ℕ) : ℝ) :=
        lt_of_lt_of_le h2a₀_gt (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) ha_ge)
      have hH_le_h : ((2 ^ a : ℕ) : ℝ) ≤ ((n / d : ℕ) : ℝ) := by exact_mod_cast ha_lo
      have hs_sq_ge : ((2 ^ a : ℕ) : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 * (w ^ RConst) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (hH_le_h.trans hhb) 2
      have hwR_sq : (w ^ RConst) ^ 2 ≤ ((2 ^ a : ℕ) : ℝ) := by
        have hw10 : (1 : ℝ) ≤ w ^ 10 := one_le_pow₀ (by linarith)
        have heq : (w ^ RConst) ^ 2 * w ^ 10 = w ^ (2 * RConst + 10) := by
          rw [← pow_mul, ← pow_add, show RConst * 2 = 2 * RConst by ring]
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ w) (2 * RConst)]
      have hH_pos : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := by positivity
      have hres : ((2 ^ a : ℕ) : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith [sq_nonneg (s : ℝ)]
      exact_mod_cast hres
  -- Bound small `h` part
  have hsmall : nuX X (fun n => ∃ h ∈ Finset.Icc 1 (min X (2 ^ a₀)), n = d * h + r) ≤
      ENNReal.ofReal ((4 * (RConst : ℝ) + 24) * Real.log w / ((d : ℝ) * Real.log (X : ℝ))) := by
    refine (nuX_exists_le _ _).trans ?_
    calc _ ≤ ∑ h ∈ Finset.Icc 1 (min X (2 ^ a₀)),
            ENNReal.ofReal ((d : ℝ) * (h : ℝ) * Real.log (X : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hh1 := (Finset.mem_Icc.mp hh).1
          have hstep := nuX_le_card_mul (X := X) (E := fun n => n = d * h + r)
            (w := ENNReal.ofReal ((d : ℝ) * (h : ℝ) * Real.log (X : ℝ))⁻¹) fun n _ _ hne => by
              subst hne; refine ENNReal.ofReal_le_ofReal ?_
              have : (d : ℝ) * (h : ℝ) ≤ ((d * h + r : ℕ) : ℝ) := by push_cast; linarith
              have hh_pos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
              exact inv_anti₀ (by positivity) (by nlinarith)
          have hcard : ((Finset.Icc 1 X).filter (fun n => n = d * h + r)).card ≤ 1 := by
            calc _ ≤ ({d * h + r} : Finset ℕ).card := Finset.card_le_card fun n hn => by
                  simp [(Finset.mem_filter.mp hn).2]
              _ = 1 := Finset.card_singleton _
          exact hstep.trans (by
            calc _ ≤ (1 : ℝ≥0∞) * _ := mul_le_mul_left (by exact_mod_cast hcard) _
              _ = _ := one_mul _)
      _ = ENNReal.ofReal (∑ h ∈ Finset.Icc 1 (min X (2 ^ a₀)), ((d : ℝ) * (h : ℝ) * Real.log (X : ℝ))⁻¹) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hrew : (∑ h ∈ Finset.Icc 1 (min X (2 ^ a₀)), ((d : ℝ) * (h : ℝ) * Real.log (X : ℝ))⁻¹) =
              (∑ h ∈ Finset.Icc 1 (min X (2 ^ a₀)), (h : ℝ)⁻¹) / ((d : ℝ) * Real.log (X : ℝ)) := by
            rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hrew]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hmin1 : 1 ≤ min X (2 ^ a₀) := le_min (by omega) (pow_pos (by norm_num : 0 < 2) a₀)
          have hs := sum_inv_Icc_one_le (min X (2 ^ a₀)) hmin1
          have hlog_min : Real.log ((min X (2 ^ a₀) : ℕ) : ℝ) ≤ (a₀ : ℝ) := by
            have h1 : ((min X (2 ^ a₀) : ℕ) : ℝ) ≤ ((2 ^ a₀ : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
            have h2 := Real.log_le_log (by exact_mod_cast hmin1) h1
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
            nlinarith
          nlinarith
  -- Bound large `h` part
  have hlarge : nuX X (fun n => ∃ a ∈ Finset.Icc a₀ (Nat.log 2 X),
        n % d = r ∧ 2 ^ a ≤ n / d ∧ n / d < 2 ^ (a + 1) ∧ 2 ^ a ≤ (smoothPart W (n / d + c')) ^ 2) ≤
      ENNReal.ofReal (32000 * Real.log w / ((d : ℝ) * Real.log (X : ℝ))) := by
    refine (nuX_exists_le _ _).trans ?_
    calc _ ≤ ∑ a ∈ Finset.Icc a₀ (Nat.log 2 X),
            ENNReal.ofReal (16000 * (Real.log w) ^ 2 / ((d : ℝ) * Real.log (X : ℝ)) * ((a : ℝ) ^ 2)⁻¹) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha_ge : a₀ ≤ a := (Finset.mem_Icc.mp ha).1
          let H := 2 ^ a
          have hH_pos : 0 < H := pow_pos (by norm_num) a
          have hH_r : (0 : ℝ) < H := by exact_mod_cast hH_pos
          have h2H_eq : 2 ^ (a + 1) = 2 * H := by dsimp [H]; rw [pow_succ]; ring
          have hW10 : W ^ 10 ≤ 2 * H := by
            have h1 : (W : ℝ) ≤ w := Nat.floor_le (by linarith)
            have h2 : (W : ℝ) ^ 10 ≤ w ^ 10 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 10
            have h3 : w ^ 10 ≤ w ^ (2 * RConst + 10) := pow_le_pow_right₀ (by linarith) (by omega)
            have h4 : w ^ (2 * RConst + 10) < (H : ℝ) :=
              lt_of_lt_of_le h2a₀_gt (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) ha_ge)
            have h5 : (W : ℝ) ^ 10 < ((2 * H : ℕ) : ℝ) := by push_cast; linarith
            have : W ^ 10 < 2 * H := by exact_mod_cast h5
            omega
          set S₂ := (Finset.Ico H (2 * H)).filter (fun h => H ≤ (smoothPart W (h + c')) ^ 2)
          have hcard_le : ((Finset.Icc 1 X).filter (fun n => n % d = r ∧ 2 ^ a ≤ n / d ∧
              n / d < 2 ^ (a + 1) ∧ 2 ^ a ≤ (smoothPart W (n / d + c')) ^ 2)).card ≤ S₂.card := by
            refine Finset.card_le_card_of_injOn (fun n => n / d) ?_ ?_
            · intro n hn
              rcases Finset.mem_filter.mp hn with ⟨_, _, h1, h2, h3⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2H_eq ▸ h2⟩, h3⟩
            · intro n₁ h₁ n₂ h₂ heq
              have r1 := (Finset.mem_filter.mp h₁).2.1
              have r2 := (Finset.mem_filter.mp h₂).2.1
              have d1 := Nat.div_add_mod n₁ d
              have d2 := Nat.div_add_mod n₂ d
              dsimp at heq; rw [heq] at d1; omega
          have hstep := nuX_le_card_mul (X := X) (E := fun n => n % d = r ∧ 2 ^ a ≤ n / d ∧
              n / d < 2 ^ (a + 1) ∧ 2 ^ a ≤ (smoothPart W (n / d + c')) ^ 2)
            (w := ENNReal.ofReal ((d : ℝ) * (H : ℝ) * Real.log (X : ℝ))⁻¹) fun n _ _ h => by
              refine ENNReal.ofReal_le_ofReal ?_
              have hdn : d * H ≤ n := (Nat.mul_le_mul_left d h.2.1).trans (Nat.mul_div_le n d)
              have hdn_r : (d : ℝ) * (H : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
              exact inv_anti₀ (by positivity) (by nlinarith)
          refine hstep.trans ((mul_le_mul_left (Nat.cast_le.mpr hcard_le) _).trans ?_)
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have htl := smooth_part_tail H W c' hW2 hW10
          have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
          have hlogH : (a : ℝ) / 2 ≤ Real.log (H : ℝ) := by
            have : Real.log (H : ℝ) = (a : ℝ) * Real.log 2 := by
              dsimp [H]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
            rw [this]; nlinarith
          have hlogW_le : Real.log (W : ℝ) ≤ Real.log w :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < W)) (Nat.floor_le (by linarith))
          have hlogW_nn : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W))
          have hsq_le : (Real.log (W : ℝ) / Real.log (H : ℝ)) ^ 2 ≤ 4 * (Real.log w) ^ 2 * ((a : ℝ) ^ 2)⁻¹ := by
            have hq : Real.log (W : ℝ) / Real.log (H : ℝ) ≤ 2 * Real.log w / (a : ℝ) := by
              rw [div_le_div_iff₀ (by linarith) ha_pos]; nlinarith
            have hq2 := pow_le_pow_left₀ (by positivity) hq 2
            calc (Real.log (W : ℝ) / Real.log (H : ℝ)) ^ 2 ≤ (2 * Real.log w / (a : ℝ)) ^ 2 := hq2
              _ = 4 * (Real.log w) ^ 2 * ((a : ℝ) ^ 2)⁻¹ := by ring
          calc (S₂.card : ℝ) * ((d : ℝ) * (H : ℝ) * Real.log (X : ℝ))⁻¹
              ≤ (4000 * (H : ℝ) * (Real.log (W : ℝ) / Real.log (H : ℝ)) ^ 2) *
                  ((d : ℝ) * (H : ℝ) * Real.log (X : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right htl (by positivity)
            _ = 4000 * (Real.log (W : ℝ) / Real.log (H : ℝ)) ^ 2 / ((d : ℝ) * Real.log (X : ℝ)) := by field_simp
            _ ≤ 4000 * (4 * (Real.log w) ^ 2 * ((a : ℝ) ^ 2)⁻¹) / ((d : ℝ) * Real.log (X : ℝ)) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ = _ := by ring
      _ = ENNReal.ofReal (∑ a ∈ Finset.Icc a₀ (Nat.log 2 X),
            16000 * (Real.log w) ^ 2 / ((d : ℝ) * Real.log (X : ℝ)) * ((a : ℝ) ^ 2)⁻¹) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          have hs := sum_inv_sq_Icc_le (B := Nat.log 2 X) ha₀_pos
          have ha₀_inv : 2 / (a₀ : ℝ) ≤ 2 / Real.log w :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith) ha₀_ge_logw
          have hcoeff : 0 ≤ 16000 * (Real.log w) ^ 2 / ((d : ℝ) * Real.log (X : ℝ)) := by positivity
          calc _ ≤ (16000 * (Real.log w) ^ 2 / ((d : ℝ) * Real.log (X : ℝ))) * (2 / Real.log w) :=
                mul_le_mul_of_nonneg_left (hs.trans ha₀_inv) hcoeff
            _ = _ := by field_simp; ring
  -- Combine small + large and compare with `geoWeight (highPrimes X τ k) d`
  refine hsplit.trans ((add_le_add hsmall hlarge).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [geoWeight_eq_inv_mul_prod (fun _ hp => highPrimes_prime hp) hd, highPrimes,
    prod_one_sub_inv_sdiff hW_le_X]
  rw [← ENNReal.ofReal_mul (by unfold cHighConst; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hepw := eulerProd_floor_bounds hw_ge2
  have hepX := eulerProd_floor_bounds (y := (X : ℝ)) (by exact_mod_cast hX)
  rw [Nat.floor_natCast] at hepX
  have hepX_pos := eulerProd_pos X
  have hsum_eq : (4 * (RConst : ℝ) + 24) * Real.log w / ((d : ℝ) * Real.log (X : ℝ)) +
      32000 * Real.log w / ((d : ℝ) * Real.log (X : ℝ)) =
      (4 * (RConst : ℝ) + 32024) * Real.log w / ((d : ℝ) * Real.log (X : ℝ)) := by ring
  rw [hsum_eq, cHighConst]
  have hrhs_eq : 12288 * (4 * (RConst : ℝ) + 32024) * ((d : ℝ)⁻¹ * (eulerProd W / eulerProd X)) =
      (4 * (RConst : ℝ) + 32024) * (12288 * eulerProd W) / ((d : ℝ) * eulerProd X) := by field_simp
  change (4 * (RConst : ℝ) + 32024) * Real.log w / ((d : ℝ) * Real.log (X : ℝ)) ≤
      12288 * (4 * (RConst : ℝ) + 32024) * ((d : ℝ)⁻¹ * (eulerProd W / eulerProd X))
  rw [hrhs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hmid : Real.log w * eulerProd X ≤ 12288 * eulerProd W * Real.log (X : ℝ) := by
    calc Real.log w * eulerProd X ≤ Real.log w * (12288 * Real.log (X : ℝ)) := by nlinarith
      _ = 12288 * Real.log w * Real.log (X : ℝ) := by ring
      _ ≤ 12288 * eulerProd W * Real.log (X : ℝ) := by nlinarith [hepw.1]
  have hfac : 0 ≤ (4 * (RConst : ℝ) + 32024) * (d : ℝ) := by positivity
  nlinarith

theorem nuX_high_event_le {X Y c k : ℕ} {Q Q₀ : Finset ℕ} {τ : ℝ}
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 100)
    (hk1 : 1 ≤ k) (hkK : k ≤ KBlocks X Y τ)
    (E : ℕ → Prop) [DecidablePred E] :
    nuX X (fun n => inTail Q Q₀ c n ∧ k ≤ marker X Y τ (maxMatch Q c n) n ∧
        E (restrictSmooth (highPrimes X τ k) (maxMatch Q c n))) ≤
      ENNReal.ofReal cHighConst *
        ∑' d : ℕ, if E d then geoWeight (highPrimes X τ k) d else 0 := by
  classical
  set Dset := (Finset.Icc 1 X).filter (fun d => IsSmooth (highPrimes X τ k) d ∧ E d)
  have hcov : nuX X (fun n => inTail Q Q₀ c n ∧ k ≤ marker X Y τ (maxMatch Q c n) n ∧
      E (restrictSmooth (highPrimes X τ k) (maxMatch Q c n))) ≤
      ∑ d ∈ Dset, nuX X (fun n => inTail Q Q₀ c n ∧ k ≤ marker X Y τ (maxMatch Q c n) n ∧
        restrictSmooth (highPrimes X τ k) (maxMatch Q c n) = d) := by
    refine (nuX_mono fun n _ hnX ⟨ht, hkj, hed⟩ => ?_).trans (nuX_exists_le _ _)
    have hsp := maxMatch_spec ht
    let d := restrictSmooth (highPrimes X τ k) (maxMatch Q c n)
    have hsm : IsSmooth (highPrimes X τ k) d := restrictSmooth_isSmooth (fun _ hp => highPrimes_prime hp) _
    have hd_le : d ≤ X :=
      (Nat.le_of_dvd hsp.1 (restrictSmooth_dvd (fun _ hp => highPrimes_prime hp) _)).trans (hsp.2.1.trans hnX)
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsm.1, hd_le⟩, hsm, hed⟩, ht, hkj, rfl⟩
  refine hcov.trans ?_
  calc _ ≤ ∑ d ∈ Dset, ENNReal.ofReal cHighConst * geoWeight (highPrimes X τ k) d :=
        Finset.sum_le_sum fun d hd => nuX_high_pointwise_le hX hY hτ0 hτ1 hk1 hkK (Finset.mem_filter.mp hd).2.1
    _ = ENNReal.ofReal cHighConst * ∑ d ∈ Dset, geoWeight (highPrimes X τ k) d := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        calc ∑ d ∈ Dset, geoWeight (highPrimes X τ k) d
            = ∑ d ∈ Dset, if E d then geoWeight (highPrimes X τ k) d else 0 :=
              Finset.sum_congr rfl fun d hd => by simp [(Finset.mem_filter.mp hd).2.2]
          _ ≤ _ := sum_le_tsum Dset

/-! ### 3. Singletons in blocks and lower-tail Chernoff -/

/-- `m` has a single prime factor (counted with multiplicity) in `blockPrimes X τ i`. -/
def isSingleton (X : ℕ) (τ : ℝ) (i m : ℕ) : Prop :=
  ∃ p ∈ blockPrimes X τ i, restrictSmooth (blockPrimes X τ i) m = p

/-- `m` has a single prime factor in `blockPrimes X τ i`, and that prime exceeds `y_i^D`. -/
def isHighSingleton (X : ℕ) (τ : ℝ) (i m : ℕ) : Prop :=
  ∃ p ∈ blockPrimes X τ i, (yScale X τ i) ^ DConst < (p : ℝ) ∧ restrictSmooth (blockPrimes X τ i) m = p

lemma isHighSingleton_imp_isSingleton {X i m : ℕ} {τ : ℝ}
    (h : isHighSingleton X τ i m) : isSingleton X τ i m :=
  let ⟨p, hp, _, heq⟩ := h; ⟨p, hp, heq⟩

lemma highSingleton_prob_ge {X Y i : ℕ} {τ : ℝ}
    (hX : 1 ≤ X) (hY : 2 ≤ Y) (hτ0 : 0 ≤ τ)
    (hi1 : 1 ≤ i) (hiK : i ≤ KBlocks X Y τ) :
    ENNReal.ofReal kappaConst ≤
      ∑' a : ℕ, open Classical in if isHighSingleton X τ i a then geoWeight (blockPrimes X τ i) a else 0 := by
  classical
  set y := yScale X τ (i - 1)
  set z := yScale X τ i
  have hK1 : 1 ≤ KBlocks X Y τ := hi1.trans hiK
  have hz_ge2 : (2 : ℝ) ≤ z := yScale_ge_two_of_le_KBlocks hY hX hτ0 hK1 hiK
  have hy_eq : y = z ^ RConst := by
    have := yScale_eq_pow_R X τ (i - 1); rwa [show i - 1 + 1 = i by omega] at this
  have hlogz_lo : (1 : ℝ) / 2 ≤ Real.log z := half_le_log_two.trans (Real.log_le_log (by norm_num) hz_ge2)
  have hlogy_eq : Real.log y = (RConst : ℝ) * Real.log z := by rw [hy_eq, Real.log_pow]
  have hzD_ge_z : z ≤ z ^ DConst := le_self_pow₀ (by linarith) DConst_pos.ne'
  have hzD_ge2 : (2 : ℝ) ≤ z ^ DConst := hz_ge2.trans hzD_ge_z
  have hzD_le_y : z ^ DConst ≤ y := by rw [hy_eq]; exact pow_le_pow_right₀ (by linarith) DConst_le_RConst
  have hy_ge2 : (2 : ℝ) ≤ y := hzD_ge2.trans hzD_le_y
  let S := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊z ^ DConst⌋₊
  have hS_sub : S ⊆ blockPrimes X τ i := fun p hp => by
    have h1 := Finset.mem_sdiff.mp hp
    have hle : ⌊z⌋₊ ≤ ⌊z ^ DConst⌋₊ := Nat.floor_mono hzD_ge_z
    exact Finset.mem_sdiff.mpr ⟨h1.1, fun hz => h1.2 (Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hz).1.trans hle, (Nat.mem_primesLE.mp hz).2⟩)⟩
  have hsum_le : ∑ p ∈ S, geoWeight (blockPrimes X τ i) p ≤
      ∑' a : ℕ, if isHighSingleton X τ i a then geoWeight (blockPrimes X τ i) a else 0 := by
    calc _ = ∑ p ∈ S, if isHighSingleton X τ i p then geoWeight (blockPrimes X τ i) p else 0 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp_in := hS_sub hp
          have hpr := blockPrimes_prime hp_in
          have hp_gt : z ^ DConst < (p : ℝ) := by
            have hnot := (Finset.mem_sdiff.mp hp).2
            have hgt : ⌊z ^ DConst⌋₊ < p := by
              by_contra hle; push Not at hle
              exact hnot (Nat.mem_primesLE.mpr ⟨hle, hpr⟩)
            exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
          have hsm : IsSmooth (blockPrimes X τ i) p :=
            isSmooth_mono (Finset.singleton_subset_iff.mpr hp_in) (by simpa using isSmooth_pow_prime hpr 1)
          have hrs : restrictSmooth (blockPrimes X τ i) p = p :=
            restrictSmooth_eq_self (fun _ hq => blockPrimes_prime hq) hsm
          have hhs : isHighSingleton X τ i p := ⟨p, hp_in, hp_gt, hrs⟩
          simp [hhs]
      _ ≤ _ := sum_le_tsum S
  refine le_trans ?_ hsum_le
  have hterm : ∀ p ∈ S, geoWeight (blockPrimes X τ i) p =
      ENNReal.ofReal ((p : ℝ)⁻¹ * (eulerProd ⌊z⌋₊ / eulerProd ⌊y⌋₊)) := by
    intro p hp
    have hp_in := hS_sub hp
    have hpr := blockPrimes_prime hp_in
    have hsm : IsSmooth (blockPrimes X τ i) p :=
      isSmooth_mono (Finset.singleton_subset_iff.mpr hp_in) (by simpa using isSmooth_pow_prime hpr 1)
    rw [geoWeight_eq_inv_mul_prod (fun _ hq => blockPrimes_prime hq) hsm, blockPrimes,
      prod_one_sub_inv_sdiff (Nat.floor_mono (hzD_ge_z.trans hzD_le_y))]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun p _ => by
    have := eulerProd_pos ⌊z⌋₊; have := eulerProd_pos ⌊y⌋₊; positivity), ← Finset.sum_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Bound `eulerProd ⌊z⌋₊ / eulerProd ⌊y⌋₊ ≥ 1 / (12288 * RConst)`
  have hepz := eulerProd_floor_bounds hz_ge2
  have hepy := eulerProd_floor_bounds hy_ge2
  have hepzD := eulerProd_floor_bounds hzD_ge2
  have hR_pos : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
  have hratio_lb : (1 : ℝ) / (12288 * (RConst : ℝ)) ≤ eulerProd ⌊z⌋₊ / eulerProd ⌊y⌋₊ := by
    rw [div_le_div_iff₀ (by positivity) (eulerProd_pos _)]
    have h1 : eulerProd ⌊y⌋₊ ≤ 12288 * (RConst : ℝ) * Real.log z := by rw [mul_assoc, ← hlogy_eq]; linarith [hepy.2]
    nlinarith [hepz.1]
  -- Bound `∑_{p ∈ S} p⁻¹ ≥ logR / 8`
  have hsub_D : Nat.primesLE ⌊z ^ DConst⌋₊ ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono hzD_le_y), (Nat.mem_primesLE.mp hp).2⟩
  have hsum_sdiff : ∑ p ∈ S, (p : ℝ)⁻¹ =
      (∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹) - ∑ p ∈ Nat.primesLE ⌊z ^ DConst⌋₊, (p : ℝ)⁻¹ := by
    have := Finset.sum_sdiff hsub_D (f := fun p : ℕ => (p : ℝ)⁻¹)
    linarith
  have hm_y := (sum_inv_primes_le_log_eulerProd_and_upper ⌊y⌋₊).2
  have hm_zD := (sum_inv_primes_le_log_eulerProd_and_upper ⌊z ^ DConst⌋₊).1
  have hsum_lb1 : Real.log (eulerProd ⌊y⌋₊) - Real.log (eulerProd ⌊z ^ DConst⌋₊) - 1 ≤
      ∑ p ∈ S, (p : ℝ)⁻¹ := by linarith
  have hlogzD_eq : Real.log (z ^ DConst) = (DConst : ℝ) * Real.log z := Real.log_pow _ _
  have hR_div_D : (RConst : ℝ) = (DConst : ℝ) * (uConst : ℝ) := by exact_mod_cast DConst_mul_uConst.symm
  have hlog_quot : Real.log (uConst : ℝ) - Real.log 12288 ≤
      Real.log (eulerProd ⌊y⌋₊) - Real.log (eulerProd ⌊z ^ DConst⌋₊) := by
    rw [← Real.log_div (by exact_mod_cast uConst_pos.ne') (by norm_num),
      ← Real.log_div (eulerProd_pos _).ne' (eulerProd_pos _).ne']
    have hu_pos : (0 : ℝ) < uConst := by exact_mod_cast uConst_pos
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by norm_num) (eulerProd_pos _)]
    have h1 : eulerProd ⌊z ^ DConst⌋₊ ≤ 12288 * (DConst : ℝ) * Real.log z := by
      rw [mul_assoc, ← hlogzD_eq]; linarith [hepzD.2]
    have h2 : (uConst : ℝ) * eulerProd ⌊z ^ DConst⌋₊ ≤ 12288 * (RConst : ℝ) * Real.log z := by
      have heq : (uConst : ℝ) * (12288 * (DConst : ℝ) * Real.log z) = 12288 * (RConst : ℝ) * Real.log z := by
        rw [hR_div_D]; ring
      nlinarith
    rw [mul_assoc, ← hlogy_eq] at h2
    linarith [hepy.1]
  have hsum_lb2 : logR / 8 ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := by
    have hlogu : Real.log (uConst : ℝ) = 50 * Real.log 2 := by
      have : (uConst : ℝ) = (2 : ℝ) ^ (50 : ℕ) := by unfold uConst; push_cast; norm_num
      rw [this, Real.log_pow]; norm_num
    have hlog12288 : Real.log 12288 ≤ 14 * Real.log 2 := by
      calc Real.log 12288 ≤ Real.log ((2 : ℝ) ^ (14 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 14 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hlog2 := half_le_log_two
    rw [logR_eq]
    linarith
  unfold kappaConst
  have h1 : (logR / 8) * (1 / (12288 * (RConst : ℝ))) ≤
      (∑ p ∈ S, (p : ℝ)⁻¹) * (eulerProd ⌊z⌋₊ / eulerProd ⌊y⌋₊) :=
    mul_le_mul hsum_lb2 hratio_lb (by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)
  calc logR / (98304 * (RConst : ℝ)) = (logR / 8) * (1 / (12288 * (RConst : ℝ))) := by ring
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
      have hlog2_pos : 0 < Real.log 2 := by linarith [half_le_log_two]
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

/-- Bad high-singleton event under `nuX` (for fixed `k₀ ≥ 1`). -/
def badSingletons (X Y c k₀ : ℕ) (Q : Finset ℕ) (τ : ℝ) (n : ℕ) : Prop :=
  open Classical in
  ∃ k ∈ Finset.Icc k₀ (marker X Y τ (maxMatch Q c n) n),
    (((Finset.Icc 1 k).filter (fun i => isHighSingleton X τ i (maxMatch Q c n))).card : ℝ) <
      kappaConst * (k : ℝ) / 2

set_option maxHeartbeats 800000 in
theorem nuX_badSingletons_le {X Y c k₀ : ℕ} {Q Q₀ : Finset ℕ} {τ : ℝ}
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 100) (hk0 : 1 ≤ k₀) :
    nuX X (fun n => inTail Q Q₀ c n ∧ badSingletons X Y c k₀ Q τ n) ≤
      ENNReal.ofReal (cHighConst * (2 / c1Sec4) * Real.exp (-c1Sec4 * (k₀ : ℝ))) := by
  classical
  set K := KBlocks X Y τ
  have hcov : nuX X (fun n => inTail Q Q₀ c n ∧ badSingletons X Y c k₀ Q τ n) ≤
      ∑ k ∈ Finset.Icc k₀ K,
        nuX X (fun n => inTail Q Q₀ c n ∧ k ≤ marker X Y τ (maxMatch Q c n) n ∧
          (((Finset.Icc 1 k).filter (fun i => isHighSingleton X τ i
            (restrictSmooth (highPrimes X τ k) (maxMatch Q c n)))).card : ℝ) <
            kappaConst * (k : ℝ) / 2) := by
    refine (nuX_mono fun n _ _ ⟨ht, hb⟩ => ?_).trans (nuX_exists_le _ _)
    rcases hb with ⟨k, hkI, hlt⟩
    rcases Finset.mem_Icc.mp hkI with ⟨hlo, hhi⟩
    refine ⟨k, Finset.mem_Icc.mpr ⟨hlo, hhi.trans (marker_le_K _ _ _ _ _)⟩, ht, hhi, ?_⟩
    have hfeq : (Finset.Icc 1 k).filter (fun i => isHighSingleton X τ i
          (restrictSmooth (highPrimes X τ k) (maxMatch Q c n))) =
        (Finset.Icc 1 k).filter (fun i => isHighSingleton X τ i (maxMatch Q c n)) := by
      ext i; simp only [Finset.mem_filter]
      refine and_congr_right fun hi => ?_
      have hiK : i ≤ k := (Finset.mem_Icc.mp hi).2
      have hsub : blockPrimes X τ i ⊆ highPrimes X τ k := fun p hp => by
        have hpX := blockPrimes_subset_primesLE (by omega) hτ0.le (by linarith) i hp
        have hnot := (Finset.mem_sdiff.mp hp).2
        refine Finset.mem_sdiff.mpr ⟨hpX, fun hpk => hnot ?_⟩
        exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hpk).1.trans
          (Nat.floor_mono (yScale_anti (by omega) hτ0.le hiK)), (Nat.mem_primesLE.mp hpk).2⟩
      have hrs : restrictSmooth (blockPrimes X τ i) (restrictSmooth (highPrimes X τ k) (maxMatch Q c n)) =
          restrictSmooth (blockPrimes X τ i) (maxMatch Q c n) := by
        refine Finset.prod_congr rfl fun p hp => by
          rw [factorization_restrictSmooth (fun _ hq => highPrimes_prime hq) _ p]
          simp only [hsub hp, ↓reduceIte]
      simp only [isHighSingleton, hrs]
    rw [hfeq]; exact hlt
  refine hcov.trans ?_
  calc _ ≤ ∑ k ∈ Finset.Icc k₀ K,
          ENNReal.ofReal cHighConst * ENNReal.ofReal (Real.exp (-c1Sec4 * (k : ℝ))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rcases Finset.mem_Icc.mp hk with ⟨hlo, hhi⟩
        have hk1 : 1 ≤ k := hk0.trans hlo
        let E_k : ℕ → Prop := fun d => (((Finset.Icc 1 k).filter (fun i => isHighSingleton X τ i d)).card : ℝ) <
            kappaConst * (k : ℝ) / 2
        refine (nuX_high_event_le hX hY hτ0 hτ1 hk1 hhi E_k).trans (mul_le_mul_right ?_ _)
        set U := (Finset.Icc 1 k).biUnion (blockPrimes X τ)
        have hU_sub : U ⊆ highPrimes X τ k := by
          intro p hp
          rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
          have hpX := blockPrimes_subset_primesLE (by omega) hτ0.le (by linarith) i hpi
          have hnot := (Finset.mem_sdiff.mp hpi).2
          have hiK := (Finset.mem_Icc.mp hi).2
          exact Finset.mem_sdiff.mpr ⟨hpX, fun hpk => hnot (Nat.mem_primesLE.mpr
            ⟨(Nat.mem_primesLE.mp hpk).1.trans (Nat.floor_mono (yScale_anti (by omega) hτ0.le hiK)),
              (Nat.mem_primesLE.mp hpk).2⟩)⟩
        have hB_prime : ∀ i ∈ Finset.Icc 1 k, ∀ p ∈ blockPrimes X τ i, Nat.Prime p :=
          fun _ _ _ hp => blockPrimes_prime hp
        have hB_disj : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ) (blockPrimes X τ) := by
          intro i hi j hj hij
          exact blockPrimes_disjoint (by omega) hτ0.le (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1 hij
        have hmarg := tsum_geoWeight_marginal (fun _ hp => highPrimes_prime hp) hU_sub
          (fun m => if (((Finset.Icc 1 k).filter (fun i => isHighSingleton X τ i (restrictSmooth (blockPrimes X τ i) m))).card : ℝ) <
              kappaConst * (k : ℝ) / 2 then (1 : ℝ≥0∞) else 0)
        simp only [mul_ite, mul_one, mul_zero] at hmarg
        have hrew : (∑' d : ℕ, if (((Finset.Icc 1 k).filter (fun i => isHighSingleton X τ i d)).card : ℝ) <
              kappaConst * (k : ℝ) / 2 then geoWeight (highPrimes X τ k) d else 0) =
            ∑' m : ℕ, if (((Finset.Icc 1 k).filter (fun i => isHighSingleton X τ i (restrictSmooth (blockPrimes X τ i) m))).card : ℝ) <
              kappaConst * (k : ℝ) / 2 then geoWeight U m else 0 := by
          rw [← hmarg]
          refine tsum_congr fun d => ?_
          have hfeq : (Finset.Icc 1 k).filter (fun i => isHighSingleton X τ i d) =
              (Finset.Icc 1 k).filter (fun i => isHighSingleton X τ i (restrictSmooth (blockPrimes X τ i) (restrictSmooth U d))) := by
            ext i; simp only [Finset.mem_filter]
            refine and_congr_right fun hi => ?_
            have hsub1 : blockPrimes X τ i ⊆ U := Finset.subset_biUnion_of_mem _ hi
            have hsub2 : blockPrimes X τ i ⊆ highPrimes X τ k := hsub1.trans hU_sub
            have hrs : restrictSmooth (blockPrimes X τ i) (restrictSmooth (blockPrimes X τ i) (restrictSmooth U d)) =
                restrictSmooth (blockPrimes X τ i) d := by
              refine Finset.prod_congr rfl fun p hp => ?_
              simp only [factorization_restrictSmooth (fun _ hq => blockPrimes_prime hq), hp, ↓reduceIte,
                factorization_restrictSmooth (fun _ hq => highPrimes_prime (hU_sub hq)), hsub1 hp]
            simp only [isHighSingleton, hrs]
          rw [hfeq]
        rw [hrew]
        have hch := chernoff_lower_tail (Finset.Icc 1 k) (blockPrimes X τ) hB_prime hB_disj
          (fun i a => isHighSingleton X τ i a) kappaConst_pos.le
          (fun i hi => highSingleton_prob_ge (by omega) hY hτ0.le (Finset.mem_Icc.mp hi).1
            ((Finset.mem_Icc.mp hi).2.trans hhi))
        have hcard : (Finset.Icc 1 k).card = k := by simp
        rw [hcard] at hch
        refine hch.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
        unfold c1Sec4
        have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hkp := kappaConst_pos
        nlinarith
    _ = ENNReal.ofReal cHighConst * ∑ k ∈ Finset.Icc k₀ K, ENNReal.ofReal (Real.exp (-c1Sec4 * (k : ℝ))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (by unfold cHighConst; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hs := sum_exp_neg_Icc_le c1Sec4_pos c1Sec4_le_one k₀ K
        have hc_nn : 0 ≤ cHighConst := by unfold cHighConst; positivity
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs hc_nn

/-! ### 4. Exponential moment of `W_i` and regularity bound (5) -/

noncomputable def blockLogSum (S : Finset ℕ) (y : ℝ) (v : ℕ) : ℝ :=
  (∑ p ∈ S, (v.factorization p : ℝ) * Real.log (p : ℝ)) / Real.log y

lemma blockLogSum_nonneg {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {y : ℝ} (hy : 2 ≤ y) (v : ℕ) :
    0 ≤ blockLogSum S y v := by
  unfold blockLogSum
  have hlogy : 0 < Real.log y := lt_of_lt_of_le (by norm_num) (half_le_log_two.trans (Real.log_le_log (by norm_num) hy))
  refine div_nonneg (Finset.sum_nonneg fun p hp => ?_) hlogy.le
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (hS p hp).one_le))

lemma exp_moment_blockLogSum_le {S : Finset ℕ} {y : ℝ} (hy : 2 ≤ y)
    (hS : S ⊆ Nat.primesLE ⌊y⌋₊) :
    ∑' m : ℕ, geoWeight S m * ENNReal.ofReal (Real.exp (blockLogSum S y m / 4)) ≤
      ENNReal.ofReal (Real.exp 6) := by
  have hS_prime : ∀ p ∈ S, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp (hS hp)).2
  have hlogy_lo : (1 : ℝ) / 2 ≤ Real.log y := half_le_log_two.trans (Real.log_le_log (by norm_num) hy)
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
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_two_le_one]
        have h1log : 0 ≤ 1 + Real.log (⌊y⌋₊ : ℝ) := by
          have : 0 ≤ Real.log (⌊y⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ⌊y⌋₊))
          linarith
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]

/-- Reference inequality `(5)` for fixed `1 ≤ k ≤ K` under `geoWeight (lowPrimes X τ 0)`. -/
theorem geoWeight_badW_single_k_le {X Y k : ℕ} {τ : ℝ}
    (hX : 1 ≤ X) (hY : 2 ≤ Y) (hτ0 : 0 ≤ τ)
    (hk1 : 1 ≤ k) (hkK : k ≤ KBlocks X Y τ) :
    (∑' m : ℕ, open Classical in
      if kappaConst * (k : ℝ) / 16 <
        (((Finset.range (k + 1)).filter
          (fun i => (DConst : ℝ) / 2 < blockLogSum (lowPrimes X τ i) (yScale X τ i) m)).card : ℝ)
      then geoWeight (lowPrimes X τ 0) m else 0) ≤
    ENNReal.ofReal (2 * Real.exp (-c1Sec4 * (k : ℝ))) := by
  classical
  have hK1 : 1 ≤ KBlocks X Y τ := hk1.trans hkK
  -- Partition `lowPrimes X τ 0` into `B i` for `i ∈ range (k + 1)`
  let B : ℕ → Finset ℕ := fun i => if i < k then blockPrimes X τ (i + 1) else lowPrimes X τ k
  have hB_sub : ∀ i ∈ Finset.range (k + 1), B i ⊆ lowPrimes X τ i := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp [B]; split_ifs with hlt
    · intro p hp
      have := (Finset.mem_sdiff.mp hp).1
      rwa [show i + 1 - 1 = i by omega] at this
    · have : i = k := by omega
      subst this; exact Finset.Subset.rfl
  have hB_prime : ∀ i ∈ Finset.range (k + 1), ∀ p ∈ B i, Nat.Prime p :=
    fun i hi p hp => lowPrimes_prime (hB_sub i hi hp)
  have hB_disj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ) B := by
    intro i hi j hj hij
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    change Disjoint (B i) (B j); dsimp [B]; split_ifs with h1 h2
    · exact blockPrimes_disjoint hX hτ0 (by omega) (by omega) (by omega)
    · exact blockPrimes_disjoint_primesLE hX hτ0 (by omega) (by omega)
    · exact (blockPrimes_disjoint_primesLE hX hτ0 (by omega) (by omega)).symm
    · omega
  have hB_union : (Finset.range (k + 1)).biUnion B = lowPrimes X τ 0 := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨i, _, hpi⟩
      have h1 := hB_sub i (Finset.mem_range.mpr ‹_›) hpi
      have hm := Nat.mem_primesLE.mp h1
      exact Nat.mem_primesLE.mpr ⟨hm.1.trans (Nat.floor_mono (yScale_anti hX hτ0 (Nat.zero_le i))), hm.2⟩
    · intro hp0
      have hpm := Nat.mem_primesLE.mp hp0
      by_cases hpk : p ∈ lowPrimes X τ k
      · exact ⟨k, by omega, by simp [B, hpk]⟩
      · have hex : ∃ i, p ∉ lowPrimes X τ (i + 1) := by
          obtain ⟨t, ht⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
          exact ⟨t, ht ▸ hpk⟩
        let i := Nat.find hex
        have hi_lt : i < k := by
          by_contra hge; push Not at hge
          have h1 := Nat.find_spec hex
          have h2 : Nat.find (p := fun i => p ∉ lowPrimes X τ (i + 1)) hex = i := rfl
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
  let U : ℕ → ℕ → ℝ := fun i v => blockLogSum (B i) (yScale X τ i) v
  let W : ℕ → ℕ → ℝ := fun i v => blockLogSum (lowPrimes X τ i) (yScale X τ i) v
  have hU_eq_W : ∀ (m : ℕ) (i : ℕ), i ≤ k →
      W i m = if i < k then U i m + W (i + 1) m / (RConst : ℝ) else U i m := by
    intro m i hik
    dsimp [W, U, B]; split_ifs with hlt
    · unfold blockLogSum
      have hsub : lowPrimes X τ (i + 1) ⊆ lowPrimes X τ i := fun p hp =>
        Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono (yScale_anti hX hτ0 (by omega))), (Nat.mem_primesLE.mp hp).2⟩
      have hsdiff : blockPrimes X τ (i + 1) = lowPrimes X τ i \ lowPrimes X τ (i + 1) := by
        unfold blockPrimes lowPrimes; simp [show i + 1 - 1 = i by omega]
      rw [hsdiff, ← Finset.sum_sdiff hsub (f := fun p => (m.factorization p : ℝ) * Real.log (p : ℝ)),
        add_div, log_yScale_succ X τ i, div_div, mul_comm (RConst : ℝ)]
    · have : i = k := by omega
      subst this; rfl
  have hsumW_le : ∀ m : ℕ, ∑ i ∈ Finset.range (k + 1), W i m ≤ 2 * ∑ i ∈ Finset.range (k + 1), U i m := by
    intro m
    have hW_nn : ∀ i ≤ k, 0 ≤ W i m := fun i hik =>
      blockLogSum_nonneg (fun _ hp => lowPrimes_prime hp) (yScale_ge_two_of_le_KBlocks hY hX hτ0 hK1 (hik.trans hkK)) m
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
      (((Finset.range (k + 1)).filter (fun i => (DConst : ℝ) / 2 < W i m)).card : ℝ) ≤
        (((Finset.range (k + 1)).filter (fun i => (DConst : ℝ) / 4 < U i m)).card : ℝ) +
        (4 / ((RConst : ℝ) * (DConst : ℝ))) * ∑ i ∈ Finset.range (k + 1), W i m := by
    intro m
    have hW_nn : ∀ i ≤ k, 0 ≤ W i m := fun i hik =>
      blockLogSum_nonneg (fun _ hp => lowPrimes_prime hp) (yScale_ge_two_of_le_KBlocks hY hX hτ0 hK1 (hik.trans hkK)) m
    have hR_pos : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
    have hD_pos : (0 : ℝ) < DConst := by exact_mod_cast DConst_pos
    have hsub : (Finset.range (k + 1)).filter (fun i => (DConst : ℝ) / 2 < W i m) ⊆
        (Finset.range (k + 1)).filter (fun i => (DConst : ℝ) / 4 < U i m) ∪
        (Finset.range k).filter (fun i => (DConst : ℝ) / 4 < W (i + 1) m / (RConst : ℝ)) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, hW⟩
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hir)
      by_cases hU : (DConst : ℝ) / 4 < U i m
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hir, hU⟩)
      · push Not at hU
        have heq := hU_eq_W m i hik
        by_cases hlt : i < k
        · simp only [hlt, ↓reduceIte] at heq
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by linarith⟩)
        · simp only [hlt, ↓reduceIte] at heq; linarith
    have hcard_u : ((Finset.range (k + 1)).filter (fun i => (DConst : ℝ) / 2 < W i m)).card ≤
        ((Finset.range (k + 1)).filter (fun i => (DConst : ℝ) / 4 < U i m)).card +
        ((Finset.range k).filter (fun i => (DConst : ℝ) / 4 < W (i + 1) m / (RConst : ℝ))).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hmarkov : (((Finset.range k).filter (fun i => (DConst : ℝ) / 4 < W (i + 1) m / (RConst : ℝ))).card : ℝ) ≤
        (4 / ((RConst : ℝ) * (DConst : ℝ))) * ∑ i ∈ Finset.range (k + 1), W i m := by
      calc _ = ∑ _i ∈ (Finset.range k).filter (fun i => (DConst : ℝ) / 4 < W (i + 1) m / (RConst : ℝ)), (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ (Finset.range k).filter (fun i => (DConst : ℝ) / 4 < W (i + 1) m / (RConst : ℝ)),
              (4 / ((RConst : ℝ) * (DConst : ℝ))) * W (i + 1) m := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h1 := (Finset.mem_filter.mp hi).2
            rw [lt_div_iff₀ hR_pos] at h1
            rw [div_mul_eq_mul_div, one_le_div (by positivity)]; nlinarith
        _ ≤ ∑ i ∈ Finset.range k, (4 / ((RConst : ℝ) * (DConst : ℝ))) * W (i + 1) m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ =>
              mul_nonneg (by positivity) (hW_nn (i + 1) (by have := Finset.mem_range.mp hi; omega))
        _ = (4 / ((RConst : ℝ) * (DConst : ℝ))) * ∑ i ∈ Finset.range k, W (i + 1) m := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Finset.sum_range_succ']; linarith [hW_nn 0 (Nat.zero_le k)]
    have hcard_r : (((Finset.range (k + 1)).filter (fun i => (DConst : ℝ) / 2 < W i m)).card : ℝ) ≤
        (((Finset.range (k + 1)).filter (fun i => (DConst : ℝ) / 4 < U i m)).card : ℝ) +
        (((Finset.range k).filter (fun i => (DConst : ℝ) / 4 < W (i + 1) m / (RConst : ℝ))).card : ℝ) := by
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
      (if kappaConst * (k : ℝ) / 16 < (((Finset.range (k + 1)).filter (fun i => (DConst : ℝ) / 2 < W i m)).card : ℝ)
        then geoWeight (lowPrimes X τ 0) m else 0) ≤
      (if (120 * (k : ℝ)) < ∑ i ∈ Finset.range (k + 1), U i m then geoWeight (lowPrimes X τ 0) m else 0) +
      (if kappaConst * (k : ℝ) / 32 < (((Finset.range (k + 1)).filter (fun i => (DConst : ℝ) / 4 < U i (restrictSmooth (B i) m))).card : ℝ)
        then geoWeight (lowPrimes X τ 0) m else 0) := by
    intro m
    by_cases h0 : kappaConst * (k : ℝ) / 16 < (((Finset.range (k + 1)).filter (fun i => (DConst : ℝ) / 2 < W i m)).card : ℝ)
    swap
    · simp only [h0, ↓reduceIte]; exact bot_le
    simp only [h0, ↓reduceIte]
    by_cases h1 : (120 * (k : ℝ)) < ∑ i ∈ Finset.range (k + 1), U i m
    · simp only [h1, ↓reduceIte]; exact le_self_add
    by_cases h2 : kappaConst * (k : ℝ) / 32 < (((Finset.range (k + 1)).filter (fun i => (DConst : ℝ) / 4 < U i (restrictSmooth (B i) m))).card : ℝ)
    · simp only [h2, ↓reduceIte]; exact le_add_self
    · exfalso; push Not at h1 h2
      have hcnt := hcnt_le m
      have hsw := hsumW_le m
      have hrat := kappa_bound_ratio
      have hfeq : (Finset.range (k + 1)).filter (fun i => (DConst : ℝ) / 4 < U i (restrictSmooth (B i) m)) =
          (Finset.range (k + 1)).filter (fun i => (DConst : ℝ) / 4 < U i m) := by
        ext i; simp only [Finset.mem_filter]; exact and_congr_right fun hi => by rw [hU_loc i hi]
      rw [hfeq] at h2
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hC1 : (C1Const : ℝ) = 240 := by unfold C1Const; norm_num
      rw [hC1] at hrat
      have hterm : (4 / ((RConst : ℝ) * (DConst : ℝ))) * ∑ i ∈ Finset.range (k + 1), W i m ≤
          kappaConst * (k : ℝ) / 32 := by
        calc _ ≤ (4 / ((RConst : ℝ) * (DConst : ℝ))) * (240 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (4 * 240 / ((RConst : ℝ) * (DConst : ℝ))) * (k : ℝ) := by ring
          _ ≤ (kappaConst / 32) * (k : ℝ) := mul_le_mul_of_nonneg_right hrat hk_nn
          _ = _ := by ring
      linarith
  -- Bound E1 via `exp((sum U)/4)`
  have hE1 : (∑' m : ℕ, if (120 * (k : ℝ)) < ∑ i ∈ Finset.range (k + 1), U i m
        then geoWeight (lowPrimes X τ 0) m else 0) ≤ ENNReal.ofReal (Real.exp (-c1Sec4 * (k : ℝ))) := by
    have hpt1 : ∀ m : ℕ,
        (if (120 * (k : ℝ)) < ∑ i ∈ Finset.range (k + 1), U i m then geoWeight (lowPrimes X τ 0) m else 0) ≤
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
          exact exp_moment_blockLogSum_le (yScale_ge_two_of_le_KBlocks hY hX hτ0 hK1 (hik.trans hkK)) (hB_sub i hi)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_natCast_mul, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          have hc1 := c1Sec4_le_one
          push_cast; nlinarith
  -- Bound E2 via `chernoff_upper_tail` with `q = kappaConst / 2048`
  have hE2 : (∑' m : ℕ, if kappaConst * (k : ℝ) / 32 <
        (((Finset.range (k + 1)).filter (fun i => (DConst : ℝ) / 4 < U i (restrictSmooth (B i) m))).card : ℝ)
        then geoWeight (lowPrimes X τ 0) m else 0) ≤ ENNReal.ofReal (Real.exp (-c1Sec4 * (k : ℝ))) := by
    rw [← hB_union]
    have hch := chernoff_upper_tail (Finset.range (k + 1)) B hB_prime hB_disj
      (fun i a => (DConst : ℝ) / 4 < U i a) (q := kappaConst / 2048) (t := kappaConst * (k : ℝ) / 32)
      (by linarith [kappaConst_pos]) (by have := kappaConst_pos; positivity) fun i hi => by
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpt : ∀ a : ℕ, (if (DConst : ℝ) / 4 < U i a then geoWeight (B i) a else 0) ≤
            ENNReal.ofReal (Real.exp (-((DConst : ℝ) / 16))) *
              (geoWeight (B i) a * ENNReal.ofReal (Real.exp (U i a / 4))) := by
          intro a; split_ifs with hlt
          · rw [← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc]
            refine le_mul_of_one_le_right' ?_
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
              show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
            exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
          · exact bot_le
        calc _ ≤ ENNReal.ofReal (Real.exp (-((DConst : ℝ) / 16))) *
                ∑' a : ℕ, geoWeight (B i) a * ENNReal.ofReal (Real.exp (U i a / 4)) := by
              rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum hpt
          _ ≤ ENNReal.ofReal (Real.exp (-((DConst : ℝ) / 16))) * ENNReal.ofReal (Real.exp 6) :=
              mul_le_mul_right (exp_moment_blockLogSum_le
                (yScale_ge_two_of_le_KBlocks hY hX hτ0 hK1 (hik.trans hkK)) (hB_sub i hi)) _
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
            then geoWeight (lowPrimes X τ 0) m else 0) +
          (∑' m : ℕ, if kappaConst * (k : ℝ) / 32 <
            (((Finset.range (k + 1)).filter (fun i => (DConst : ℝ) / 4 < U i (restrictSmooth (B i) m))).card : ℝ)
            then geoWeight (lowPrimes X τ 0) m else 0) := by
        rw [← tsum_add]; exact tsum_le_tsum hsplit_ev
    _ ≤ ENNReal.ofReal (Real.exp (-c1Sec4 * (k : ℝ))) + ENNReal.ofReal (Real.exp (-c1Sec4 * (k : ℝ))) :=
        add_le_add hE1 hE2
    _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring

/-- Bad regularity-weight event `(5)` on an integer `v`. -/
def badW (X Y k₀ : ℕ) (τ : ℝ) (v : ℕ) : Prop :=
  open Classical in
  ∃ k ∈ Finset.Icc k₀ (KBlocks X Y τ),
    kappaConst * (k : ℝ) / 16 <
      (((Finset.range (k + 1)).filter
        (fun i => (DConst : ℝ) / 2 < blockLogSum (lowPrimes X τ i) (yScale X τ i) v)).card : ℝ)

theorem badW_iff_smoothPart {X Y k₀ : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ) (v : ℕ) :
    badW X Y k₀ τ v ↔ badW X Y k₀ τ (smoothPart ⌊yScale X τ 0⌋₊ v) := by
  classical
  unfold badW
  refine exists_congr fun k => and_congr_right fun _ => ?_
  have hfeq : (Finset.range (k + 1)).filter
        (fun i => (DConst : ℝ) / 2 < blockLogSum (lowPrimes X τ i) (yScale X τ i) v) =
      (Finset.range (k + 1)).filter
        (fun i => (DConst : ℝ) / 2 < blockLogSum (lowPrimes X τ i) (yScale X τ i) (smoothPart ⌊yScale X τ 0⌋₊ v)) := by
    ext i; simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    have heq : blockLogSum (lowPrimes X τ i) (yScale X τ i) (smoothPart ⌊yScale X τ 0⌋₊ v) =
        blockLogSum (lowPrimes X τ i) (yScale X τ i) v := by
      unfold blockLogSum; congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have h1 := Nat.mem_primesLE.mp hp
      have hp0 : p ∈ Nat.primesLE ⌊yScale X τ 0⌋₊ :=
        Nat.mem_primesLE.mpr ⟨h1.1.trans (Nat.floor_mono (yScale_anti hX hτ0 (Nat.zero_le i))), h1.2⟩
      simp only [factorization_smoothPart, hp0, ↓reduceIte]
    rw [heq]
  rw [hfeq]

/-- Transfer `(5)` from `geoWeight (lowPrimes 0)` to `ν_X`. -/
theorem nuX_badW_le {X Y c k₀ : ℕ} {τ : ℝ}
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 100)
    (hk0 : 1 ≤ k₀) (hK1 : 1 ≤ KBlocks X Y τ) :
    nuX X (fun n => badW X Y k₀ τ (n + c)) ≤
      ENNReal.ofReal (3 * τ + (2359296 / c1Sec4) * Real.exp (-c1Sec4 * (k₀ : ℝ))) := by
  classical
  set y₀ := yScale X τ 0
  let W₀ := ⌊y₀⌋₊
  have hy₀_ge2 : (2 : ℝ) ≤ y₀ := yScale_ge_two_of_le_KBlocks hY (by omega) hτ0.le hK1 (Nat.zero_le _)
  have hW₀2 : 2 ≤ W₀ := Nat.le_floor hy₀_ge2
  have hlogy₀_eq : Real.log y₀ = τ ^ 3 * Real.log (X : ℝ) := by rw [log_yScale, pow_zero, div_one]
  have hlogy₀_lo : (1 : ℝ) / 2 ≤ Real.log y₀ := half_le_log_two.trans (Real.log_le_log (by norm_num) hy₀_ge2)
  have hlogW₀_lo : Real.log y₀ / 2 ≤ Real.log (W₀ : ℝ) := half_log_le_log_floor hy₀_ge2
  have hlogX_lo : (1 : ℝ) / 2 ≤ Real.log (X : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hτlogX_ge : (2 : ℝ) ≤ τ * Real.log (X : ℝ) := by
    have h1 : τ ^ 2 ≤ 1 / 10000 := by nlinarith
    have h2 : 1 / 2 ≤ τ ^ 2 * (τ * Real.log (X : ℝ)) := by linarith
    have h3 : 0 ≤ τ * Real.log (X : ℝ) := by positivity
    nlinarith
  -- Bound `badW` under `geoWeight (lowPrimes 0)`
  have hgeo_badW : (∑' s : ℕ, if badW X Y k₀ τ s then geoWeight (lowPrimes X τ 0) s else 0) ≤
      ENNReal.ofReal ((4 / c1Sec4) * Real.exp (-c1Sec4 * (k₀ : ℝ))) := by
    set K := KBlocks X Y τ
    have hpt : ∀ s : ℕ, (if badW X Y k₀ τ s then geoWeight (lowPrimes X τ 0) s else 0) ≤
        ∑ k ∈ Finset.Icc k₀ K,
          if kappaConst * (k : ℝ) / 16 <
            (((Finset.range (k + 1)).filter
              (fun i => (DConst : ℝ) / 2 < blockLogSum (lowPrimes X τ i) (yScale X τ i) s)).card : ℝ)
          then geoWeight (lowPrimes X τ 0) s else 0 := by
      intro s; split_ifs with hb
      · rcases hb with ⟨k, hkI, hlt⟩
        have := Finset.single_le_sum (f := fun k : ℕ =>
          if kappaConst * (k : ℝ) / 16 <
            (((Finset.range (k + 1)).filter
              (fun i => (DConst : ℝ) / 2 < blockLogSum (lowPrimes X τ i) (yScale X τ i) s)).card : ℝ)
          then geoWeight (lowPrimes X τ 0) s else 0) (fun _ _ => bot_le) hkI
        simpa [hlt] using this
      · exact bot_le
    calc _ ≤ ∑ k ∈ Finset.Icc k₀ K, ∑' s : ℕ,
            if kappaConst * (k : ℝ) / 16 <
              (((Finset.range (k + 1)).filter
                (fun i => (DConst : ℝ) / 2 < blockLogSum (lowPrimes X τ i) (yScale X τ i) s)).card : ℝ)
            then geoWeight (lowPrimes X τ 0) s else 0 := by
          refine (tsum_le_tsum hpt).trans_eq ?_
          exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
      _ ≤ ∑ k ∈ Finset.Icc k₀ K, ENNReal.ofReal (2 * Real.exp (-c1Sec4 * (k : ℝ))) :=
          Finset.sum_le_sum fun k hk => geoWeight_badW_single_k_le (by omega) hY hτ0.le
            (hk0.trans (Finset.mem_Icc.mp hk).1) (Finset.mem_Icc.mp hk).2
      _ = ENNReal.ofReal (2 * ∑ k ∈ Finset.Icc k₀ K, Real.exp (-c1Sec4 * (k : ℝ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.mul_sum]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hse := sum_exp_neg_Icc_le c1Sec4_pos c1Sec4_le_one k₀ K
          calc 2 * ∑ k ∈ Finset.Icc k₀ K, Real.exp (-c1Sec4 * (k : ℝ))
              ≤ 2 * (2 / c1Sec4 * Real.exp (-c1Sec4 * (k₀ : ℝ))) := by linarith
            _ = 4 / c1Sec4 * Real.exp (-c1Sec4 * (k₀ : ℝ)) := by ring
  -- Split `n ∈ Icc 1 X` at `exp(τ log X)`
  let ncut := ⌊Real.exp (τ * Real.log (X : ℝ))⌋₊
  let scales := (Finset.range (Nat.log 2 X + 1)).filter (fun a => Real.exp (τ * Real.log (X : ℝ)) < ((2 ^ (a + 1) : ℕ) : ℝ))
  have hsplit : nuX X (fun n => badW X Y k₀ τ (n + c)) ≤
      nuX X (fun n => n ≤ ncut) +
      nuX X (fun n => ∃ a ∈ scales, 2 ^ a ≤ n ∧ n < 2 ^ (a + 1) ∧ 2 ^ a ≤ (smoothPart W₀ (n + c)) ^ 2) +
      nuX X (fun n => ∃ a ∈ scales, 2 ^ a ≤ n ∧ n < 2 ^ (a + 1) ∧ (smoothPart W₀ (n + c)) ^ 2 < 2 ^ a ∧
        badW X Y k₀ τ (smoothPart W₀ (n + c))) := by
    have h1 := nuX_mono (X := X) (E₁ := fun n => badW X Y k₀ τ (n + c))
      (E₂ := fun n => (n ≤ ncut ∨ ∃ a ∈ scales, 2 ^ a ≤ n ∧ n < 2 ^ (a + 1) ∧ 2 ^ a ≤ (smoothPart W₀ (n + c)) ^ 2) ∨
        ∃ a ∈ scales, 2 ^ a ≤ n ∧ n < 2 ^ (a + 1) ∧ (smoothPart W₀ (n + c)) ^ 2 < 2 ^ a ∧
          badW X Y k₀ τ (smoothPart W₀ (n + c))) fun n hn1 hnX hb => by
      by_cases hle : n ≤ ncut
      · exact Or.inl (Or.inl hle)
      · push Not at hle
        have hn_gt : Real.exp (τ * Real.log (X : ℝ)) < (n : ℝ) :=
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
          exact Or.inr ⟨a, ha_sc, ha_lo, ha_hi, hsq, (badW_iff_smoothPart (by omega) hτ0.le (n + c)).mp hb⟩
    exact h1.trans ((nuX_or_le _ _).trans (add_le_add_left (nuX_or_le _ _) _))
  -- Part 1: `n ≤ ncut`
  have hp1 : nuX X (fun n => n ≤ ncut) ≤ ENNReal.ofReal (2 * τ) := by
    classical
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
        _ ≤ ENNReal.ofReal (2 * τ) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_le_iff₀ (by linarith)]
            have hs := sum_inv_Icc_one_le ncut hnc
            have hlog_nc : Real.log (ncut : ℝ) ≤ τ * Real.log (X : ℝ) := by
              calc Real.log (ncut : ℝ) ≤ Real.log (Real.exp (τ * Real.log (X : ℝ))) :=
                    Real.log_le_log (by exact_mod_cast (by omega : 0 < ncut)) (Nat.floor_le (Real.exp_pos _).le)
                _ = τ * Real.log (X : ℝ) := Real.log_exp _
            linarith
    · rw [nuX_eq_zero]; exact bot_le
      intro n hn1 _ hle; omega
  have hsc_card : (scales.card : ℝ) ≤ 4 * Real.log (X : ℝ) := by
    have h1 : scales.card ≤ Nat.log 2 X + 1 := (Finset.card_filter_le _ _).trans (by simp)
    have h2 : ((Nat.log 2 X : ℕ) : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) :=
      nat_log_two_le_mul_log (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
    have hlog2 := half_le_log_two
    have h1r : (scales.card : ℝ) ≤ (Nat.log 2 X : ℝ) + 1 := by exact_mod_cast h1
    nlinarith
  have hW₀10 : ∀ a ∈ scales, W₀ ^ 10 ≤ 2 * 2 ^ a := fun a ha => by
    have hgt := (Finset.mem_filter.mp ha).2
    have h1 : (W₀ : ℝ) ^ 10 ≤ y₀ ^ 10 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) 10
    have h2 : y₀ ^ 10 ≤ Real.exp (τ * Real.log (X : ℝ)) := by
      unfold y₀ yScale; rw [pow_zero, div_one, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have hτ2 : 10 * τ ^ 2 ≤ 1 := by nlinarith
      have hτ3 : 10 * τ ^ 3 ≤ τ := by
        have : 10 * τ ^ 3 = (10 * τ ^ 2) * τ := by ring
        nlinarith
      push_cast; nlinarith
    have h3 : (W₀ : ℝ) ^ 10 < ((2 * 2 ^ a : ℕ) : ℝ) := by
      have : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
      rw [← this]; linarith
    have : W₀ ^ 10 < 2 * 2 ^ a := by exact_mod_cast h3
    omega
  -- Part 2: large `smoothPart`
  have hp2 : nuX X (fun n => ∃ a ∈ scales, 2 ^ a ≤ n ∧ n < 2 ^ (a + 1) ∧ 2 ^ a ≤ (smoothPart W₀ (n + c)) ^ 2) ≤
      ENNReal.ofReal τ := by
    refine (nuX_exists_le _ _).trans ?_
    calc _ ≤ ∑ _a ∈ scales, ENNReal.ofReal (τ / (4 * Real.log (X : ℝ))) := by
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
          have hlog2H : τ * Real.log (X : ℝ) < Real.log ((2 : ℝ) * (H : ℝ)) := by
            rw [← Real.log_exp (τ * Real.log (X : ℝ))]
            refine Real.log_lt_log (Real.exp_pos _) ?_
            have := (Finset.mem_filter.mp ha).2
            rw [h2H_eq] at this; exact_mod_cast this
          rw [Real.log_mul (by norm_num) hH_r.ne'] at hlog2H
          have hlogH_lo : τ * Real.log (X : ℝ) / 2 ≤ Real.log (H : ℝ) := by
            linarith [log_two_le_one]
          have hlogW₀_le : Real.log (W₀ : ℝ) ≤ τ ^ 3 * Real.log (X : ℝ) := by
            rw [← hlogy₀_eq]
            exact Real.log_le_log (by exact_mod_cast (by omega : 0 < W₀)) (Nat.floor_le (by linarith))
          have hq : Real.log (W₀ : ℝ) / Real.log (H : ℝ) ≤ 2 * τ ^ 2 := by
            rw [div_le_iff₀ (by linarith)]
            have : 0 ≤ τ ^ 2 := by positivity
            nlinarith
          have hq2 : (Real.log (W₀ : ℝ) / Real.log (H : ℝ)) ^ 2 ≤ 4 * τ ^ 4 := by
            have := pow_le_pow_left₀ (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W₀))) (by linarith)) hq 2
            linarith
          calc (S₂.card : ℝ) * ((H : ℝ) * Real.log (X : ℝ))⁻¹
              ≤ (4000 * (H : ℝ) * (Real.log (W₀ : ℝ) / Real.log (H : ℝ)) ^ 2) * ((H : ℝ) * Real.log (X : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right htl (by positivity)
            _ = 4000 * (Real.log (W₀ : ℝ) / Real.log (H : ℝ)) ^ 2 / Real.log (X : ℝ) := by field_simp
            _ ≤ (16000 * τ ^ 4) / Real.log (X : ℝ) := div_le_div_of_nonneg_right (by linarith) (by linarith)
            _ ≤ τ / (4 * Real.log (X : ℝ)) := by
                rw [div_le_div_iff₀ (by linarith) (by linarith)]
                have hτ3 : 64000 * τ ^ 3 ≤ 1 := by nlinarith
                nlinarith
      _ = (scales.card : ℝ≥0∞) * ENNReal.ofReal (τ / (4 * Real.log (X : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (scales.card : ℝ) * (τ / (4 * Real.log (X : ℝ)))
              ≤ (4 * Real.log (X : ℝ)) * (τ / (4 * Real.log (X : ℝ))) :=
                mul_le_mul_of_nonneg_right hsc_card (by positivity)
            _ = τ := by field_simp
  -- Part 3: small `smoothPart` with `badW`
  have hp3 : nuX X (fun n => ∃ a ∈ scales, 2 ^ a ≤ n ∧ n < 2 ^ (a + 1) ∧ (smoothPart W₀ (n + c)) ^ 2 < 2 ^ a ∧
        badW X Y k₀ τ (smoothPart W₀ (n + c))) ≤
      ENNReal.ofReal ((2359296 / c1Sec4) * Real.exp (-c1Sec4 * (k₀ : ℝ))) := by
    refine (nuX_exists_le _ _).trans ?_
    calc _ ≤ ∑ _a ∈ scales, ENNReal.ofReal (147456 / Real.log (X : ℝ)) *
            ENNReal.ofReal ((4 / c1Sec4) * Real.exp (-c1Sec4 * (k₀ : ℝ))) := by
          refine Finset.sum_le_sum fun a ha => ?_
          let H := 2 ^ a
          have hH_pos : 0 < H := pow_pos (by norm_num) a
          have hH_r : (0 : ℝ) < H := by exact_mod_cast hH_pos
          have h2H_eq : 2 ^ (a + 1) = 2 * H := by dsimp [H]; rw [pow_succ]; ring
          set Sset := (Finset.Icc 1 H).filter (fun s => IsSmooth (lowPrimes X τ 0) s ∧ badW X Y k₀ τ s ∧ s ^ 2 < H)
          have hcov_s : nuX X (fun n => H ≤ n ∧ n < 2 ^ (a + 1) ∧ (smoothPart W₀ (n + c)) ^ 2 < H ∧
                badW X Y k₀ τ (smoothPart W₀ (n + c))) ≤
              ∑ s ∈ Sset, nuX X (fun n => H ≤ n ∧ n < 2 * H ∧ smoothPart W₀ (n + c) = s) := by
            refine (nuX_mono fun n _ _ ⟨h1, h2, h3, h4⟩ => ?_).trans (nuX_exists_le _ _)
            set s := smoothPart W₀ (n + c)
            have hs_sm : IsSmooth (lowPrimes X τ 0) s := smoothPart_isSmooth W₀ (n + c)
            have hs_le : s ≤ H := by
              have : s ≤ s ^ 2 := by nlinarith [hs_sm.1]
              omega
            exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_sm.1, hs_le⟩, hs_sm, h4, h3⟩,
              h1, h2H_eq ▸ h2, rfl⟩
          refine hcov_s.trans ?_
          calc _ ≤ ∑ s ∈ Sset, ENNReal.ofReal (147456 / Real.log (X : ℝ)) * geoWeight (lowPrimes X τ 0) s := by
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
                rw [geoWeight_eq_inv_mul_prod (fun _ hp => lowPrimes_prime hp) hs_sm, lowPrimes,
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
            _ = ENNReal.ofReal (147456 / Real.log (X : ℝ)) * ∑ s ∈ Sset, geoWeight (lowPrimes X τ 0) s :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ _ := by
                refine mul_le_mul_right ?_ _
                calc ∑ s ∈ Sset, geoWeight (lowPrimes X τ 0) s
                    = ∑ s ∈ Sset, if badW X Y k₀ τ s then geoWeight (lowPrimes X τ 0) s else 0 :=
                      Finset.sum_congr rfl fun s hs => by simp [(Finset.mem_filter.mp hs).2.2.1]
                  _ ≤ ∑' s : ℕ, if badW X Y k₀ τ s then geoWeight (lowPrimes X τ 0) s else 0 := sum_le_tsum Sset
                  _ ≤ _ := hgeo_badW
      _ = (scales.card : ℝ≥0∞) * (ENNReal.ofReal (147456 / Real.log (X : ℝ)) *
            ENNReal.ofReal ((4 / c1Sec4) * Real.exp (-c1Sec4 * (k₀ : ℝ)))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hrest : 0 ≤ (4 / c1Sec4) * Real.exp (-c1Sec4 * (k₀ : ℝ)) := by have := c1Sec4_pos; positivity
          have h1 : (scales.card : ℝ) * (147456 / Real.log (X : ℝ)) ≤ 4 * 147456 := by
            calc _ ≤ (4 * Real.log (X : ℝ)) * (147456 / Real.log (X : ℝ)) :=
                  mul_le_mul_of_nonneg_right hsc_card (by positivity)
              _ = 4 * 147456 := by field_simp
          calc (scales.card : ℝ) * (147456 / Real.log (X : ℝ) * ((4 / c1Sec4) * Real.exp (-c1Sec4 * (k₀ : ℝ))))
              = ((scales.card : ℝ) * (147456 / Real.log (X : ℝ))) * ((4 / c1Sec4) * Real.exp (-c1Sec4 * (k₀ : ℝ))) := by ring
            _ ≤ (4 * 147456) * ((4 / c1Sec4) * Real.exp (-c1Sec4 * (k₀ : ℝ))) := mul_le_mul_of_nonneg_right h1 hrest
            _ = _ := by ring
  refine hsplit.trans ((add_le_add (add_le_add hp1 hp2) hp3).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) hτ0.le,
    ← ENNReal.ofReal_add (by positivity) (by have := c1Sec4_pos; positivity)]
  refine ENNReal.ofReal_le_ofReal (by linarith)

/-! ### 5. Main Section 4 theorem (4) -/

def isUsable (X : ℕ) (τ : ℝ) (i m n c : ℕ) : Prop :=
  isRegular X τ i m n c ∧ isSingleton X τ i m

def badSec4 (X Y c k₀ : ℕ) (Q : Finset ℕ) (τ : ℝ) (n : ℕ) : Prop :=
  open Classical in
  ∃ k ∈ Finset.Icc k₀ (marker X Y τ (maxMatch Q c n) n),
    (((Finset.Icc 1 k).filter (fun i => isUsable X τ i (maxMatch Q c n) n c)).card : ℝ) <
      gammaConst * (k : ℝ)

noncomputable def c4Sec4 : ℝ := 3 + cHighConst * (2 / c1Sec4) + 2359296 / c1Sec4

theorem nuX_badSec4_le {X Y c k₀ : ℕ} {Q Q₀ : Finset ℕ} {τ : ℝ}
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 100)
    (hk0 : 1 ≤ k₀) (hK1 : 1 ≤ KBlocks X Y τ) :
    nuX X (fun n => inTail Q Q₀ c n ∧ badSec4 X Y c k₀ Q τ n) ≤
      ENNReal.ofReal (c4Sec4 * (τ + Real.exp (-c1Sec4 * (k₀ : ℝ)))) := by
  classical
  have hsub : nuX X (fun n => inTail Q Q₀ c n ∧ badSec4 X Y c k₀ Q τ n) ≤
      nuX X (fun n => (inTail Q Q₀ c n ∧ badSingletons X Y c k₀ Q τ n) ∨ badW X Y k₀ τ (n + c)) := by
    refine nuX_mono fun n hn1 hnX ⟨ht, hb4⟩ => ?_
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨hns, hnw⟩
    have hns' : ¬ badSingletons X Y c k₀ Q τ n := fun h => hns ht h
    rcases hb4 with ⟨k, hkI, hus_lt⟩
    rcases Finset.mem_Icc.mp hkI with ⟨hk0k, hkj⟩
    have hkK : k ≤ KBlocks X Y τ := hkj.trans (marker_le_K _ _ _ _ _)
    set m := maxMatch Q c n
    have hsp := maxMatch_spec ht
    have hsing_ge : kappaConst * (k : ℝ) / 2 ≤
        (((Finset.Icc 1 k).filter (fun i => isHighSingleton X τ i m)).card : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hns' ⟨k, hkI, hlt⟩
    have hW_le : (((Finset.range (k + 1)).filter
        (fun r => (DConst : ℝ) / 2 < blockLogSum (lowPrimes X τ r) (yScale X τ r) (n + c))).card : ℝ) ≤
        kappaConst * (k : ℝ) / 16 := by
      by_contra hlt; push Not at hlt
      exact hnw ⟨k, Finset.mem_Icc.mpr ⟨hk0k, hkK⟩, hlt⟩
    set B₀ := (Finset.Icc 1 k).filter (fun i => (DConst : ℝ) / 2 < blockLogSum (lowPrimes X τ i) (yScale X τ i) (n + c))
    set B₁ := (Finset.Icc 1 k).filter (fun i => (DConst : ℝ) / 2 < blockLogSum (lowPrimes X τ (i - 1)) (yScale X τ (i - 1)) (n + c))
    set Ball := (Finset.range (k + 1)).filter (fun r => (DConst : ℝ) / 2 < blockLogSum (lowPrimes X τ r) (yScale X τ r) (n + c))
    have hB0_le : B₀.card ≤ Ball.card := Finset.card_le_card fun i hi => by
      rcases Finset.mem_filter.mp hi with ⟨hI, hW⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hI).2; omega), hW⟩
    have hB1_le : B₁.card ≤ Ball.card := by
      refine Finset.card_le_card_of_injOn (fun i => i - 1) ?_ ?_
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hI, hW⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; have := (Finset.mem_Icc.mp hI).2; omega), hW⟩
      · intro i₁ h₁ i₂ h₂ heq
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h₁).1).1
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h₂).1).1
        dsimp at heq; omega
    have hcov_s : (Finset.Icc 1 k).filter (fun i => isHighSingleton X τ i m) ⊆
        (Finset.Icc 1 k).filter (fun i => isUsable X τ i m n c) ∪ (B₀ ∪ B₁) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiI, hhs⟩
      rcases Finset.mem_Icc.mp hiI with ⟨hi1, hik⟩
      by_cases h0 : (DConst : ℝ) / 2 < blockLogSum (lowPrimes X τ i) (yScale X τ i) (n + c)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI, h0⟩))
      by_cases h1 : (DConst : ℝ) / 2 < blockLogSum (lowPrimes X τ (i - 1)) (yScale X τ (i - 1)) (n + c)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiI, h1⟩))
      push Not at h0 h1
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI, ?_, isHighSingleton_imp_isSingleton hhs⟩)
      -- Prove `isRegular X τ i m n c`
      rcases hhs with ⟨p, hpB, hp_gt, hmp⟩
      set d := restrictSmooth (highPrimes X τ (i - 1)) m
      have hd_pos : 0 < d := restrictSmooth_pos (fun _ hq => highPrimes_prime hq) m
      have hdisj : Disjoint (highPrimes X τ (i - 1)) (blockPrimes X τ i) :=
        Finset.disjoint_left.mpr fun q hqh hqb => (Finset.mem_sdiff.mp hqh).2 (Finset.mem_sdiff.mp hqb).1
      have hsub_X : highPrimes X τ (i - 1) ∪ blockPrimes X τ i ⊆ Nat.primesLE X :=
        Finset.union_subset Finset.sdiff_subset (blockPrimes_subset_primesLE (by omega) hτ0.le (by linarith) i)
      have hdp_dvd : d * p ∣ m := by
        rw [← hmp, ← restrictSmooth_union hdisj]
        exact restrictSmooth_dvd (fun _ hq => (Nat.mem_primesLE.mp (hsub_X hq)).2) m
      have hdp_le_n : d * p ≤ n := (Nat.le_of_dvd hsp.1 hdp_dvd).trans hsp.2.1
      have hp_le_h : p ≤ n / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rwa [mul_comm])
      have hyi_ge2 : (2 : ℝ) ≤ yScale X τ i :=
        yScale_ge_two_of_le_KBlocks hY (by omega) hτ0.le hK1 (hik.trans hkK)
      have hyim_ge2 : (2 : ℝ) ≤ yScale X τ (i - 1) :=
        yScale_ge_two_of_le_KBlocks hY (by omega) hτ0.le hK1 (by omega)
      have hh_gt_D : (yScale X τ i) ^ DConst < ((n / d : ℕ) : ℝ) :=
        hp_gt.trans_le (by exact_mod_cast hp_le_h)
      refine ⟨?_, ?_, ?_⟩
      · exact (pow_le_pow_right₀ (by linarith) (by have := DConst_ge_16; omega)).trans hh_gt_D.le
      · -- `n / d ≤ yScale (i - 1) ^ RConst`
        have hmb := (marker_pos_bounds (by omega : 1 ≤ marker X Y τ m n)).1
        have hy_le : yScale X τ (marker X Y τ m n - 1) ≤ yScale X τ (i - 1) :=
          yScale_anti (by omega) hτ0.le (by omega)
        have hm_sm : IsSmooth (Nat.primesLE X) m := isSmooth_of_le hsp.1 (hsp.2.1.trans hnX)
        have hleX : ⌊yScale X τ (i - 1)⌋₊ ≤ X := Nat.floor_le_of_le
          ((yScale_anti (by omega) hτ0.le (Nat.zero_le _)).trans (yScale_zero_le (by omega) hτ0.le (by linarith)))
        have hsubL : lowPrimes X τ (i - 1) ⊆ Nat.primesLE X := fun q hq =>
          Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hq).1.trans hleX, (Nat.mem_primesLE.mp hq).2⟩
        have hm_fac : d * smoothPart ⌊yScale X τ (i - 1)⌋₊ m = m := by
          change restrictSmooth (highPrimes X τ (i - 1)) m * restrictSmooth (lowPrimes X τ (i - 1)) m = m
          have hdisjL : Disjoint (highPrimes X τ (i - 1)) (lowPrimes X τ (i - 1)) := Finset.sdiff_disjoint
          have hunL : highPrimes X τ (i - 1) ∪ lowPrimes X τ (i - 1) = Nat.primesLE X :=
            Finset.sdiff_union_of_subset hsubL
          rw [← restrictSmooth_union hdisjL, hunL,
            restrictSmooth_eq_self (fun _ hq => (Nat.mem_primesLE.mp hq).2) hm_sm]
        have hsm_le : smoothPart ⌊yScale X τ (i - 1)⌋₊ m ≤ smoothPart ⌊yScale X τ (i - 1)⌋₊ (n + c) := by
          refine Nat.le_of_dvd (smoothPart_pos _ _) ?_
          rw [← Nat.factorization_le_iff_dvd (smoothPart_pos _ _).ne' (smoothPart_pos _ _).ne']
          intro q; rw [factorization_smoothPart, factorization_smoothPart]
          by_cases hq : q ∈ Nat.primesLE ⌊yScale X τ (i - 1)⌋₊
          · simp only [hq, ↓reduceIte]
            exact (Nat.factorization_le_iff_dvd (Nat.one_le_iff_ne_zero.mp hsp.1) (by omega)).mpr hsp.2.2.1 q
          · simp [hq]
        have hh_le : ((n / d : ℕ) : ℝ) ≤ yScale X τ (i - 1) * (smoothPart ⌊yScale X τ (i - 1)⌋₊ (n + c) : ℝ) := by
          have hd_r : (0 : ℝ) < d := by exact_mod_cast hd_pos
          have h1' : (d : ℝ) * ((n / d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n d
          have h2' : (n : ℝ) ≤ (m : ℝ) * yScale X τ (i - 1) := by
            have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
          have h3' : (m : ℝ) ≤ (d : ℝ) * (smoothPart ⌊yScale X τ (i - 1)⌋₊ (n + c) : ℝ) := by
            have : m ≤ d * smoothPart ⌊yScale X τ (i - 1)⌋₊ (n + c) := by
              rw [← hm_fac]; exact Nat.mul_le_mul_left d hsm_le
            exact_mod_cast this
          have hy_nn : 0 ≤ yScale X τ (i - 1) := (yScale_pos _ _ _).le
          nlinarith
        refine hh_le.trans ?_
        rw [← Real.log_le_log_iff (by have := smoothPart_pos ⌊yScale X τ (i - 1)⌋₊ (n + c); positivity) (by positivity),
          Real.log_mul (by linarith) (by exact_mod_cast (smoothPart_pos _ _).ne'),
          log_smoothPart_eq_sum, Real.log_pow]
        have hlogy_pos : 0 < Real.log (yScale X τ (i - 1)) :=
          lt_of_lt_of_le (by norm_num) (half_le_log_two.trans (Real.log_le_log (by norm_num) hyim_ge2))
        unfold blockLogSum lowPrimes at h1
        rw [div_le_iff₀ hlogy_pos] at h1
        have hDR : (DConst : ℝ) ≤ (RConst : ℝ) := by exact_mod_cast DConst_le_RConst
        have hD16 : (16 : ℝ) ≤ (DConst : ℝ) := by exact_mod_cast DConst_ge_16
        nlinarith
      · -- `e ^ 2 ≤ n / d`
        set e := smoothPart ⌊yScale X τ i⌋₊ (n + c)
        have he_pos : 0 < e := smoothPart_pos _ _
        have hlog_e : Real.log ((e : ℝ) ^ 2) ≤ Real.log ((yScale X τ i) ^ DConst) := by
          rw [Real.log_pow, Real.log_pow, log_smoothPart_eq_sum]
          have hlogy_pos : 0 < Real.log (yScale X τ i) :=
            lt_of_lt_of_le (by norm_num) (half_le_log_two.trans (Real.log_le_log (by norm_num) hyi_ge2))
          unfold blockLogSum lowPrimes at h0
          rw [div_le_iff₀ hlogy_pos] at h0
          push_cast; linarith
        have he2_lt : (e : ℝ) ^ 2 < ((n / d : ℕ) : ℝ) :=
          ((Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_e).trans_lt hh_gt_D
        have : e ^ 2 < n / d := by exact_mod_cast he2_lt
        exact this.le
    have hcard := (Finset.card_le_card hcov_s).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hcard_r : (((Finset.Icc 1 k).filter (fun i => isHighSingleton X τ i m)).card : ℝ) ≤
        (((Finset.Icc 1 k).filter (fun i => isUsable X τ i m n c)).card : ℝ) +
        (B₀.card : ℝ) + (B₁.card : ℝ) := by
      have : (((Finset.Icc 1 k).filter (fun i => isHighSingleton X τ i m)).card : ℝ) ≤
          (((Finset.Icc 1 k).filter (fun i => isUsable X τ i m n c)).card + (B₀.card + B₁.card) : ℕ) :=
        by exact_mod_cast hcard
      push_cast at this; linarith
    have hB0_r : (B₀.card : ℝ) ≤ Ball.card := by exact_mod_cast hB0_le
    have hB1_r : (B₁.card : ℝ) ≤ Ball.card := by exact_mod_cast hB1_le
    unfold gammaConst at hus_lt
    linarith
  refine hsub.trans ((nuX_or_le _ _).trans ?_)
  refine (add_le_add (nuX_badSingletons_le hX hY hτ0 hτ1 hk0) (nuX_badW_le hX hY hτ0 hτ1 hk0 hK1)).trans ?_
  have hc1p := c1Sec4_pos
  have hcH : 0 ≤ cHighConst := by unfold cHighConst; positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold c4Sec4
  have he_nn : 0 ≤ Real.exp (-c1Sec4 * (k₀ : ℝ)) := (Real.exp_pos _).le
  have h1 : 0 ≤ cHighConst * (2 / c1Sec4) := by positivity
  have h2 : 0 ≤ (2359296 : ℝ) / c1Sec4 := by positivity
  nlinarith

end Erdos25Sec4
