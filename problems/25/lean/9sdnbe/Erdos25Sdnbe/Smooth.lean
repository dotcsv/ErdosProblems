/-
Copyright 2026 Formalization of Erdős Problem 25 (Smooth-Part Bounds).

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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth-Part Estimates (Section 2, Equation (2) of `25/4g4rzh`)

Proves unconditionally, with explicit constants, both smooth-part bounds for
`h ∈ [H, 2H)` and shift `c : ℕ` (so `h + c ≥ 1`), assuming `W ≥ 2` and `W ^ 10 ≤ 2 * H`:
1. `smooth_part_pointwise`: for `W`-smooth `s ≥ 1` with `s ^ 2 ≤ 2 * H`,
   `#{h ∈ [H, 2H) : smoothPart W (h + c) = s} ≤ 6 * H / (s * log W)`.
2. `smooth_part_tail`:
   `#{h ∈ [H, 2H) : H ≤ (smoothPart W (h + c)) ^ 2} ≤ 4000 * H * (log W / log H) ^ 2`.
-/

@[expose] public section

open Finset Erdos25Arith

namespace Erdos25Smooth

/-- A positive natural number whose prime factors all lie in `S`. -/
def IsSmooth (S : Finset ℕ) (m : ℕ) : Prop :=
  0 < m ∧ ∀ p ∈ m.primeFactors, p ∈ S

/-- The `W`-smooth part of `m`: product of `p^{v_p(m)}` over primes `p ≤ W`. -/
def smoothPart (W m : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE W, p ^ m.factorization p

lemma smoothPart_pos (W m : ℕ) : 0 < smoothPart W m :=
  Finset.prod_pos fun _p hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _

lemma smoothPart_dvd (W m : ℕ) : smoothPart W m ∣ m := by
  by_cases hm : m = 0
  · subst hm; exact dvd_zero _
  have h1 : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    Nat.prod_factorization_pow_eq_self hm
  have hsub : Nat.primesLE W ∩ m.primeFactors ⊆ m.primeFactors := Finset.inter_subset_right
  have heq : smoothPart W m = ∏ p ∈ Nat.primesLE W ∩ m.primeFactors, p ^ m.factorization p := by
    unfold smoothPart
    symm
    refine Finset.prod_subset Finset.inter_subset_left fun p hp hnot => ?_
    have hnot' : p ∉ m.primeFactors := fun h => hnot (Finset.mem_inter.mpr ⟨hp, h⟩)
    rw [Nat.mem_primeFactors] at hnot'
    have h0 : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
      hnot' ⟨(Nat.mem_primesLE.mp hp).2, hd, hm⟩
    simp [h0]
  rw [heq]
  exact (Finset.prod_dvd_prod_of_subset (Nat.primesLE W ∩ m.primeFactors) m.primeFactors (fun p => p ^ m.factorization p) hsub).trans (dvd_of_eq h1)

lemma factorization_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (e : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ S, q ^ e q).factorization p = if p ∈ S then e p else 0 := by
  have hfs : ∀ (T : Finset ℕ) (F : ℕ → ℕ →₀ ℕ), (∑ q ∈ T, F q) p = ∑ q ∈ T, F q p := by
    intro T F
    induction T using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => simp
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (hS q hq).ne_zero), hfs]
  have hterm : ∀ q ∈ S, (q ^ e q).factorization p = if q = p then e p else 0 := by
    intro q hq
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul, (hS q hq).factorization,
      Finsupp.single_apply]
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [hqp, Ne.symm hqp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

lemma factorization_smoothPart (W m p : ℕ) :
    (smoothPart W m).factorization p = if p ∈ Nat.primesLE W then m.factorization p else 0 :=
  factorization_prod_primes _ (fun _ hq => (Nat.mem_primesLE.mp hq).2) _ p

lemma smoothPart_isSmooth (W m : ℕ) : IsSmooth (Nat.primesLE W) (smoothPart W m) := by
  refine ⟨smoothPart_pos W m, fun p hp => ?_⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_smoothPart] at hp
  by_contra hnot
  simp [hnot] at hp

lemma smoothPart_eq_self_of_isSmooth {W s : ℕ} (hs : IsSmooth (Nat.primesLE W) s) :
    smoothPart W s = s := by
  have h1 : ∏ p ∈ s.primeFactors, p ^ s.factorization p = s :=
    Nat.prod_factorization_pow_eq_self hs.1.ne'
  unfold smoothPart
  refine Eq.trans ?_ h1
  symm
  refine Finset.prod_subset (s₁ := s.primeFactors) (s₂ := Nat.primesLE W)
    (f := fun p => p ^ s.factorization p) hs.2 fun p hp hnot => ?_
  rw [Nat.mem_primeFactors] at hnot
  have h0 : s.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
    hnot ⟨(Nat.mem_primesLE.mp hp).2, hd, hs.1.ne'⟩
  simp [h0]

lemma smoothPart_eq_iff {W m s : ℕ} (hm : 0 < m) :
    smoothPart W m = s ↔ IsSmooth (Nat.primesLE W) s ∧ s ∣ m ∧ IsRough W ((m / s : ℕ) : ℤ) := by
  constructor
  · rintro rfl
    refine ⟨smoothPart_isSmooth W m, smoothPart_dvd W m, fun p hp hpW hdvd => ?_⟩
    have hdvd_nat : p ∣ m / smoothPart W m := Int.ofNat_dvd.mp hdvd
    have hsp_ne : smoothPart W m ≠ 0 := (smoothPart_pos W m).ne'
    have hq_ne : m / smoothPart W m ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hm (smoothPart_dvd W m)) (smoothPart_pos W m)).ne'
    have hfac := Nat.factorization_div (smoothPart_dvd W m)
    have hfp : (m / smoothPart W m).factorization p = 0 := by
      rw [hfac, Finsupp.tsub_apply, factorization_smoothPart]
      simp only [Nat.mem_primesLE.mpr ⟨hpW, hp⟩, ↓reduceIte, Nat.sub_self]
    have hpos : 0 < (m / smoothPart W m).factorization p :=
      hp.factorization_pos_of_dvd hq_ne hdvd_nat
    omega
  · rintro ⟨hs, hsm, hrough⟩
    have hq_ne : m / s ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm hsm) hs.1).ne'
    apply Nat.eq_of_factorization_eq (smoothPart_pos W m).ne' hs.1.ne'
    intro p
    rw [factorization_smoothPart]
    by_cases hpW : p ∈ Nat.primesLE W
    · simp only [hpW, ↓reduceIte]
      have hfac := Nat.factorization_div hsm
      have hpr := (Nat.mem_primesLE.mp hpW).2
      have hq0 : (m / s).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hrough p hpr (Nat.mem_primesLE.mp hpW).1 (Int.ofNat_dvd.mpr hd)
      have hmul := Nat.factorization_mul hs.1.ne' hq_ne
      have hms : s * (m / s) = m := Nat.mul_div_cancel' hsm
      rw [← hms, hmul, add_apply, hq0, add_zero]
    · simp only [hpW, ↓reduceIte]
      by_contra hne
      exact hpW (hs.2 p (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (Ne.symm hne)))

/-- Pointwise smooth-part bound (2b) of `25/4g4rzh` (covering both `s² ≤ H` and `s² ≤ 2H`). -/
theorem smooth_part_pointwise (H W c s : ℕ) (hW : 2 ≤ W) (hH : W ^ 10 ≤ 2 * H)
    (hs1 : 1 ≤ s) (hs2 : s ^ 2 ≤ 2 * H) :
    (((Finset.Ico H (2 * H)).filter (fun h => smoothPart W (h + c) = s)).card : ℝ) ≤
      6 * (H : ℝ) / ((s : ℝ) * Real.log (W : ℝ)) := by
  classical
  have hH_pos : 512 ≤ H := by
    have : 2 ^ 10 ≤ W ^ 10 := Nat.pow_le_pow_left hW 10
    omega
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
  have hsr : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hWr : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hlogW_pos : 0 < Real.log (W : ℝ) := Real.log_pos (by linarith)
  have hlogW_le : Real.log (W : ℝ) ≤ (W : ℝ) := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  let a : ℤ := ((H + c) / s : ℕ)
  let L : ℕ := H / s + 2
  have hcard_le : ((Finset.Ico H (2 * H)).filter (fun h => smoothPart W (h + c) = s)).card ≤
      ((Finset.Ico a (a + (L : ℤ))).filter (IsRough W)).card := by
    refine Finset.card_le_card_of_injOn (fun h => (((h + c) / s : ℕ) : ℤ)) ?_ ?_
    · intro h hh
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hh ⊢
      rcases hh with ⟨⟨hH1, hH2⟩, hsm⟩
      have hiff := (smoothPart_eq_iff (by omega : 0 < h + c)).mp hsm
      refine ⟨⟨?_, ?_⟩, hiff.2.2⟩
      · dsimp only [a]; exact_mod_cast Nat.div_le_div_right (c := s) (by omega : H + c ≤ h + c)
      · dsimp only [a, L]
        have hd1 : s * ((H + c) / s) ≤ H + c := Nat.mul_div_le (H + c) s
        have hd2 : H + c < s * ((H + c) / s + 1) := by
          have := Nat.lt_mul_div_succ (H + c) hs1; nlinarith
        have hd3 : H < s * (H / s + 1) := by
          have := Nat.lt_mul_div_succ H hs1; nlinarith
        have hlt_nat : (h + c) / s < (H + c) / s + (H / s + 2) := by
          refine Nat.div_lt_of_lt_mul ?_
          nlinarith
        exact_mod_cast hlt_nat
    · intro h₁ hh₁ h₂ hh₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hh₁ hh₂
      have hd1 := ((smoothPart_eq_iff (by omega : 0 < h₁ + c)).mp hh₁.2).2.1
      have hd2 := ((smoothPart_eq_iff (by omega : 0 < h₂ + c)).mp hh₂.2).2.1
      have heq_nat : (h₁ + c) / s = (h₂ + c) / s := Int.ofNat.inj heq
      have hmul : h₁ + c = h₂ + c := by
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq_nat]
      omega
  have hsieve := selberg_sieve_Ico a L W hW
  have hL_le : (L : ℝ) ≤ (H : ℝ) / (s : ℝ) + 2 := by
    dsimp only [L]; push_cast
    have : ((H / s : ℕ) : ℝ) ≤ (H : ℝ) / (s : ℝ) := Nat.cast_div_le
    linarith
  have hH_div_s_sq : (W : ℝ) ^ 10 ≤ 2 * (H : ℝ) := by exact_mod_cast hH
  have hs2r : (s : ℝ) ^ 2 ≤ 2 * (H : ℝ) := by exact_mod_cast hs2
  have hHs_ge : (W : ℝ) ^ 5 / 2 ≤ (H : ℝ) / (s : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hsr]
    have hsq_le : ((W : ℝ) ^ 5 * (s : ℝ)) ^ 2 ≤ (2 * (H : ℝ)) ^ 2 := by
      have : (W : ℝ) ^ 10 * (s : ℝ) ^ 2 ≤ (2 * (H : ℝ)) * (2 * (H : ℝ)) :=
        mul_le_mul hH_div_s_sq hs2r (by positivity) (by positivity)
      nlinarith
    nlinarith [sq_nonneg ((W : ℝ) ^ 5 * (s : ℝ)), show 0 ≤ (W : ℝ) ^ 5 * (s : ℝ) by positivity]
  have hW5_ge : (32 : ℝ) ≤ (W : ℝ) ^ 5 := by
    have : (2 : ℝ) ^ 5 ≤ (W : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hWr 5
    linarith
  have hW4_le : (W : ℝ) ^ 4 ≤ 2 * (H : ℝ) / ((s : ℝ) * Real.log (W : ℝ)) := by
    have h1 : (W : ℝ) ^ 4 * Real.log (W : ℝ) ≤ (W : ℝ) ^ 5 := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ W by linarith) 4]
    rw [le_div_iff₀ (by positivity)]
    have h2 : (W : ℝ) ^ 5 * (s : ℝ) ≤ 2 * (H : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hsr] at hHs_ge; linarith
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ W by linarith) 4]
  have h2_le : (2 : ℝ) ≤ (H : ℝ) / (s : ℝ) := by linarith
  have hmain_le : 2 * (L : ℝ) / Real.log (W : ℝ) ≤ 4 * (H : ℝ) / ((s : ℝ) * Real.log (W : ℝ)) := by
    rw [div_le_div_iff₀ hlogW_pos (by positivity)]
    have hLs : (L : ℝ) * (s : ℝ) ≤ 2 * (H : ℝ) := by
      have h1 : (L : ℝ) ≤ 2 * ((H : ℝ) / (s : ℝ)) := by linarith
      have := mul_le_mul_of_nonneg_right h1 hsr.le
      rwa [mul_div_assoc', div_mul_cancel₀ _ hsr.ne'] at this
    nlinarith
  have hcard_r : (((Finset.Ico H (2 * H)).filter (fun h => smoothPart W (h + c) = s)).card : ℝ) ≤
      (((Finset.Ico a (a + (L : ℤ))).filter (IsRough W)).card : ℝ) := Nat.cast_le.mpr hcard_le
  have hadd6 : 4 * (H : ℝ) / ((s : ℝ) * Real.log (W : ℝ)) + 2 * (H : ℝ) / ((s : ℝ) * Real.log (W : ℝ)) = 6 * (H : ℝ) / ((s : ℝ) * Real.log (W : ℝ)) := by ring
  linarith

private lemma sum_mul_pow_inv_le (p : ℕ) (hp : 2 ≤ p) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) / ((p : ℝ) ^ m) ≤ (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hstrong : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, (m : ℝ) / ((p : ℝ) ^ m) ≤
      (p : ℝ) / ((p : ℝ) - 1) ^ 2 - (((N : ℝ) + 1) * (p : ℝ) - (N : ℝ)) / (((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hstep : (((k : ℝ) + 1) / (p : ℝ) ^ (k + 1)) =
          (((k : ℝ) + 1) * (p : ℝ) - (k : ℝ)) / (((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ k) -
          ((((k + 1 : ℕ) : ℝ) + 1) * (p : ℝ) - ((k + 1 : ℕ) : ℝ)) / (((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ (k + 1)) := by
        push_cast
        have hpk : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k hp_pos.ne'
        have hpk1 : (p : ℝ) ^ (k + 1) = (p : ℝ) ^ k * (p : ℝ) := pow_succ _ k
        rw [hpk1]
        field_simp [hp_pos.ne', hp1_pos.ne', hpk]
        ring
      push_cast at *
      linarith
  have hrem_nn : 0 ≤ (((M : ℝ) + 1) * (p : ℝ) - (M : ℝ)) / (((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ M) := by
    apply div_nonneg _ (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  linarith [hstrong M]

/-- Tail smooth-part bound (2a) of `25/4g4rzh` (covering `W ≥ 2`, `W ^ 10 ≤ 2 * H`). -/
theorem smooth_part_tail (H W c : ℕ) (hW : 2 ≤ W) (hH : W ^ 10 ≤ 2 * H) :
    (((Finset.Ico H (2 * H)).filter (fun h => H ≤ (smoothPart W (h + c)) ^ 2)).card : ℝ) ≤
      4000 * (H : ℝ) * (Real.log (W : ℝ) / Real.log (H : ℝ)) ^ 2 := by
  have hH_pos : 512 ≤ H := by
    have : 2 ^ 10 ≤ W ^ 10 := Nat.pow_le_pow_left hW 10
    omega
  have hHr : (512 : ℝ) ≤ H := by exact_mod_cast hH_pos
  have hWr : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogW_ge : (1 : ℝ) / 2 ≤ Real.log (W : ℝ) :=
    hlog2_ge.trans (Real.log_le_log (by norm_num) hWr)
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hlogW_pos : 0 < Real.log (W : ℝ) := by linarith
  let P := Nat.primesLE W
  let ap : ℕ → ℕ := fun p => Nat.log p (2 * H)
  let pairs : Finset (Sigma fun _ : ℕ => ℕ) := P.sigma (fun p => Finset.Icc 1 (ap p))
  let L : ℕ → ℝ := fun h =>
    ∑ x ∈ pairs, if x.1 ^ x.2 ∣ h + c then Real.log (x.1 : ℝ) else 0
  have hL_eq : ∀ h ∈ Finset.Ico H (2 * H),
      L h = ∑ p ∈ P, ((min ((h + c).factorization p) (ap p) : ℕ) : ℝ) * Real.log (p : ℝ) := by
    intro h hh
    have hhc_pos : 0 < h + c := by have := (Finset.mem_Ico.mp hh).1; omega
    simp only [L, pairs, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (Nat.mem_primesLE.mp hp).2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : (Finset.Icc 1 (ap p)).filter (fun a => p ^ a ∣ h + c) =
        Finset.Icc 1 (min ((h + c).factorization p) (ap p)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, hpr.pow_dvd_iff_le_factorization hhc_pos.ne']
      omega
    rw [hfilt, Nat.card_Icc]; simp
  -- Step 1: if smoothPart W (h + c)^2 ≥ H then L h ≥ (log H) / 2
  have hL_ge : ∀ h ∈ (Finset.Ico H (2 * H)).filter (fun h => H ≤ (smoothPart W (h + c)) ^ 2),
      Real.log (H : ℝ) / 2 ≤ L h := by
    intro h hh
    rcases Finset.mem_filter.mp hh with ⟨hhI, hsq⟩
    rw [hL_eq h hhI]
    by_cases hbig : ∃ p ∈ P, ap p ≤ (h + c).factorization p
    · rcases hbig with ⟨p, hp, hle⟩
      have hpr := (Nat.mem_primesLE.mp hp).2
      have hpr_r : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hle_W : (p : ℝ) ≤ W := by exact_mod_cast (Nat.mem_primesLE.mp hp).1
      have hsingle : ((ap p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
          ∑ q ∈ P, ((min ((h + c).factorization q) (ap q) : ℕ) : ℝ) * Real.log (q : ℝ) := by
        rw [← Nat.min_eq_right hle]
        exact Finset.single_le_sum (f := fun q => ((min ((h + c).factorization q) (ap q) : ℕ) : ℝ) * Real.log (q : ℝ)) (fun q hq => mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.mem_primesLE.mp hq).2.one_le))) hp
      have hpow_gt : 2 * H < p ^ (ap p + 1) := Nat.lt_pow_succ_log_self hpr.one_lt (2 * H)
      have hpow_ge : (2 * (H : ℝ)) ≤ (p : ℝ) ^ (ap p) * (p : ℝ) := by
        rw [← pow_succ]; exact_mod_cast hpow_gt.le
      have hW10 : (W : ℝ) ^ 10 ≤ 2 * (H : ℝ) := by exact_mod_cast hH
      have hH_le_pow : (H : ℝ) ≤ ((p : ℝ) ^ (ap p)) ^ 2 := by
        have hp10 : (p : ℝ) ^ 10 ≤ 2 * (H : ℝ) :=
          (pow_le_pow_left₀ (by linarith) hle_W 10).trans hW10
        have hp2_le : (p : ℝ) ^ 2 ≤ 4 * (H : ℝ) := by
          have : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
          linarith
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ p by linarith) (ap p)]
      have hlog_pow : Real.log (H : ℝ) ≤ 2 * (((ap p : ℕ) : ℝ) * Real.log (p : ℝ)) := by
        have := Real.log_le_log (by linarith) hH_le_pow
        rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at this
      linarith
    · push Not at hbig
      have hsum_eq : ∑ p ∈ P, ((min ((h + c).factorization p) (ap p) : ℕ) : ℝ) * Real.log (p : ℝ) =
          Real.log (smoothPart W (h + c) : ℝ) := by
        unfold smoothPart
        rw [Nat.cast_prod]
        simp_rw [Nat.cast_pow]
        rw [Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp hp).2.ne_zero))]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Real.log_pow, Nat.min_eq_left (hbig p hp).le]
      rw [hsum_eq]
      have hsq_r : (H : ℝ) ≤ (smoothPart W (h + c) : ℝ) ^ 2 := by exact_mod_cast hsq
      have := Real.log_le_log (by linarith) hsq_r
      rw [Real.log_pow, Nat.cast_ofNat] at this
      linarith
  -- Step 2: Markov
  have hmarkov : (((Finset.Ico H (2 * H)).filter (fun h => H ≤ (smoothPart W (h + c)) ^ 2)).card : ℝ) *
      (Real.log (H : ℝ) / 2) ^ 2 ≤ ∑ h ∈ Finset.Ico H (2 * H), L h ^ 2 := by
    calc _ = ∑ _h ∈ (Finset.Ico H (2 * H)).filter (fun h => H ≤ (smoothPart W (h + c)) ^ 2),
              (Real.log (H : ℝ) / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ (Finset.Ico H (2 * H)).filter (fun h => H ≤ (smoothPart W (h + c)) ^ 2), L h ^ 2 :=
          Finset.sum_le_sum fun h hh => sq_le_sq' (by linarith [hL_ge h hh]) (hL_ge h hh)
      _ ≤ ∑ h ∈ Finset.Ico H (2 * H), L h ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  -- Step 3: expand L h ^ 2 and apply multiples-in-interval bound
  have hpairs_pos : ∀ x ∈ pairs, Nat.Prime x.1 ∧ x.1 ≤ W ∧ 1 ≤ x.2 ∧ x.2 ≤ ap x.1 := by
    rintro ⟨p, a⟩ hx
    simp only [pairs, Finset.mem_sigma] at hx
    rcases hx with ⟨hp, ha⟩
    exact ⟨(Nat.mem_primesLE.mp hp).2, (Nat.mem_primesLE.mp hp).1,
      (Finset.mem_Icc.mp ha).1, (Finset.mem_Icc.mp ha).2⟩
  have hexp : ∑ h ∈ Finset.Ico H (2 * H), L h ^ 2 ≤
      (H : ℝ) * (∑ x ∈ pairs, ∑ y ∈ pairs,
        Real.log (x.1 : ℝ) * Real.log (y.1 : ℝ) / ((x.1 ^ x.2).lcm (y.1 ^ y.2) : ℝ)) +
      (∑ x ∈ pairs, Real.log (x.1 : ℝ)) ^ 2 := by
    have hL2 : ∑ h ∈ Finset.Ico H (2 * H), L h ^ 2 =
        ∑ x ∈ pairs, ∑ y ∈ pairs, Real.log (x.1 : ℝ) * Real.log (y.1 : ℝ) *
          (((Finset.Ico H (2 * H)).filter (fun h => (x.1 ^ x.2).lcm (y.1 ^ y.2) ∣ h + c)).card : ℝ) := by
      calc ∑ h ∈ Finset.Ico H (2 * H), L h ^ 2
          = ∑ h ∈ Finset.Ico H (2 * H), ∑ x ∈ pairs, ∑ y ∈ pairs,
              if x.1 ^ x.2 ∣ h + c ∧ y.1 ^ y.2 ∣ h + c then Real.log (x.1 : ℝ) * Real.log (y.1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun h _ => ?_
            simp only [L, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases hx : x.1 ^ x.2 ∣ h + c <;> by_cases hy : y.1 ^ y.2 ∣ h + c <;> simp [hx, hy, mul_comm]
        _ = ∑ x ∈ pairs, ∑ h ∈ Finset.Ico H (2 * H), ∑ y ∈ pairs, _ := Finset.sum_comm
        _ = ∑ x ∈ pairs, ∑ y ∈ pairs, ∑ h ∈ Finset.Ico H (2 * H), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            have hf : (Finset.Ico H (2 * H)).filter (fun h => x.1 ^ x.2 ∣ h + c ∧ y.1 ^ y.2 ∣ h + c) =
                (Finset.Ico H (2 * H)).filter (fun h => (x.1 ^ x.2).lcm (y.1 ^ y.2) ∣ h + c) := by
              ext h; simp only [Finset.mem_filter, Nat.lcm_dvd_iff]
            rw [hf]
    rw [hL2, sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y hy => ?_
    have hx_info := hpairs_pos x hx
    have hy_info := hpairs_pos y hy
    have hM_pos : 0 < (x.1 ^ x.2).lcm (y.1 ^ y.2) :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (pow_ne_zero _ hx_info.1.ne_zero) (pow_ne_zero _ hy_info.1.ne_zero))
    have hshift_card : ((Finset.Ico H (2 * H)).filter (fun h => (x.1 ^ x.2).lcm (y.1 ^ y.2) ∣ h + c)).card =
        ((Finset.Ico ((H + c : ℕ) : ℤ) (((H + c : ℕ) : ℤ) + (H : ℤ))).filter
          (fun n => (((x.1 ^ x.2).lcm (y.1 ^ y.2) : ℕ) : ℤ) ∣ n)).card := by
      refine Finset.card_bij (fun h _ => ((h + c : ℕ) : ℤ)) ?_ ?_ ?_
      · intro h hh; simp only [Finset.mem_filter, Finset.mem_Ico, Int.ofNat_dvd] at hh ⊢
        exact ⟨⟨by omega, by omega⟩, hh.2⟩
      · intro a _ b _ h; omega
      · intro n hn; simp only [Finset.mem_filter, Finset.mem_Ico] at hn
        refine ⟨(n - c).toNat, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, Int.ofNat_dvd.mp (by convert hn.2 using 1; omega)⟩
    have hbd := abs_card_multiples_Ico_sub_le_one ((H + c : ℕ) : ℤ) H ((x.1 ^ x.2).lcm (y.1 ^ y.2)) hM_pos
    rw [← hshift_card, abs_le] at hbd
    have hlog_nn : 0 ≤ Real.log (x.1 : ℝ) * Real.log (y.1 : ℝ) :=
      mul_nonneg (Real.log_nonneg (by exact_mod_cast hx_info.1.one_le))
        (Real.log_nonneg (by exact_mod_cast hy_info.1.one_le))
    have hmul_bd := mul_le_mul_of_nonneg_left (show (((Finset.Ico H (2 * H)).filter (fun h => (x.1 ^ x.2).lcm (y.1 ^ y.2) ∣ h + c)).card : ℝ) ≤ (H : ℝ) / ((x.1 ^ x.2).lcm (y.1 ^ y.2) : ℝ) + 1 by linarith [hbd.2]) hlog_nn
    have halg : Real.log (x.1 : ℝ) * Real.log (y.1 : ℝ) * ((H : ℝ) / ((x.1 ^ x.2).lcm (y.1 ^ y.2) : ℝ) + 1) = (H : ℝ) * (Real.log (x.1 : ℝ) * Real.log (y.1 : ℝ) / ((x.1 ^ x.2).lcm (y.1 ^ y.2) : ℝ)) + Real.log (x.1 : ℝ) * Real.log (y.1 : ℝ) := by ring
    linarith
  -- Step 4: bound remainder (∑ log p)^2 ≤ 800 * H * (log W)^2
  have hrem : (∑ x ∈ pairs, Real.log (x.1 : ℝ)) ^ 2 ≤ 800 * (H : ℝ) * Real.log (W : ℝ) ^ 2 := by
    have hs1 : ∑ x ∈ pairs, Real.log (x.1 : ℝ) ≤ (W : ℝ) * (2 * Real.log (H : ℝ)) := by
      simp only [pairs, Finset.sum_sigma]
      calc ∑ p ∈ P, ∑ _a ∈ Finset.Icc 1 (ap p), Real.log (p : ℝ)
          ≤ ∑ _p ∈ P, (2 * Real.log (H : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpr := (Nat.mem_primesLE.mp hp).2
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            simp only [add_tsub_cancel_right]
            have hpow : (p : ℝ) ^ (ap p) ≤ 2 * (H : ℝ) := by
              exact_mod_cast Nat.pow_log_le_self p (by omega : 2 * H ≠ 0)
            have hlog1 : ((ap p : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log (2 * (H : ℝ)) := by
              rw [← Real.log_pow]
              exact Real.log_le_log (pow_pos (by exact_mod_cast hpr.pos) _) hpow
            have hlog2H : Real.log (2 * (H : ℝ)) ≤ 2 * Real.log (H : ℝ) := by
              rw [show 2 * Real.log (H : ℝ) = Real.log ((H : ℝ) ^ 2) by rw [Real.log_pow, Nat.cast_ofNat]]
              exact Real.log_le_log (by linarith) (by nlinarith)
            linarith
        _ = (P.card : ℝ) * (2 * Real.log (H : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (W : ℝ) * (2 * Real.log (H : ℝ)) := by
            gcongr
            have : P.card ≤ (Finset.Icc 1 W).card := Finset.card_le_card fun p hp =>
              Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le, (Nat.mem_primesLE.mp hp).1⟩
            simpa using this
    have hs_nn : 0 ≤ ∑ x ∈ pairs, Real.log (x.1 : ℝ) := Finset.sum_nonneg fun x hx =>
      Real.log_nonneg (by exact_mod_cast (hpairs_pos x hx).1.one_le)
    have hlogH_rpow : Real.log (H : ℝ) ≤ 5 * (H : ℝ) ^ ((1 : ℝ) / 5) := by
      have h1 : Real.log ((H : ℝ) ^ ((1 : ℝ) / 5)) ≤ (H : ℝ) ^ ((1 : ℝ) / 5) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)).trans (by linarith)
      rw [Real.log_rpow (by linarith)] at h1
      linarith
    have hW10 : (W : ℝ) ^ 10 ≤ 2 * (H : ℝ) := by exact_mod_cast hH
    have hW2 : (W : ℝ) ^ 2 ≤ 2 * (H : ℝ) ^ ((1 : ℝ) / 5) := by
      have h1 : ((W : ℝ) ^ 2) ^ 5 ≤ (2 * (H : ℝ)) := by linarith [show ((W : ℝ) ^ 2) ^ 5 = (W : ℝ) ^ 10 by ring]
      have h2 : (W : ℝ) ^ 2 ≤ (2 * (H : ℝ)) ^ ((1 : ℝ) / 5) := by
        rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by linarith) (by norm_num : (0 : ℝ) < 5)]
        exact_mod_cast h1
      rw [Real.mul_rpow (by norm_num) (by linarith)] at h2
      have h25 : (2 : ℝ) ^ ((1 : ℝ) / 5) ≤ 2 := by
        conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < H by linarith) ((1 : ℝ) / 5)]
    have hprod_le : (W : ℝ) ^ 2 * Real.log (H : ℝ) ^ 2 ≤ 50 * (H : ℝ) := by
      have hsq_log : Real.log (H : ℝ) ^ 2 ≤ 25 * (H : ℝ) ^ ((2 : ℝ) / 5) := by
        have h1 : Real.log (H : ℝ) ^ 2 ≤ (5 * (H : ℝ) ^ ((1 : ℝ) / 5)) ^ 2 :=
          sq_le_sq' (by linarith) hlogH_rpow
        have h2 : ((H : ℝ) ^ ((1 : ℝ) / 5)) ^ 2 = (H : ℝ) ^ ((2 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        nlinarith
      have h3 : (H : ℝ) ^ ((1 : ℝ) / 5) * (H : ℝ) ^ ((2 : ℝ) / 5) = (H : ℝ) ^ ((3 : ℝ) / 5) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have h4 : (H : ℝ) ^ ((3 : ℝ) / 5) ≤ (H : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (H : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc (W : ℝ) ^ 2 * Real.log (H : ℝ) ^ 2
          ≤ (2 * (H : ℝ) ^ ((1 : ℝ) / 5)) * (25 * (H : ℝ) ^ ((2 : ℝ) / 5)) :=
            mul_le_mul hW2 hsq_log (sq_nonneg _) (by positivity)
        _ = 50 * ((H : ℝ) ^ ((1 : ℝ) / 5) * (H : ℝ) ^ ((2 : ℝ) / 5)) := by ring
        _ ≤ 50 * (H : ℝ) := by rw [h3]; linarith
    have hlogW2 : (1 : ℝ) / 4 ≤ Real.log (W : ℝ) ^ 2 := by nlinarith
    have hsq1 : (∑ x ∈ pairs, Real.log (x.1 : ℝ)) ^ 2 ≤ ((W : ℝ) * (2 * Real.log (H : ℝ))) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg (show (0 : ℝ) ≤ W by linarith) (show 0 ≤ 2 * Real.log (H : ℝ) by linarith)]) hs1
    nlinarith
  -- Step 5: bound main double sum ≤ 150 * (log W)^2
  have hmertens : ∑ p ∈ P, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ 9 * Real.log (W : ℝ) := by
    have h1 := sum_primes_log_div_sub_one_le W (by omega)
    have hlog4 : Real.log 4 ≤ (3 : ℝ) / 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9]
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    nlinarith
  have hsingle_sum : ∑ x ∈ pairs, Real.log (x.1 : ℝ) / ((x.1 : ℝ) ^ x.2) ≤ 9 * Real.log (W : ℝ) := by
    simp only [pairs, Finset.sum_sigma]
    refine (Finset.sum_le_sum fun p hp => ?_).trans hmertens
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hpr_r : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    simp_rw [div_eq_mul_inv (Real.log (p : ℝ)), ← Finset.mul_sum]
    have hgeom : ∑ a ∈ Finset.Icc 1 (ap p), ((p : ℝ) ^ a)⁻¹ ≤ ((p : ℝ) - 1)⁻¹ := by
      have hshift : ∑ a ∈ Finset.Icc 1 (ap p), ((p : ℝ) ^ a)⁻¹ =
          (p : ℝ)⁻¹ * ∑ k ∈ Finset.range (ap p), ((p : ℝ)⁻¹) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro a ha
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          rw [inv_pow, ← mul_inv, ← pow_succ', Nat.sub_add_cancel ha1]
      rw [hshift]
      have hr_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      rw [geom_sum_eq hr_lt.ne]
      have h1 : ((p : ℝ)⁻¹ ^ ap p - 1) / ((p : ℝ)⁻¹ - 1) ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub, ← one_div (1 - (p : ℝ)⁻¹)]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)) (ap p)])
          (by linarith)
      calc (p : ℝ)⁻¹ * (((p : ℝ)⁻¹ ^ ap p - 1) / ((p : ℝ)⁻¹ - 1))
          ≤ (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((p : ℝ) - 1)⁻¹ := by field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    exact mul_le_mul_of_nonneg_left hgeom (Real.log_nonneg (by linarith))
  have hmain : ∑ x ∈ pairs, ∑ y ∈ pairs,
      Real.log (x.1 : ℝ) * Real.log (y.1 : ℝ) / ((x.1 ^ x.2).lcm (y.1 ^ y.2) : ℝ) ≤
      150 * Real.log (W : ℝ) ^ 2 := by
    have hsplit : ∀ x ∈ pairs, ∀ y ∈ pairs,
        Real.log (x.1 : ℝ) * Real.log (y.1 : ℝ) / ((x.1 ^ x.2).lcm (y.1 ^ y.2) : ℝ) ≤
        (Real.log (x.1 : ℝ) / ((x.1 : ℝ) ^ x.2)) * (Real.log (y.1 : ℝ) / ((y.1 : ℝ) ^ y.2)) +
        if x.1 = y.1 then Real.log (x.1 : ℝ) ^ 2 / ((x.1 : ℝ) ^ max x.2 y.2) else 0 := by
      intro x hx y hy
      have hxi := hpairs_pos x hx
      have hyi := hpairs_pos y hy
      by_cases hxy : x.1 = y.1
      · simp only [hxy, ↓reduceIte]
        have hlcm : (x.1 ^ x.2).lcm (y.1 ^ y.2) = x.1 ^ max x.2 y.2 := by
          rw [← hxy]
          rcases le_total x.2 y.2 with h | h
          · rw [max_eq_right h, Nat.lcm_eq_right (Nat.pow_dvd_pow x.1 h)]
          · rw [max_eq_left h, Nat.lcm_eq_left (Nat.pow_dvd_pow x.1 h)]
        rw [hxy] at hlcm
        rw [hlcm, ← sq]
        have hnn : 0 ≤ (Real.log (y.1 : ℝ) / (y.1 : ℝ) ^ x.2) * (Real.log (y.1 : ℝ) / (y.1 : ℝ) ^ y.2) :=
          mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hyi.1.one_le)) (by positivity))
            (div_nonneg (Real.log_nonneg (by exact_mod_cast hyi.1.one_le)) (by positivity))
        push_cast; linarith
      · simp only [hxy, ↓reduceIte, add_zero]
        have hcop : Nat.Coprime (x.1 ^ x.2) (y.1 ^ y.2) :=
          ((Nat.coprime_primes hxi.1 hyi.1).mpr hxy).pow _ _
        have hlcm : (x.1 ^ x.2).lcm (y.1 ^ y.2) = x.1 ^ x.2 * y.1 ^ y.2 := hcop.lcm_eq_mul
        rw [hlcm]; push_cast; ring_nf; exact le_rfl
    have hdiag_le : ∑ x ∈ pairs, ∑ y ∈ pairs,
        (if x.1 = y.1 then Real.log (x.1 : ℝ) ^ 2 / ((x.1 : ℝ) ^ max x.2 y.2) else 0) ≤
        36 * Real.log (W : ℝ) ^ 2 := by
      simp only [pairs, Finset.sum_sigma]
      have hcollapse : ∀ p ∈ P,
          ∑ a ∈ Finset.Icc 1 (ap p), ∑ q ∈ P, ∑ b ∈ Finset.Icc 1 (ap q),
            (if p = q then Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ max a b) else 0) =
          Real.log (p : ℝ) ^ 2 * ∑ a ∈ Finset.Icc 1 (ap p), ∑ b ∈ Finset.Icc 1 (ap p),
            ((p : ℝ) ^ max a b)⁻¹ := by
        intro p hp
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hq : ∀ q ∈ P, (∑ b ∈ Finset.Icc 1 (ap q),
            if p = q then Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ max a b) else 0) =
            if p = q then Real.log (p : ℝ) ^ 2 * ∑ b ∈ Finset.Icc 1 (ap p), ((p : ℝ) ^ max a b)⁻¹ else 0 := by
          intro q _
          by_cases hpq : p = q
          · subst hpq; simp only [↓reduceIte, Finset.mul_sum, div_eq_mul_inv]
          · simp [hpq]
        rw [Finset.sum_congr rfl hq, Finset.sum_ite_eq P p]; simp only [hp, ↓reduceIte]
      rw [Finset.sum_congr rfl hcollapse]
      calc ∑ p ∈ P, Real.log (p : ℝ) ^ 2 * ∑ a ∈ Finset.Icc 1 (ap p), ∑ b ∈ Finset.Icc 1 (ap p), ((p : ℝ) ^ max a b)⁻¹
          ≤ ∑ p ∈ P, (4 * Real.log (W : ℝ)) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpr := (Nat.mem_primesLE.mp hp).2
            have hpr_r : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
            have hpW : (p : ℝ) ≤ W := by exact_mod_cast (Nat.mem_primesLE.mp hp).1
            have hmax_sum : ∑ a ∈ Finset.Icc 1 (ap p), ∑ b ∈ Finset.Icc 1 (ap p), ((p : ℝ) ^ max a b)⁻¹ ≤
                2 * ∑ m ∈ Finset.Icc 1 (ap p), (m : ℝ) / ((p : ℝ) ^ m) := by
              have hle : ∀ a b : ℕ, ((p : ℝ) ^ max a b)⁻¹ ≤
                  (if b ≤ a then ((p : ℝ) ^ a)⁻¹ else 0) + (if a ≤ b then ((p : ℝ) ^ b)⁻¹ else 0) := by
                intro a b
                rcases le_total a b with h | h
                · simp only [max_eq_right h, h, ↓reduceIte]
                  linarith [show (0 : ℝ) ≤ if b ≤ a then ((p : ℝ) ^ a)⁻¹ else 0 by split_ifs <;> positivity]
                · simp only [max_eq_left h, h, ↓reduceIte]
                  linarith [show (0 : ℝ) ≤ if a ≤ b then ((p : ℝ) ^ b)⁻¹ else 0 by split_ifs <;> positivity]
              calc _ ≤ ∑ a ∈ Finset.Icc 1 (ap p), ∑ b ∈ Finset.Icc 1 (ap p),
                    ((if b ≤ a then ((p : ℝ) ^ a)⁻¹ else 0) + (if a ≤ b then ((p : ℝ) ^ b)⁻¹ else 0)) :=
                    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hle a b
                _ = (∑ a ∈ Finset.Icc 1 (ap p), ∑ b ∈ Finset.Icc 1 (ap p), if b ≤ a then ((p : ℝ) ^ a)⁻¹ else 0) +
                    (∑ b ∈ Finset.Icc 1 (ap p), ∑ a ∈ Finset.Icc 1 (ap p), if a ≤ b then ((p : ℝ) ^ b)⁻¹ else 0) := by
                    simp_rw [Finset.sum_add_distrib]
                    congr 1; exact Finset.sum_comm
                _ = 2 * ∑ m ∈ Finset.Icc 1 (ap p), (m : ℝ) / ((p : ℝ) ^ m) := by
                    rw [two_mul, ← Finset.sum_add_distrib]
                    have heq1 : ∀ m ∈ Finset.Icc 1 (ap p),
                        (∑ b ∈ Finset.Icc 1 (ap p), if b ≤ m then ((p : ℝ) ^ m)⁻¹ else 0) =
                        (m : ℝ) / ((p : ℝ) ^ m) := by
                      intro m hm
                      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
                      congr 1
                      have hf : (Finset.Icc 1 (ap p)).filter (fun b => b ≤ m) = Finset.Icc 1 m := by
                        ext b; simp only [Finset.mem_filter, Finset.mem_Icc]
                        have := (Finset.mem_Icc.mp hm).2; omega
                      rw [hf, Nat.card_Icc]; simp
                    rw [Finset.sum_add_distrib, Finset.sum_congr rfl heq1]
            have hbound_p : 2 * ((p : ℝ) / ((p : ℝ) - 1) ^ 2) ≤ 4 / ((p : ℝ) - 1) := by
              rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1)) (by linarith)]; nlinarith
            have htot_p : ∑ a ∈ Finset.Icc 1 (ap p), ∑ b ∈ Finset.Icc 1 (ap p), ((p : ℝ) ^ max a b)⁻¹ ≤
                4 / ((p : ℝ) - 1) := by
              linarith [sum_mul_pow_inv_le p hpr.two_le (ap p)]
            have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
            have hlogp_le : Real.log (p : ℝ) ≤ Real.log (W : ℝ) := Real.log_le_log (by linarith) hpW
            calc Real.log (p : ℝ) ^ 2 * _
                ≤ Real.log (p : ℝ) ^ 2 * (4 / ((p : ℝ) - 1)) :=
                  mul_le_mul_of_nonneg_left htot_p (sq_nonneg _)
              _ = (4 * Real.log (p : ℝ)) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by ring
              _ ≤ (4 * Real.log (W : ℝ)) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hlogp_nn (by linarith))
        _ = (4 * Real.log (W : ℝ)) * ∑ p ∈ P, Real.log (p : ℝ) / ((p : ℝ) - 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ 36 * Real.log (W : ℝ) ^ 2 := by nlinarith
    have hprod_le : (∑ x ∈ pairs, ∑ y ∈ pairs,
        (Real.log (x.1 : ℝ) / ((x.1 : ℝ) ^ x.2)) * (Real.log (y.1 : ℝ) / ((y.1 : ℝ) ^ y.2))) ≤
        81 * Real.log (W : ℝ) ^ 2 := by
      rw [← Finset.sum_mul_sum]
      have hnn : 0 ≤ ∑ x ∈ pairs, Real.log (x.1 : ℝ) / ((x.1 : ℝ) ^ x.2) :=
        Finset.sum_nonneg fun x hx => div_nonneg (Real.log_nonneg (by exact_mod_cast (hpairs_pos x hx).1.one_le)) (by positivity)
      nlinarith
    have hsum_le : ∑ x ∈ pairs, ∑ y ∈ pairs,
        Real.log (x.1 : ℝ) * Real.log (y.1 : ℝ) / ((x.1 ^ x.2).lcm (y.1 ^ y.2) : ℝ) ≤
        (∑ x ∈ pairs, ∑ y ∈ pairs,
          (Real.log (x.1 : ℝ) / ((x.1 : ℝ) ^ x.2)) * (Real.log (y.1 : ℝ) / ((y.1 : ℝ) ^ y.2))) +
        (∑ x ∈ pairs, ∑ y ∈ pairs,
          if x.1 = y.1 then Real.log (x.1 : ℝ) ^ 2 / ((x.1 : ℝ) ^ max x.2 y.2) else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hsplit x hx y hy
    nlinarith [sq_nonneg (Real.log (W : ℝ))]
  -- Step 6: combine
  have htot : ∑ h ∈ Finset.Ico H (2 * H), L h ^ 2 ≤ 1000 * (H : ℝ) * Real.log (W : ℝ) ^ 2 := by nlinarith
  have hlogH2_pos : 0 < Real.log (H : ℝ) ^ 2 := sq_pos_of_pos hlogH_pos
  have hfinal : (((Finset.Ico H (2 * H)).filter (fun h => H ≤ (smoothPart W (h + c)) ^ 2)).card : ℝ) *
      Real.log (H : ℝ) ^ 2 ≤ 4000 * (H : ℝ) * Real.log (W : ℝ) ^ 2 := by nlinarith
  rw [div_pow, mul_div_assoc', le_div_iff₀ hlogH2_pos]
  exact hfinal

end Erdos25Smooth
