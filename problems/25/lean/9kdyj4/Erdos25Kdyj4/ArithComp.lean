/-
Copyright 2026 Formalization of Erdős Problem 25 Submission 9kdyj4.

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

public import Erdos25Kdyj4.Defs
public import Erdos25Kdyj4.Sieve
public import Erdos25Kdyj4.Blocks

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

@[expose] public section

namespace Erdos25Kdyj4

open scoped Classical

/-! ### 1. Elementary harmonic and residue-class bounds -/

/-- `∑_{n=1}^K 1/n ≤ 1 + log K` for `K ≥ 1` (and `0` for `K = 0`). -/
lemma harmonic_Icc_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Finset.Icc 1 K, (n : ℝ)⁻¹ ≤ 1 + Real.log (K : ℝ) := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hm1r : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        rw [← Real.log_div hm1r.ne' hmr.ne']
        have hinv : (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 - ((m + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by linarith]; ring
        have hexp : 1 - ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Real.exp (-((m + 1 : ℕ) : ℝ)⁻¹) := by
          linarith [Real.add_one_le_exp (-((m + 1 : ℕ) : ℝ)⁻¹)]
        have hpos : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hmr hm1r
        have hlog := Real.log_le_log hpos (hinv.trans_le hexp)
        rw [Real.log_exp, Real.log_div hmr.ne' hm1r.ne'] at hlog
        rw [Real.log_div hm1r.ne' hmr.ne']
        linarith
      linarith [ih hm1]

/-- Count of `n ∈ [a, a + L)` with `n % p = r` is at most `L / p + 1` (over `ℝ`). -/
lemma card_Ico_modEq_le (a L p r : ℕ) (hp : 1 ≤ p) :
    (((Finset.Ico a (a + L)).filter (fun n => n % p = r)).card : ℝ) ≤ (L : ℝ) / (p : ℝ) + 1 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hinj : Set.InjOn (fun n : ℕ => (n - a) / p)
      (((Finset.Ico a (a + L)).filter (fun n => n % p = r)) : Set ℕ) := by
    intro x hx y hy heq
    have hxm := Finset.mem_filter.mp hx
    have hym := Finset.mem_filter.mp hy
    have hxa : a ≤ x := (Finset.mem_Ico.mp hxm.1).1
    have hya : a ≤ y := (Finset.mem_Ico.mp hym.1).1
    have hmod : (x - a) % p = (y - a) % p := by
      have : (x : ℤ) ≡ (y : ℤ) [ZMOD (p : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast (hxm.2.trans hym.2.symm)
      have hsub : ((x - a : ℕ) : ℤ) ≡ ((y - a : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
        rw [Nat.cast_sub hxa, Nat.cast_sub hya]; exact this.sub_right _
      rw [Int.ModEq] at hsub
      exact_mod_cast hsub
    have hdiff : x - a = y - a := by
      dsimp only at heq; rw [← Nat.div_add_mod (x - a) p, ← Nat.div_add_mod (y - a) p, heq, hmod]
    omega
  have hmaps : ((Finset.Ico a (a + L)).filter (fun n => n % p = r)).image (fun n => (n - a) / p) ⊆
      Finset.range (L / p + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
    have hnm := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have hcard : ((Finset.Ico a (a + L)).filter (fun n => n % p = r)).card ≤ L / p + 1 := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hmaps).trans_eq (Finset.card_range _)
  have hdiv : ((L / p : ℕ) : ℝ) ≤ (L : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hp0]
    exact_mod_cast Nat.div_mul_le_self L p
  have hcr : (((Finset.Ico a (a + L)).filter (fun n => n % p = r)).card : ℝ) ≤ ((L / p + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  push_cast at hcr; linarith

/-- Count of `n ∈ [N, 2N)` with `n % p ∈ R` is at most `N * (|R| / p) + |R|`. -/
lemma card_Ico_mod_mem_le (N p : ℕ) (hp : 1 ≤ p) (R : Finset ℕ) :
    (((Finset.Ico N (2 * N)).filter (fun n => n % p ∈ R)).card : ℝ) ≤
      (N : ℝ) * ((R.card : ℝ) / (p : ℝ)) + (R.card : ℝ) := by
  have hsub : (Finset.Ico N (2 * N)).filter (fun n => n % p ∈ R) ⊆
      R.biUnion (fun r => (Finset.Ico N (N + N)).filter (fun n => n % p = r)) := by
    intro n hn
    have hnm := Finset.mem_filter.mp hn
    have hni := Finset.mem_Ico.mp hnm.1
    exact Finset.mem_biUnion.mpr ⟨n % p, hnm.2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩⟩
  calc (((Finset.Ico N (2 * N)).filter (fun n => n % p ∈ R)).card : ℝ)
      ≤ ((R.biUnion (fun r => (Finset.Ico N (N + N)).filter (fun n => n % p = r))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ r ∈ R, (((Finset.Ico N (N + N)).filter (fun n => n % p = r)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ R, ((N : ℝ) / (p : ℝ) + 1) := Finset.sum_le_sum fun r _ => card_Ico_modEq_le N N p r hp
    _ = (R.card : ℝ) * ((N : ℝ) / (p : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (N : ℝ) * ((R.card : ℝ) / (p : ℝ)) + (R.card : ℝ) := by ring

/-- Count of `n ∈ [a, a + p)` with `n % p = r` is at most `1`. -/
lemma card_Ico_mod_le_one (a p r : ℕ) :
    ((Finset.Ico a (a + p)).filter (fun n => n % p = r)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  have hxm := Finset.mem_filter.mp hx
  have hym := Finset.mem_filter.mp hy
  have hxi := Finset.mem_Ico.mp hxm.1
  have hyi := Finset.mem_Ico.mp hym.1
  by_contra hne
  have hp0 : 0 < p := by omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hdvd : p ∣ y - x := (Nat.modEq_iff_dvd' hlt.le).mp (hxm.2.trans hym.2.symm)
    have := Nat.le_of_dvd (by omega) hdvd; omega
  · have hdvd : p ∣ x - y := (Nat.modEq_iff_dvd' hlt.le).mp (hym.2.trans hxm.2.symm)
    have := Nat.le_of_dvd (by omega) hdvd; omega

/-- Product of nonblank primes in `S` under pattern `σ`. -/
def patProd (S : Finset ℕ) (σ : ℕ → Option ℕ) : ℕ :=
  (suppPat S σ).prod id

lemma patProd_pos {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (σ : ℕ → Option ℕ) :
    1 ≤ patProd S σ :=
  prod_primes_pos fun p hp => hS p (Finset.filter_subset _ _ hp)

lemma patProd_eq_prod (S : Finset ℕ) (σ : ℕ → Option ℕ) :
    patProd S σ = ∏ p ∈ S, if (σ p).isSome then p else 1 := by
  simp [patProd, suppPat, Finset.prod_filter]

lemma patProd_union {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂) (σ : ℕ → Option ℕ) :
    patProd (S₁ ∪ S₂) σ = patProd S₁ σ * patProd S₂ σ := by
  simp only [patProd_eq_prod, Finset.prod_union hdisj]

/-- Normalized log-product `W(v) = log(patProd S σ) / log v`. -/
noncomputable def WVal (S : Finset ℕ) (v : ℝ) (σ : ℕ → Option ℕ) : ℝ :=
  Real.log (patProd S σ : ℝ) / Real.log v

lemma WVal_nonneg {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {v : ℝ} (hv : 1 ≤ v) (σ : ℕ → Option ℕ) :
    0 ≤ WVal S v σ := by
  refine div_nonneg (Real.log_nonneg ?_) (Real.log_nonneg hv)
  exact_mod_cast patProd_pos hS σ

lemma log_patProd_eq_sum (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (σ : ℕ → Option ℕ) :
    Real.log (patProd S σ : ℝ) = ∑ p ∈ S, if (σ p).isSome then Real.log (p : ℝ) else 0 := by
  rw [patProd_eq_prod, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  · intro p hp; split_ifs
    · exact Nat.cast_ne_zero.mpr (hS p hp).ne_zero
    · norm_num

lemma WVal_congr {S : Finset ℕ} {v : ℝ} {σ₁ σ₂ : ℕ → Option ℕ}
    (h : ∀ p ∈ S, σ₁ p = σ₂ p) : WVal S v σ₁ = WVal S v σ₂ := by
  dsimp [WVal, patProd, suppPat]
  congr 3; exact Finset.prod_congr (by ext p; simp only [Finset.mem_filter]; exact and_congr_right fun hp => by rw [h p hp]) fun _ _ => rfl

lemma patProd_mono_set {S₁ S₂ : Finset ℕ} (hsub : S₁ ⊆ S₂) (hS₂ : ∀ p ∈ S₂, Nat.Prime p) (σ : ℕ → Option ℕ) :
    patProd S₁ σ ≤ patProd S₂ σ := by
  rw [patProd_eq_prod, patProd_eq_prod]
  refine Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => ?_
  split_ifs; exact (hS₂ p hp).one_le; exact le_rfl

/-- Observed nonblank product `S_z(n)` on `(Y, z]`. -/
noncomputable def obsProd (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (Y : ℕ) (z : ℝ) (n : ℕ) : ℕ :=
  patProd (primesIoc (Y : ℝ) z) (obsPat ρ (primesIoc (Y : ℝ) z) n)

lemma obsProd_pos (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (Y : ℕ) (z : ℝ) (n : ℕ) :
    1 ≤ obsProd ρ Y z n :=
  patProd_pos (fun _ hp => prime_of_mem_primesIoc hp) _

lemma obsProd_mono (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (Y : ℕ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) (n : ℕ) :
    obsProd ρ Y z₁ n ≤ obsProd ρ Y z₂ n := by
  dsimp [obsProd]
  have heq : patProd (primesIoc (Y : ℝ) z₁) (obsPat ρ (primesIoc (Y : ℝ) z₁) n) =
      patProd (primesIoc (Y : ℝ) z₁) (obsPat ρ (primesIoc (Y : ℝ) z₂) n) := by
    simp only [patProd_eq_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 := primesIoc_subset le_rfl hz hp
    simp [obsPat, hp, hp2]
  rw [heq]
  exact patProd_mono_set (primesIoc_subset le_rfl hz) (fun _ hp => prime_of_mem_primesIoc hp) _

lemma isSome_obsPat_iff {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {S : Finset ℕ} {p n : ℕ} (hp : p ∈ S) :
    (obsPat ρ S n p).isSome ↔ n % p ∈ palette ρ p 1 := by
  simp only [obsPat, hp, true_and]; split_ifs with h <;> simp [h]

/-! ### 2. Initial discards (Section 4, lines 104–108) -/

/-- Discard `n < X^α`: logarithmic mass is at most `α + 1 / log X`. -/
theorem logMass_small_n {X : ℕ} (hX : 2 ≤ X) {α : ℝ} (hα : 0 ≤ α) :
    logMass X {n : ℕ | (n : ℝ) < Real.exp (Real.log (X : ℝ) * α)} ≤
      α + 1 / Real.log (X : ℝ) := by
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  dsimp [logMass]
  set K := ⌊Real.exp (Real.log (X : ℝ) * α)⌋₊
  have hsub : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) < Real.exp (Real.log (X : ℝ) * α)) ⊆
      Finset.Icc 1 K := by
    intro n hn
    have hnm := Finset.mem_filter.mp hn
    have hni := Finset.mem_Icc.mp hnm.1
    exact Finset.mem_Icc.mpr ⟨hni.1, Nat.le_floor hnm.2.le⟩
  have hsum : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) < Real.exp (Real.log (X : ℝ) * α)), (n : ℝ)⁻¹ ≤
      1 + Real.log (X : ℝ) * α := by
    have h1 : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) < Real.exp (Real.log (X : ℝ) * α)), (n : ℝ)⁻¹ ≤
        ∑ n ∈ Finset.Icc 1 K, (n : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    refine h1.trans ?_
    by_cases hK : K = 0
    · simp only [hK, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
      nlinarith
    · refine (harmonic_Icc_le K (by omega)).trans ?_
      have hKr : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hKle : (K : ℝ) ≤ Real.exp (Real.log (X : ℝ) * α) := Nat.floor_le (Real.exp_pos _).le
      linarith [Real.log_le_log hKr hKle, Real.log_exp (Real.log (X : ℝ) * α)]
  calc (Real.log (X : ℝ))⁻¹ * _
      ≤ (Real.log (X : ℝ))⁻¹ * (1 + Real.log (X : ℝ) * α) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hlogX.le)
    _ = α + 1 / Real.log (X : ℝ) := by field_simp [hlogX.ne']; ring

/-- Discard `n ≥ X^α` with `S_{y_0}(n) > n^{1/3}` (in fact `> N^{1/3}` on its dyadic interval `[N, 2N)`). -/
theorem logMass_large_Sy0 {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A)
    {Y X : ℕ} (hY : 2 ≤ Y) (hX : 3 ≤ X)
    {α θ : ℝ} (hα : 0 < α) (_hα1 : α ≤ 1) (hθ : 0 < θ) (hθα : 4 * θ ≤ α)
    (hlogX_ge : 2 / α ≤ Real.log (X : ℝ))
    {y₀ : ℝ} (hy₀_eq : y₀ = Real.exp (Real.log (X : ℝ) * θ))
    (hYy : (Y : ℝ) ≤ y₀) :
    logMass X {n : ℕ | Real.exp (Real.log (X : ℝ) * α) ≤ (n : ℝ) ∧
      (n : ℝ) < (obsProd ρ Y y₀ n : ℝ) ^ 3} ≤
      18 * (4 * A + 2) * θ / α := by
  have hA : 0 ≤ A := palette_A_nonneg hpal
  have hlogX : 1 < Real.log (X : ℝ) := by
    have : 2 ≤ Real.log (X : ℝ) := by
      have : 2 ≤ 2 / α := by rw [le_div_iff₀ hα]; linarith
      linarith
    linarith
  have hy2 : 2 ≤ y₀ := (by exact_mod_cast hY : (2 : ℝ) ≤ Y).trans hYy
  have hlogy : Real.log y₀ = Real.log (X : ℝ) * θ := by rw [hy₀_eq, Real.log_exp]
  have hlogy_nn : 0 ≤ Real.log y₀ := Real.log_nonneg (by linarith)
  set Xα := Real.exp (Real.log (X : ℝ) * α)
  have hXα_ge4 : 4 ≤ Xα := by
    have : Real.log 4 ≤ Real.log (X : ℝ) * α := by
      have hl4 : Real.log 4 < 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_two_lt_one]
      have hge2 : 2 ≤ Real.log (X : ℝ) * α := (div_le_iff₀ hα).mp hlogX_ge
      linarith
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Xα := Real.exp_le_exp.mpr this
  -- Cover `Icc 1 X ∩ {n ≥ Xα, n < obsProd^3}` by dyadic intervals `Ico (2^m) (2 * 2^m)`
  set m_hi := Nat.log 2 X
  set E_set := (Finset.Icc 1 X).filter (fun n : ℕ => Xα ≤ (n : ℝ) ∧ (n : ℝ) < (obsProd ρ Y y₀ n : ℝ) ^ 3)
  set M_set := (Finset.range (m_hi + 1)).filter (fun m => Xα / 2 < ((2 ^ m : ℕ) : ℝ))
  have hcov : E_set ⊆ M_set.biUnion (fun m =>
      (Finset.Ico (2 ^ m) (2 * 2 ^ m)).filter (fun n : ℕ => ((2 ^ m : ℕ) : ℝ) < (obsProd ρ Y y₀ n : ℝ) ^ 3)) := by
    intro n hn
    have hnm := Finset.mem_filter.mp hn
    have hni := Finset.mem_Icc.mp hnm.1
    set m := Nat.log 2 n
    have hm1 : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hm2 : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hm_le : m ≤ m_hi := Nat.log_mono_right hni.2
    have hnr : ((2 ^ m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm1
    have h2m : (n : ℝ) < 2 * ((2 ^ m : ℕ) : ℝ) := by
      have : (n : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hm2
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat] at this; exact this
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by linarith [hnm.2.1]⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm1, by rw [← pow_succ']; exact hm2⟩, lt_of_le_of_lt hnr hnm.2.2⟩⟩
  -- Bound each dyadic interval
  have hdyad : ∀ m ∈ M_set,
      ∑ n ∈ (Finset.Ico (2 ^ m) (2 * 2 ^ m)).filter (fun n : ℕ => ((2 ^ m : ℕ) : ℝ) < (obsProd ρ Y y₀ n : ℝ) ^ 3), (n : ℝ)⁻¹ ≤
      6 * (4 * A + 2) * θ / α := by
    intro m hm
    have hN_gt : Xα / 2 < ((2 ^ m : ℕ) : ℝ) := (Finset.mem_filter.mp hm).2
    set N := 2 ^ m
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by linarith
    have hN_pos : (0 : ℝ) < N := by linarith
    have hy0_sq_le : y₀ ^ 2 ≤ (N : ℝ) := by
      have h2t : y₀ ^ 2 = Real.exp (Real.log (X : ℝ) * (2 * θ)) := by
        rw [hy₀_eq, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
      have hhalf : Real.exp (Real.log (X : ℝ) * (α / 2)) ≤ Xα / 2 := by
        have h1 : Real.log 2 ≤ Real.log (X : ℝ) * (α / 2) := by
          have hge2 : 2 ≤ Real.log (X : ℝ) * α := (div_le_iff₀ hα).mp hlogX_ge
          linarith [log_two_lt_one]
        have h2 : (2 : ℝ) ≤ Real.exp (Real.log (X : ℝ) * (α / 2)) := by
          calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
            _ ≤ _ := Real.exp_le_exp.mpr h1
        have hprod : Real.exp (Real.log (X : ℝ) * (α / 2)) * Real.exp (Real.log (X : ℝ) * (α / 2)) = Xα := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [Real.exp_pos (Real.log (X : ℝ) * (α / 2))]
      calc y₀ ^ 2 ≤ Real.exp (Real.log (X : ℝ) * (α / 2)) := by
            rw [h2t]; exact Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ Xα / 2 := hhalf
        _ ≤ (N : ℝ) := hN_gt.le
    have hlogN_ge : Real.log (X : ℝ) * α / 2 ≤ Real.log (N : ℝ) := by
      have h1 : Real.log (Xα / 2) ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) hN_gt.le
      rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
      have hge2 : 2 ≤ Real.log (X : ℝ) * α := (div_le_iff₀ hα).mp hlogX_ge
      linarith [log_two_lt_one]
    have hlogN_pos : 0 < Real.log (N : ℝ) := by
      have : 0 < Real.log (X : ℝ) * α / 2 := by positivity
      linarith
    -- Markov on `log (obsProd n)`
    have hsum_log : ∑ n ∈ Finset.Ico N (2 * N), Real.log (obsProd ρ Y y₀ n : ℝ) ≤
        (N : ℝ) * (4 * A + 2) * Real.log y₀ := by
      have heq : ∀ n : ℕ, Real.log (obsProd ρ Y y₀ n : ℝ) =
          ∑ p ∈ primesIoc (Y : ℝ) y₀, if n % p ∈ palette ρ p 1 then Real.log (p : ℝ) else 0 := fun n => by
        rw [obsProd, log_patProd_eq_sum _ (fun _ hp => prime_of_mem_primesIoc hp)]
        refine Finset.sum_congr rfl fun p hp => by simp [isSome_obsPat_iff hp]
      simp_rw [heq]
      rw [Finset.sum_comm]
      have hstep : ∀ p ∈ primesIoc (Y : ℝ) y₀,
          ∑ n ∈ Finset.Ico N (2 * N), (if n % p ∈ palette ρ p 1 then Real.log (p : ℝ) else 0) ≤
          (N : ℝ) * ((paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ)) + (p : ℝ) * Real.log y₀ := by
        intro p hp
        have hpm := (mem_primesIoc (by positivity) (by linarith)).mp hp
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpm.1.one_le)
        have hlp_le : Real.log (p : ℝ) ≤ Real.log y₀ :=
          Real.log_le_log (Nat.cast_pos.mpr hpm.1.pos) hpm.2.2
        have hrc_le : (paletteCard ρ p 1 : ℝ) ≤ (p : ℝ) := by
          have := paletteCard_le ρ p 1; rw [pow_one] at this; exact_mod_cast this
        have hc := card_Ico_mod_mem_le N p hpm.1.one_le (palette ρ p 1)
        have h1 : (N : ℝ) * ((paletteCard ρ p 1 : ℝ) / (p : ℝ)) * Real.log (p : ℝ) = (N : ℝ) * ((paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ)) := by ring
        have h2 : (paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) * Real.log y₀ := mul_le_mul hrc_le hlp_le hlp_nn (by positivity)
        dsimp [paletteCard] at h1 h2 ⊢
        nlinarith [mul_le_mul_of_nonneg_right hc hlp_nn]
      calc _ ≤ ∑ p ∈ primesIoc (Y : ℝ) y₀,
                ((N : ℝ) * ((paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ)) + (p : ℝ) * Real.log y₀) :=
              Finset.sum_le_sum hstep
        _ = (N : ℝ) * (∑ p ∈ primesIoc (Y : ℝ) y₀, (paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ)) +
            ∑ p ∈ primesIoc (Y : ℝ) y₀, (p : ℝ) * Real.log y₀ := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ (N : ℝ) * ((4 * A + 1) * Real.log y₀) + y₀ ^ 2 * Real.log y₀ := by
              refine add_le_add (mul_le_mul_of_nonneg_left ?_ hN_pos.le) ?_
              · refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_).trans
                  (sum_palette_log_div_le hpal hy2)
                · rw [primesIoc_eq_sdiff hYy]; exact Finset.sdiff_subset
                · have hpr : 2 ≤ p := by
                    exact (Nat.mem_primesLE.mp hp).2.two_le
                  exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p)))) (by positivity)
              · calc ∑ p ∈ primesIoc (Y : ℝ) y₀, (p : ℝ) * Real.log y₀
                    ≤ ∑ _p ∈ primesIoc (Y : ℝ) y₀, y₀ * Real.log y₀ := Finset.sum_le_sum fun p hp =>
                        mul_le_mul_of_nonneg_right ((mem_primesIoc (by positivity) (by linarith)).mp hp).2.2 hlogy_nn
                  _ = ((primesIoc (Y : ℝ) y₀).card : ℝ) * (y₀ * Real.log y₀) := by rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ y₀ * (y₀ * Real.log y₀) := by
                        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) hlogy_nn)
                        have hsub : primesIoc (Y : ℝ) y₀ ⊆ Finset.Ioc 0 ⌊y₀⌋₊ := fun p hp =>
                          Finset.Ioc_subset_Ioc_left (Nat.zero_le _) (Finset.filter_subset _ _ hp)
                        have hc : (primesIoc (Y : ℝ) y₀).card ≤ ⌊y₀⌋₊ := by
                          simpa using Finset.card_le_card hsub
                        exact (by exact_mod_cast hc : ((primesIoc (Y : ℝ) y₀).card : ℝ) ≤ (⌊y₀⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
                  _ = y₀ ^ 2 * Real.log y₀ := by ring
        _ ≤ (N : ℝ) * (4 * A + 2) * Real.log y₀ := by nlinarith
    have hcard_bd : (((Finset.Ico N (2 * N)).filter (fun n => (N : ℝ) < (obsProd ρ Y y₀ n : ℝ) ^ 3)).card : ℝ) *
        Real.log (N : ℝ) ≤ 3 * ((N : ℝ) * (4 * A + 2) * Real.log y₀) := by
      calc _ = ∑ _n ∈ (Finset.Ico N (2 * N)).filter (fun n => (N : ℝ) < (obsProd ρ Y y₀ n : ℝ) ^ 3), Real.log (N : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n => (N : ℝ) < (obsProd ρ Y y₀ n : ℝ) ^ 3),
              3 * Real.log (obsProd ρ Y y₀ n : ℝ) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hlt := (Finset.mem_filter.mp hn).2
              have hl := Real.log_le_log hN_pos hlt.le
              rw [Real.log_pow] at hl; push_cast at hl; linarith
        _ ≤ ∑ n ∈ Finset.Ico N (2 * N), 3 * Real.log (obsProd ρ Y y₀ n : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
                mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast obsProd_pos ρ Y y₀ n))
        _ = 3 * ∑ n ∈ Finset.Ico N (2 * N), Real.log (obsProd ρ Y y₀ n : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 3 * ((N : ℝ) * (4 * A + 2) * Real.log y₀) := mul_le_mul_of_nonneg_left hsum_log (by norm_num)
    calc _ ≤ ∑ _n ∈ (Finset.Ico N (2 * N)).filter (fun n => (N : ℝ) < (obsProd ρ Y y₀ n : ℝ) ^ 3), (N : ℝ)⁻¹ :=
            Finset.sum_le_sum fun n hn => inv_anti₀ hN_pos (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1)
      _ = (((Finset.Ico N (2 * N)).filter (fun n => (N : ℝ) < (obsProd ρ Y y₀ n : ℝ) ^ 3)).card : ℝ) / (N : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ 3 * (4 * A + 2) * Real.log y₀ / Real.log (N : ℝ) := by
            rw [div_le_div_iff₀ hN_pos hlogN_pos]; linarith
      _ ≤ 3 * (4 * A + 2) * (Real.log (X : ℝ) * θ) / (Real.log (X : ℝ) * α / 2) := by
            rw [hlogy]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlogN_ge
      _ = 6 * (4 * A + 2) * θ / α := by
            have hne : Real.log (X : ℝ) ≠ 0 := by linarith
            field_simp [hne, hα.ne']; ring
  -- Count `M_set.card ≤ m_hi + 1 ≤ 3 * log X`
  have hMcard : (M_set.card : ℝ) ≤ 3 * Real.log (X : ℝ) := by
    have h1 : M_set.card ≤ m_hi + 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have h2 : (2 : ℝ) ^ m_hi ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h3 : (m_hi : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
      have := Real.log_le_log (pow_pos (by norm_num) m_hi) h2
      rwa [Real.log_pow] at this
    have h1r : (M_set.card : ℝ) ≤ (m_hi : ℝ) + 1 := by exact_mod_cast h1
    nlinarith [log_two_gt_half]
  have htot : ∑ n ∈ E_set, (n : ℝ)⁻¹ ≤ (3 * Real.log (X : ℝ)) * (6 * (4 * A + 2) * θ / α) := by
    calc ∑ n ∈ E_set, (n : ℝ)⁻¹
        ≤ ∑ n ∈ M_set.biUnion (fun m =>
              (Finset.Ico (2 ^ m) (2 * 2 ^ m)).filter (fun n : ℕ => ((2 ^ m : ℕ) : ℝ) < (obsProd ρ Y y₀ n : ℝ) ^ 3)), (n : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
      _ ≤ ∑ m ∈ M_set, ∑ n ∈ (Finset.Ico (2 ^ m) (2 * 2 ^ m)).filter
              (fun n => ((2 ^ m : ℕ) : ℝ) < (obsProd ρ Y y₀ n : ℝ) ^ 3), (n : ℝ)⁻¹ :=
          sum_biUnion_le_of_nonneg fun _ => by positivity
      _ ≤ ∑ _m ∈ M_set, (6 * (4 * A + 2) * θ / α) := Finset.sum_le_sum hdyad
      _ = (M_set.card : ℝ) * (6 * (4 * A + 2) * θ / α) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * Real.log (X : ℝ)) * (6 * (4 * A + 2) * θ / α) :=
          mul_le_mul_of_nonneg_right hMcard (by positivity)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hlogm : logMass X {n : ℕ | Xα ≤ (n : ℝ) ∧ (n : ℝ) < (obsProd ρ Y y₀ n : ℝ) ^ 3} = (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E_set, (n : ℝ)⁻¹ := by
    rw [logMass]; congr 1; refine Finset.sum_congr (by ext n; simp [E_set]) fun _ _ => rfl
  rw [hlogm]
  calc (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E_set, (n : ℝ)⁻¹
      ≤ (Real.log (X : ℝ))⁻¹ * ((3 * Real.log (X : ℝ)) * (6 * (4 * A + 2) * θ / α)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hlogX_pos.le)
    _ = 18 * (4 * A + 2) * θ / α := by field_simp [hlogX_pos.ne', hα.ne']; ring

/-! ### 3. MGF of `W(v)` and `C_*` discard (Section 4, lines 110–115) -/

/-- Constant `cMGF A = exp(3 * (4 * A + 1))` bounding `𝔼_ν[exp(W(v))]`. -/
noncomputable def cMGF (A : ℝ) : ℝ := Real.exp (3 * (4 * A + 1))

lemma cMGF_pos (A : ℝ) : 0 < cMGF A := Real.exp_pos _

/-- MGF bound: `∑ σ ∈ patSet ρ S, patWeight ρ S σ * exp(WVal S v σ) ≤ cMGF A` for `S ⊆ primesIoc Y v`. -/
lemma patWeight_exp_WVal_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) {Y : ℕ} (hY : 2 ≤ Y) {v : ℝ} (hYv : (Y : ℝ) ≤ v) :
    let S := primesIoc (Y : ℝ) v
    ∑ σ ∈ patSet ρ S, patWeight ρ S σ * Real.exp (WVal S v σ) ≤ cMGF A := by
  intro S
  have hv2 : 2 ≤ v := (by exact_mod_cast hY : (2 : ℝ) ≤ Y).trans hYv
  have hlv : 0 < Real.log v := Real.log_pos (by linarith)
  have hSpr : ∀ p ∈ S, Nat.Prime p := fun _ hp => prime_of_mem_primesIoc hp
  have hfac : ∀ σ, patWeight ρ S σ * Real.exp (WVal S v σ) =
      ∏ p ∈ S, nuCoord ρ p (σ p) * (if (σ p).isSome then Real.exp (Real.log (p : ℝ) / Real.log v) else 1) := by
    intro σ
    have hexp : Real.exp (WVal S v σ) = ∏ p ∈ S, if (σ p).isSome then Real.exp (Real.log (p : ℝ) / Real.log v) else 1 := by
      rw [WVal, log_patProd_eq_sum S hSpr σ, div_eq_mul_inv, Finset.sum_mul, Real.exp_sum]
      refine Finset.prod_congr rfl fun p _ => by split_ifs <;> simp [div_eq_mul_inv]
    rw [patWeight, hexp, ← Finset.prod_mul_distrib]
  simp_rw [hfac]
  rw [sum_patSet_prod (φ := fun p c => nuCoord ρ p c * if c.isSome then Real.exp (Real.log (p : ℝ) / Real.log v) else 1)]
  have hprime_bd : ∀ p ∈ S,
      ∑ c ∈ coordSet ρ p, nuCoord ρ p c * (if c.isSome then Real.exp (Real.log (p : ℝ) / Real.log v) else 1) ≤
      Real.exp (3 * ((paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ)) / Real.log v) := by
    intro p hp
    have hpm := (mem_primesIoc (by positivity) (by linarith)).mp hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpm.1.pos
    have hsum_eq : ∑ c ∈ coordSet ρ p, nuCoord ρ p c * (if c.isSome then Real.exp (Real.log (p : ℝ) / Real.log v) else 1) =
        1 + ((paletteCard ρ p 1 : ℝ) / (p : ℝ)) * (Real.exp (Real.log (p : ℝ) / Real.log v) - 1) := by
      dsimp [coordSet]
      rw [Finset.sum_insert (by simp), Finset.sum_image (by intro _ _ _ _ h; exact Option.some.inj h)]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mul_one, Option.isSome_some, nuCoord]
      have hin : ∑ r ∈ palette ρ p 1, (if r ∈ palette ρ p 1 then (p : ℝ)⁻¹ else 0) * Real.exp (Real.log (p : ℝ) / Real.log v) =
          (paletteCard ρ p 1 : ℝ) * (p : ℝ)⁻¹ * Real.exp (Real.log (p : ℝ) / Real.log v) := by
        rw [Finset.sum_congr rfl fun r hr => show (if r ∈ palette ρ p 1 then (p : ℝ)⁻¹ else 0) * Real.exp (Real.log (p : ℝ) / Real.log v) = (p : ℝ)⁻¹ * Real.exp (Real.log (p : ℝ) / Real.log v) by simp [hr]]
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]; rfl
      rw [hin]; ring
    rw [hsum_eq]
    have hfrac0 : 0 ≤ Real.log (p : ℝ) / Real.log v :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hpm.1.one_le)) hlv.le
    have hfrac1 : Real.log (p : ℝ) / Real.log v ≤ 1 :=
      div_le_one_of_le₀ (Real.log_le_log hp_pos hpm.2.2) hlv.le
    have hexp_sub := exp_sub_one_le_three_mul hfrac0 hfrac1
    calc 1 + ((paletteCard ρ p 1 : ℝ) / (p : ℝ)) * (Real.exp (Real.log (p : ℝ) / Real.log v) - 1)
        ≤ 1 + ((paletteCard ρ p 1 : ℝ) / (p : ℝ)) * (3 * (Real.log (p : ℝ) / Real.log v)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hexp_sub (by positivity)) 1
      _ = 3 * ((paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ)) / Real.log v + 1 := by ring
      _ ≤ Real.exp (3 * ((paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ)) / Real.log v) :=
          Real.add_one_le_exp _
  have hnn : ∀ p ∈ S, 0 ≤ ∑ c ∈ coordSet ρ p,
      nuCoord ρ p c * (if c.isSome then Real.exp (Real.log (p : ℝ) / Real.log v) else 1) := fun p hp =>
    Finset.sum_nonneg fun c _ => mul_nonneg (nuCoord_nonneg ρ (hSpr p hp).one_le c) (by split_ifs <;> positivity)
  calc _ ≤ ∏ p ∈ S, Real.exp (3 * ((paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ)) / Real.log v) :=
        Finset.prod_le_prod₀ hnn hprime_bd
    _ = Real.exp (∑ p ∈ S, 3 * ((paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ)) / Real.log v) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp (3 * (4 * A + 1)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsum_le : ∑ p ∈ S, (paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ) ≤
            (4 * A + 1) * Real.log v := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_).trans (sum_palette_log_div_le hpal hv2)
          · rw [show S = primesIoc (Y : ℝ) v from rfl, primesIoc_eq_sdiff hYv]; exact Finset.sdiff_subset
          · have hpr : 2 ≤ p := by exact (Nat.mem_primesLE.mp hp).2.two_le
            exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p)))) (by positivity)
        have hrew : ∑ p ∈ S, 3 * ((paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ)) / Real.log v =
            (3 / Real.log v) * ∑ p ∈ S, (paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        rw [hrew]
        calc (3 / Real.log v) * ∑ p ∈ S, (paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ)
            ≤ (3 / Real.log v) * ((4 * A + 1) * Real.log v) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 3 * (4 * A + 1) := by field_simp [hlv.ne']

/-- Mean bound: `∑ σ ∈ patSet ρ S, patWeight ρ S σ * WVal S v σ ≤ 4 * A + 1`. -/
lemma patWeight_WVal_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) {Y : ℕ} (hY : 2 ≤ Y) {v : ℝ} (hYv : (Y : ℝ) ≤ v) :
    let S := primesIoc (Y : ℝ) v
    ∑ σ ∈ patSet ρ S, patWeight ρ S σ * WVal S v σ ≤ 4 * A + 1 := by
  intro S
  have hSpr : ∀ p ∈ S, Nat.Prime p := fun _ hp => prime_of_mem_primesIoc hp
  have hv2 : 2 ≤ v := (by exact_mod_cast hY : (2 : ℝ) ≤ Y).trans hYv
  have hlv : 0 < Real.log v := Real.log_pos (by linarith)
  have hA : 0 ≤ A := palette_A_nonneg hpal
  have hrew : ∑ σ ∈ patSet ρ S, patWeight ρ S σ * WVal S v σ =
      ∑ p ∈ S, (∑ σ ∈ patSet ρ S, patWeight ρ S σ * (if (σ p).isSome then Real.log (p : ℝ) / Real.log v else 0)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
    rw [WVal, log_patProd_eq_sum S hSpr σ, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp [div_eq_mul_inv]
  rw [hrew]
  have hterm : ∀ p ∈ S,
      ∑ σ ∈ patSet ρ S, patWeight ρ S σ * (if (σ p).isSome then Real.log (p : ℝ) / Real.log v else 0) =
      (paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ) / Real.log v := by
    intro p hp
    have hsplit : S = insert p (S.erase p) := (Finset.insert_erase hp).symm
    conv_lhs => rw [hsplit]
    rw [sum_patSet_insert ρ (Finset.notMem_erase p S)]
    have hinner : ∀ τ ∈ patSet ρ (S.erase p),
        ∑ c ∈ coordSet ρ p, patWeight ρ (insert p (S.erase p)) (Function.update τ p c) *
          (if (Function.update τ p c p).isSome then Real.log (p : ℝ) / Real.log v else 0) =
        patWeight ρ (S.erase p) τ * ((paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ) / Real.log v) := by
      intro τ _
      have hpw : ∀ c, patWeight ρ (insert p (S.erase p)) (Function.update τ p c) =
          patWeight ρ (S.erase p) τ * nuCoord ρ p c := fun c => by
        rw [patWeight, Finset.prod_insert (Finset.notMem_erase p S), Function.update_self, mul_comm]
        congr 1; exact Finset.prod_congr rfl fun q hq => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
      simp_rw [hpw, Function.update_self, mul_assoc, ← Finset.mul_sum]
      congr 1; dsimp [coordSet]
      rw [Finset.sum_insert (by simp), Finset.sum_image (by intro _ _ _ _ h; exact Option.some.inj h)]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, Option.isSome_some, nuCoord]
      rw [Finset.sum_congr rfl (fun r hr => show (if r ∈ palette ρ p 1 then (p : ℝ)⁻¹ else 0) * (Real.log (p : ℝ) / Real.log v) = (p : ℝ)⁻¹ * (Real.log (p : ℝ) / Real.log v) by simp [hr]), Finset.sum_const, nsmul_eq_mul]
      dsimp [paletteCard]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul,
      sum_patWeight_eq_one ρ (fun q hq => (hSpr q (Finset.mem_of_mem_erase hq)).one_le), one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hsum_le : ∑ p ∈ S, (paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ) ≤ (4 * A + 1) * Real.log v := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_).trans (sum_palette_log_div_le hpal hv2)
    · rw [show S = primesIoc (Y : ℝ) v from rfl, primesIoc_eq_sdiff hYv]; exact Finset.sdiff_subset
    · have hpr : 2 ≤ p := by exact (Nat.mem_primesLE.mp hp).2.two_le
      exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p)))) (by positivity)
  simp_rw [div_eq_mul_inv (b := Real.log v)]
  rw [← Finset.sum_mul]
  calc _ ≤ ((4 * A + 1) * Real.log v) * (Real.log v)⁻¹ := mul_le_mul_of_nonneg_right hsum_le (by positivity)
    _ = 4 * A + 1 := by field_simp [hlv.ne']

/-- Marginalizing `patWeight` on `S₁ ∪ S₂` when `f` depends only on `S₁`. -/
lemma patWeight_marginal {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {S₁ S₂ : Finset ℕ}
    (hdisj : Disjoint S₁ S₂) (hS₂ : ∀ p ∈ S₂, 1 ≤ p)
    (f : (ℕ → Option ℕ) → ℝ) (hf : ∀ σ₁ ∈ patSet ρ S₁, ∀ σ₂ ∈ patSet ρ S₂, f (fillPat σ₁ σ₂) = f σ₁) :
    ∑ σ ∈ patSet ρ (S₁ ∪ S₂), patWeight ρ (S₁ ∪ S₂) σ * f σ =
      ∑ σ₁ ∈ patSet ρ S₁, patWeight ρ S₁ σ₁ * f σ₁ := by
  rw [sum_patWeight_union ρ hdisj]
  refine Finset.sum_congr rfl fun σ₁ h1 => ?_
  rw [Finset.sum_congr rfl fun σ₂ h2 => by rw [hf σ₁ h1 σ₂ h2], ← Finset.sum_mul,
    sum_patWeight_eq_one ρ hS₂, one_mul]

/-- Markov tail for `WVal S v σ > t` under `patWeight` on any superset `S_big = primesIoc Y y₀`. -/
lemma patWeight_WVal_tail_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) {Y : ℕ} (hY : 2 ≤ Y) {v y₀ : ℝ}
    (hYv : (Y : ℝ) ≤ v) (hvy : v ≤ y₀) (t : ℝ) :
    ∑ σ ∈ patSet ρ (primesIoc (Y : ℝ) y₀), patWeight ρ (primesIoc (Y : ℝ) y₀) σ *
      (if t < WVal (primesIoc (Y : ℝ) v) v σ then 1 else 0) ≤
    cMGF A * Real.exp (-t) := by
  have hsplit : primesIoc (Y : ℝ) y₀ = primesIoc (Y : ℝ) v ∪ primesIoc v y₀ := (primesIoc_union hYv hvy).symm
  have hdisj : Disjoint (primesIoc (Y : ℝ) v) (primesIoc v y₀) := primesIoc_disjoint le_rfl
  rw [hsplit, patWeight_marginal hdisj (fun _ hp => (prime_of_mem_primesIoc hp).one_le)]
  · calc _ ≤ ∑ σ ∈ patSet ρ (primesIoc (Y : ℝ) v), patWeight ρ (primesIoc (Y : ℝ) v) σ *
              (Real.exp (-t) * Real.exp (WVal (primesIoc (Y : ℝ) v) v σ)) := by
            refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_
              (patWeight_nonneg ρ (fun _ hp => (prime_of_mem_primesIoc hp).one_le) σ)
            split_ifs with hlt
            · rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
            · positivity
      _ = Real.exp (-t) * ∑ σ ∈ patSet ρ (primesIoc (Y : ℝ) v),
            patWeight ρ (primesIoc (Y : ℝ) v) σ * Real.exp (WVal (primesIoc (Y : ℝ) v) v σ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
      _ ≤ Real.exp (-t) * cMGF A := mul_le_mul_of_nonneg_left (patWeight_exp_WVal_le hpal hY hYv) (Real.exp_pos _).le
      _ = cMGF A * Real.exp (-t) := mul_comm _ _
  · intro σ₁ h1 σ₂ h2
    have hcon : WVal (primesIoc (Y : ℝ) v) v (fillPat σ₁ σ₂) = WVal (primesIoc (Y : ℝ) v) v σ₁ :=
      WVal_congr fun p hp => by
        have hp2 : p ∉ primesIoc v y₀ := Finset.disjoint_left.mp hdisj hp
        have hnone : σ₂ p = none := (mem_patSet.mp h2).2 p hp2
        dsimp [fillPat]; cases σ₁ p <;> simp [hnone]
    rw [hcon]

/-- `C_*` regularity predicate on all scales `y_0, ..., y_J`. -/
def IsGoodW (X : ℕ) (θ : ℝ) (D Y : ℕ) (Cstar : ℝ) (J : ℕ) (σ : ℕ → Option ℕ) : Prop :=
  ∀ i : Fin (J + 1),
    WVal (primesIoc (Y : ℝ) (yScale X θ D i.val)) (yScale X θ D i.val) σ ≤
      Cstar * (1 + Real.log ((i.val : ℝ) + 2))

/-- Telescoping bound `∑_{i < N} ((i + 2)^2)⁻¹ ≤ 1`. -/
lemma sum_inv_sq_add_two_le (N : ℕ) :
    ∑ i ∈ Finset.range N, (((i : ℝ) + 2) ^ 2)⁻¹ ≤ 1 := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hstrong : ∀ n : ℕ, ∑ i ∈ Finset.range n, (((i : ℝ) + 2) ^ 2)⁻¹ ≤ 1 - ((n : ℝ) + 1)⁻¹ := by
      intro n; induction n with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ]
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hstep : (((k : ℝ) + 2) ^ 2)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ := by
          have : ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
            field_simp [hk1.ne', hk2.ne']; ring
          rw [this, one_div]; exact inv_anti₀ (by positivity) (by nlinarith)
        have : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
        rw [this]; linarith
    have := hstrong (m + 1)
    have : 0 ≤ (((m + 1 : ℕ) : ℝ) + 1)⁻¹ := by positivity
    linarith

/-- Under `ν_{≤ y_0}`, `¬ IsGoodW` has probability at most `cMGF A * exp(-C_*)` for `C_* ≥ 2`. -/
theorem patWeight_not_isGoodW_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A)
    {X D Y J : ℕ} (hY : 2 ≤ Y) (hX : 1 ≤ X) (hD : 1 ≤ D) {θ Cstar : ℝ}
    (hθ : 0 ≤ θ) (hC : 2 ≤ Cstar)
    (hYyJ : (Y : ℝ) ≤ yScale X θ D J) :
    ∑ σ ∈ patSet ρ (primesIoc (Y : ℝ) (yScale X θ D 0)),
      patWeight ρ (primesIoc (Y : ℝ) (yScale X θ D 0)) σ *
        (if IsGoodW X θ D Y Cstar J σ then 0 else 1) ≤
    cMGF A * Real.exp (-Cstar) := by
  set y₀ := yScale X θ D 0
  set S₀ := primesIoc (Y : ℝ) y₀
  have hS₀ : ∀ p ∈ S₀, 1 ≤ p := fun _ hp => (prime_of_mem_primesIoc hp).one_le
  have hpt : ∀ σ, (if IsGoodW X θ D Y Cstar J σ then (0 : ℝ) else 1) ≤
      ∑ i ∈ Finset.range (J + 1),
        if Cstar * (1 + Real.log ((i : ℝ) + 2)) < WVal (primesIoc (Y : ℝ) (yScale X θ D i)) (yScale X θ D i) σ
        then 1 else 0 := by
    intro σ; split_ifs with hg
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · dsimp [IsGoodW] at hg; push Not at hg
      rcases hg with ⟨i, hi⟩
      refine le_trans (le_of_eq (by simp [hi])) (Finset.single_le_sum
        (f := fun j : ℕ => if Cstar * (1 + Real.log ((j : ℝ) + 2)) <
            WVal (primesIoc (Y : ℝ) (yScale X θ D j)) (yScale X θ D j) σ then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_range.mpr i.isLt))
  calc _ ≤ ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * ∑ i ∈ Finset.range (J + 1),
              if Cstar * (1 + Real.log ((i : ℝ) + 2)) < WVal (primesIoc (Y : ℝ) (yScale X θ D i)) (yScale X θ D i) σ
              then 1 else 0 :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (patWeight_nonneg ρ hS₀ σ)
    _ = ∑ i ∈ Finset.range (J + 1), ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ *
          (if Cstar * (1 + Real.log ((i : ℝ) + 2)) < WVal (primesIoc (Y : ℝ) (yScale X θ D i)) (yScale X θ D i) σ
          then 1 else 0) := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range (J + 1), cMGF A * Real.exp (-(Cstar * (1 + Real.log ((i : ℝ) + 2)))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiJ : i ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact patWeight_WVal_tail_le hpal hY
            (hYyJ.trans (yScale_antitone hX hθ hD hiJ))
            (yScale_antitone hX hθ hD (Nat.zero_le i)) _
    _ ≤ ∑ i ∈ Finset.range (J + 1), (cMGF A * Real.exp (-Cstar)) * (((i : ℝ) + 2) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (cMGF_pos A).le
          have hi2 : (2 : ℝ) ≤ (i : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
          have hli : 0 ≤ Real.log ((i : ℝ) + 2) := Real.log_nonneg (by linarith)
          have hinv : (((i : ℝ) + 2) ^ 2)⁻¹ = Real.exp (-(2 * Real.log ((i : ℝ) + 2))) := by
            rw [Real.exp_neg, show (2 : ℝ) * Real.log ((i : ℝ) + 2) = ((2 : ℕ) : ℝ) * Real.log ((i : ℝ) + 2) by norm_num, ← Real.log_pow, Real.exp_log (by positivity)]
          rw [hinv, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
    _ = (cMGF A * Real.exp (-Cstar)) * ∑ i ∈ Finset.range (J + 1), (((i : ℝ) + 2) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ cMGF A * Real.exp (-Cstar) * 1 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_add_two_le (J + 1)) (mul_nonneg (cMGF_pos A).le (Real.exp_pos _).le)
    _ = cMGF A * Real.exp (-Cstar) := mul_one _

/-! ### 4. Equation (5): Chebyshev bound on `{l < s : W(z_l) > D / 4}` (lines 115–119) -/

/-- Smooth 1-Lipschitz upper indicator for `x > D / 4`. -/
noncomputable def uClip (D : ℕ) (x : ℝ) : ℝ :=
  min 1 (max 0 (x - (D : ℝ) / 4 + 1))

lemma uClip_bounds (D : ℕ) (x : ℝ) : 0 ≤ uClip D x ∧ uClip D x ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

lemma uClip_ge_ind (D : ℕ) (x : ℝ) : (if (D : ℝ) / 4 < x then (1 : ℝ) else 0) ≤ uClip D x := by
  dsimp [uClip]; split_ifs with h
  · exact le_min le_rfl (le_max_of_le_right (by linarith))
  · exact le_min (by norm_num) (le_max_left _ _)

lemma uClip_le_ind (D : ℕ) (x : ℝ) : uClip D x ≤ if (D : ℝ) / 4 - 1 < x then (1 : ℝ) else 0 := by
  dsimp [uClip]; split_ifs with h
  · exact min_le_left _ _
  · refine (min_le_right _ _).trans (max_le le_rfl (by linarith))

lemma abs_uClip_sub_le (D : ℕ) (x y : ℝ) : |uClip D x - uClip D y| ≤ |x - y| := by
  dsimp [uClip]
  have h1 : |max (0 : ℝ) (x - (D : ℝ) / 4 + 1) - max 0 (y - (D : ℝ) / 4 + 1)| ≤ |x - y| := by
    refine (abs_max_sub_max_le_max 0 (x - (D : ℝ) / 4 + 1) 0 (y - (D : ℝ) / 4 + 1)).trans ?_
    have : (x - (D : ℝ) / 4 + 1) - (y - (D : ℝ) / 4 + 1) = x - y := by ring
    simp [this]
  refine (abs_min_sub_min_le_max 1 _ 1 _).trans ?_
  simpa using h1

/-- Condition `(5)`: for all `s₀ ≤ s ≤ J`, `#{l < s : W(z_l) > D / 4} ≤ κ s / (4 D)`. -/
def IsGoodZ5 (A : ℝ) (k C X : ℕ) (θ : ℝ) (D Y s₀ J : ℕ) (σ : ℕ → Option ℕ) : Prop :=
  ∀ s : ℕ, s₀ ≤ s → s ≤ J →
    (((Finset.range s).filter (fun l =>
      (D : ℝ) / 4 < WVal (primesIoc (Y : ℝ) (zPt X θ D l)) (zPt X θ D l) σ)).card : ℝ) ≤
      kappaParam A k C * (s : ℝ) / (4 * (D : ℝ))

private lemma sum_inv_two_pow_le (m : ℕ) :
    ∑ r ∈ Finset.range m, ((2 : ℝ) ^ r)⁻¹ ≤ 2 := by
  have h : ∀ n : ℕ, ∑ r ∈ Finset.range n, ((2 : ℝ) ^ r)⁻¹ = 2 - 2 * ((2 : ℝ) ^ n)⁻¹ := by
    intro n; induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ, mul_inv]; ring
  rw [h m]; linarith [inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m)]

/-- Covariance bound for `uClip D (W_i)` and `uClip D (W_j)` when `i < j < J`. -/
private lemma cov_uClip_W_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A)
    {X D Y : ℕ} (hY : 2 ≤ Y) (hX : 1 ≤ X) (hD : 1 ≤ D) {θ : ℝ} (hθ : 0 < θ)
    {i j : ℕ} (hij : i ≤ j) (hYyj : (Y : ℝ) ≤ yScale X θ D (j + 1)) :
    let y₀ := yScale X θ D 0
    let S₀ := primesIoc (Y : ℝ) y₀
    let f : ℕ → (ℕ → Option ℕ) → ℝ := fun l σ =>
      uClip D (WVal (primesIoc (Y : ℝ) (zPt X θ D l)) (zPt X θ D l) σ)
    let μ : ℕ → ℝ := fun l => ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * f l σ
    ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * ((f i σ - μ i) * (f j σ - μ j)) ≤
      (4 * A + 1) * ((RParam D : ℝ) ^ (j - i))⁻¹ := by
  intro y₀ S₀ f μ
  have hA : 0 ≤ A := palette_A_nonneg hpal
  have hX1 : 1 < X := by
    by_contra hle
    have hXe : X = 1 := by omega
    subst hXe; simp [yScale] at hYyj; omega
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX1)
  have hyj2 : 2 ≤ yScale X θ D (j + 1) := (by exact_mod_cast hY : (2 : ℝ) ≤ Y).trans hYyj
  have hyi2 : 2 ≤ yScale X θ D (i + 1) := hyj2.trans (yScale_antitone hX hθ.le hD (by omega))
  obtain ⟨hyzj, hzbj, hbtj⟩ := yScale_le_zPt_le_bufTop_le_yTop hD hyj2
  obtain ⟨hyzi, hzbi, hbti⟩ := yScale_le_zPt_le_bufTop_le_yTop hD hyi2
  have hzj_le_zi : zPt X θ D j ≤ zPt X θ D i :=
    pow_le_pow_left₀ (yScale_pos _ _ _ _).le (yScale_antitone hX hθ.le hD (by omega)) LBand
  have hzi_le_y0 : zPt X θ D i ≤ y₀ :=
    (hzbi.trans hbti).trans (yScale_antitone hX hθ.le hD (Nat.zero_le _))
  set Sj := primesIoc (Y : ℝ) (zPt X θ D j)
  set Sm := primesIoc (zPt X θ D j) (zPt X θ D i)
  set Si := primesIoc (Y : ℝ) (zPt X θ D i)
  set Sh := primesIoc (zPt X θ D i) y₀
  have hS0_eq : S₀ = Si ∪ Sh := (primesIoc_union (hYyj.trans (hyzj.trans hzj_le_zi)) hzi_le_y0).symm
  have hSi_eq : Si = Sj ∪ Sm := (primesIoc_union (hYyj.trans hyzj) hzj_le_zi).symm
  have hd_ih : Disjoint Si Sh := primesIoc_disjoint le_rfl
  have hd_jm : Disjoint Sj Sm := primesIoc_disjoint le_rfl
  have hSj_pr : ∀ p ∈ Sj, Nat.Prime p := fun _ hp => prime_of_mem_primesIoc hp
  have hSm_pr : ∀ p ∈ Sm, Nat.Prime p := fun _ hp => prime_of_mem_primesIoc hp
  have hSi_pr : ∀ p ∈ Si, Nat.Prime p := fun _ hp => prime_of_mem_primesIoc hp
  have hSh_pr : ∀ p ∈ Sh, Nat.Prime p := fun _ hp => prime_of_mem_primesIoc hp
  -- First marginalize `Sh`
  have hcongr_Si : ∀ l, l = i ∨ l = j → ∀ σ₁ ∈ patSet ρ Si, ∀ σ₂ ∈ patSet ρ Sh,
      f l (fillPat σ₁ σ₂) = f l σ₁ := by
    rintro l (rfl | rfl) σ₁ _ σ₂ h2 <;> dsimp [f] <;> congr 1 <;> refine WVal_congr fun p hp => ?_
    · have : σ₂ p = none := (mem_patSet.mp h2).2 p (Finset.disjoint_left.mp hd_ih hp)
      dsimp [fillPat]; cases σ₁ p <;> simp [this]
    · have : σ₂ p = none := (mem_patSet.mp h2).2 p
        (Finset.disjoint_left.mp hd_ih (primesIoc_subset le_rfl hzj_le_zi hp))
      dsimp [fillPat]; cases σ₁ p <;> simp [this]
  have hμj_eq : μ j = ∑ σj ∈ patSet ρ Sj, patWeight ρ Sj σj * f j σj := by
    have hS0_j : S₀ = Sj ∪ primesIoc (zPt X θ D j) y₀ :=
      (primesIoc_union (hYyj.trans hyzj) (hzj_le_zi.trans hzi_le_y0)).symm
    dsimp [μ]; rw [hS0_j]
    exact patWeight_marginal (primesIoc_disjoint le_rfl) (fun _ hp => (prime_of_mem_primesIoc hp).one_le) _
      fun σ₁ _ σ₂ h2 => by
        dsimp [f]; congr 1; refine WVal_congr fun p hp => ?_
        have : σ₂ p = none := (mem_patSet.mp h2).2 p (Finset.disjoint_left.mp (primesIoc_disjoint le_rfl) hp)
        dsimp [fillPat]; cases σ₁ p <;> simp [this]
  have hμj_bd : 0 ≤ μ j ∧ μ j ≤ 1 := by
    rw [hμj_eq]
    constructor
    · exact Finset.sum_nonneg fun σj _ => mul_nonneg (patWeight_nonneg ρ (fun p hp => (hSj_pr p hp).one_le) σj) (uClip_bounds D _).1
    · calc _ ≤ ∑ σj ∈ patSet ρ Sj, patWeight ρ Sj σj * 1 := Finset.sum_le_sum fun σj _ =>
              mul_le_mul_of_nonneg_left (uClip_bounds D _).2 (patWeight_nonneg ρ (fun p hp => (hSj_pr p hp).one_le) σj)
        _ = 1 := by simp [sum_patWeight_eq_one ρ (fun p hp => (hSj_pr p hp).one_le)]
  have hzero_j : ∑ σj ∈ patSet ρ Sj, patWeight ρ Sj σj * (f j σj - μ j) = 0 := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_patWeight_eq_one ρ (fun p hp => (hSj_pr p hp).one_le), one_mul, hμj_eq, sub_self]
  -- Marginalize out `Sh` and split `Si = Sj ∪ Sm`
  have hcov_split : ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * ((f i σ - μ i) * (f j σ - μ j)) =
      ∑ σm ∈ patSet ρ Sm, patWeight ρ Sm σm *
        ∑ σj ∈ patSet ρ Sj, patWeight ρ Sj σj *
          ((f i (fillPat σj σm) - uClip D (WVal Sm (zPt X θ D i) σm)) * (f j σj - μ j)) := by
    rw [hS0_eq, patWeight_marginal hd_ih (fun p hp => (hSh_pr p hp).one_le) _ fun σ₁ h1 σ₂ h2 => by
      rw [hcongr_Si i (Or.inl rfl) σ₁ h1 σ₂ h2, hcongr_Si j (Or.inr rfl) σ₁ h1 σ₂ h2]]
    rw [hSi_eq, sum_patWeight_union ρ hd_jm]
    have hfj : ∀ σj ∈ patSet ρ Sj, ∀ σm ∈ patSet ρ Sm, f j (fillPat σj σm) = f j σj := fun σj _ σm hm => by
      dsimp [f]; congr 1; refine WVal_congr fun p hp => ?_
      have : σm p = none := (mem_patSet.mp hm).2 p (Finset.disjoint_left.mp hd_jm hp)
      have hfp : fillPat σj σm p = σj p := by dsimp [fillPat]; cases σj p <;> simp [this]
      rw [hfp]
    trans ∑ σj ∈ patSet ρ Sj, ∑ σm ∈ patSet ρ Sm,
        patWeight ρ Sj σj * (patWeight ρ Sm σm * ((f i (fillPat σj σm) - μ i) * (f j σj - μ j)))
    · refine Finset.sum_congr rfl fun σj hj => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σm hm => by rw [hfj σj hj σm hm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σm _ => ?_
    rw [Finset.mul_sum]
    set T := uClip D (WVal Sm (zPt X θ D i) σm)
    have hsub : ∀ σj, (f i (fillPat σj σm) - μ i) * (f j σj - μ j) =
        (f i (fillPat σj σm) - T) * (f j σj - μ j) + (T - μ i) * (f j σj - μ j) := fun _ => by ring
    trans ∑ σj ∈ patSet ρ Sj, (patWeight ρ Sm σm * (patWeight ρ Sj σj * ((f i (fillPat σj σm) - T) * (f j σj - μ j))) +
        patWeight ρ Sm σm * (T - μ i) * (patWeight ρ Sj σj * (f j σj - μ j)))
    · refine Finset.sum_congr rfl fun σj _ => by rw [hsub]; ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hzero_j, mul_zero, add_zero]
  rw [hcov_split]
  set r := ((RParam D : ℝ) ^ (j - i))⁻¹
  have hr_eq : Real.log (zPt X θ D j) / Real.log (zPt X θ D i) = r := by
    have h := log_zPt_ratio hD X θ hij
    have hne : Real.log (X : ℝ) * θ ≠ 0 := by positivity
    simpa [hne, r] using h
  have hWi_eq : ∀ σj ∈ patSet ρ Sj, ∀ σm ∈ patSet ρ Sm,
      WVal Si (zPt X θ D i) (fillPat σj σm) = WVal Sm (zPt X θ D i) σm + r * WVal Sj (zPt X θ D j) σj := by
    intro σj hj σm hm
    have hzi_pos : 0 < Real.log (zPt X θ D i) := Real.log_pos (by linarith)
    have hzj_pos : 0 < Real.log (zPt X θ D j) := Real.log_pos (by linarith)
    dsimp [WVal]
    rw [hSi_eq, patProd_union hd_jm, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr (by have := patProd_pos hSj_pr (fillPat σj σm); omega))
        (Nat.cast_ne_zero.mpr (by have := patProd_pos hSm_pr (fillPat σj σm); omega))]
    have hp1 : patProd Sj (fillPat σj σm) = patProd Sj σj := by
      simp only [patProd_eq_prod]; refine Finset.prod_congr rfl fun p hp => ?_
      have : σm p = none := (mem_patSet.mp hm).2 p (Finset.disjoint_left.mp hd_jm hp)
      have hfp : fillPat σj σm p = σj p := by dsimp [fillPat]; cases σj p <;> simp [this]
      rw [hfp]
    have hp2 : patProd Sm (fillPat σj σm) = patProd Sm σm := by
      simp only [patProd_eq_prod]; refine Finset.prod_congr rfl fun p hp => ?_
      have : σj p = none := (mem_patSet.mp hj).2 p (Finset.disjoint_right.mp hd_jm hp)
      dsimp [fillPat]; simp [this]
    rw [hp1, hp2, ← hr_eq]; field_simp [hzi_pos.ne', hzj_pos.ne']; ring
  have hinner_le : ∀ σm ∈ patSet ρ Sm,
      ∑ σj ∈ patSet ρ Sj, patWeight ρ Sj σj *
        ((f i (fillPat σj σm) - uClip D (WVal Sm (zPt X θ D i) σm)) * (f j σj - μ j)) ≤
      r * (4 * A + 1) := by
    intro σm hm
    calc _ ≤ ∑ σj ∈ patSet ρ Sj, patWeight ρ Sj σj * (r * WVal Sj (zPt X θ D j) σj) := by
          refine Finset.sum_le_sum fun σj hj => mul_le_mul_of_nonneg_left ?_
            (patWeight_nonneg ρ (fun p hp => (hSj_pr p hp).one_le) σj)
          have h1 : |f i (fillPat σj σm) - uClip D (WVal Sm (zPt X θ D i) σm)| ≤ r * WVal Sj (zPt X θ D j) σj := by
            dsimp [f]; rw [hWi_eq σj hj σm hm]
            refine (abs_uClip_sub_le D _ _).trans ?_
            rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (by positivity) (WVal_nonneg hSj_pr (by linarith) σj))]
          have hfb := uClip_bounds D (WVal (primesIoc (Y : ℝ) (zPt X θ D j)) (zPt X θ D j) σj)
          have h2 : |f j σj - μ j| ≤ 1 := abs_le.mpr ⟨by linarith [hfb.1, hμj_bd.2], by linarith [hfb.2, hμj_bd.1]⟩
          calc (f i (fillPat σj σm) - uClip D (WVal Sm (zPt X θ D i) σm)) * (f j σj - μ j)
              ≤ |(f i (fillPat σj σm) - uClip D (WVal Sm (zPt X θ D i) σm)) * (f j σj - μ j)| := le_abs_self _
            _ = |f i (fillPat σj σm) - uClip D (WVal Sm (zPt X θ D i) σm)| * |f j σj - μ j| := abs_mul _ _
            _ ≤ (r * WVal Sj (zPt X θ D j) σj) * 1 := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (by positivity) (WVal_nonneg hSj_pr (by linarith) σj))
            _ = _ := mul_one _
      _ = r * ∑ σj ∈ patSet ρ Sj, patWeight ρ Sj σj * WVal Sj (zPt X θ D j) σj := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ r * (4 * A + 1) := mul_le_mul_of_nonneg_left (patWeight_WVal_le hpal hY (hYyj.trans hyzj)) (by positivity)
  calc _ ≤ ∑ σm ∈ patSet ρ Sm, patWeight ρ Sm σm * (r * (4 * A + 1)) :=
        Finset.sum_le_sum fun σm hm => mul_le_mul_of_nonneg_left (hinner_le σm hm)
          (patWeight_nonneg ρ (fun p hp => (hSm_pr p hp).one_le) σm)
    _ = r * (4 * A + 1) := by rw [← Finset.sum_mul, sum_patWeight_eq_one ρ (fun p hp => (hSm_pr p hp).one_le), one_mul]
    _ = (4 * A + 1) * r := mul_comm _ _

/-- Single-`s` Chebyshev bound for `{l < s : W(z_l) > D / 4} > κ s / (8 D)`. -/
private lemma patWeight_z5_single_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A)
    {k C X D Y s J : ℕ} (hC : 1 ≤ C) (hD : 1 ≤ D) (hY : 2 ≤ Y) (hX : 1 ≤ X)
    {θ : ℝ} (hθ : 0 < θ) (hs1 : 1 ≤ s) (hsJ : s ≤ J)
    (hYyJ : (Y : ℝ) ≤ yScale X θ D J)
    (hD_mean : cMGF A * Real.exp (1 - (D : ℝ) / 4) ≤ kappaParam A k C / (32 * (D : ℝ))) :
    let S₀ := primesIoc (Y : ℝ) (yScale X θ D 0)
    ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ *
      (if kappaParam A k C * (s : ℝ) / (8 * (D : ℝ)) <
          (((Finset.range s).filter (fun l =>
            (D : ℝ) / 4 < WVal (primesIoc (Y : ℝ) (zPt X θ D l)) (zPt X θ D l) σ)).card : ℝ)
       then 1 else 0) ≤
    256 * (12 * A + 3) * (D : ℝ) ^ 2 / (kappaParam A k C ^ 2 * (s : ℝ)) := by
  intro S₀
  have hA : 0 ≤ A := palette_A_nonneg hpal
  have hκ := kappaParam_pos A k hC
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hsr : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hS₀ : ∀ p ∈ S₀, 1 ≤ p := fun _ hp => (prime_of_mem_primesIoc hp).one_le
  set f : ℕ → (ℕ → Option ℕ) → ℝ := fun l σ =>
    uClip D (WVal (primesIoc (Y : ℝ) (zPt X θ D l)) (zPt X θ D l) σ)
  set μ : ℕ → ℝ := fun l => ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * f l σ
  have hμ_le : ∀ l < s, μ l ≤ kappaParam A k C / (32 * (D : ℝ)) := by
    intro l hl
    have hyl : (Y : ℝ) ≤ yScale X θ D (l + 1) := hYyJ.trans (yScale_antitone hX hθ.le hD (by omega))
    obtain ⟨hyzl, hzbl, hbtl⟩ := yScale_le_zPt_le_bufTop_le_yTop hD ((by exact_mod_cast hY : (2 : ℝ) ≤ Y).trans hyl)
    have h1 : μ l ≤ ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ *
        (if (D : ℝ) / 4 - 1 < WVal (primesIoc (Y : ℝ) (zPt X θ D l)) (zPt X θ D l) σ then 1 else 0) :=
      Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (uClip_le_ind D _) (patWeight_nonneg ρ hS₀ σ)
    refine h1.trans ((patWeight_WVal_tail_le hpal hY (hyl.trans hyzl)
      ((hzbl.trans hbtl).trans (yScale_antitone hX hθ.le hD (Nat.zero_le _))) ((D : ℝ) / 4 - 1)).trans ?_)
    rwa [neg_sub]
  -- Variance bound
  have hvar : ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * (∑ l ∈ Finset.range s, (f l σ - μ l)) ^ 2 ≤
      (s : ℝ) * (12 * A + 3) := by
    have hexp : ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * (∑ l ∈ Finset.range s, (f l σ - μ l)) ^ 2 =
        ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
          ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * ((f i σ - μ i) * (f j σ - μ j)) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_comm
    rw [hexp]
    have hR2 : (2 : ℝ) ≤ RParam D := by exact_mod_cast RParam_ge_two hD
    have hcov_sym : ∀ i ∈ Finset.range s, ∀ j ∈ Finset.range s,
        ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * ((f i σ - μ i) * (f j σ - μ j)) ≤
        (if i = j then (4 * A + 1) else 0) +
        (if i < j then (4 * A + 1) * ((2 : ℝ) ^ (j - i))⁻¹ else 0) +
        (if j < i then (4 * A + 1) * ((2 : ℝ) ^ (i - j))⁻¹ else 0) := by
      intro i hi j hj
      have hiJ : (Y : ℝ) ≤ yScale X θ D (i + 1) := hYyJ.trans (yScale_antitone hX hθ.le hD (by have := Finset.mem_range.mp hi; omega))
      have hjJ : (Y : ℝ) ≤ yScale X θ D (j + 1) := hYyJ.trans (yScale_antitone hX hθ.le hD (by have := Finset.mem_range.mp hj; omega))
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp only [hlt.ne, hlt, lt_asymm hlt, ↓reduceIte, zero_add, add_zero]
        exact (cov_uClip_W_le hpal hY hX hD hθ hlt.le hjJ).trans
          (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hR2 _)) (by linarith))
      · simp only [lt_irrefl, ↓reduceIte, add_zero]
        have := cov_uClip_W_le hpal hY hX hD hθ le_rfl hiJ; simpa using this
      · simp only [hgt.ne', hgt, lt_asymm hgt, ↓reduceIte, zero_add]
        have hsw : ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * ((f i σ - μ i) * (f j σ - μ j)) =
            ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * ((f j σ - μ j) * (f i σ - μ i)) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [hsw]
        exact (cov_uClip_W_le hpal hY hX hD hθ hgt.le hiJ).trans
          (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hR2 _)) (by linarith))
    have hrow : ∀ i ∈ Finset.range s,
        ∑ j ∈ Finset.range s, ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * ((f i σ - μ i) * (f j σ - μ j)) ≤
        12 * A + 3 := by
      intro i hi
      refine (Finset.sum_le_sum fun j hj => hcov_sym i hi j hj).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h1 : ∑ j ∈ Finset.range s, (if i = j then (4 * A + 1) else 0) ≤ 4 * A + 1 := by
        simp [Finset.mem_range.mp hi]
      have h2 : ∑ j ∈ Finset.range s, (if i < j then (4 * A + 1) * ((2 : ℝ) ^ (j - i))⁻¹ else 0) ≤
          2 * (4 * A + 1) - (4 * A + 1) := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        have hsub : ((Finset.range s).filter (fun j => i < j)).image (fun j => j - i - 1) ⊆ Finset.range s := by
          intro r hr; rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
          have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; exact Finset.mem_range.mpr (by omega)
        have hinj : Set.InjOn (fun j : ℕ => j - i - 1) (((Finset.range s).filter (fun j => i < j)) : Set ℕ) := by
          intro a ha b hb heq
          dsimp only at heq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega
        have hs : ∑ j ∈ (Finset.range s).filter (fun j => i < j), ((2 : ℝ) ^ (j - i))⁻¹ ≤ 1 := by
          have : ∑ j ∈ (Finset.range s).filter (fun j => i < j), ((2 : ℝ) ^ (j - i))⁻¹ =
              (1 / 2 : ℝ) * ∑ r ∈ ((Finset.range s).filter (fun j => i < j)).image (fun j => j - i - 1), ((2 : ℝ) ^ r)⁻¹ := by
            rw [Finset.sum_image hinj, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have := (Finset.mem_filter.mp hj).2
            have he : j - i = (j - i - 1) + 1 := by omega
            conv_lhs => rw [he]
            rw [pow_succ, mul_inv]; ring
          rw [this]
          linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity : ∀ r ∈ Finset.range s, _ → 0 ≤ ((2 : ℝ) ^ r)⁻¹),
            sum_inv_two_pow_le s]
        nlinarith
      have h3 : ∑ j ∈ Finset.range s, (if j < i then (4 * A + 1) * ((2 : ℝ) ^ (i - j))⁻¹ else 0) ≤ 4 * A + 1 := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        have hsub : ((Finset.range s).filter (fun j => j < i)).image (fun j => i - j - 1) ⊆ Finset.range s := by
          intro r hr; rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
          have := Finset.mem_range.mp hi; exact Finset.mem_range.mpr (by omega)
        have hinj : Set.InjOn (fun j : ℕ => i - j - 1) (((Finset.range s).filter (fun j => j < i)) : Set ℕ) := by
          intro a ha b hb heq
          dsimp only at heq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega
        have hs : ∑ j ∈ (Finset.range s).filter (fun j => j < i), ((2 : ℝ) ^ (i - j))⁻¹ ≤ 1 := by
          have : ∑ j ∈ (Finset.range s).filter (fun j => j < i), ((2 : ℝ) ^ (i - j))⁻¹ =
              (1 / 2 : ℝ) * ∑ r ∈ ((Finset.range s).filter (fun j => j < i)).image (fun j => i - j - 1), ((2 : ℝ) ^ r)⁻¹ := by
            rw [Finset.sum_image hinj, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have := (Finset.mem_filter.mp hj).2
            have he : i - j = (i - j - 1) + 1 := by omega
            conv_lhs => rw [he]
            rw [pow_succ, mul_inv]; ring
          rw [this]
          linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity : ∀ r ∈ Finset.range s, _ → 0 ≤ ((2 : ℝ) ^ r)⁻¹),
            sum_inv_two_pow_le s]
        nlinarith
      linarith
    calc _ ≤ ∑ _i ∈ Finset.range s, (12 * A + 3) := Finset.sum_le_sum hrow
      _ = (s : ℝ) * (12 * A + 3) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  set dev := kappaParam A k C * (s : ℝ) / (16 * (D : ℝ))
  have hdev_pos : 0 < dev := by positivity
  have hdev_sq : dev ^ 2 * (∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ *
      (if kappaParam A k C * (s : ℝ) / (8 * (D : ℝ)) <
          (((Finset.range s).filter (fun l =>
            (D : ℝ) / 4 < WVal (primesIoc (Y : ℝ) (zPt X θ D l)) (zPt X θ D l) σ)).card : ℝ)
       then 1 else 0)) ≤ (s : ℝ) * (12 * A + 3) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun σ _ => ?_).trans hvar
    rw [← mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (patWeight_nonneg ρ hS₀ σ)
    split_ifs with hgt
    · rw [mul_one]
      have hcnt_le : (((Finset.range s).filter (fun l =>
          (D : ℝ) / 4 < WVal (primesIoc (Y : ℝ) (zPt X θ D l)) (zPt X θ D l) σ)).card : ℝ) ≤
          ∑ l ∈ Finset.range s, f l σ := by
        rw [Finset.card_filter]; push_cast
        exact Finset.sum_le_sum fun l _ => by
          have := uClip_ge_ind D (WVal (primesIoc (Y : ℝ) (zPt X θ D l)) (zPt X θ D l) σ)
          split_ifs at this ⊢ <;> simpa using this
      have hμ_sum : ∑ l ∈ Finset.range s, μ l ≤ (s : ℝ) * (kappaParam A k C / (32 * (D : ℝ))) := by
        calc _ ≤ ∑ _l ∈ Finset.range s, (kappaParam A k C / (32 * (D : ℝ))) :=
              Finset.sum_le_sum fun l hl => hμ_le l (Finset.mem_range.mp hl)
          _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hdiff : dev ≤ ∑ l ∈ Finset.range s, (f l σ - μ l) := by
        rw [Finset.sum_sub_distrib]; dsimp [dev]
        have hmul : (s : ℝ) * (kappaParam A k C / (32 * (D : ℝ))) = kappaParam A k C * (s : ℝ) / (32 * (D : ℝ)) := by ring
        have h8 : kappaParam A k C * (s : ℝ) / (8 * (D : ℝ)) = 4 * (kappaParam A k C * (s : ℝ) / (32 * (D : ℝ))) := by ring
        have h16 : kappaParam A k C * (s : ℝ) / (16 * (D : ℝ)) = 2 * (kappaParam A k C * (s : ℝ) / (32 * (D : ℝ))) := by ring
        linarith
      exact pow_le_pow_left₀ hdev_pos.le hdiff 2
    · rw [mul_zero]; exact sq_nonneg _
  rw [le_div_iff₀ (by positivity)]
  have hstep : ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ *
      (if kappaParam A k C * (s : ℝ) / (8 * (D : ℝ)) <
          (((Finset.range s).filter (fun l =>
            (D : ℝ) / 4 < WVal (primesIoc (Y : ℝ) (zPt X θ D l)) (zPt X θ D l) σ)).card : ℝ)
       then 1 else 0) ≤ (s : ℝ) * (12 * A + 3) / dev ^ 2 := (le_div_iff₀' (sq_pos_of_pos hdev_pos)).mpr hdev_sq
  have : (s : ℝ) * (12 * A + 3) / dev ^ 2 * (kappaParam A k C ^ 2 * (s : ℝ)) = 256 * (12 * A + 3) * (D : ℝ) ^ 2 := by
    dsimp [dev]; field_simp [hκ.ne', hDr.ne', hsr.ne']; ring
  linarith [mul_le_mul_of_nonneg_right hstep (by positivity : 0 ≤ kappaParam A k C ^ 2 * (s : ℝ))]

/-- Full dyadic union bound for `¬ IsGoodZ5` under `ν_{≤ y_0}`. -/
theorem patWeight_not_isGoodZ5_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A)
    {k C X D Y s₀ J : ℕ} (hC : 1 ≤ C) (hD : 1 ≤ D) (hY : 2 ≤ Y) (hX : 1 ≤ X)
    {θ : ℝ} (hθ : 0 < θ) (hs₀ : 1 ≤ s₀) (hYyJ : (Y : ℝ) ≤ yScale X θ D J)
    (hD_mean : cMGF A * Real.exp (1 - (D : ℝ) / 4) ≤ kappaParam A k C / (32 * (D : ℝ))) :
    let S₀ := primesIoc (Y : ℝ) (yScale X θ D 0)
    ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * (if IsGoodZ5 A k C X θ D Y s₀ J σ then 0 else 1) ≤
      768 * (12 * A + 3) * (D : ℝ) ^ 2 / (kappaParam A k C ^ 2 * (s₀ : ℝ)) := by
  intro S₀
  have hA : 0 ≤ A := palette_A_nonneg hpal
  have hκ := kappaParam_pos A k hC
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hs₀r : (0 : ℝ) < s₀ := Nat.cast_pos.mpr hs₀
  have hS₀ : ∀ p ∈ S₀, 1 ≤ p := fun _ hp => (prime_of_mem_primesIoc hp).one_le
  by_cases hJ : J < s₀
  · have : ∀ σ, IsGoodZ5 A k C X θ D Y s₀ J σ := fun _ s h1 h2 => by omega
    simp only [this, ↓reduceIte, mul_zero, Finset.sum_const_zero]; positivity
  have hs₀J : s₀ ≤ J := not_lt.mp hJ
  have hJ1 : 1 ≤ J := by omega
  set M := Nat.log 2 J + 2
  let cnt : ℕ → (ℕ → Option ℕ) → ℝ := fun s σ =>
    (((Finset.range s).filter (fun l =>
      (D : ℝ) / 4 < WVal (primesIoc (Y : ℝ) (zPt X θ D l)) (zPt X θ D l) σ)).card : ℝ)
  have hcnt_mono : ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → ∀ σ, cnt s₁ σ ≤ cnt s₂ σ := fun h σ => by
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h)))
  let badAt : ℕ → (ℕ → Option ℕ) → Prop := fun s σ =>
    kappaParam A k C * (s : ℝ) / (8 * (D : ℝ)) < cnt s σ
  have hpt : ∀ σ, (if IsGoodZ5 A k C X θ D Y s₀ J σ then (0 : ℝ) else 1) ≤
      (∑ m ∈ Finset.range M, if s₀ * 2 ^ m ≤ J ∧ badAt (s₀ * 2 ^ m) σ then (1 : ℝ) else 0) +
      (if badAt J σ then (1 : ℝ) else 0) := by
    intro σ; by_cases hg : IsGoodZ5 A k C X θ D Y s₀ J σ
    · simp only [hg, ↓reduceIte]
      exact add_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    · simp only [hg, ↓reduceIte]; by_cases hbJ : badAt J σ
      · simp only [hbJ, ↓reduceIte]
        linarith [Finset.sum_nonneg (s := Finset.range M) (f := fun m => if s₀ * 2 ^ m ≤ J ∧ badAt (s₀ * 2 ^ m) σ then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num)]
      · simp only [hbJ, ↓reduceIte, add_zero]
        dsimp [IsGoodZ5] at hg; push Not at hg
        rcases hg with ⟨s, hss₀, hsJ, hgt⟩
        have hcnt_gt : kappaParam A k C * (s : ℝ) / (4 * (D : ℝ)) < cnt s σ := hgt
        set m := Nat.log 2 (s / s₀) + 1
        have hq_pos : 0 < s / s₀ := Nat.div_pos hss₀ hs₀
        have hm_le : 2 ^ (Nat.log 2 (s / s₀)) ≤ s / s₀ := Nat.pow_log_le_self 2 (by omega)
        have hm_gt : s / s₀ < 2 ^ m := Nat.lt_pow_succ_log_self (by norm_num) (s / s₀)
        have hs_le_sm : s ≤ s₀ * 2 ^ m := by
          have hdm := Nat.div_add_mod s s₀
          have hmod := Nat.mod_lt s hs₀
          have : s / s₀ + 1 ≤ 2 ^ m := hm_gt
          nlinarith
        have hsm_le_2s : s₀ * 2 ^ m ≤ 2 * s := by
          have hdm := Nat.div_add_mod s s₀
          have : s₀ * 2 ^ (Nat.log 2 (s / s₀)) ≤ s := (Nat.mul_le_mul_left s₀ hm_le).trans (by omega)
          rw [show m = Nat.log 2 (s / s₀) + 1 from rfl, pow_succ]; linarith
        have hm_lt_M : m < M := by
          have : Nat.log 2 (s / s₀) ≤ Nat.log 2 J := Nat.log_mono_right ((Nat.div_le_self s s₀).trans hsJ)
          omega
        by_cases hsmJ : s₀ * 2 ^ m ≤ J
        · have hbad_m : badAt (s₀ * 2 ^ m) σ := by
            dsimp [badAt]
            have hcm := hcnt_mono hs_le_sm σ
            have h2sr : ((s₀ * 2 ^ m : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hsm_le_2s
            have : kappaParam A k C * ((s₀ * 2 ^ m : ℕ) : ℝ) / (8 * (D : ℝ)) ≤
                kappaParam A k C * (s : ℝ) / (4 * (D : ℝ)) := by
              have := mul_le_mul_of_nonneg_left h2sr hκ.le
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hDr]
            linarith
          have h1 : (1 : ℝ) ≤ ∑ r ∈ Finset.range M, if s₀ * 2 ^ r ≤ J ∧ badAt (s₀ * 2 ^ r) σ then (1 : ℝ) else 0 :=
            (le_of_eq (by simp [hsmJ, hbad_m])).trans (Finset.single_le_sum
              (f := fun r => if s₀ * 2 ^ r ≤ J ∧ badAt (s₀ * 2 ^ r) σ then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_range.mpr hm_lt_M))
          linarith
        · exfalso; apply hbJ; dsimp [badAt]
          have hcm := hcnt_mono hsJ σ
          have hJ_lt_2s : (J : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (by omega : J ≤ 2 * s)
          have : kappaParam A k C * (J : ℝ) / (8 * (D : ℝ)) ≤ kappaParam A k C * (s : ℝ) / (4 * (D : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hJ_lt_2s hκ.le
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hDr]
          linarith
  set Kconst := 256 * (12 * A + 3) * (D : ℝ) ^ 2 / kappaParam A k C ^ 2
  have hK_nn : 0 ≤ Kconst := by dsimp [Kconst]; positivity
  have hterm_m : ∀ m ∈ Finset.range M,
      ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * (if s₀ * 2 ^ m ≤ J ∧ badAt (s₀ * 2 ^ m) σ then (1 : ℝ) else 0) ≤
      (Kconst / (s₀ : ℝ)) * ((2 : ℝ) ^ m)⁻¹ := by
    intro m _
    by_cases hle : s₀ * 2 ^ m ≤ J
    · have h1 : (∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * (if s₀ * 2 ^ m ≤ J ∧ badAt (s₀ * 2 ^ m) σ then (1 : ℝ) else 0)) =
          ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * (if badAt (s₀ * 2 ^ m) σ then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun _ _ => by simp [hle]
      rw [h1]
      have hb := patWeight_z5_single_le hpal hC hD hY hX hθ (Nat.mul_pos hs₀ (pow_pos (by norm_num) m)) hle hYyJ hD_mean
      refine hb.trans_eq ?_
      dsimp [Kconst]; push_cast; field_simp [hκ.ne', hs₀r.ne']
    · have h0 : (∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * (if s₀ * 2 ^ m ≤ J ∧ badAt (s₀ * 2 ^ m) σ then (1 : ℝ) else 0)) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [hle]
      rw [h0]; positivity
  have hterm_J : ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * (if badAt J σ then (1 : ℝ) else 0) ≤ Kconst / (s₀ : ℝ) := by
    have hb := patWeight_z5_single_le hpal hC hD hY hX hθ hJ1 le_rfl hYyJ hD_mean
    refine hb.trans ?_
    have hJr : (s₀ : ℝ) ≤ (J : ℝ) := by exact_mod_cast hs₀J
    calc _ = Kconst / (J : ℝ) := by dsimp [Kconst]; field_simp [hκ.ne', (show (J : ℝ) ≠ 0 by linarith)]
      _ ≤ Kconst / (s₀ : ℝ) := div_le_div_of_nonneg_left hK_nn hs₀r hJr
  calc _ ≤ ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ *
            ((∑ m ∈ Finset.range M, if s₀ * 2 ^ m ≤ J ∧ badAt (s₀ * 2 ^ m) σ then (1 : ℝ) else 0) +
              (if badAt J σ then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (patWeight_nonneg ρ hS₀ σ)
    _ = (∑ m ∈ Finset.range M, ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ *
            (if s₀ * 2 ^ m ≤ J ∧ badAt (s₀ * 2 ^ m) σ then (1 : ℝ) else 0)) +
          ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * (if badAt J σ then (1 : ℝ) else 0) := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib]; congr 1
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ (∑ m ∈ Finset.range M, (Kconst / (s₀ : ℝ)) * ((2 : ℝ) ^ m)⁻¹) + Kconst / (s₀ : ℝ) :=
          add_le_add (Finset.sum_le_sum hterm_m) hterm_J
    _ = (Kconst / (s₀ : ℝ)) * (∑ m ∈ Finset.range M, ((2 : ℝ) ^ m)⁻¹) + Kconst / (s₀ : ℝ) := by
          rw [← Finset.mul_sum]
    _ ≤ (Kconst / (s₀ : ℝ)) * 2 + Kconst / (s₀ : ℝ) :=
          add_le_add_left (mul_le_mul_of_nonneg_left (sum_inv_two_pow_le M) (by positivity)) _
    _ = 768 * (12 * A + 3) * (D : ℝ) ^ 2 / (kappaParam A k C ^ 2 * (s₀ : ℝ)) := by
          dsimp [Kconst]; ring

/-- Push any event `P : (ℕ → Option ℕ) → Prop` on `obsPat y₀` from arithmetic `Icc 1 X` to `ν_{≤ y_0}`. -/
theorem domination_y0_event {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A)
    {Y F X : ℕ} (hY : 2 ≤ Y) (hF : 1 ≤ F) (hF_pr : ∀ p ∈ F.primeFactors, p ≤ Y) (hYX : Y ≤ X)
    {y₀ : ℝ} (hYy : (Y : ℝ) ≤ y₀) (hyX : y₀ ≤ (X : ℝ))
    (P : (ℕ → Option ℕ) → Prop) :
    let S₀ := primesIoc (Y : ℝ) y₀
    logMass X {n : ℕ | y₀ ^ B1 A ≤ (n : ℝ) ∧
      ((F * obsProd ρ Y y₀ n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧ P (obsPat ρ S₀ n)} ≤
    (54 * cMert) * ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * (if P σ then 1 else 0) := by
  intro S₀
  have hlogX_nn : 0 ≤ (Real.log (X : ℝ))⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))
  have hFr : (0 : ℝ) < F := Nat.cast_pos.mpr hF
  have hS₀ : ∀ p ∈ S₀, 1 ≤ p := fun _ hp => (prime_of_mem_primesIoc hp).one_le
  set E_set := (Finset.Icc 1 X).filter (fun n : ℕ => y₀ ^ B1 A ≤ (n : ℝ) ∧
    ((F * obsProd ρ Y y₀ n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧ P (obsPat ρ S₀ n))
  have hcov : E_set ⊆ (Finset.range F ×ˢ (patSet ρ S₀).filter P).biUnion (fun p =>
      (Finset.Icc 1 X).filter (fun n => n % F = p.1 ∧ obsPat ρ S₀ n = p.2 ∧
        y₀ ^ B1 A ≤ (n : ℝ) ∧ ((F * (suppPat S₀ p.2).prod id : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ))) := by
    intro n hn
    have hnm := Finset.mem_filter.mp hn
    refine Finset.mem_biUnion.mpr ⟨(n % F, obsPat ρ S₀ n),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hF),
        Finset.mem_filter.mpr ⟨obsPat_mem_patSet ρ S₀ n, hnm.2.2.2⟩⟩,
      Finset.mem_filter.mpr ⟨hnm.1, rfl, rfl, hnm.2.1, hnm.2.2.1⟩⟩
  have hlogm : logMass X {n : ℕ | y₀ ^ B1 A ≤ (n : ℝ) ∧ ((F * obsProd ρ Y y₀ n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧ P (obsPat ρ S₀ n)} = (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E_set, (n : ℝ)⁻¹ := by
    rw [logMass]; congr 1; refine Finset.sum_congr (by ext n; simp [E_set]) fun _ _ => rfl
  rw [hlogm]
  calc (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E_set, (n : ℝ)⁻¹
      ≤ (Real.log (X : ℝ))⁻¹ * ∑ p ∈ Finset.range F ×ˢ (patSet ρ S₀).filter P,
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % F = p.1 ∧ obsPat ρ S₀ n = p.2 ∧
            y₀ ^ B1 A ≤ (n : ℝ) ∧ ((F * (suppPat S₀ p.2).prod id : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ)), (n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity).trans
          (sum_biUnion_le_of_nonneg fun _ => by positivity)) hlogX_nn
    _ = ∑ p ∈ Finset.range F ×ˢ (patSet ρ S₀).filter P,
          (Real.log (X : ℝ))⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % F = p.1 ∧ obsPat ρ S₀ n = p.2 ∧
            y₀ ^ B1 A ≤ (n : ℝ) ∧ ((F * (suppPat S₀ p.2).prod id : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ)), (n : ℝ)⁻¹ :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ p ∈ Finset.range F ×ˢ (patSet ρ S₀).filter P,
          (54 * cMert) * ((F : ℝ)⁻¹ * patWeight ρ S₀ p.2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpm := Finset.mem_product.mp hp
        exact domination_y0 hpal hY hF hF_pr hYX hYy hyX (Finset.mem_range.mp hpm.1)
          (Finset.mem_filter.mp hpm.2).1
    _ = (54 * cMert) * ∑ σ ∈ (patSet ρ S₀).filter P, patWeight ρ S₀ σ := by
        rw [Finset.sum_product]; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        have : (F : ℝ) * ((54 * cMert) * ((F : ℝ)⁻¹ * ∑ σ ∈ (patSet ρ S₀).filter P, patWeight ρ S₀ σ)) =
            (54 * cMert) * ∑ σ ∈ (patSet ρ S₀).filter P, patWeight ρ S₀ σ := by field_simp [hFr.ne']
        exact this
    _ = (54 * cMert) * ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * (if P σ then (1 : ℝ) else 0) := by
        rw [Finset.sum_filter]; congr 1; refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp

/-- Existence of large `D ≥ max 8 (B1 A)` satisfying the mean condition for `uClip`. -/
lemma exists_good_D (A : ℝ) (k : ℕ) {C : ℕ} (hC : 1 ≤ C) :
    ∃ D : ℕ, 8 ≤ D ∧ B1 A ≤ D ∧
      cMGF A * Real.exp (1 - (D : ℝ) / 4) ≤ kappaParam A k C / (32 * (D : ℝ)) := by
  have hκ := kappaParam_pos A k hC
  have hM := cMGF_pos A
  set D := max 8 (max (B1 A) (Nat.ceil (64 * (32 * cMGF A * Real.exp 1) / kappaParam A k C) + 1))
  refine ⟨D, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  have hD8 : 8 ≤ D := le_max_left 8 _
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hD_big : 64 * (32 * cMGF A * Real.exp 1) / kappaParam A k C ≤ (D : ℝ) := by
    have h1 : Nat.ceil (64 * (32 * cMGF A * Real.exp 1) / kappaParam A k C) ≤ D :=
      (Nat.le_succ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hexp_ge : 1 + ((D : ℝ) / 8) ≤ Real.exp ((D : ℝ) / 8) := by linarith [Real.add_one_le_exp ((D : ℝ) / 8)]
  have hexp_sq : ((D : ℝ) / 8) ^ 2 ≤ Real.exp ((D : ℝ) / 4) := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (D : ℝ) / 8) (show (D : ℝ) / 8 ≤ Real.exp ((D : ℝ) / 8) by linarith) 2
    rwa [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * ((D : ℝ) / 8) = (D : ℝ) / 4 by push_cast; ring] at h
  have hrew : Real.exp (1 - (D : ℝ) / 4) = Real.exp 1 / Real.exp ((D : ℝ) / 4) := Real.exp_sub 1 _
  rw [hrew, div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have hD2 : 2048 * cMGF A * Real.exp 1 ≤ kappaParam A k C * (D : ℝ) := by
    have := (div_le_iff₀ hκ).mp hD_big; linarith
  have hD3 : (D : ℝ) ^ 2 / 64 ≤ Real.exp ((D : ℝ) / 4) := by nlinarith
  have hD4 : 2 * 2048 * cMGF A * Real.exp 1 ≤ kappaParam A k C * (D : ℝ) * 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hD2 (by positivity : 0 ≤ (D : ℝ))]

/-! ### 5. Marker `j`, regular windows, domination conditions, and terminal bound -/

/-- Logarithmic exponent threshold `L_i = C₀ * (1 + log(i + 2))`. -/
noncomputable def LThresh (C₀ : ℝ) (i : ℕ) : ℝ :=
  C₀ * (1 + Real.log ((i : ℝ) + 2))

lemma LThresh_pos {C₀ : ℝ} (hC : 0 ≤ C₀) (i : ℕ) : C₀ ≤ LThresh C₀ i := by
  have hi : (1 : ℝ) ≤ (i : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have := Real.log_nonneg hi
  dsimp [LThresh]; nlinarith

lemma LThresh_mono {C₀ : ℝ} (hC : 0 ≤ C₀) {i j : ℕ} (hij : i ≤ j) :
    LThresh C₀ i ≤ LThresh C₀ j := by
  refine mul_le_mul_of_nonneg_left (add_le_add_right (Real.log_le_log (by positivity) ?_) 1) hC
  exact_mod_cast (by omega : i + 2 ≤ j + 2)

lemma LThresh_log_yScale_antitone {C₀ : ℝ} (hC : 0 ≤ C₀) {X : ℕ} (hX : 1 ≤ X)
    {θ : ℝ} (hθ : 0 ≤ θ) {D : ℕ} (hD : 1 ≤ D) {i j : ℕ} (hij : i ≤ j) :
    LThresh C₀ j * Real.log (yScale X θ D j) ≤ LThresh C₀ i * Real.log (yScale X θ D i) := by
  have hstep : ∀ m : ℕ, LThresh C₀ (m + 1) * Real.log (yScale X θ D (m + 1)) ≤
      LThresh C₀ m * Real.log (yScale X θ D m) := by
    intro m
    have hlog_step : Real.log (yScale X θ D m) = (RParam D : ℝ) * Real.log (yScale X θ D (m + 1)) := by
      rw [← yScale_succ_pow hD X θ m, Real.log_pow]
    have hR2 : (2 : ℝ) ≤ RParam D := by exact_mod_cast RParam_ge_two hD
    have hlog_nn : 0 ≤ Real.log (yScale X θ D (m + 1)) := by
      dsimp [yScale]; rw [Real.log_exp]; exact div_nonneg (mul_nonneg (Real.log_nonneg (by exact_mod_cast hX)) hθ) (by positivity)
    have hL2 : LThresh C₀ (m + 1) ≤ 2 * LThresh C₀ m := by
      dsimp [LThresh]
      have h1 : ((m + 1 : ℕ) : ℝ) + 2 ≤ 2 * ((m : ℝ) + 2) := by push_cast; linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) (by positivity)] at h2
      nlinarith [log_two_lt_one, Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) ≤ (m : ℝ) + 2)]
    rw [hlog_step]
    have h1 := LThresh_pos hC m
    have h2 : LThresh C₀ m * (↑(RParam D) * Real.log (yScale X θ D (m + 1))) = (LThresh C₀ m * ↑(RParam D)) * Real.log (yScale X θ D (m + 1)) := by ring
    rw [h2]; exact mul_le_mul_of_nonneg_right (by nlinarith) hlog_nn
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact (hstep _).trans ih

/-- Marker `j ∈ {0, ..., J}`: largest `i ≤ J` with `i = 0 ∨ log t ≤ L_{i-1} * log y_{i-1}`. -/
noncomputable def markerOf (X : ℕ) (θ : ℝ) (D : ℕ) (C₀ : ℝ) (J : ℕ) (t : ℝ) : ℕ :=
  ((Finset.range (J + 1)).filter (fun i =>
    i = 0 ∨ Real.log t ≤ LThresh C₀ (i - 1) * Real.log (yScale X θ D (i - 1)))).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ J), Or.inl rfl⟩⟩

lemma markerOf_spec (X : ℕ) (θ : ℝ) (D : ℕ) (C₀ : ℝ) (J : ℕ) (t : ℝ) :
    let j := markerOf X θ D C₀ J t
    j ≤ J ∧
    (0 < j → Real.log t ≤ LThresh C₀ (j - 1) * Real.log (yScale X θ D (j - 1))) ∧
    (j < J → LThresh C₀ j * Real.log (yScale X θ D j) < Real.log t) := by
  intro j
  have hj_def : j = ((Finset.range (J + 1)).filter (fun i =>
    i = 0 ∨ Real.log t ≤ LThresh C₀ (i - 1) * Real.log (yScale X θ D (i - 1)))).max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ J), Or.inl rfl⟩⟩ := rfl
  have hmem : j ∈ _ := hj_def ▸ Finset.max'_mem ((Finset.range (J + 1)).filter (fun i =>
    i = 0 ∨ Real.log t ≤ LThresh C₀ (i - 1) * Real.log (yScale X θ D (i - 1)))) ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ J), Or.inl rfl⟩⟩
  have hmf := Finset.mem_filter.mp hmem
  refine ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hmf.1), fun hj => ?_, fun hj => ?_⟩
  · rcases hmf.2 with h0 | hle; omega; exact hle
  · by_contra hle; push Not at hle
    have hmem' : j + 1 ∈ (Finset.range (J + 1)).filter (fun i =>
        i = 0 ∨ Real.log t ≤ LThresh C₀ (i - 1) * Real.log (yScale X θ D (i - 1))) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inr (by simpa using hle)⟩
    have : j + 1 ≤ j := hj_def.symm ▸ Finset.le_max' _ (j + 1) hmem'; omega

lemma log_t_le_of_lt_marker {C₀ : ℝ} (hC : 0 ≤ C₀) {X : ℕ} (hX : 1 ≤ X)
    {θ : ℝ} (hθ : 0 ≤ θ) {D J l : ℕ} (hD : 1 ≤ D) {t : ℝ}
    (hl : l < markerOf X θ D C₀ J t) :
    Real.log t ≤ LThresh C₀ l * Real.log (yScale X θ D l) := by
  have hj := (markerOf_spec X θ D C₀ J t).2.1 (by omega)
  exact hj.trans (LThresh_log_yScale_antitone hC hX hθ hD (by omega))

/-- Regularity predicate for window `l` (0-based): `n / d ≥ z_l^D` and `F * S_{z_l}(n) ≤ √(n / d)`. -/
def IsRegularWindow (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (Y F X : ℕ) (θ : ℝ) (D l : ℕ)
    (n : ℕ) (d : Finset ℕ) : Prop :=
  (zPt X θ D l) ^ D ≤ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ∧
  ((F * obsProd ρ Y (zPt X θ D l) n : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / ((d.prod id : ℕ) : ℝ))

/-- From `Realizes ρ Q a`, `q ∈ Q`, `n ≡ a q [ZMOD q]`, `IsReducedModulus Y F q`, deduce `ruleMatches`. -/
lemma ruleMatches_highPrimes {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Set ℕ} {a : ℕ → ℤ}
    (hreal : Realizes ρ Q a) {Y F q n : ℕ} {w : ℝ}
    (hqQ : q ∈ Q) (hred : IsReducedModulus Y F q) (hYw : (Y : ℝ) ≤ w)
    (hn : (n : ℤ) ≡ a q [ZMOD (q : ℤ)]) :
    ruleMatches ρ (highPrimes q w) n := by
  intro p hp
  have hpm := Finset.mem_filter.mp hp
  have hp_pr := Nat.prime_of_mem_primeFactors hpm.1
  have hpY : Y < p := by exact_mod_cast lt_of_le_of_lt hYw hpm.2
  have hfilt : (highPrimes q w).filter (fun r => p < r) = q.primeFactors.filter (fun r => p < r) := by
    ext r; simp only [highPrimes, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hr1, _⟩, hr2⟩; exact ⟨hr1, hr2⟩
    · rintro ⟨hr1, hr2⟩
      exact ⟨⟨hr1, hpm.2.trans (by exact_mod_cast hr2)⟩, hr2⟩
  rw [hfilt, ← realizes_high_prime hreal hqQ hred hpm.1 hpY]
  have hdvd : (p : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hpm.1)
  have hmod : (n : ℤ) ≡ a q [ZMOD (p : ℤ)] := hn.of_dvd hdvd
  rw [Int.ModEq] at hmod
  rw [← hmod]
  rw [← Int.natCast_emod, Int.toNat_natCast]

lemma highPrimes_subset_primesIoc {q X : ℕ} {w : ℝ} (hw : 0 ≤ w) (hqX : q ≤ X) :
    highPrimes q w ⊆ primesIoc w (X : ℝ) := by
  intro p hp
  have hpm := Finset.mem_filter.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hpm.1
  have hq0 : q ≠ 0 := (Nat.mem_primeFactors.mp hpm.1).2.2
  have hpq : p ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) (Nat.dvd_of_mem_primeFactors hpm.1)
  exact (mem_primesIoc hw (by positivity)).mpr ⟨hpr, hpm.2, by exact_mod_cast hpq.trans hqX⟩

lemma lowPart_pos (q : ℕ) (w : ℝ) : 1 ≤ lowPart q w := by
  refine Finset.one_le_prod fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hp)).pos _

lemma n_div_highPrimes_bounds {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Set ℕ} {a : ℕ → ℤ}
    (hreal : Realizes ρ Q a) {Y F q n : ℕ} {w : ℝ}
    (hF : 1 ≤ F) (hqQ : q ∈ Q) (hred : IsReducedModulus Y F q) (hYw : (Y : ℝ) ≤ w)
    (hn : (n : ℤ) ≡ a q [ZMOD (q : ℤ)]) :
    let d := highPrimes q w
    let t := (n : ℝ) / (q : ℝ)
    (n : ℝ) / ((d.prod id : ℕ) : ℝ) = t * (lowPart q w : ℝ) ∧
    t ≤ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ∧
    (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ t * ((F * obsProd ρ Y w n : ℕ) : ℝ) := by
  intro d t
  have hq1 : 1 ≤ q := hred.1
  have hd1 : 1 ≤ d.prod id := prod_primes_pos fun p hp => Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hp)
  have hfac := isReduced_factor_w hred hYw
  have heq : (n : ℝ) / ((d.prod id : ℕ) : ℝ) = t * (lowPart q w : ℝ) := by
    have hqr : (q : ℝ) = (lowPart q w : ℝ) * ((d.prod id : ℕ) : ℝ) := by exact_mod_cast hfac
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd0 : ((d.prod id : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [t]; rw [hqr]; field_simp [hd0, (show (lowPart q w : ℝ) ≠ 0 by exact_mod_cast (by have := lowPart_pos q w; omega : lowPart q w ≠ 0))]
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]; exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast lowPart_pos q w)
  · rw [heq]
    have hdvd := isReduced_lowPart_w_dvd hred hreal hqQ hn hYw
    have hle : lowPart q w ≤ F * obsProd ρ Y w n :=
      Nat.le_of_dvd (Nat.mul_pos hF (obsProd_pos ρ Y w n)) hdvd
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity)

/-- Exponentiation helper: if `0 < a` and `log a ≤ M * log b` with `1 < b`, then `a ≤ b^M` (using `rpow`). -/
lemma le_pow_of_log_le_mul {a b : ℝ} {M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log a ≤ M * Real.log b) : a ≤ b ^ M := by
  rw [Real.rpow_def_of_pos hb, mul_comm]
  exact (Real.exp_log ha) ▸ Real.exp_le_exp.mpr h

/-- Exponent multiplier for marker `j < J`. -/
noncomputable def MMarker (R : ℕ) (θ C₀ Cstar : ℝ) (j : ℕ) : ℝ :=
  ((R : ℝ) * C₀ + 1 + Cstar) * (1 + Real.log ((j : ℝ) + 2)) + θ⁻¹

/-- Exponent multiplier for regular window `l < j`. -/
noncomputable def MWindow (C₀ Cstar : ℝ) (l : ℕ) : ℝ :=
  (LBand : ℝ) * (C₀ + 1 + Cstar) * (1 + Real.log ((l : ℝ) + 2))

/-- Domination conditions `(3)` at marker `j < J`. -/
lemma marker_lt_J_conds {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Set ℕ} {a : ℕ → ℤ} {A : ℝ}
    (hreal : Realizes ρ Q a) {Y F X D J q n : ℕ} {θ Cstar C₀ : ℝ}
    (hY : 2 ≤ Y) (hF : 1 ≤ F) (hX : 1 ≤ X) (hD : 1 ≤ D)
    (hθ : 0 < θ) (hCstar : 0 ≤ Cstar) (hC0_B1 : (B1 A : ℝ) ≤ C₀) (hC0_Cs : 2 * (1 + Cstar) ≤ C₀)
    (hqQ : q ∈ Q) (hred : IsReducedModulus Y F q) (hqn : q ≤ n) (hnX : n ≤ X)
    (hn : (n : ℤ) ≡ a q [ZMOD (q : ℤ)])
    (hFyJ : (F : ℝ) ≤ yScale X θ D J) (hYyJ : (Y : ℝ) ≤ yScale X θ D J)
    (hGW : IsGoodW X θ D Y Cstar J (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D 0)) n))
    (hjJ : markerOf X θ D C₀ J ((n : ℝ) / (q : ℝ)) < J) :
    let j := markerOf X θ D C₀ J ((n : ℝ) / (q : ℝ))
    let yj := yScale X θ D j
    let d := highPrimes q yj
    yj ^ B1 A ≤ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ∧
    (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ yj ^ (MMarker (RParam D) θ C₀ Cstar j) ∧
    ((F * obsProd ρ Y yj n : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) := by
  intro j yj d
  have hC0 : 0 ≤ C₀ := by linarith
  have hyj_ge_yJ : yScale X θ D J ≤ yj := yScale_antitone hX hθ.le hD hjJ.le
  have hyj2 : 2 ≤ yj := ((by exact_mod_cast hY : (2 : ℝ) ≤ Y).trans hYyJ).trans hyj_ge_yJ
  have hlyj : 0 < Real.log yj := Real.log_pos (by linarith)
  have hlyj_ge : 1 / 2 < Real.log yj := log_two_gt_half.trans_le (Real.log_le_log (by norm_num) hyj2)
  set t := (n : ℝ) / (q : ℝ)
  have hq1 : 1 ≤ q := hred.1
  have ht1 : 1 ≤ t := (one_le_div (Nat.cast_pos.mpr hq1)).mpr (by exact_mod_cast hqn)
  have hms := markerOf_spec X θ D C₀ J t
  obtain ⟨_, htd_le, htd_ub⟩ := n_div_highPrimes_bounds hreal hF hqQ hred (hYyJ.trans hyj_ge_yJ) hn
  have hnd_pos : 0 < (n : ℝ) / ((d.prod id : ℕ) : ℝ) := lt_of_lt_of_le (by linarith) htd_le
  have hlogt_gt : LThresh C₀ j * Real.log yj < Real.log t := hms.2.2 hjJ
  have hlogFS : Real.log ((F * obsProd ρ Y yj n : ℕ) : ℝ) ≤ (1 + Cstar * (1 + Real.log ((j : ℝ) + 2))) * Real.log yj := by
    have hj_le : j < J + 1 := Nat.lt_succ_of_le (Nat.le_of_lt hjJ)
    have hW := hGW ⟨j, hj_le⟩
    dsimp [WVal] at hW
    have hW_eq : obsProd ρ Y yj n = patProd (primesIoc (Y : ℝ) yj) (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D 0)) n) := by
      simp only [obsProd, patProd_eq_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp0 := primesIoc_subset le_rfl (yScale_antitone hX hθ.le hD (Nat.zero_le j)) hp
      simp [obsPat, hp, hp0]
    rw [← hW_eq] at hW
    have hlogS : Real.log (obsProd ρ Y yj n : ℝ) ≤ Cstar * (1 + Real.log ((j : ℝ) + 2)) * Real.log yj :=
      (div_le_iff₀ hlyj).mp hW
    have hlogF : Real.log (F : ℝ) ≤ Real.log yj := Real.log_le_log (Nat.cast_pos.mpr hF) (hFyJ.trans hyj_ge_yJ)
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr (by have := obsProd_pos ρ Y yj n; omega))]
    linarith
  have hlj_nn : 0 ≤ Real.log ((j : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ((B1 A : ℕ) : ℝ) * Real.log yj ≤ Real.log ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) := by
      have := LThresh_pos hC0 j
      have := Real.log_le_log (by linarith) htd_le
      nlinarith
    have h2 : Real.log (yj ^ B1 A) ≤ Real.log ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) := by rwa [Real.log_pow]
    calc yj ^ B1 A = Real.exp (Real.log (yj ^ B1 A)) := (Real.exp_log (pow_pos (by linarith) _)).symm
      _ ≤ Real.exp (Real.log ((n : ℝ) / ((d.prod id : ℕ) : ℝ))) := Real.exp_le_exp.mpr h2
      _ = (n : ℝ) / ((d.prod id : ℕ) : ℝ) := Real.exp_log hnd_pos
  · refine le_pow_of_log_le_mul hnd_pos (by linarith) ?_
    by_cases hj0 : j = 0
    · have hnd_leX : (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ (X : ℝ) := by
        have hd1 : (1 : ℝ) ≤ (d.prod id : ℕ) := by exact_mod_cast prod_primes_pos fun p hp => Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hp)
        exact (div_le_self (by positivity) hd1).trans (by exact_mod_cast hnX)
      have hlogX_eq : Real.log (X : ℝ) = θ⁻¹ * Real.log yj := by
        have : yj = yScale X θ D 0 := by simp [yj, hj0]
        rw [this, yScale_zero hX, Real.log_exp]; field_simp [hθ.ne']
      have h1 : Real.log ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) ≤ θ⁻¹ * Real.log yj :=
        hlogX_eq ▸ Real.log_le_log hnd_pos hnd_leX
      dsimp [MMarker]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (RParam D : ℝ) * C₀ + 1 + Cstar) (by linarith : 0 ≤ 1 + Real.log ((j : ℝ) + 2))]
    · have hlogt_le := hms.2.1 (Nat.pos_of_ne_zero hj0)
      have hlog_prev : Real.log (yScale X θ D (j - 1)) = (RParam D : ℝ) * Real.log yj := by
        have : j - 1 + 1 = j := by omega
        rw [← yScale_succ_pow hD X θ (j - 1), this, Real.log_pow]
      have hL_le : LThresh C₀ (j - 1) ≤ LThresh C₀ j := LThresh_mono hC0 (by omega)
      have hR_nn : (0 : ℝ) ≤ RParam D := by positivity
      have hlognd : Real.log ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) ≤ Real.log t + Real.log ((F * obsProd ρ Y yj n : ℕ) : ℝ) := by
        have h := Real.log_le_log hnd_pos htd_ub
        rwa [Real.log_mul (by linarith) (Nat.cast_ne_zero.mpr (by have := obsProd_pos ρ Y yj n; positivity))] at h
      dsimp [MMarker, LThresh] at *
      change Real.log t ≤ _ at hlogt_le
      have hLt : Real.log t ≤ C₀ * (1 + Real.log ((j : ℝ) + 2)) * ((RParam D : ℝ) * Real.log yj) := by
        rw [← hlog_prev]; exact hlogt_le.trans (mul_le_mul_of_nonneg_right hL_le (by linarith [hlog_prev, mul_nonneg hR_nn hlyj.le]))
      nlinarith [inv_nonneg.mpr hθ.le]
  · rw [Real.le_sqrt (by positivity) hnd_pos.le, sq]
    have hFS_pos : 0 < ((F * obsProd ρ Y yj n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hF (obsProd_pos ρ Y yj n))
    have hlog2 : 2 * Real.log ((F * obsProd ρ Y yj n : ℕ) : ℝ) ≤ Real.log ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) := by
      have h1 := Real.log_le_log (by linarith) htd_le
      dsimp [LThresh] at hlogt_gt
      have hpos1 : 0 ≤ 1 + Real.log ((j : ℝ) + 2) := by linarith
      have h2C : 2 * (1 + Cstar) * (1 + Real.log ((j : ℝ) + 2)) ≤ C₀ * (1 + Real.log ((j : ℝ) + 2)) := mul_le_mul_of_nonneg_right hC0_Cs hpos1
      nlinarith [mul_le_mul_of_nonneg_right h2C hlyj.le]
    have h3 : Real.log (((F * obsProd ρ Y yj n : ℕ) : ℝ) * ((F * obsProd ρ Y yj n : ℕ) : ℝ)) ≤
        Real.log ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) := by
      rw [Real.log_mul hFS_pos.ne' hFS_pos.ne']; linarith
    exact (Real.exp_log (mul_pos hFS_pos hFS_pos)) ▸ (Real.exp_log hnd_pos) ▸ Real.exp_le_exp.mpr h3

/-- Domination conditions `(3)` at a regular window `l < j`. -/
lemma regular_window_conds {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Set ℕ} {a : ℕ → ℤ} {A : ℝ}
    (hreal : Realizes ρ Q a) {k C Y F X D J l q n : ℕ} {θ Cstar C₀ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hY : 2 ≤ Y) (hF : 1 ≤ F)
    (hX : 1 ≤ X) (hD : 1 ≤ D) (hDB1 : B1 A ≤ D)
    (hθ : 0 < θ) (hCstar : 0 ≤ Cstar) (hC0 : 0 ≤ C₀)
    (hqQ : q ∈ Q) (hred : IsReducedModulus Y F q) (hqn : q ≤ n)
    (hn : (n : ℤ) ≡ a q [ZMOD (q : ℤ)])
    (hFyJ : (F : ℝ) ≤ yScale X θ D J) (hYyJ : (Y : ℝ) ≤ yScale X θ D J)
    (hYsH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D J)
    (hGW : IsGoodW X θ D Y Cstar J (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D 0)) n))
    (hlj : l < markerOf X θ D C₀ J ((n : ℝ) / (q : ℝ)))
    (al : Fin (HParam A k C))
    (hreg : IsRegularWindow ρ Y F X θ D l n (highPrimes q (blockCut ρ A k C X θ D l al))) :
    let w := blockCut ρ A k C X θ D l al
    let z := zPt X θ D l
    let d := highPrimes q w
    z ^ B1 A ≤ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ∧
    (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ w ^ (MWindow C₀ Cstar l) ∧
    ((F * obsProd ρ Y z n : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) := by
  intro w z d
  have hjJ : markerOf X θ D C₀ J ((n : ℝ) / (q : ℝ)) ≤ J := (markerOf_spec X θ D C₀ J _).1
  have hl1J : l + 1 ≤ J := by omega
  have hyl1_ge : yScale X θ D J ≤ yScale X θ D (l + 1) := yScale_antitone hX hθ.le hD hl1J
  have hyl_ge : yScale X θ D J ≤ yScale X θ D l := yScale_antitone hX hθ.le hD (by omega)
  have hyl1_2 : 2 ≤ yScale X θ D (l + 1) := ((by exact_mod_cast hY : (2 : ℝ) ≤ Y).trans hYyJ).trans hyl1_ge
  obtain ⟨hyz, hzb, hbt⟩ := yScale_le_zPt_le_bufTop_le_yTop hD hyl1_2
  obtain ⟨hbw, hwy, _, _⟩ := blockCut_bounds (X := X) (θ := θ) (D := D) (l := l) hpal hC hD hyl1_2
    (hYsH.trans hyl1_ge) al
  refine ⟨?_, ?_, hreg.2⟩
  · exact (pow_le_pow_right₀ (by linarith) hDB1).trans hreg.1
  · set t := (n : ℝ) / (q : ℝ)
    have hq1 : 1 ≤ q := hred.1
    have ht1 : 1 ≤ t := (one_le_div (Nat.cast_pos.mpr hq1)).mpr (by exact_mod_cast hqn)
    obtain ⟨_, htd_le, htd_ub⟩ := n_div_highPrimes_bounds hreal hF hqQ hred
      (hYyJ.trans (hyl1_ge.trans (hyz.trans (hzb.trans hbw)))) hn
    have hnd_pos : 0 < (n : ℝ) / ((d.prod id : ℕ) : ℝ) := lt_of_lt_of_le (by linarith) htd_le
    refine le_pow_of_log_le_mul hnd_pos (by linarith) ?_
    have hlogt := log_t_le_of_lt_marker hC0 hX hθ.le hD hlj
    have hlyl : 0 < Real.log (yScale X θ D l) := Real.log_pos (by linarith)
    have hlog_yl_le : Real.log (yScale X θ D l) ≤ (LBand : ℝ) * Real.log w := by
      rw [← bufTop_pow_LBand hD X θ l, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hbw) (by positivity)
    have hW := hGW ⟨l, by omega⟩
    dsimp [WVal] at hW
    have hW_eq : obsProd ρ Y (yScale X θ D l) n = patProd (primesIoc (Y : ℝ) (yScale X θ D l))
        (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D 0)) n) := by
      simp only [obsProd, patProd_eq_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp0 := primesIoc_subset le_rfl (yScale_antitone hX hθ.le hD (Nat.zero_le l)) hp
      simp [obsPat, hp, hp0]
    rw [← hW_eq] at hW
    have hlogS : Real.log (obsProd ρ Y w n : ℝ) ≤ Cstar * (1 + Real.log ((l : ℝ) + 2)) * Real.log (yScale X θ D l) := by
      have hm := Real.log_le_log (Nat.cast_pos.mpr (obsProd_pos ρ Y w n)) (Nat.cast_le.mpr (obsProd_mono ρ Y hwy n))
      exact hm.trans ((div_le_iff₀ hlyl).mp hW)
    have hlogF : Real.log (F : ℝ) ≤ Real.log (yScale X θ D l) :=
      Real.log_le_log (Nat.cast_pos.mpr hF) (hFyJ.trans hyl_ge)
    have hlognd : Real.log ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) ≤
        Real.log t + Real.log (F : ℝ) + Real.log (obsProd ρ Y w n : ℝ) := by
      have h := Real.log_le_log hnd_pos htd_ub
      have hop_ne : (obsProd ρ Y w n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (obsProd_pos ρ Y w n))
      have hF_ne : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_mul, Real.log_mul (by linarith) (mul_ne_zero hF_ne hop_ne),
        Real.log_mul hF_ne hop_ne] at h
      linarith
    have hll_nn : 0 ≤ Real.log ((l : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) l])
    dsimp [MWindow, LThresh] at *
    have hsum : Real.log ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) ≤
        (C₀ + 1 + Cstar) * (1 + Real.log ((l : ℝ) + 2)) * Real.log (yScale X θ D l) := by nlinarith
    calc Real.log ((n : ℝ) / ((d.prod id : ℕ) : ℝ))
        ≤ (C₀ + 1 + Cstar) * (1 + Real.log ((l : ℝ) + 2)) * ((LBand : ℝ) * Real.log w) :=
          hsum.trans (mul_le_mul_of_nonneg_left hlog_yl_le (by nlinarith))
      _ = (LBand : ℝ) * (C₀ + 1 + Cstar) * (1 + Real.log ((l : ℝ) + 2)) * Real.log w := by ring

/-- Fixed terminal constant (independent of `X` and `J`) for the `j = J` marker bound. -/
noncomputable def cTermConst (_Y F D : ℕ) (Ys C₀ Cstar : ℝ) : ℝ :=
  let U := Nat.ceil (Ys ^ (RParam D)) + 1
  (2 * cMert) * ((F : ℝ) * ((U : ℝ) ^ U)) *
    (1 + ((RParam D : ℝ) ^ 2 * C₀ + (RParam D : ℝ) * (1 + Cstar)) * Real.log Ys)

/-- Direct progression bound at terminal marker `j = J` (Section 4, lines 127–131). -/
theorem domination_terminal_J {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ}
    {Y F X D J : ℕ} (hY : 2 ≤ Y) (hF : 1 ≤ F) (hX : 2 ≤ X) (hD : 1 ≤ D) (_hJ : 1 ≤ J)
    {θ Ys C₀ Cstar : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hYs : 2 ≤ Ys)
    (_hY_Ys : (Y : ℝ) ≤ Ys) (hC₀ : 0 ≤ C₀) (hCstar : 0 ≤ Cstar)
    (hYs_le_yJ : Ys ≤ yScale X θ D J) (hyJ_lt : yScale X θ D J < Ys ^ (RParam D))
    {d : Finset ℕ} (hd : d ⊆ primesIoc (yScale X θ D J) (X : ℝ))
    {r₀ : ℕ} (_hr₀ : r₀ < F)
    {σ : ℕ → Option ℕ} (_hσ : σ ∈ patSet ρ (primesIoc (Y : ℝ) (yScale X θ D J))) :
    let yJ := yScale X θ D J
    let Bterm := Real.exp (((RParam D : ℝ) ^ 2 * C₀ + (RParam D : ℝ) * (1 + Cstar)) *
      (1 + Real.log ((J : ℝ) + 2)) * Real.log Ys)
    (Real.log (X : ℝ))⁻¹ *
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n =>
        ruleMatches ρ d n ∧ n % F = r₀ ∧ obsPat ρ (primesIoc (Y : ℝ) yJ) n = σ ∧
        ((d.prod id : ℕ) : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ Bterm),
        (n : ℝ)⁻¹ ≤
      cTermConst Y F D Ys C₀ Cstar * (1 + Real.log ((J : ℝ) + 2)) *
        bernWeight (primesIoc yJ (X : ℝ)) d * ((F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) yJ) σ) := by
  intro yJ Bterm
  set S_filt := (Finset.Icc 1 X).filter (fun n =>
    ruleMatches ρ d n ∧ n % F = r₀ ∧ obsPat ρ (primesIoc (Y : ℝ) yJ) n = σ ∧
    ((d.prod id : ℕ) : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ Bterm)
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hyJ2 : 2 ≤ yJ := hYs.trans hYs_le_yJ
  have hyJX : yJ ≤ (X : ℝ) := (yScale_antitone (by omega) hθ.le hD (Nat.zero_le J)).trans (yScale_zero_le_X (by omega) hθ1 D)
  have hlogYs : 0 < Real.log Ys := Real.log_pos (by linarith)
  have hlogJ : 0 ≤ Real.log ((J : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) J])
  have hcTerm_nn : 0 ≤ cTermConst Y F D Ys C₀ Cstar := by
    have := cMert_pos; dsimp [cTermConst]; positivity
  by_cases hemp : S_filt = ∅
  · rw [hemp, Finset.sum_empty, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hcTerm_nn (by linarith))
      (bernWeight_nonneg (fun _ hp => (prime_of_mem_primesIoc hp).one_le) d))
      (mul_nonneg (by positivity) (patWeight_nonneg ρ (fun _ hp => (prime_of_mem_primesIoc hp).one_le) σ))
  obtain ⟨n₀, hn₀⟩ := Finset.ne_empty_iff_nonempty.mp hemp
  have hn₀m := Finset.mem_filter.mp hn₀
  -- Every `n ∈ S_filt` has `n % Dprod = n₀ % Dprod`
  set Dprod := d.prod id
  have hDprod_pos : 1 ≤ Dprod := prod_primes_pos fun p hp => prime_of_mem_primesIoc (hd hp)
  have hDr : (0 : ℝ) < Dprod := Nat.cast_pos.mpr hDprod_pos
  have hmod_eq : ∀ n ∈ S_filt, n % Dprod = n₀ % Dprod := by
    intro n hn
    have hrm := (Finset.mem_filter.mp hn).2.1
    have hrm0 := hn₀m.2.1
    have hdvd : (Dprod : ℤ) ∣ (n : ℤ) - (n₀ : ℤ) := by
      rw [show (Dprod : ℤ) = ∏ p ∈ d, (p : ℤ) by simp [Dprod]]
      refine Finset.prod_dvd_of_coprime ?_ fun p hp => ?_
      · intro p hp q hq hpq
        exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (prime_of_mem_primesIoc (hd hp))
          (prime_of_mem_primesIoc (hd hq))).mpr hpq)
      · have h1 := hrm p hp; have h2 := hrm0 p hp
        exact Int.ModEq.dvd (by rw [Int.ModEq]; exact_mod_cast (h2.trans h1.symm))
    have hme : (n : ℤ) ≡ (n₀ : ℤ) [ZMOD (Dprod : ℤ)] := Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hdvd)
    rw [Int.ModEq] at hme; exact_mod_cast hme
  -- Bound `∑_{n ∈ S_filt} 1/n ≤ (1 + log Bterm) / Dprod`
  set K := Nat.floor Bterm
  have hB1 : 1 ≤ Bterm := Real.one_le_exp (by positivity)
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have : Bterm < 1 := (Nat.floor_eq_zero.mp h0); linarith)
  have hcov : S_filt ⊆ (Finset.Icc 1 K).biUnion (fun m =>
      (Finset.Ico (m * Dprod) (m * Dprod + Dprod)).filter (fun n => n % Dprod = n₀ % Dprod)) := by
    intro n hn
    have hnm := Finset.mem_filter.mp hn
    have hge : Dprod ≤ n := by exact_mod_cast hnm.2.2.2.2.1
    have hle : (n : ℝ) ≤ Bterm * (Dprod : ℝ) := (div_le_iff₀ hDr).mp hnm.2.2.2.2.2
    set m := n / Dprod
    have hm1 : 1 ≤ m := Nat.div_pos hge hDprod_pos
    have hmK : m ≤ K := Nat.le_floor (le_of_mul_le_mul_right (by
      have : ((Dprod * m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n Dprod
      rw [Nat.cast_mul] at this; linarith) hDr)
    have hdm : Dprod * m + n % Dprod = n := Nat.div_add_mod n Dprod
    have hmlt := Nat.mod_lt n hDprod_pos
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmK⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by rw [Nat.mul_comm]; omega, by rw [Nat.mul_comm]; omega⟩, hmod_eq n hn⟩⟩
  have hsum_filt : ∑ n ∈ S_filt, (n : ℝ)⁻¹ ≤ (1 + Real.log Bterm) / (Dprod : ℝ) := by
    calc ∑ n ∈ S_filt, (n : ℝ)⁻¹
        ≤ ∑ m ∈ Finset.Icc 1 K, ∑ n ∈ (Finset.Ico (m * Dprod) (m * Dprod + Dprod)).filter
            (fun n => n % Dprod = n₀ % Dprod), (n : ℝ)⁻¹ :=
          (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity).trans
            (sum_biUnion_le_of_nonneg fun _ => by positivity)
      _ ≤ ∑ m ∈ Finset.Icc 1 K, ((m * Dprod : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          calc _ ≤ ∑ _n ∈ (Finset.Ico (m * Dprod) (m * Dprod + Dprod)).filter
                  (fun n => n % Dprod = n₀ % Dprod), ((m * Dprod : ℕ) : ℝ)⁻¹ :=
                Finset.sum_le_sum fun n hn => inv_anti₀ (Nat.cast_pos.mpr (Nat.mul_pos hm1 hDprod_pos))
                  (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1)
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 * ((m * Dprod : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_right
                (by exact_mod_cast card_Ico_mod_le_one (m * Dprod) Dprod (n₀ % Dprod)) (by positivity)
            _ = _ := one_mul _
      _ = (Dprod : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 K, (m : ℝ)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by push_cast; rw [mul_inv, mul_comm]
      _ ≤ (Dprod : ℝ)⁻¹ * (1 + Real.log (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_Icc_le K hK1) (by positivity)
      _ ≤ (Dprod : ℝ)⁻¹ * (1 + Real.log Bterm) :=
          mul_le_mul_of_nonneg_left (add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hK1) (Nat.floor_le (by linarith))) 1) (by positivity)
      _ = (1 + Real.log Bterm) / (Dprod : ℝ) := by rw [div_eq_mul_inv, mul_comm]
  -- Lower bound `patWeight ρ (primesIoc Y yJ) σ ≥ ((U : ℝ) ^ U)⁻¹`
  set U := Nat.ceil (Ys ^ (RParam D)) + 1
  have hS_card : (primesIoc (Y : ℝ) yJ).card ≤ U := by
    have hsub : primesIoc (Y : ℝ) yJ ⊆ Finset.Ioc 0 ⌊yJ⌋₊ := fun p hp =>
      Finset.Ioc_subset_Ioc_left (Nat.zero_le _) (Finset.filter_subset _ _ hp)
    have h1 : (primesIoc (Y : ℝ) yJ).card ≤ ⌊yJ⌋₊ := by simpa using Finset.card_le_card hsub
    have h2 : ⌊yJ⌋₊ ≤ U := Nat.floor_le_of_le ((hyJ_lt.le).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)))
    exact h1.trans h2
  have hU_ge1 : (1 : ℝ) ≤ U := by exact_mod_cast (by omega : 1 ≤ U)
  have hpw_ge : ((U : ℝ) ^ U)⁻¹ ≤ patWeight ρ (primesIoc (Y : ℝ) yJ) σ := by
    have hstep : ∀ p ∈ primesIoc (Y : ℝ) yJ, (U : ℝ)⁻¹ ≤ nuCoord ρ p (σ p) := by
      intro p hp
      have hpm := (mem_primesIoc (by positivity) (by linarith)).mp hp
      have hpU : (p : ℝ) ≤ (U : ℝ) := hpm.2.2.trans (hyJ_lt.le.trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)))
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpm.1.pos
      have hobs : obsPat ρ (primesIoc (Y : ℝ) yJ) n₀ p = σ p := congrFun hn₀m.2.2.2.1 p
      dsimp [obsPat] at hobs; simp only [hp, true_and] at hobs
      cases hsp : σ p with
      | some r =>
        rw [hsp] at hobs; by_cases hmem : n₀ % p ∈ palette ρ p 1
        · simp only [hmem, ↓reduceIte] at hobs
          have : r = n₀ % p := (Option.some.inj hobs).symm; subst this
          simp only [nuCoord, hmem, ↓reduceIte]; exact inv_anti₀ hp_pos hpU
        · simp only [hmem, ↓reduceIte] at hobs; exact absurd hobs (by simp)
      | none =>
        rw [hsp] at hobs; by_cases hmem : n₀ % p ∈ palette ρ p 1
        · simp only [hmem, ↓reduceIte] at hobs; exact absurd hobs (by simp)
        · have hlt : n₀ % p < p := Nat.mod_lt n₀ hpm.1.pos
          have hsub : palette ρ p 1 ⊆ (Finset.range p).erase (n₀ % p) := fun r hr =>
            Finset.mem_erase.mpr ⟨fun heq => hmem (heq ▸ hr), (pow_one p ▸ palette_subset_range ρ p 1 hr)⟩
          have hrc_lt : paletteCard ρ p 1 ≤ p - 1 := by
            have := Finset.card_le_card hsub
            rwa [Finset.card_erase_of_mem (Finset.mem_range.mpr hlt), Finset.card_range] at this
          have hrc_r : (paletteCard ρ p 1 : ℝ) ≤ (p : ℝ) - 1 := by
            have : paletteCard ρ p 1 + 1 ≤ p := by have := hpm.1.one_le; omega
            have : (paletteCard ρ p 1 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
            linarith
          simp only [nuCoord]
          have : (p : ℝ)⁻¹ ≤ 1 - (paletteCard ρ p 1 : ℝ) / (p : ℝ) := by
            rw [le_sub_iff_add_le, inv_eq_one_div, ← add_div, div_le_one hp_pos]; linarith
          exact (inv_anti₀ hp_pos hpU).trans this
    calc ((U : ℝ) ^ U)⁻¹ = ((U : ℝ)⁻¹) ^ U := (inv_pow _ _).symm
      _ ≤ ((U : ℝ)⁻¹) ^ (primesIoc (Y : ℝ) yJ).card :=
          pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hU_ge1) hS_card
      _ = ∏ _p ∈ primesIoc (Y : ℝ) yJ, (U : ℝ)⁻¹ := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ primesIoc (Y : ℝ) yJ, nuCoord ρ p (σ p) := Finset.prod_le_prod₀ (fun _ _ => by positivity) hstep
  -- Combine with `bernWeight_ge_log_ratio`
  have hbern := bernWeight_ge_log_ratio hyJ2 hyJX hd
  have hlyJ_gt : (1 / 2 : ℝ) < Real.log yJ := log_two_gt_half.trans_le (Real.log_le_log (by norm_num) hyJ2)
  have hbw_nn : 0 ≤ bernWeight (primesIoc yJ (X : ℝ)) d :=
    bernWeight_nonneg (fun _ hp => (prime_of_mem_primesIoc hp).one_le) d
  have h1_div : (Dprod : ℝ)⁻¹ * (Real.log (X : ℝ))⁻¹ ≤ 2 * cMert * bernWeight (primesIoc yJ (X : ℝ)) d := by
    have hc := cMert_pos
    have h1 : 1 / (2 * (Dprod : ℝ) * cMert * Real.log (X : ℝ)) ≤ bernWeight (primesIoc yJ (X : ℝ)) d := by
      refine le_trans ?_ hbern
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 < (Dprod : ℝ) * (cMert * Real.log (X : ℝ)) := by positivity
      nlinarith
    rw [div_le_iff₀ (by positivity)] at h1
    rw [← mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have hB_log : 1 + Real.log Bterm ≤
      (1 + ((RParam D : ℝ) ^ 2 * C₀ + (RParam D : ℝ) * (1 + Cstar)) * Real.log Ys) * (1 + Real.log ((J : ℝ) + 2)) := by
    dsimp [Bterm]; rw [Real.log_exp]; nlinarith
  have hF_pw : 1 ≤ ((F : ℝ) * ((U : ℝ) ^ U)) * ((F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) yJ) σ) := by
    have hFr : (0 : ℝ) < F := Nat.cast_pos.mpr hF
    have hUU : (0 : ℝ) < (U : ℝ) ^ U := by positivity
    calc (1 : ℝ) = ((F : ℝ) * (U : ℝ) ^ U) * ((F : ℝ)⁻¹ * ((U : ℝ) ^ U)⁻¹) := by field_simp [hFr.ne', hUU.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpw_ge (by positivity)) (by positivity)
  have hlogB_nn : 0 ≤ 1 + Real.log Bterm := by dsimp [Bterm]; rw [Real.log_exp]; positivity
  calc (Real.log (X : ℝ))⁻¹ * ∑ n ∈ S_filt, (n : ℝ)⁻¹
      ≤ (Real.log (X : ℝ))⁻¹ * ((1 + Real.log Bterm) / (Dprod : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_filt (by positivity)
    _ = (1 + Real.log Bterm) * ((Dprod : ℝ)⁻¹ * (Real.log (X : ℝ))⁻¹) := by ring
    _ ≤ (1 + Real.log Bterm) * (2 * cMert * bernWeight (primesIoc yJ (X : ℝ)) d) :=
        mul_le_mul_of_nonneg_left h1_div hlogB_nn
    _ ≤ ((1 + ((RParam D : ℝ) ^ 2 * C₀ + (RParam D : ℝ) * (1 + Cstar)) * Real.log Ys) * (1 + Real.log ((J : ℝ) + 2))) *
          (2 * cMert * bernWeight (primesIoc yJ (X : ℝ)) d) :=
        mul_le_mul_of_nonneg_right hB_log (by have := cMert_pos; positivity)
    _ ≤ _ := by
        have hpos : 0 ≤ (1 + ((RParam D : ℝ) ^ 2 * C₀ + (RParam D : ℝ) * (1 + Cstar)) * Real.log Ys) *
            (1 + Real.log ((J : ℝ) + 2)) * (2 * cMert * bernWeight (primesIoc yJ (X : ℝ)) d) := by
          have := cMert_pos; positivity
        calc _ = (2 * cMert) * (1 + ((RParam D : ℝ) ^ 2 * C₀ + (RParam D : ℝ) * (1 + Cstar)) * Real.log Ys) *
                (1 + Real.log ((J : ℝ) + 2)) * bernWeight (primesIoc yJ (X : ℝ)) d * 1 := by ring
          _ ≤ (2 * cMert) * (1 + ((RParam D : ℝ) ^ 2 * C₀ + (RParam D : ℝ) * (1 + Cstar)) * Real.log Ys) *
                (1 + Real.log ((J : ℝ) + 2)) * bernWeight (primesIoc yJ (X : ℝ)) d *
                (((F : ℝ) * ((U : ℝ) ^ U)) * ((F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) yJ) σ)) :=
              mul_le_mul_of_nonneg_left hF_pw (by linarith)
          _ = _ := by dsimp [cTermConst]; ring

/-- Terminal upper bound `n / d ≤ Bterm` when `markerOf = J ≥ 1`. -/
lemma terminal_J_ratio_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Set ℕ} {a : ℕ → ℤ}
    (hreal : Realizes ρ Q a) {Y F X D J q n : ℕ} {θ Ys C₀ Cstar : ℝ}
    (_hY : 2 ≤ Y) (hF : 1 ≤ F) (hX : 1 ≤ X) (hD : 1 ≤ D) (hJ : 1 ≤ J)
    (hθ : 0 < θ) (hYs : 2 ≤ Ys) (hC₀ : 0 ≤ C₀) (hCstar : 0 ≤ Cstar)
    (hqQ : q ∈ Q) (hred : IsReducedModulus Y F q) (hqn : q ≤ n)
    (hn : (n : ℤ) ≡ a q [ZMOD (q : ℤ)])
    (hFyJ : (F : ℝ) ≤ yScale X θ D J) (hYyJ : (Y : ℝ) ≤ yScale X θ D J)
    (hYs_le_yJ : Ys ≤ yScale X θ D J) (hyJ_lt : yScale X θ D J < Ys ^ (RParam D))
    (hGW : IsGoodW X θ D Y Cstar J (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D 0)) n))
    (hj_eq : markerOf X θ D C₀ J ((n : ℝ) / (q : ℝ)) = J) :
    let yJ := yScale X θ D J
    let d := highPrimes q yJ
    ((d.prod id : ℕ) : ℝ) ≤ (n : ℝ) ∧
    (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤
      Real.exp (((RParam D : ℝ) ^ 2 * C₀ + (RParam D : ℝ) * (1 + Cstar)) *
        (1 + Real.log ((J : ℝ) + 2)) * Real.log Ys) := by
  intro yJ d
  have hfac := isReduced_factor_w hred hYyJ
  have hd_le_q : d.prod id ≤ q := by
    have : 1 ≤ lowPart q yJ := lowPart_pos q yJ
    nlinarith
  refine ⟨by exact_mod_cast hd_le_q.trans hqn, ?_⟩
  set t := (n : ℝ) / (q : ℝ)
  have hq1 : 1 ≤ q := hred.1
  have ht1 : 1 ≤ t := (one_le_div (Nat.cast_pos.mpr hq1)).mpr (by exact_mod_cast hqn)
  obtain ⟨_, htd_le, htd_ub⟩ := n_div_highPrimes_bounds hreal hF hqQ hred hYyJ hn
  have hnd_pos : 0 < (n : ℝ) / ((d.prod id : ℕ) : ℝ) := lt_of_lt_of_le (by linarith) htd_le
  have hyJ2 : 2 ≤ yJ := hYs.trans hYs_le_yJ
  have hlyJ : 0 < Real.log yJ := Real.log_pos (by linarith)
  have hlyJ_le : Real.log yJ ≤ (RParam D : ℝ) * Real.log Ys := by
    have := Real.log_le_log (by linarith) hyJ_lt.le
    rwa [Real.log_pow] at this
  have hlogt : Real.log t ≤ LThresh C₀ (J - 1) * Real.log (yScale X θ D (J - 1)) := by
    have := (markerOf_spec X θ D C₀ J t).2.1 (by omega)
    simpa [hj_eq] using this
  have hlog_prev : Real.log (yScale X θ D (J - 1)) = (RParam D : ℝ) * Real.log yJ := by
    have : J - 1 + 1 = J := by omega
    rw [← yScale_succ_pow hD X θ (J - 1), this, Real.log_pow]
  have hL_le : LThresh C₀ (J - 1) ≤ LThresh C₀ J := LThresh_mono hC₀ (by omega)
  have hW := hGW ⟨J, by omega⟩
  dsimp [WVal] at hW
  have hW_eq : obsProd ρ Y yJ n = patProd (primesIoc (Y : ℝ) yJ) (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D 0)) n) := by
    simp only [obsProd, patProd_eq_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 := primesIoc_subset le_rfl (yScale_antitone hX hθ.le hD (Nat.zero_le J)) hp
    simp [obsPat, hp, hp0]
  rw [← hW_eq] at hW
  have hlogS : Real.log (obsProd ρ Y yJ n : ℝ) ≤ Cstar * (1 + Real.log ((J : ℝ) + 2)) * Real.log yJ :=
    (div_le_iff₀ hlyJ).mp hW
  have hlogF : Real.log (F : ℝ) ≤ Real.log yJ := Real.log_le_log (Nat.cast_pos.mpr hF) hFyJ
  have hlognd : Real.log ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) ≤
      Real.log t + Real.log (F : ℝ) + Real.log (obsProd ρ Y yJ n : ℝ) := by
    have h := Real.log_le_log hnd_pos htd_ub
    have hop_ne : (obsProd ρ Y yJ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (obsProd_pos ρ Y yJ n))
    have hF_ne : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_mul, Real.log_mul (by linarith) (mul_ne_zero hF_ne hop_ne),
      Real.log_mul hF_ne hop_ne] at h
    linarith
  have hlogJ : 0 ≤ Real.log ((J : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) J])
  have hbound : Real.log ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) ≤
      ((RParam D : ℝ) ^ 2 * C₀ + (RParam D : ℝ) * (1 + Cstar)) * (1 + Real.log ((J : ℝ) + 2)) * Real.log Ys := by
    dsimp [LThresh] at *
    have hR_nn : (0 : ℝ) ≤ RParam D := by positivity
    have hLt : Real.log t ≤ C₀ * (1 + Real.log ((J : ℝ) + 2)) * ((RParam D : ℝ) * Real.log yJ) := by
      rw [← hlog_prev]; exact hlogt.trans (mul_le_mul_of_nonneg_right hL_le (by rw [hlog_prev]; exact mul_nonneg hR_nn hlyJ.le))
    have h1 : Real.log ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) ≤
        ((RParam D : ℝ) * C₀ + (1 + Cstar)) * (1 + Real.log ((J : ℝ) + 2)) * Real.log yJ := by nlinarith
    have hcoeff_nn : 0 ≤ ((RParam D : ℝ) * C₀ + (1 + Cstar)) * (1 + Real.log ((J : ℝ) + 2)) :=
      mul_nonneg (by positivity) (by linarith)
    calc _ ≤ ((RParam D : ℝ) * C₀ + (1 + Cstar)) * (1 + Real.log ((J : ℝ) + 2)) * ((RParam D : ℝ) * Real.log Ys) :=
          h1.trans (mul_le_mul_of_nonneg_left hlyJ_le hcoeff_nn)
      _ = _ := by ring
  calc (n : ℝ) / ((d.prod id : ℕ) : ℝ) = Real.exp (Real.log ((n : ℝ) / ((d.prod id : ℕ) : ℝ))) := (Real.exp_log hnd_pos).symm
    _ ≤ _ := Real.exp_le_exp.mpr hbound

/-- Every good block `l < s` with `W(z_l) ≤ D / 4` is regular (for `D ≥ 4`, `F ≤ y_s`, `q ≤ n`). -/
lemma isRegularWindow_of_good {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    {k C Y F X D s q n : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hY : 2 ≤ Y) (hF : 1 ≤ F)
    (hX : 1 ≤ X) (hD4 : 4 ≤ D) (hθ : 0 < θ)
    (hred : IsReducedModulus Y F q) (hqn : q ≤ n)
    (hFys : (F : ℝ) ≤ yScale X θ D s) (hYys : (Y : ℝ) ≤ yScale X θ D s)
    (hYsH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    {l : ℕ} (hls : l < s) {al : Fin (HParam A k C)}
    (hgood : IsGoodBlockAt ρ A k C X θ D l al (highPrimes q (yScale X θ D s)))
    (hWz : WVal (primesIoc (Y : ℝ) (zPt X θ D l)) (zPt X θ D l)
      (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D 0)) n) ≤ (D : ℝ) / 4) :
    IsRegularWindow ρ Y F X θ D l n (highPrimes q (blockCut ρ A k C X θ D l al)) := by
  have hD : 1 ≤ D := by omega
  have hyl1_ge : yScale X θ D s ≤ yScale X θ D (l + 1) := yScale_antitone hX hθ.le hD (by omega)
  have hyl1_2 : 2 ≤ yScale X θ D (l + 1) := ((by exact_mod_cast hY : (2 : ℝ) ≤ Y).trans hYys).trans hyl1_ge
  obtain ⟨hyz, hzb, hbt⟩ := yScale_le_zPt_le_bufTop_le_yTop hD hyl1_2
  obtain ⟨hbw, hwy, _, _⟩ := blockCut_bounds (X := X) (θ := θ) (D := D) (l := l) hpal hC hD hyl1_2
    (hYsH.trans hyl1_ge) al
  set w := blockCut ρ A k C X θ D l al
  set z := zPt X θ D l
  set d := highPrimes q w
  -- `E` is nonempty and every `p ∈ E` divides `lowPart q w` and satisfies `bufTop l < p`
  obtain ⟨⟨p, hpE⟩, hp_gt⟩ : (highPrimes q (yScale X θ D s) ∩ primesIoc z w).Nonempty ∧
      ∀ p ∈ highPrimes q (yScale X θ D s) ∩ primesIoc z w, bufTop X θ D l < (p : ℝ) :=
    ⟨Finset.one_le_card.mp hgood.2.1.1, hgood.2.2.1⟩
  have hpm := Finset.mem_inter.mp hpE
  have hp_qf : p ∈ q.primeFactors := (Finset.mem_filter.mp hpm.1).1
  have hp_le_w : (p : ℝ) ≤ w := ((mem_primesIoc (by linarith) (by linarith)).mp hpm.2).2.2
  have hp_dvd_low : p ∣ lowPart q w := by
    dsimp [lowPart]
    have hmem : p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w) :=
      Finset.mem_filter.mpr ⟨hp_qf, hp_le_w⟩
    exact (dvd_pow_self p (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp_qf)
      (Nat.one_le_iff_ne_zero.mp hred.1) (Nat.dvd_of_mem_primeFactors hp_qf)).ne').trans
      (Finset.dvd_prod_of_mem _ hmem)
  have hp_le_low : p ≤ lowPart q w := Nat.le_of_dvd (lowPart_pos q w) hp_dvd_low
  have hfac := isReduced_factor_w hred (hYys.trans (hyl1_ge.trans (hyz.trans (hzb.trans hbw))))
  have hd_pos : (0 : ℝ) < (d.prod id : ℕ) := Nat.cast_pos.mpr (prod_primes_pos fun r hr => Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hr))
  have hlow_le_nd : (lowPart q w : ℝ) ≤ (n : ℝ) / ((d.prod id : ℕ) : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    have : lowPart q w * d.prod id ≤ n := hfac ▸ hqn
    exact_mod_cast this
  have hnd_ge : z ^ D ≤ (n : ℝ) / ((d.prod id : ℕ) : ℝ) := by
    have hp_r : z ^ D < (p : ℝ) := hp_gt p hpE
    have : (p : ℝ) ≤ (lowPart q w : ℝ) := by exact_mod_cast hp_le_low
    linarith
  refine ⟨hnd_ge, ?_⟩
  have hz2 : 2 ≤ z := hyl1_2.trans hyz
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hW_eq : obsProd ρ Y z n = patProd (primesIoc (Y : ℝ) z) (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D 0)) n) := by
    simp only [obsProd, patProd_eq_prod]
    refine Finset.prod_congr rfl fun r hr => ?_
    have hr0 := primesIoc_subset le_rfl ((hzb.trans hbt).trans (yScale_antitone hX hθ.le hD (Nat.zero_le l))) hr
    simp [obsPat, hr, hr0]
  dsimp [WVal] at hWz; rw [← hW_eq] at hWz
  have hlogS : Real.log (obsProd ρ Y z n : ℝ) ≤ (D : ℝ) / 4 * Real.log z := (div_le_iff₀ hlz).mp hWz
  have hlogF : Real.log (F : ℝ) ≤ Real.log z := Real.log_le_log (Nat.cast_pos.mpr hF) (hFys.trans (hyl1_ge.trans hyz))
  have hFS_pos : 0 < ((F * obsProd ρ Y z n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hF (obsProd_pos ρ Y z n))
  have hDr : (4 : ℝ) ≤ D := by exact_mod_cast hD4
  have hsq : ((F * obsProd ρ Y z n : ℕ) : ℝ) ^ 2 ≤ z ^ D := by
    have hlog2 : Real.log (((F * obsProd ρ Y z n : ℕ) : ℝ) ^ 2) ≤ Real.log (z ^ D) := by
      rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega))
        (Nat.cast_ne_zero.mpr (by have := obsProd_pos ρ Y z n; omega))]
      push_cast; nlinarith
    calc ((F * obsProd ρ Y z n : ℕ) : ℝ) ^ 2 = Real.exp (Real.log (((F * obsProd ρ Y z n : ℕ) : ℝ) ^ 2)) := (Real.exp_log (sq_pos_of_pos hFS_pos)).symm
      _ ≤ Real.exp (Real.log (z ^ D)) := Real.exp_le_exp.mpr hlog2
      _ = z ^ D := Real.exp_log (pow_pos (by linarith) D)
  exact Real.le_sqrt_of_sq_le (hsq.trans hnd_ge)

/-- Outside `(5)`, if `goodBlockCount > κ s / (2 D)` for `s₀ ≤ s ≤ J`, then at least `κ s / (4 D)`
earlier blocks `l < s` are both good and regular. -/
lemma good_regular_count_ge {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    {k C Y F X D s₀ s J q n : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hY : 2 ≤ Y) (hF : 1 ≤ F)
    (hX : 1 ≤ X) (hD4 : 4 ≤ D) (hθ : 0 < θ)
    (hred : IsReducedModulus Y F q) (hqn : q ≤ n)
    (hFyJ : (F : ℝ) ≤ yScale X θ D J) (hYyJ : (Y : ℝ) ≤ yScale X θ D J)
    (hYsH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D J)
    (hss₀ : s₀ ≤ s) (hsJ : s ≤ J)
    (ch : Fin s → Fin (HParam A k C))
    (hgood_cnt : kappaParam A k C * (s : ℝ) / (2 * (D : ℝ)) <
      (goodBlockCount ρ A k C X θ D s ch (highPrimes q (yScale X θ D s)) : ℝ))
    (hZ5 : IsGoodZ5 A k C X θ D Y s₀ J (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D 0)) n)) :
    kappaParam A k C * (s : ℝ) / (4 * (D : ℝ)) ≤
      ((Finset.univ.filter (fun l : Fin s =>
        IsGoodBlockAt ρ A k C X θ D l.val (ch l) (highPrimes q (yScale X θ D s)) ∧
        IsRegularWindow ρ Y F X θ D l.val n (highPrimes q (blockCut ρ A k C X θ D l.val (ch l))))).card : ℝ) := by
  have hD : 1 ≤ D := by omega
  have hys_ge := yScale_antitone hX hθ.le hD hsJ
  set S_g := Finset.univ.filter (fun l : Fin s =>
    IsGoodBlockAt ρ A k C X θ D l.val (ch l) (highPrimes q (yScale X θ D s)))
  set S_b := Finset.univ.filter (fun l : Fin s =>
    (D : ℝ) / 4 < WVal (primesIoc (Y : ℝ) (zPt X θ D l.val)) (zPt X θ D l.val)
      (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D 0)) n))
  set S_gr := Finset.univ.filter (fun l : Fin s =>
    IsGoodBlockAt ρ A k C X θ D l.val (ch l) (highPrimes q (yScale X θ D s)) ∧
    IsRegularWindow ρ Y F X θ D l.val n (highPrimes q (blockCut ρ A k C X θ D l.val (ch l))))
  have hsub : S_g ⊆ S_gr ∪ S_b := by
    intro l hl
    have hlg := (Finset.mem_filter.mp hl).2
    by_cases hW : (D : ℝ) / 4 < WVal (primesIoc (Y : ℝ) (zPt X θ D l.val)) (zPt X θ D l.val)
        (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D 0)) n)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlg,
        isRegularWindow_of_good hpal hC hY hF hX hD4 hθ hred hqn (hFyJ.trans hys_ge)
          (hYyJ.trans hys_ge) (hYsH.trans hys_ge) l.isLt hlg (not_lt.mp hW)⟩)
  have hcard : S_g.card ≤ S_gr.card + S_b.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hSb_le : (S_b.card : ℝ) ≤ kappaParam A k C * (s : ℝ) / (4 * (D : ℝ)) := by
    have hinj : Set.InjOn (Fin.val : Fin s → ℕ) (S_b : Set (Fin s)) := fun _ _ _ _ h => Fin.ext h
    have hmaps : S_b.image Fin.val ⊆ (Finset.range s).filter (fun l =>
        (D : ℝ) / 4 < WVal (primesIoc (Y : ℝ) (zPt X θ D l)) (zPt X θ D l)
          (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D 0)) n)) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l.isLt, (Finset.mem_filter.mp hl).2⟩
    have hc : S_b.card ≤ ((Finset.range s).filter (fun l =>
        (D : ℝ) / 4 < WVal (primesIoc (Y : ℝ) (zPt X θ D l)) (zPt X θ D l)
          (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D 0)) n))).card := by
      rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hmaps
    exact (Nat.cast_le.mpr hc).trans (hZ5 s hss₀ hsJ)
  have hcr : (S_g.card : ℝ) ≤ (S_gr.card : ℝ) + (S_b.card : ℝ) := by exact_mod_cast hcard
  have hsg_eq : (S_g.card : ℝ) = (goodBlockCount ρ A k C X θ D s ch (highPrimes q (yScale X θ D s)) : ℝ) := rfl
  have hhalf : kappaParam A k C * (s : ℝ) / (2 * (D : ℝ)) =
      2 * (kappaParam A k C * (s : ℝ) / (4 * (D : ℝ))) := by ring
  linarith

end Erdos25Kdyj4
