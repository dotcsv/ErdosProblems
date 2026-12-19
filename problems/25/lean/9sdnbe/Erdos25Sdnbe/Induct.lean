/-
Copyright 2026 Formalization of Erdős Problem 25 Submission 9sdnbe (Inductive Proof of Main Bound).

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
public import Erdos25Sdnbe.Regularity
public import Erdos25Sdnbe.Poisson
public import Erdos25Sdnbe.Compare
public import Erdos25Sdnbe.UnitBridge
import Erdos25Sdnbe.Prob

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inductive Proof of Equation `(3)` (`mainInd_all`)

Completes Sections 5–6 of submission `25/9sdnbe` (with audit fixes 2–6):
- Averages over the truncated Poisson addition configuration `d` across blocks `1..J`.
- Handles heavy proper sub-tuples via the inductive hypothesis on `k - 1` (`gTest`, Markov).
- Routes surviving hits through the first regular success `(6b)`, the unregularized marker
  `(6a)`, or the terminal scale `j = J` `(7)`.
- Bounds each slot by lifting to `(u₀, k, d)`, applying the Poisson splitting decay `(7)`
  (`eq7_split_step`), the unit maximal inequalities (`sum_elig_long_le`, `sum_elig_short_le`),
  and the Cauchy–Schwarz enlargement bound `(8)` (`eq8_cauchy_schwarz`).
-/

@[expose] public section

open scoped BigOperators ENNReal Classical
open Finset Erdos25Arith Erdos25Smooth Erdos25Prob Erdos25Geo Erdos25SdnbeSieve Erdos25SdnbeDensity
  Erdos25SdnbeUnits Erdos25SdnbeModel Erdos25SdnbeRegularity Erdos25SdnbePoisson
  Erdos25SdnbeCompare Erdos25SdnbeUnitBridge

namespace Erdos25SdnbeInduct

/-! ### 1. Basic `GoodX` and `UnitTuple` arithmetic helpers -/

private lemma goodX_theta_lt_one {k C s₀ X : ℕ} {α θ : ℝ} (hGood : GoodX k C α θ s₀ X) :
    θ < 1 := by
  have h1 : θ * (4 * (B1Const : ℝ)) < α :=
    (lt_div_iff₀ (by unfold B1Const; norm_num)).mp hGood.hθ
  have hB1 : (B1Const : ℝ) = 640 := by unfold B1Const; norm_num
  rw [hB1] at h1
  linarith [hGood.hα1, hGood.hθ0]

private lemma goodX_X_ge_one {k C s₀ X : ℕ} {α θ : ℝ} (hGood : GoodX k C α θ s₀ X) :
    1 ≤ X := by have := hGood.hX; omega

private lemma goodX_X_ge_two {k C s₀ X : ℕ} {α θ : ℝ} (hGood : GoodX k C α θ s₀ X) :
    2 ≤ X := by have := hGood.hX; omega

private lemma Be_le_ue {X k : ℕ} {e : UnitTuple} (he : IsValidTuple X k e) :
    e.Be ≤ e.ue := by
  unfold UnitTuple.ue
  exact Nat.le_mul_of_pos_right _ he.De_pos

private lemma coprime_Be_of_coprime_ue {m : ℕ} {e : UnitTuple} (h : Nat.Coprime m e.ue) :
    Nat.Coprime m e.Be := by
  unfold UnitTuple.ue at h
  exact (Nat.coprime_mul_iff_right.mp h).1

private lemma coprime_ue_of_same_supp {X k₁ k₂ m : ℕ} {e₁ e₂ : UnitTuple}
    (he₁ : IsValidTuple X k₁ e₁) (he₂ : IsValidTuple X k₂ e₂)
    (hsupp : e₂.supp = e₁.supp) (hcop : Nat.Coprime m e₁.ue) :
    Nat.Coprime m e₂.ue := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_left _ _)
  have hpu2 : p ∣ e₂.ue := hpd.trans (Nat.gcd_dvd_right _ _)
  unfold UnitTuple.ue UnitTuple.Be UnitTuple.De at hpu2
  have hp_supp2 : p ∈ e₂.supp := by
    rcases hp.dvd_mul.mp hpu2 with h1 | h1 <;>
    · obtain ⟨q, hq, hpq⟩ := Prime.exists_mem_finset_dvd hp.prime h1
      have hqp := (Nat.mem_primesLE.mp (he₂.supp_subset hq)).2
      rwa [(Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)]
  have hp_supp1 : p ∈ e₁.supp := hsupp ▸ hp_supp2
  have hd1 : 1 ≤ e₁.dOf p := (he₁.spec_of_mem hp_supp1).2.1
  have hpu1 : p ∣ e₁.ue := by
    unfold UnitTuple.ue
    refine dvd_mul_of_dvd_right ?_ _
    unfold UnitTuple.De
    exact (dvd_pow_self p (by omega)).trans (Finset.dvd_prod_of_mem _ hp_supp1)
  have h1 : p ∣ Nat.gcd m e₁.ue := Nat.dvd_gcd hpm hpu1
  rw [hcop.gcd_eq_one] at h1
  exact hp.not_dvd_one h1

private lemma Be_factorization_eq_zero_of_mem_block {k C s₀ X i p : ℕ} {α θ : ℝ} {e : UnitTuple}
    (hGood : GoodX k C α θ s₀ X) (he : IsValidTuple X k e)
    (hiJ : i ≤ JBlocks X θ) (hp : p ∈ blockPrimes X θ i) :
    e.Be.factorization p = 0 := by
  rw [factorization_Be he]
  split_ifs with hpe
  · have hnot : p ∉ Nat.primesLE ⌊yScale X θ i⌋₊ := (Finset.mem_sdiff.mp hp).2
    have hpr := blockPrimes_prime hp
    have hgt_fl : ⌊yScale X θ i⌋₊ < p := by
      by_contra hle; exact hnot (Nat.mem_primesLE.mpr ⟨by omega, hpr⟩)
    have hgt_y : yScale X θ i < (p : ℝ) := by
      have := Nat.lt_floor_add_one (yScale X θ i)
      have : (⌊yScale X θ i⌋₊ + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt_fl
      linarith
    have hyJ : yScale X θ (JBlocks X θ) ≤ yScale X θ i :=
      yScale_anti (goodX_X_ge_one hGood) hGood.hθ0.le hiJ
    exact (he.rOf_eq_zero_of_gt_L5 hpe (hGood.hL5_lt_yJ.trans (hyJ.trans_lt hgt_y))).1
  · rfl

private lemma isSmooth_of_dvd {S : Finset ℕ} {a b : ℕ} (hb : IsSmooth S b) (hd : a ∣ b) :
    IsSmooth S a := by
  have ha0 : a ≠ 0 := ne_zero_of_dvd_ne_zero hb.1.ne' hd
  exact ⟨Nat.pos_of_ne_zero ha0, fun p hp => hb.2 p (Nat.primeFactors_mono hd hb.1.ne' hp)⟩

private lemma isSmooth_mono_set {S T : Finset ℕ} (hST : S ⊆ T) {a : ℕ} (ha : IsSmooth S a) :
    IsSmooth T a :=
  ⟨ha.1, fun p hp => hST (ha.2 p hp)⟩

private lemma isSmooth_mul {S : Finset ℕ} {a b : ℕ} (ha : IsSmooth S a) (hb : IsSmooth S b) :
    IsSmooth S (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp => ?_⟩
  rw [Nat.primeFactors_mul ha.1.ne' hb.1.ne', Finset.mem_union] at hp
  exact hp.elim (ha.2 p) (hb.2 p)

private lemma dvd_of_factorization_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p, a.factorization p ≤ b.factorization p) : a ∣ b :=
  (Nat.factorization_le_iff_dvd ha hb).mp h

private lemma geoWeight_eq_zero_of_zero (S : Finset ℕ) : geoWeight S 0 = 0 := by
  unfold geoWeight; simp [IsSmooth]

private lemma pos_of_geoWeight_ne_zero {S : Finset ℕ} {u : ℕ} (h : geoWeight S u ≠ 0) :
    1 ≤ u := by
  by_contra h0; exact h ((show u = 0 by omega) ▸ geoWeight_eq_zero_of_zero S)

private lemma usePrimes_subset_primesLE {X K : ℕ} {θ : ℝ} (hX : 1 ≤ X) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (useK : Fin K → Bool) : usePrimes X K θ useK ⊆ Nat.primesLE X := by
  intro p hp
  rcases Finset.mem_union.mp hp with h | h
  · exact (Finset.mem_sdiff.mp h).1
  · rcases Finset.mem_biUnion.mp h with ⟨l, _, hpl⟩
    exact blockPrimes_subset_primesLE hX hθ0 hθ1 hpl

private lemma sqrtR_sq_eq {t : ℝ} (ht : 0 < t) : sqrtR (t ^ 2) = t := by
  unfold sqrtR
  rw [Real.log_pow]
  push_cast
  rw [mul_div_cancel_left₀ _ (by norm_num), Real.exp_log ht]

private lemma exp_neg_mul_le_of_ge {M c δ : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hδ : 0 < δ)
    {n : ℕ} (hn : M / (c * δ) ≤ (n : ℝ)) :
    M * Real.exp (-(c * (n : ℝ))) ≤ δ := by
  have hx : 0 ≤ c * (n : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg _)
  have h1 : c * (n : ℝ) + 1 ≤ Real.exp (c * (n : ℝ)) := by linarith [Real.add_one_le_exp (c * (n : ℝ))]
  have hpos : 0 < c * (n : ℝ) + 1 := by linarith
  have hexp : Real.exp (-(c * (n : ℝ))) ≤ (c * (n : ℝ) + 1)⁻¹ := by
    rw [Real.exp_neg]; exact (inv_le_inv₀ (Real.exp_pos _) hpos).mpr h1
  have hMle : M ≤ c * (n : ℝ) * δ := by
    have := (div_le_iff₀ (mul_pos hc hδ)).mp hn; linarith
  calc M * Real.exp (-(c * (n : ℝ)))
      ≤ M * (c * (n : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_left hexp hM
    _ ≤ (c * (n : ℝ) * δ) * (c * (n : ℝ) + 1)⁻¹ :=
        mul_le_mul_of_nonneg_right hMle (inv_nonneg.mpr hpos.le)
    _ ≤ ((c * (n : ℝ) + 1) * δ) * (c * (n : ℝ) + 1)⁻¹ :=
        mul_le_mul_of_nonneg_right (by nlinarith) (inv_nonneg.mpr hpos.le)
    _ = δ := by field_simp

/-! ### 2. Tail additions, `evalBlocks` / `v1Of` / `vOutOf` relations, and singleton jumps -/

/-- Product of added Poisson jumps on blocks `s + 1 .. K` (indices `s ≤ l.val`). -/
noncomputable def dTailFrom {X K N : ℕ} {θ : ℝ} (d : BlockCfg X K N θ) (s : ℕ) : ℕ :=
  ∏ l : Fin K, if s ≤ l.val then evalJump (blockPrimes X θ (l.val + 1)) N (d l) else 1

private lemma dTailFrom_pos {X K N : ℕ} {θ : ℝ} (d : BlockCfg X K N θ) (s : ℕ) :
    1 ≤ dTailFrom d s := by
  unfold dTailFrom
  exact Nat.succ_le_of_lt (Finset.prod_pos fun l _ => by
    split_ifs
    · exact evalJump_pos (fun _ hp => blockPrimes_prime hp) N (d l)
    · norm_num)

private lemma dTailFrom_dvd_evalBlocks {X K N : ℕ} {θ : ℝ} (d : BlockCfg X K N θ) (s : ℕ) :
    dTailFrom d s ∣ evalBlocks X K N θ d := by
  unfold dTailFrom evalBlocks
  exact Finset.prod_dvd_prod_of_dvd _ _ fun l _ => by split_ifs <;> [exact dvd_rfl; exact one_dvd _]

private lemma dTailFrom_isSmooth {X K N s : ℕ} {θ : ℝ} (hX : 1 ≤ X) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (d : BlockCfg X K N θ) : IsSmooth (Nat.primesLE X) (dTailFrom d s) := by
  refine ⟨dTailFrom_pos d s, fun p hp => ?_⟩
  obtain ⟨l, _, hpl⟩ := Prime.exists_mem_finset_dvd (Nat.prime_of_mem_primeFactors hp).prime
    (Nat.dvd_of_mem_primeFactors hp)
  split_ifs at hpl with hs
  · exact blockPrimes_subset_primesLE hX hθ0 hθ1
      ((evalJump_isSmooth (fun _ hq => blockPrimes_prime hq) N (d l)).2 p
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpl,
          (evalJump_pos (fun _ hq => blockPrimes_prime hq) N _).ne'⟩))
  · exact absurd hpl (Nat.prime_of_mem_primeFactors hp).not_dvd_one

private lemma vBase_eq_v_mul_tail {X K N s : ℕ} {θ : ℝ} (hX : 1 ≤ X) (hθ0 : 0 ≤ θ)
    (hs : s ≤ K) {useK useD : Fin K → Bool}
    (huseK_lt : ∀ l : Fin K, l.val < s → useK l = true)
    {v : ℕ} (hv : IsSmooth (usePrimes X K θ useK) v)
    {k d : BlockCfg X K N θ} (hmk : matchesUseK useK v k) :
    vOutOf X K N s θ useK useD (restrictSmooth (restPrimes X K θ) v) k d *
        evalBlocks X s N θ (fun r => k ⟨r.val, by omega⟩) =
      v * ∏ l : Fin K,
        if s ≤ l.val ∧ useD l = true then evalJump (blockPrimes X θ (l.val + 1)) N (d l) else 1 := by
  have hveq := isSmooth_usePrimes_eq_mul hX hθ0 useK hv hmk
  unfold vOutOf evalBlocks
  rw [prod_fin_split hs (fun l : Fin K =>
    if s ≤ l.val then
      (if useK l = true then evalJump (blockPrimes X θ (l.val + 1)) N (k l) else 1) *
      (if useD l = true then evalJump (blockPrimes X θ (l.val + 1)) N (d l) else 1)
    else 1)]
  have hpref1 : ∏ r : Fin s,
      (if s ≤ r.val then
        (if useK ⟨r.val, by omega⟩ = true then evalJump (blockPrimes X θ (r.val + 1)) N (k ⟨r.val, by omega⟩) else 1) *
        (if useD ⟨r.val, by omega⟩ = true then evalJump (blockPrimes X θ (r.val + 1)) N (d ⟨r.val, by omega⟩) else 1)
      else 1) = 1 := Finset.prod_eq_one fun r _ => by simp [show ¬ s ≤ r.val by omega]
  rw [hpref1, one_mul]
  have htail1 : ∏ l : {l : Fin K // ¬ l.val < s},
      (if s ≤ l.1.val then
        (if useK l.1 = true then evalJump (blockPrimes X θ (l.1.val + 1)) N (k l.1) else 1) *
        (if useD l.1 = true then evalJump (blockPrimes X θ (l.1.val + 1)) N (d l.1) else 1)
      else 1) =
      (∏ l : {l : Fin K // ¬ l.val < s},
        if useK l.1 = true then evalJump (blockPrimes X θ (l.1.val + 1)) N (k l.1) else 1) *
      (∏ l : {l : Fin K // ¬ l.val < s},
        if useD l.1 = true then evalJump (blockPrimes X θ (l.1.val + 1)) N (d l.1) else 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by
      have hge : s ≤ l.1.val := by have := l.2; omega
      simp [hge]
  rw [htail1]
  have hKsplit : ∏ l : Fin K,
      (if useK l = true then evalJump (blockPrimes X θ (l.val + 1)) N (k l) else 1) =
      (∏ r : Fin s, evalJump (blockPrimes X θ (r.val + 1)) N (k ⟨r.val, by omega⟩)) *
      (∏ l : {l : Fin K // ¬ l.val < s},
        if useK l.1 = true then evalJump (blockPrimes X θ (l.1.val + 1)) N (k l.1) else 1) := by
    rw [prod_fin_split hs]
    congr 1
    exact Finset.prod_congr rfl fun r _ => by simp [huseK_lt ⟨r.val, by omega⟩ r.isLt]
  have hDsplit : ∏ l : Fin K,
      (if s ≤ l.val ∧ useD l = true then evalJump (blockPrimes X θ (l.val + 1)) N (d l) else 1) =
      ∏ l : {l : Fin K // ¬ l.val < s},
        if useD l.1 = true then evalJump (blockPrimes X θ (l.1.val + 1)) N (d l.1) else 1 := by
    rw [prod_fin_split hs]
    have hp : ∏ r : Fin s,
        (if s ≤ r.val ∧ useD ⟨r.val, by omega⟩ = true then evalJump (blockPrimes X θ (r.val + 1)) N (d ⟨r.val, by omega⟩) else 1) = 1 :=
      Finset.prod_eq_one fun r _ => by simp [show ¬ s ≤ r.val by omega]
    rw [hp, one_mul]
    exact Finset.prod_congr rfl fun l _ => by
      have hge : s ≤ l.1.val := by have := l.2; omega
      simp [hge]
  rw [hDsplit]
  conv_rhs => rw [hveq]
  rw [hKsplit]
  ring

private lemma vBase_dvd_v1Of {X K N s : ℕ} {θ : ℝ} (hs : s ≤ K)
    (useK useD : Fin K → Bool) (u₀ : ℕ) (k d : BlockCfg X K N θ) :
    vOutOf X K N s θ useK useD u₀ k d *
        evalBlocks X s N θ (fun r => k ⟨r.val, by omega⟩) ∣
      v1Of s hs useK useD u₀ k d := by
  unfold v1Of evalBlocks
  refine Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_dvd _ _ fun r _ => ?_)
  exact evalJump_dvd_of_le N fun e => by dsimp; omega

private lemma v1Of_dvd_v_mul_d {X K N s : ℕ} {θ : ℝ} (hX : 1 ≤ X) (hθ0 : 0 ≤ θ)
    (hs : s ≤ K) {useK useD : Fin K → Bool}
    (huseK_lt : ∀ l : Fin K, l.val < s → useK l = true)
    {v : ℕ} (hv : IsSmooth (usePrimes X K θ useK) v)
    {k d : BlockCfg X K N θ} (hmk : matchesUseK useK v k) :
    v1Of s hs useK useD (restrictSmooth (restPrimes X K θ) v) k d ∣
      v * evalBlocks X K N θ d := by
  have hbase := vBase_eq_v_mul_tail hX hθ0 hs (useD := useD) (d := d) huseK_lt hv hmk
  have hv1 : v1Of s hs useK useD (restrictSmooth (restPrimes X K θ) v) k d =
      vOutOf X K N s θ useK useD (restrictSmooth (restPrimes X K θ) v) k d *
        evalBlocks X s N θ (fun r => k ⟨r.val, by omega⟩) *
        evalBlocks X s N θ (fun r => d ⟨r.val, by omega⟩) := by
    unfold v1Of evalBlocks
    rw [mul_assoc]; congr 1
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ =>
      evalJump_add (blockPrimes X θ (r.val + 1)) N (k ⟨r.val, by omega⟩) (d ⟨r.val, by omega⟩)
  rw [hv1, hbase, mul_assoc]
  refine Nat.mul_dvd_mul_left _ ?_
  unfold evalBlocks
  rw [prod_fin_split hs (fun l : Fin K => evalJump (blockPrimes X θ (l.val + 1)) N (d l)),
    prod_fin_split hs (fun l : Fin K =>
      if s ≤ l.val ∧ useD l = true then evalJump (blockPrimes X θ (l.val + 1)) N (d l) else 1)]
  have hp : ∏ r : Fin s,
      (if s ≤ r.val ∧ useD ⟨r.val, by omega⟩ = true then evalJump (blockPrimes X θ (r.val + 1)) N (d ⟨r.val, by omega⟩) else 1) = 1 :=
    Finset.prod_eq_one fun r _ => by simp [show ¬ s ≤ r.val by omega]
  rw [hp, one_mul, mul_comm]
  exact Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_dvd _ _ fun l _ => by
    split_ifs <;> [exact dvd_rfl; exact one_dvd _])

private lemma vOutOf_pos {X K N s : ℕ} {θ : ℝ} (useK useD : Fin K → Bool)
    {u₀ : ℕ} (hu : 1 ≤ u₀) (k d : BlockCfg X K N θ) :
    1 ≤ vOutOf X K N s θ useK useD u₀ k d := by
  unfold vOutOf
  refine Nat.mul_pos hu (Finset.prod_pos fun l _ => ?_)
  by_cases h1 : s ≤ l.val
  · rw [ite_eq_left_iff.mpr fun h => absurd h1 h]
    exact Nat.mul_pos
      (by split_ifs <;> [exact evalJump_pos (fun _ hp => blockPrimes_prime hp) N _; norm_num])
      (by split_ifs <;> [exact evalJump_pos (fun _ hp => blockPrimes_prime hp) N _; norm_num])
  · rw [ite_eq_right_iff.mpr fun h => absurd h h1]; norm_num

private lemma vOutTail_pos {X K N s : ℕ} {θ : ℝ} (useK useD : Fin K → Bool)
    {u₀ : ℕ} (hu : 1 ≤ u₀) (k₂ d₂ : BlockTailCfg X K N s θ) :
    1 ≤ vOutTail X K N s θ useK useD u₀ k₂ d₂ := by
  unfold vOutTail
  refine Nat.mul_pos hu (Finset.prod_pos fun l _ => ?_)
  exact Nat.mul_pos
    (by split_ifs <;> [exact evalJump_pos (fun _ hp => blockPrimes_prime hp) N _; norm_num])
    (by split_ifs <;> [exact evalJump_pos (fun _ hp => blockPrimes_prime hp) N _; norm_num])

private lemma v1Of_pos {X K N s : ℕ} {θ : ℝ} (hs : s ≤ K)
    (useK useD : Fin K → Bool) {u₀ : ℕ} (hu : 1 ≤ u₀) (k d : BlockCfg X K N θ) :
    1 ≤ v1Of s hs useK useD u₀ k d :=
  Nat.mul_pos (vOutOf_pos useK useD hu k d) (evalBlocks_pos _)

private lemma vOutTail_mul_dvd_join {X K N s : ℕ} {θ : ℝ} (hs : s ≤ K)
    (useK useD : Fin K → Bool) (u₀ : ℕ)
    (k₂ d₂ : BlockTailCfg X K N s θ) (c₁ : BlockCfg X s N θ) :
    vOutTail X K N s θ useK useD u₀ k₂ d₂ * evalBlocks X s N θ c₁ ∣
      u₀ * evalBlocks X K N θ (joinBlockCfg c₁ (fun l e => k₂ l e + d₂ l e)) := by
  rw [evalBlocks_join hs]
  unfold vOutTail
  rw [mul_assoc, mul_comm _ (evalBlocks X s N θ c₁)]
  refine Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ ?_)
  refine Finset.prod_dvd_prod_of_dvd _ _ fun l _ => ?_
  rw [evalJump_add]
  exact Nat.mul_dvd_mul
    (by split_ifs <;> [exact dvd_rfl; exact one_dvd _])
    (by split_ifs <;> [exact dvd_rfl; exact one_dvd _])

private lemma factorization_evalBlocks_block {X K N : ℕ} {θ : ℝ} (κ : BlockCfg X K N θ) (q : ℕ) :
    (evalBlocks X K N θ κ).factorization q =
      ∑ l : Fin K, (evalJump (blockPrimes X θ (l.val + 1)) N (κ l)).factorization q := by
  unfold evalBlocks
  rw [Nat.factorization_prod (fun l _ => (evalJump_pos (fun _ hp => blockPrimes_prime hp) N _).ne')]
  change (FunLike.evalAddMonoidHom (ℕ →₀ ℕ) q) _ = _
  rw [map_sum]; rfl

private lemma factorization_evalBlocks_eq_zero_of_le_yK {X K N q : ℕ} {θ : ℝ}
    (hX : 1 ≤ X) (hθ0 : 0 ≤ θ) (κ : BlockCfg X K N θ) (hq : q ≤ ⌊yScale X θ K⌋₊) :
    (evalBlocks X K N θ κ).factorization q = 0 := by
  rw [factorization_evalBlocks_block]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [factorization_evalJump (fun _ hp => blockPrimes_prime hp)]
  split_ifs with hql
  · exfalso
    exact (Finset.mem_sdiff.mp hql).2 (Nat.mem_primesLE.mpr
      ⟨hq.trans (Nat.floor_mono (yScale_anti hX hθ0 (by omega))), blockPrimes_prime hql⟩)
  · rfl

private lemma restrictSmooth_evalBlocks_eq {X K N : ℕ} {θ : ℝ}
    (hX : 1 ≤ X) (hθ0 : 0 ≤ θ) (κ : BlockCfg X K N θ) (l₀ : Fin K) :
    restrictSmooth (blockPrimes X θ (l₀.val + 1)) (evalBlocks X K N θ κ) =
      evalJump (blockPrimes X θ (l₀.val + 1)) N (κ l₀) := by
  have hS : ∀ p ∈ blockPrimes X θ (l₀.val + 1), Nat.Prime p := fun _ hp => blockPrimes_prime hp
  rw [← Nat.factorization_inj (restrictSmooth_pos hS _).ne' (evalJump_pos hS N _).ne']
  ext q
  rw [factorization_restrictSmooth hS]
  by_cases hq : q ∈ blockPrimes X θ (l₀.val + 1)
  · simp only [hq, ↓reduceIte]
    rw [factorization_evalBlocks_block, Finset.sum_eq_single l₀]
    · intro l _ hlne
      rw [factorization_evalJump (fun _ hp => blockPrimes_prime hp)]
      have hdisj := blockPrimes_pairwise_disjoint hX hθ0 (l₀.val + 1) (l.val + 1)
        (by omega) (by omega) (fun h => hlne (Fin.ext (by omega)))
      simp [Finset.disjoint_left.mp hdisj hq]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hq, ↓reduceIte]
    rw [factorization_evalJump hS]; simp [hq]

private lemma singleton_jump_spec {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {N : ℕ} (hN0 : 0 < N)
    {κ δ : JumpCfg S N} {p₀ : ℕ} (hp₀ : p₀ ∈ S) (heq : evalJump S N κ = p₀) :
    let e₀ : ↥S × Fin N := (⟨p₀, hp₀⟩, ⟨0, hN0⟩)
    κ e₀ = 1 ∧ decJump (fun e => κ e + δ e) e₀ = δ := by
  have hpr := hS p₀ hp₀
  have hfac := ((evalJump_eq_iff hS N κ p₀).mp heq).2
  have hκ_zero : ∀ e : ↥S × Fin N, e ≠ (⟨p₀, hp₀⟩, ⟨0, hN0⟩) → κ e = 0 := by
    intro ⟨q, a⟩ hne
    have hq := hfac q
    unfold jumpSum at hq
    by_cases hqp : q.val = p₀
    · have hqeq : q = ⟨p₀, hp₀⟩ := Subtype.ext hqp
      subst hqeq
      have ha0 : a.val ≠ 0 := fun h => hne (by ext <;> simp [h])
      rw [hpr.factorization, Finsupp.single_eq_same] at hq
      have hle : (a.val + 1) * κ (⟨p₀, hp₀⟩, a) ≤ 1 := by
        conv_rhs => rw [← hq]
        exact Finset.single_le_sum (f := fun x : Fin N => (x.val + 1) * κ (⟨p₀, hp₀⟩, x))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      have ha2 : 2 ≤ a.val + 1 := by omega
      nlinarith
    · rw [hpr.factorization, Finsupp.single_eq_of_ne hqp] at hq
      have h0 := (Finset.sum_eq_zero_iff.mp hq) a (Finset.mem_univ a)
      dsimp only at h0
      rcases Nat.mul_eq_zero.mp h0 with h | h <;> omega
  have hκ1 : κ (⟨p₀, hp₀⟩, ⟨0, hN0⟩) = 1 := by
    have hq := hfac ⟨p₀, hp₀⟩
    unfold jumpSum at hq
    rw [hpr.factorization, Finsupp.single_eq_same, Finset.sum_eq_single ⟨0, hN0⟩] at hq
    · simpa using hq
    · intro a _ ha
      dsimp only
      rw [hκ_zero (⟨p₀, hp₀⟩, a) (fun h => ha (congrArg Prod.snd h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨hκ1, ?_⟩
  funext e
  unfold decJump
  by_cases he : e = (⟨p₀, hp₀⟩, ⟨0, hN0⟩)
  · subst he; simp [hκ1]
  · simp [Function.update, he, hκ_zero e he]

private lemma vBase_dvd_vStateDec_of_d_pos {X K N s : ℕ} {θ : ℝ} (hs : s ≤ K)
    (useK useD : Fin K → Bool) (u₀ : ℕ) (k d : BlockCfg X K N θ)
    (r : Fin s) (e_crit : ↥(blockPrimes X θ (r.val + 1)) × Fin N)
    (hdpos : 1 ≤ d ⟨r.val, by omega⟩ e_crit) :
    let vOut := vOutOf X K N s θ useK useD u₀ k d
    let c_in : BlockCfg X s N θ := fun j e => k ⟨j.val, by omega⟩ e + d ⟨j.val, by omega⟩ e
    let hist : ∀ j : Fin r.val, SplitΩ X s N θ c_in ⟨j.val, by omega⟩ :=
      fun j e => ⟨k ⟨j.val, by omega⟩ e, by dsimp [c_in]; omega⟩
    vOut * evalBlocks X s N θ (fun j => k ⟨j.val, by omega⟩) ∣
      vStateDec X s N θ vOut c_in r hist e_crit := by
  intro vOut c_in hist
  unfold vStateDec evalBlocks
  refine Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ?_)
  split_ifs with hlt hr
  · exact dvd_rfl
  · subst hr
    exact evalJump_dvd_of_le N fun x => by
      unfold decJump
      by_cases hx : x = e_crit
      · subst hx; dsimp [c_in, Function.update]; simp; omega
      · simp [Function.update, hx, c_in]
  · exact evalJump_dvd_of_le N fun x => by dsimp [c_in]; omega

private lemma vStateDec_mul_eval_eq {X K N s : ℕ} {θ : ℝ} (hs : s ≤ K)
    (useK useD : Fin K → Bool) (u₀ : ℕ) (k d : BlockCfg X K N θ)
    (r : Fin s) (e₀ : ↥(blockPrimes X θ (r.val + 1)) × Fin N)
    (hdec : decJump (fun e => k ⟨r.val, by omega⟩ e + d ⟨r.val, by omega⟩ e) e₀ =
      d ⟨r.val, by omega⟩) :
    let vOut := vOutOf X K N s θ useK useD u₀ k d
    let c_in : BlockCfg X s N θ := fun j e => k ⟨j.val, by omega⟩ e + d ⟨j.val, by omega⟩ e
    let hist : ∀ j : Fin r.val, SplitΩ X s N θ c_in ⟨j.val, by omega⟩ :=
      fun j e => ⟨k ⟨j.val, by omega⟩ e, by dsimp [c_in]; omega⟩
    vStateDec X s N θ vOut c_in r hist e₀ *
        evalJump (blockPrimes X θ (r.val + 1)) N (k ⟨r.val, by omega⟩) =
      vOut * evalBlocks X s N θ (fun j => k ⟨j.val, by omega⟩) *
        ∏ j : Fin s, if r.val ≤ j.val then evalJump (blockPrimes X θ (j.val + 1)) N (d ⟨j.val, by omega⟩) else 1 := by
  intro vOut c_in hist
  unfold vStateDec evalBlocks
  rw [mul_assoc, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ (fun j : Fin s =>
      evalJump (blockPrimes X θ (j.val + 1)) N (k ⟨j.val, by omega⟩) *
        if r.val ≤ j.val then evalJump (blockPrimes X θ (j.val + 1)) N (d ⟨j.val, by omega⟩) else 1)
      (Finset.mem_univ r),
    mul_right_comm]
  have hr_eq : (if h : r.val < r.val then evalJump (blockPrimes X θ (r.val + 1)) N (fun x => (hist ⟨r.val, h⟩ x).val)
      else if hr : r = r then evalJump (blockPrimes X θ (r.val + 1)) N (decJump (c_in r) (hr ▸ e₀))
      else evalJump (blockPrimes X θ (r.val + 1)) N (c_in r)) *
      evalJump (blockPrimes X θ (r.val + 1)) N (k ⟨r.val, by omega⟩) =
      evalJump (blockPrimes X θ (r.val + 1)) N (k ⟨r.val, by omega⟩) *
      (if r.val ≤ r.val then evalJump (blockPrimes X θ (r.val + 1)) N (d ⟨r.val, by omega⟩) else 1) := by
    simp [c_in, hdec, mul_comm]
  rw [hr_eq]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjne : j ≠ r := (Finset.mem_erase.mp hj).1
  by_cases hlt : j.val < r.val
  · simp [hlt, hist, show ¬ r.val ≤ j.val by omega]
  · simp [hlt, hjne, show r.val ≤ j.val by omega, c_in, evalJump_add]

/-! ### 3. `fewHighSingletons` transfer & unified `mk_demandOKPair9` -/

private lemma fewHS_evalBlocks_of_m {X K N s v m : ℕ} {θ : ℝ}
    (hX : 1 ≤ X) (hθ0 : 0 ≤ θ) (hs : s ≤ K)
    {useK : Fin K → Bool} (huseK_lt : ∀ l : Fin K, l.val < s → useK l = true)
    {kcfg : BlockCfg X K N θ} (hmk : matchesUseK useK v kcfg)
    (hv_block : ∀ i, 1 ≤ i → i ≤ s → restrictSmooth (blockPrimes X θ i) v = restrictSmooth (blockPrimes X θ i) m)
    (hfew : fewHighSingletons X θ s m) :
    fewHighSingletons X θ s (evalBlocks X K N θ kcfg) := by
  unfold fewHighSingletons at hfew ⊢
  convert hfew using 2
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have his : i ≤ s := (Finset.mem_Icc.mp hi).2
  let l : Fin K := ⟨i - 1, by omega⟩
  have hli : l.val + 1 = i := by dsimp [l]; omega
  rw [← isHighSingleton_restrictSmooth (evalBlocks X K N θ kcfg),
    ← isHighSingleton_restrictSmooth m, ← hli, restrictSmooth_evalBlocks_eq hX hθ0 kcfg l,
    hmk l (huseK_lt l (by dsimp [l]; omega)), hli, hv_block i hi1 his]

set_option maxHeartbeats 800000 in
private lemma mk_demandOKPair9 {k C s₀ X N s c n v : ℕ} {α θ : ℝ}
    {b : UnitTuple → ℕ → Bool} {pred : ℕ → Bool}
    {useK useD : Fin (JBlocks X θ) → Bool}
    {kcfg d : BlockCfg X (JBlocks X θ) N θ}
    (hGood : GoodX k C α θ s₀ X) (hb : IsValidTest X k b)
    (hN0 : 0 < N) (hc : 1 ≤ c) (hs0 : s₀ ≤ s) (hs : s ≤ JBlocks X θ)
    (huseK_lt : ∀ l : Fin (JBlocks X θ), l.val < s → useK l = true)
    (hpred_mono : ∀ T₁ T₂, 1 ≤ T₁ → 1 ≤ T₂ → T₁ ∣ T₂ → pred T₁ = true → pred T₂ = true)
    (hn : hitsCond2 X k C c b n) (hnbad : ¬ badW X s₀ θ (n + c))
    (hsj : s ≤ markerJ X k C c θ b n)
    (hhs : ¬ fewHighSingletons X θ s (maxMatch X k C c b n))
    (hv_sm : IsSmooth (usePrimes X (JBlocks X θ) θ useK) v)
    (hmk : matchesUseK useK v kcfg)
    (hv_block : ∀ i, 1 ≤ i → i ≤ s →
      restrictSmooth (blockPrimes X θ i) v = restrictSmooth (blockPrimes X θ i) (maxMatch X k C c b n))
    (hv_erase_dvd : ∀ i, 1 ≤ i → i ≤ s → ∀ q ∈ erasePrimes X θ i,
      v.factorization q ≤ (ZWin X θ i (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) *
        (chooseTuple X k C c b n).Be).factorization q)
    (htrue_base : pred (vOutOf X (JBlocks X θ) N s θ useK useD
      (restrictSmooth (restPrimes X (JBlocks X θ) θ) v) kcfg d *
      evalBlocks X s N θ (fun r => kcfg ⟨r.val, by omega⟩)) = true)
    (hfalse_win : ∀ i, 1 ≤ i → i ≤ s →
      isRegWin X θ i (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) n →
      pred (ZWin X θ i (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) *
        (chooseTuple X k C c b n).Be * dTailFrom d (i - 1)) = false) :
    demandOKPair9 s hs pred useK useD (restrictSmooth (restPrimes X (JBlocks X θ) θ) v) kcfg d := by
  let K := JBlocks X θ
  let e := chooseTuple X k C c b n
  let m := maxMatch X k C c b n
  let u₀ := restrictSmooth (restPrimes X K θ) v
  let vOut := vOutOf X K N s θ useK useD u₀ kcfg d
  let c_in : BlockCfg X s N θ := fun j x => kcfg ⟨j.val, by omega⟩ x + d ⟨j.val, by omega⟩ x
  let ω : ∀ r : Fin s, SplitΩ X s N θ c_in r := fun r x => ⟨kcfg ⟨r.val, by omega⟩ x, by dsimp [c_in]; omega⟩
  have hX1 := goodX_X_ge_one hGood
  have hθ0 := hGood.hθ0.le
  have hθ1 := (goodX_theta_lt_one hGood).le
  have hu₀_pos : 1 ≤ u₀ := restrictSmooth_pos (fun _ hp => restPrimes_prime hp) v
  have hvBase_pos : 1 ≤ vOut * evalBlocks X s N θ (fun r => kcfg ⟨r.val, by omega⟩) :=
    Nat.mul_pos (vOutOf_pos useK useD hu₀_pos kcfg d) (evalBlocks_pos _)
  unfold demandOKPair9 demandOK9
  refine ⟨?_, ?_, ?_⟩
  · exact hpred_mono _ _ hvBase_pos (v1Of_pos hs useK useD hu₀_pos kcfg d)
      (vBase_dvd_v1Of hs useK useD u₀ kcfg d) htrue_base
  · intro r hist hdem
    have hdem' : pred (vState X s N θ vOut c_in r hist) = true ∧
        ∃ e_c : ↥(blockPrimes X θ (r.val + 1)) × Fin N,
          1 ≤ c_in r e_c ∧ pred (vStateDec X s N θ vOut c_in r hist e_c) = false := by
      simpa [demAt9] using hdem
    unfold badAt9
    split_ifs with hex
    · rw [decide_eq_true_eq]
      set ec := Classical.choose hex
      have hec_false : pred (vStateDec X s N θ vOut c_in r hist ec) = false :=
        (Classical.choose_spec hex).2
      have hdec_pos : 1 ≤ vStateDec X s N θ vOut c_in r hist ec := by
        unfold vStateDec
        refine Nat.mul_pos (vOutOf_pos useK useD hu₀_pos kcfg d) (Finset.prod_pos fun j _ => ?_)
        split_ifs <;> exact evalJump_pos (fun _ hp => blockPrimes_prime hp) N _
      have hd0 : d ⟨r.val, by omega⟩ ec = 0 := by
        by_contra hne
        have hdvd := vBase_dvd_vStateDec_of_d_pos hs useK useD u₀ kcfg d r ec (by omega)
        have ht := hpred_mono _ _ hvBase_pos hdec_pos hdvd htrue_base
        exact Bool.false_ne_true (hec_false.symm.trans ht)
      change kcfg ⟨r.val, by omega⟩ ec = kcfg ⟨r.val, by omega⟩ ec + d ⟨r.val, by omega⟩ ec
      omega
    · exact absurd hdem'.2 hex
  · have hreg := regular_singletons_ge_gamma hGood hb hn hnbad hs0 hsj hhs
    refine hreg.trans (Nat.cast_le.mpr ?_)
    have hs1_ne : s ≠ 0 := by have := hGood.hs0; omega
    have hinj : ((Finset.Icc 1 s).filter fun i =>
        isHighSingleton X θ i m ∧ isRegWin X θ i e m (n + c) n).card ≤
      (Finset.univ.filter fun r : Fin s =>
        demAt9 X s N θ pred vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true).card := by
      refine Finset.card_le_card_of_injOn (fun i => ⟨min (i - 1) (s - 1), by omega⟩) ?_ ?_
      · intro i hi
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hi) with ⟨hiI, hhs_i, hreg_i⟩
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hiI).1
        have his : i ≤ s := (Finset.mem_Icc.mp hiI).2
        let r : Fin s := ⟨min (i - 1) (s - 1), by omega⟩
        have hri : r.val + 1 = i := by dsimp [r]; omega
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold demAt9
        rw [decide_eq_true_eq]
        constructor
        · have hvSt_pos : 1 ≤ vState X s N θ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) := by
            unfold vState
            refine Nat.mul_pos (vOutOf_pos useK useD hu₀_pos kcfg d) (Finset.prod_pos fun j _ => ?_)
            split_ifs <;> exact evalJump_pos (fun _ hp => blockPrimes_prime hp) N _
          have hdvd_st : vOut * evalBlocks X s N θ (fun j => kcfg ⟨j.val, by omega⟩) ∣
              vState X s N θ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) := by
            unfold vState evalBlocks
            refine Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ?_)
            split_ifs with hlt
            · exact dvd_rfl
            · exact evalJump_dvd_of_le N fun x => by dsimp [c_in]; omega
          exact hpred_mono _ _ hvBase_pos hvSt_pos hdvd_st htrue_base
        · rcases hhs_i with ⟨p₀, hp₀, _, hsm_p₀⟩
          have hp₀r : p₀ ∈ blockPrimes X θ (r.val + 1) := hri.symm ▸ hp₀
          have hSp : ∀ q ∈ blockPrimes X θ (r.val + 1), Nat.Prime q := fun _ hq => blockPrimes_prime hq
          have heval_p₀ : evalJump (blockPrimes X θ (r.val + 1)) N (kcfg ⟨r.val, by omega⟩) = p₀ := by
            have hmkr := hmk ⟨r.val, by omega⟩ (huseK_lt ⟨r.val, by omega⟩ r.isLt)
            dsimp only at hmkr
            rw [hmkr, hri, hv_block i hi1 his, hsm_p₀]
          obtain ⟨hk1, hdec⟩ := singleton_jump_spec hSp hN0 hp₀r (δ := d ⟨r.val, by omega⟩) heval_p₀
          let e₀ : ↥(blockPrimes X θ (r.val + 1)) × Fin N := (⟨p₀, hp₀r⟩, ⟨0, hN0⟩)
          refine ⟨e₀, by change 1 ≤ kcfg ⟨r.val, by omega⟩ (⟨p₀, hp₀r⟩, ⟨0, hN0⟩) + d ⟨r.val, by omega⟩ (⟨p₀, hp₀r⟩, ⟨0, hN0⟩); omega, ?_⟩
          have hdec_pos : 1 ≤ vStateDec X s N θ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) e₀ := by
            unfold vStateDec
            refine Nat.mul_pos (vOutOf_pos useK useD hu₀_pos kcfg d) (Finset.prod_pos fun j _ => ?_)
            split_ifs <;> exact evalJump_pos (fun _ hq => blockPrimes_prime hq) N _
          have hZp := ZWin_props hGood hc hi1 (his.trans hs) hb hn
          have hrhs_pos : 1 ≤ ZWin X θ i e m (n + c) * e.Be * dTailFrom d (i - 1) :=
            Nat.mul_pos (Nat.mul_pos hZp.2.2.2.1 hZp.1.Be_pos) (dTailFrom_pos d _)
          have hD_dvd : (∏ l : Fin K, if s ≤ l.val ∧ useD l = true then
                evalJump (blockPrimes X θ (l.val + 1)) N (d l) else 1) *
              (∏ j : Fin s, if r.val ≤ j.val then
                evalJump (blockPrimes X θ (j.val + 1)) N (d ⟨j.val, by omega⟩) else 1) ∣
              dTailFrom d (i - 1) := by
            unfold dTailFrom
            rw [prod_fin_split hs (fun l : Fin K =>
              if i - 1 ≤ l.val then evalJump (blockPrimes X θ (l.val + 1)) N (d l) else 1),
              mul_comm (∏ l : Fin K, _)]
            refine Nat.mul_dvd_mul ?_ ?_
            · exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ => by
                have : i - 1 = r.val := by omega
                rw [this]
            · rw [prod_fin_split hs]
              have hp1 : ∏ j : Fin s,
                  (if s ≤ j.val ∧ useD ⟨j.val, by omega⟩ = true then
                    evalJump (blockPrimes X θ (j.val + 1)) N (d ⟨j.val, by omega⟩) else 1) = 1 :=
                Finset.prod_eq_one fun j _ => by simp [show ¬ s ≤ j.val by omega]
              rw [hp1, one_mul]
              exact Finset.prod_dvd_prod_of_dvd _ _ fun l _ => by
                split_ifs <;> first | exact dvd_rfl | exact one_dvd _ | (exfalso; have := l.2; omega)
          set Dpart := (∏ l : Fin K, if s ≤ l.val ∧ useD l = true then
                evalJump (blockPrimes X θ (l.val + 1)) N (d l) else 1) *
              (∏ j : Fin s, if r.val ≤ j.val then
                evalJump (blockPrimes X θ (j.val + 1)) N (d ⟨j.val, by omega⟩) else 1)
          have hDpart_pos : Dpart ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.one_le_iff_ne_zero.mp (dTailFrom_pos d _)) hD_dvd
          have hDpart_sm : IsSmooth (Nat.primesLE X) Dpart :=
            isSmooth_of_dvd (dTailFrom_isSmooth hX1 hθ0 hθ1 d) hD_dvd
          have heq_mul := vStateDec_mul_eval_eq hs useK useD u₀ kcfg d r e₀ hdec
          dsimp only at heq_mul
          have hbm := vBase_eq_v_mul_tail hX1 hθ0 hs (useD := useD) (d := d) huseK_lt hv_sm hmk
          rw [heval_p₀, show vOut * evalBlocks X s N θ (fun j => kcfg ⟨j.val, by omega⟩) = _ from hbm,
            mul_assoc] at heq_mul
          have hdec_dvd : vStateDec X s N θ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) e₀ ∣
              ZWin X θ i e m (n + c) * e.Be * dTailFrom d (i - 1) := by
            refine dvd_of_factorization_le (Nat.one_le_iff_ne_zero.mp hdec_pos) (Nat.one_le_iff_ne_zero.mp hrhs_pos) fun q => ?_
            have hfeq := congrArg (fun t => t.factorization q) heq_mul
            rw [Nat.factorization_mul (Nat.one_le_iff_ne_zero.mp hdec_pos) (blockPrimes_prime hp₀).pos.ne',
              Nat.factorization_mul (Nat.one_le_iff_ne_zero.mp hv_sm.1) hDpart_pos, add_apply, add_apply] at hfeq
            rw [Nat.factorization_mul (Nat.one_le_iff_ne_zero.mp (Nat.mul_pos hZp.2.2.2.1 hZp.1.Be_pos)) (Nat.one_le_iff_ne_zero.mp (dTailFrom_pos d _)),
              add_apply]
            have hDle : Dpart.factorization q ≤ (dTailFrom d (i - 1)).factorization q :=
              (Nat.factorization_le_iff_dvd hDpart_pos (Nat.one_le_iff_ne_zero.mp (dTailFrom_pos d _))).mpr hD_dvd q
            by_cases hqI : q ∈ blockPrimes X θ i
            · have hvq : v.factorization q = p₀.factorization q := by
                have hSi : ∀ p ∈ blockPrimes X θ i, Nat.Prime p := fun _ h => blockPrimes_prime h
                have := congrArg (fun t => t.factorization q) ((hv_block i hi1 his).trans hsm_p₀)
                rwa [factorization_restrictSmooth hSi, ite_eq_left_iff.mpr fun h => absurd hqI h] at this
              omega
            · by_cases hqX : q ∈ Nat.primesLE X
              · have hqe : q ∈ erasePrimes X θ i := Finset.mem_sdiff.mpr ⟨hqX, hqI⟩
                have hvle := hv_erase_dvd i hi1 his q hqe
                omega
              · have hv0 : v.factorization q = 0 :=
                  factorization_eq_zero_of_not_mem (isSmooth_mono_set (usePrimes_subset_primesLE hX1 hθ0 hθ1 useK) hv_sm) hqX
                have hD0 : Dpart.factorization q = 0 := factorization_eq_zero_of_not_mem hDpart_sm hqX
                omega
          cases hval : pred (vStateDec X s N θ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) e₀)
          · rfl
          · exfalso
            have ht := hpred_mono _ _ hdec_pos hrhs_pos hdec_dvd hval
            exact Bool.false_ne_true ((hfalse_win i hi1 his hreg_i).symm.trans ht)
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).1
        have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).1
        have hv : min (i₁ - 1) (s - 1) = min (i₂ - 1) (s - 1) := congrArg Fin.val heq
        omega
    refine hinj.trans (le_of_eq (congrArg Finset.card ?_))
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl

/-! ### 4. Abstract slot-sum bounds -/

private lemma swap_d_u0_k {X K N : ℕ} {θ : ℝ}
    (F : BlockCfg X K N θ → ℕ → BlockCfg X K N θ → ℝ≥0∞) :
    (∑' d : BlockCfg X K N θ, ∑' u₀ : ℕ, ∑' k : BlockCfg X K N θ, F d u₀ k) =
      ∑' u₀ : ℕ, ∑' k : BlockCfg X K N θ, ∑' d : BlockCfg X K N θ, F d u₀ k := by
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_comm

private lemma tsum_split_enlarged_le {k C s₀ X N s : ℕ} {α θ β : ℝ}
    (hGood : GoodX k C α θ s₀ X) (hXN : X + 1 ≤ N) (hβ0 : 0 < β)
    (hs : s ≤ JBlocks X θ) (useK useD : Fin (JBlocks X θ) → Bool)
    {h : ℕ → ℝ} (h01 : ∀ u, 0 ≤ h u ∧ h u ≤ 1)
    (hmono : ∀ u₁ u₂, 1 ≤ u₁ → 1 ≤ u₂ → u₁ ∣ u₂ → h u₁ ≤ h u₂)
    (hmean : (∑' u : ℕ, geoWeight (Nat.primesLE X) u * ENNReal.ofReal (h u)) ≤ ENNReal.ofReal β) :
    let K := JBlocks X θ
    let δ : Fin K → ℝ := fun l => deltaVal9 (l.val + 1)
    (∑' u₀ : ℕ, ∑' k₂ : BlockTailCfg X K N s θ, ∑' d₂ : BlockTailCfg X K N s θ,
      ∑' c₁ : BlockCfg X s N θ,
        geoWeight (restPrimes X K θ) u₀ *
          blockTailPMF X K N s θ (fun _ => 1) k₂ *
          blockTailPMF X K N s θ δ d₂ *
          blockPMF X s N θ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
          ENNReal.ofReal (h (vOutTail X K N s θ useK useD u₀ k₂ d₂ * evalBlocks X s N θ c₁))) ≤
      ENNReal.ofReal (c8Const * sqrtR β) := by
  intro K δ
  have h1 : ∀ l : Fin K, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) l := fun _ => by norm_num
  have hδ : ∀ l : Fin K, 0 ≤ δ l := fun l => (deltaVal9_pos _).le
  refine (tsum_le_tsum fun u₀ => ?_).trans (eq8_cauchy_schwarz hGood hXN hβ0 h h01 hmean)
  by_cases hu0 : geoWeight (restPrimes X K θ) u₀ = 0
  · simp [hu0]
  have hu1 := pos_of_geoWeight_ne_zero hu0
  have hstep :
      (∑' k₂ : BlockTailCfg X K N s θ, ∑' d₂ : BlockTailCfg X K N s θ,
        ∑' c₁ : BlockCfg X s N θ,
          geoWeight (restPrimes X K θ) u₀ *
            blockTailPMF X K N s θ (fun _ => 1) k₂ *
            blockTailPMF X K N s θ δ d₂ *
            blockPMF X s N θ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
            ENNReal.ofReal (h (vOutTail X K N s θ useK useD u₀ k₂ d₂ * evalBlocks X s N θ c₁))) ≤
      geoWeight (restPrimes X K θ) u₀ *
        ∑' k₂ : BlockTailCfg X K N s θ, ∑' d₂ : BlockTailCfg X K N s θ,
          blockTailPMF X K N s θ (fun _ => 1) k₂ * blockTailPMF X K N s θ δ d₂ *
            ∑' c₁ : BlockCfg X s N θ,
              blockPMF X s N θ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
                ENNReal.ofReal (h (u₀ * evalBlocks X K N θ (joinBlockCfg c₁ (fun l e => k₂ l e + d₂ l e)))) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k₂ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun d₂ => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun c₁ => ?_
    have hre : ∀ x : ℝ≥0∞,
        geoWeight (restPrimes X K θ) u₀ *
          (blockTailPMF X K N s θ (fun _ => 1) k₂ * blockTailPMF X K N s θ δ d₂ *
            (blockPMF X s N θ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ * x)) =
        geoWeight (restPrimes X K θ) u₀ * blockTailPMF X K N s θ (fun _ => 1) k₂ *
          blockTailPMF X K N s θ δ d₂ * blockPMF X s N θ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ * x :=
      fun _ => by ring
    rw [hre]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    exact hmono _ _ (Nat.mul_pos (vOutTail_pos useK useD hu1 k₂ d₂) (evalBlocks_pos _))
      (Nat.mul_pos hu1 (evalBlocks_pos _)) (vOutTail_mul_dvd_join hs useK useD u₀ k₂ d₂ c₁)
  refine hstep.trans (le_of_eq ?_)
  rw [blockTailPMF_conv X K N s θ h1 hδ (g := fun c₂ =>
      ∑' c₁ : BlockCfg X s N θ, blockPMF X s N θ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
        ENNReal.ofReal (h (u₀ * evalBlocks X K N θ (joinBlockCfg c₁ c₂)))),
    tsum_split_blocks hs (g := fun c =>
      geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun l => 1 + δ l) c *
        ENNReal.ofReal (h (u₀ * evalBlocks X K N θ c))),
    tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun c₂ => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun c₁ => ?_
  rw [blockPMF_join hs]
  ring

private lemma slot_small_le {k C s₀ X N s : ℕ} {α θ β : ℝ}
    {ι : Type} (I : Finset ι) (w : ι → ℝ) (hw : ∀ z, 0 ≤ w z)
    (b : UnitTuple → ℕ → Bool) (hb : IsValidTest X k b)
    (hGood : GoodX k C α θ s₀ X) (hMN : C * X + 1 ≤ N) (hXN : X + 1 ≤ N) (hβ0 : 0 < β)
    (hmean : expF X k b ≤ ENNReal.ofReal β)
    (hs : s ≤ JBlocks X θ) (useK useD : Fin (JBlocks X θ) → Bool)
    (elig : ι → ℕ → Prop) {Bfac : ℝ} (hBfac : 0 ≤ Bfac)
    (helig_sum : ∀ V : ℕ, ∑ z ∈ I, (if elig z V then w z else 0) ≤
      Bfac * prodAvg (fTestReal X k b V))
    (E : BlockCfg X (JBlocks X θ) N θ → ι → ℕ → Prop)
    (goodV : BlockCfg X (JBlocks X θ) N θ → ι → ℕ → Prop)
    (hbound : ∀ d : BlockCfg X (JBlocks X θ) N θ, ∀ z ∈ I,
      nuX X (E d z) ≤ ∑ v ∈ Finset.Icc 1 (C * X),
        if goodV d z v then ENNReal.ofReal (w z) * geoWeight (usePrimes X (JBlocks X θ) θ useK) v else 0)
    (hgood : ∀ d z v, v ∈ Finset.Icc 1 (C * X) → goodV d z v →
      IsSmooth (usePrimes X (JBlocks X θ) θ useK) v ∧
      ∀ kcfg : BlockCfg X (JBlocks X θ) N θ, matchesUseK useK v kcfg →
        elig z (v1Of s hs useK useD (restrictSmooth (restPrimes X (JBlocks X θ) θ) v) kcfg d)) :
    let K := JBlocks X θ
    let δ : Fin K → ℝ := fun l => deltaVal9 (l.val + 1)
    (∑' d : BlockCfg X K N θ, blockPMF X K N θ δ d * ∑ z ∈ I, nuX X (E d z)) ≤
      ENNReal.ofReal (Bfac * (c8Const * sqrtR β)) := by
  intro K δ
  have hX1 := goodX_X_ge_one hGood
  have hθ0 := hGood.hθ0.le
  have hθ1 := (goodX_theta_lt_one hGood).le
  have h1 : ∀ l : Fin K, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) l := fun _ => by norm_num
  have hδ : ∀ l : Fin K, 0 ≤ δ l := fun l => (deltaVal9_pos _).le
  have hd_le : ∀ d : BlockCfg X K N θ,
      ∑ z ∈ I, nuX X (E d z) ≤
      ENNReal.ofReal Bfac * ∑' u₀ : ℕ, ∑' kcfg : BlockCfg X K N θ,
        geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) kcfg *
          ENNReal.ofReal (prodAvg (fTestReal X k b (u₀ * evalBlocks X K N θ (fun l e => kcfg l e + d l e)))) := by
    intro d
    calc ∑ z ∈ I, nuX X (E d z)
        ≤ ∑ z ∈ I, ENNReal.ofReal (w z) *
            ∑ v ∈ Finset.Icc 1 (C * X),
              if goodV d z v then geoWeight (usePrimes X K θ useK) v else 0 :=
          Finset.sum_le_sum fun z hz => (hbound d z hz).trans (le_of_eq (by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> [rfl; simp]))
      _ ≤ ∑ z ∈ I, ENNReal.ofReal (w z) *
            ∑' u₀ : ℕ, ∑' kcfg : BlockCfg X K N θ,
              geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) kcfg *
                if elig z (v1Of s hs useK useD u₀ kcfg d) then 1 else 0 :=
          Finset.sum_le_sum fun z _ => mul_le_mul_right
            (sum_geoWeight_goodV_le9 hX1 hMN hθ0 hθ1 useK (goodV d z)
              (fun u₀ kcfg => elig z (v1Of s hs useK useD u₀ kcfg d)) (hgood d z)) _
      _ = ∑' u₀ : ℕ, ∑' kcfg : BlockCfg X K N θ,
            geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) kcfg *
              ENNReal.ofReal (∑ z ∈ I, if elig z (v1Of s hs useK useD u₀ kcfg d) then w z else 0) := by
          simp_rw [← ENNReal.tsum_mul_left]
          rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
          refine tsum_congr fun u₀ => ?_
          rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
          refine tsum_congr fun kcfg => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun z _ => by split_ifs <;> [exact hw z; exact le_rfl],
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by split_ifs <;> [ring; simp]
      _ ≤ _ := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun u₀ => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun kcfg => ?_
          by_cases hu0 : geoWeight (restPrimes X K θ) u₀ = 0
          · simp [hu0]
          have hu1 := pos_of_geoWeight_ne_zero hu0
          have hre : ENNReal.ofReal Bfac * (geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) kcfg *
              ENNReal.ofReal (prodAvg (fTestReal X k b (u₀ * evalBlocks X K N θ (fun l e => kcfg l e + d l e))))) =
              geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) kcfg *
              (ENNReal.ofReal Bfac * ENNReal.ofReal (prodAvg (fTestReal X k b (u₀ * evalBlocks X K N θ (fun l e => kcfg l e + d l e))))) := by ring
          rw [hre, ← ENNReal.ofReal_mul hBfac]
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ((helig_sum _).trans ?_)) _
          exact mul_le_mul_of_nonneg_left (prodAvg_fTestReal_mono hb (v1Of_pos hs useK useD hu1 kcfg d)
            (Nat.mul_pos hu1 (evalBlocks_pos _)) (v1Of_dvd_full hs useK useD u₀ kcfg d)) hBfac
  rw [ENNReal.ofReal_mul hBfac]
  calc _ ≤ ∑' d : BlockCfg X K N θ, ENNReal.ofReal Bfac *
        (blockPMF X K N θ δ d * ∑' u₀ : ℕ, ∑' kcfg : BlockCfg X K N θ,
          geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) kcfg *
            ENNReal.ofReal (prodAvg (fTestReal X k b (u₀ * evalBlocks X K N θ (fun l e => kcfg l e + d l e))))) :=
        tsum_le_tsum fun d => (mul_le_mul_right (hd_le d) _).trans (le_of_eq (by ring))
    _ = ENNReal.ofReal Bfac * ∑' u₀ : ℕ,
          geoWeight (restPrimes X K θ) u₀ *
            ∑' kcfg : BlockCfg X K N θ, ∑' d : BlockCfg X K N θ,
              blockPMF X K N θ (fun _ => 1) kcfg * blockPMF X K N θ δ d *
                ENNReal.ofReal (prodAvg (fTestReal X k b (u₀ * evalBlocks X K N θ (fun l e => kcfg l e + d l e)))) := by
        rw [ENNReal.tsum_mul_left]; congr 1
        simp_rw [← ENNReal.tsum_mul_left]
        rw [swap_d_u0_k]
        exact tsum_congr fun u₀ => tsum_congr fun kcfg => tsum_congr fun d => by ring
    _ = ENNReal.ofReal Bfac * ∑' u₀ : ℕ, ∑' c : BlockCfg X K N θ,
          geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun l => 1 + δ l) c *
            ENNReal.ofReal (prodAvg (fTestReal X k b (u₀ * evalBlocks X K N θ c))) := by
        congr 1; refine tsum_congr fun u₀ => ?_
        rw [blockPMF_conv X K N θ h1 hδ (g := fun c =>
            ENNReal.ofReal (prodAvg (fTestReal X k b (u₀ * evalBlocks X K N θ c)))),
          ← ENNReal.tsum_mul_left]
        refine tsum_congr fun c => by ring
    _ ≤ _ := mul_le_mul_right (eq8_cauchy_schwarz hGood hXN hβ0
          (fun u => prodAvg (fTestReal X k b u)) (prodAvg_fTestReal_bounds X k b) hmean) _

private lemma slot_fewHS_le {k C s₀ X N s : ℕ} {α θ : ℝ}
    {ι : Type} (I : Finset ι) (w : ι → ℝ) (hw : ∀ z, 0 ≤ w z)
    (b : UnitTuple → ℕ → Bool)
    (hGood : GoodX k C α θ s₀ X) (hMN : C * X + 1 ≤ N) (hXN : X + 1 ≤ N)
    (hs : s ≤ JBlocks X θ) (useK useD : Fin (JBlocks X θ) → Bool)
    (elig : ι → ℕ → Prop) {Bfac : ℝ} (hBfac : 0 ≤ Bfac)
    (helig_sum : ∀ V : ℕ, ∑ z ∈ I, (if elig z V then w z else 0) ≤
      Bfac * prodAvg (fTestReal X k b V))
    (E : BlockCfg X (JBlocks X θ) N θ → ι → ℕ → Prop)
    (goodV : BlockCfg X (JBlocks X θ) N θ → ι → ℕ → Prop)
    (hbound : ∀ d : BlockCfg X (JBlocks X θ) N θ, ∀ z ∈ I,
      nuX X (E d z) ≤ ∑ v ∈ Finset.Icc 1 (C * X),
        if goodV d z v then ENNReal.ofReal (w z) * geoWeight (usePrimes X (JBlocks X θ) θ useK) v else 0)
    (hgood : ∀ d z v, v ∈ Finset.Icc 1 (C * X) → goodV d z v →
      IsSmooth (usePrimes X (JBlocks X θ) θ useK) v ∧
      ∀ kcfg : BlockCfg X (JBlocks X θ) N θ, matchesUseK useK v kcfg →
        fewHighSingletons X θ s (evalBlocks X (JBlocks X θ) N θ kcfg) ∧
        elig z (v1Of s hs useK useD (restrictSmooth (restPrimes X (JBlocks X θ) θ) v) kcfg d)) :
    let K := JBlocks X θ
    let δ : Fin K → ℝ := fun l => deltaVal9 (l.val + 1)
    (∑' d : BlockCfg X K N θ, blockPMF X K N θ δ d * ∑ z ∈ I, nuX X (E d z)) ≤
      ENNReal.ofReal (Bfac * (Real.exp 1 * Real.exp (-(kappaConst * (s : ℝ) / 8)))) := by
  intro K δ
  have hX1 := goodX_X_ge_one hGood
  have hθ0 := hGood.hθ0.le
  have hθ1 := (goodX_theta_lt_one hGood).le
  have hδ : ∀ l : Fin K, 0 ≤ δ l := fun l => (deltaVal9_pos _).le
  rw [ENNReal.ofReal_mul hBfac]
  have hd_le : ∀ d : BlockCfg X K N θ,
      ∑ z ∈ I, nuX X (E d z) ≤
      ENNReal.ofReal Bfac * ENNReal.ofReal (Real.exp 1 * Real.exp (-(kappaConst * (s : ℝ) / 8))) := by
    intro d
    calc ∑ z ∈ I, nuX X (E d z)
        ≤ ∑ z ∈ I, ENNReal.ofReal (w z) *
            ∑' u₀ : ℕ, ∑' kcfg : BlockCfg X K N θ,
              geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) kcfg *
                if fewHighSingletons X θ s (evalBlocks X K N θ kcfg) ∧
                  elig z (v1Of s hs useK useD u₀ kcfg d) then 1 else 0 :=
          Finset.sum_le_sum fun z hz => by
            refine (hbound d z hz).trans ((le_of_eq (b :=
                ENNReal.ofReal (w z) * ∑ v ∈ Finset.Icc 1 (C * X),
                  if goodV d z v then geoWeight (usePrimes X K θ useK) v else 0) (by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> [rfl; simp])).trans ?_)
            convert mul_le_mul_right (sum_geoWeight_goodV_le9 hX1 hMN hθ0 hθ1 useK (goodV d z)
              (fun u₀ kcfg => fewHighSingletons X θ s (evalBlocks X K N θ kcfg) ∧
                elig z (v1Of s hs useK useD u₀ kcfg d)) (hgood d z)) (ENNReal.ofReal (w z))
      _ ≤ ∑' u₀ : ℕ, ∑' kcfg : BlockCfg X K N θ,
            geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) kcfg *
              (if fewHighSingletons X θ s (evalBlocks X K N θ kcfg) then ENNReal.ofReal Bfac else 0) := by
          simp_rw [← ENNReal.tsum_mul_left]
          rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
          refine tsum_le_tsum fun u₀ => ?_
          rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
          refine tsum_le_tsum fun kcfg => ?_
          by_cases hf : fewHighSingletons X θ s (evalBlocks X K N θ kcfg)
          · simp only [hf, true_and, ↓reduceIte]
            calc _ = geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) kcfg *
                  ENNReal.ofReal (∑ z ∈ I, if elig z (v1Of s hs useK useD u₀ kcfg d) then w z else 0) := by
                    rw [ENNReal.ofReal_sum_of_nonneg fun z _ => by split_ifs <;> [exact hw z; exact le_rfl],
                      Finset.mul_sum]
                    exact Finset.sum_congr rfl fun z _ => by split_ifs <;> [ring; simp]
              _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal ((helig_sum _).trans
                    (mul_le_of_le_one_right hBfac (prodAvg_fTestReal_bounds X k b _).2))) _
          · simp [hf]
      _ = ENNReal.ofReal Bfac * (∑' u₀ : ℕ, geoWeight (restPrimes X K θ) u₀) *
            ∑' kcfg : BlockCfg X K N θ,
              blockPMF X K N θ (fun _ => 1) kcfg *
                if fewHighSingletons X θ s (evalBlocks X K N θ kcfg) then 1 else 0 := by
          rw [← ENNReal.tsum_mul_left (a := ENNReal.ofReal Bfac), ← ENNReal.tsum_mul_right]
          refine tsum_congr fun u₀ => ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun kcfg => by split_ifs <;> [ring; simp]
      _ ≤ _ := by
          rw [tsum_geoWeight (fun _ hp => restPrimes_prime hp), mul_one]
          exact mul_le_mul_right (tsum_fewHS_le hGood hXN hs) _
  calc _ ≤ ∑' d : BlockCfg X K N θ, blockPMF X K N θ δ d *
        (ENNReal.ofReal Bfac * ENNReal.ofReal (Real.exp 1 * Real.exp (-(kappaConst * (s : ℝ) / 8)))) :=
        tsum_le_tsum fun d => mul_le_mul_right (hd_le d) _
    _ = _ := by rw [ENNReal.tsum_mul_right, tsum_blockPMF_eq_one X K N θ hδ, one_mul]

private lemma slot_demand_le {k C s₀ X N s : ℕ} {α θ β : ℝ}
    {ι : Type} (I : Finset ι) (w : ι → ℝ) (hw : ∀ z, 0 ≤ w z)
    (b : UnitTuple → ℕ → Bool) (hb : IsValidTest X k b)
    (hGood : GoodX k C α θ s₀ X) (hMN : C * X + 1 ≤ N) (hXN : X + 1 ≤ N) (hβ0 : 0 < β)
    (hmean : expF X k b ≤ ENNReal.ofReal β)
    (hs : s ≤ JBlocks X θ) (useK useD : Fin (JBlocks X θ) → Bool)
    (pred : ι → ℕ → Bool) (elig : ι → ℕ → Prop) {Bfac : ℝ} (hBfac : 0 ≤ Bfac)
    (helig_sum : ∀ V : ℕ, ∑ z ∈ I, (if elig z V then w z else 0) ≤
      Bfac * prodAvg (fTestReal X k b V))
    (E : BlockCfg X (JBlocks X θ) N θ → ι → ℕ → Prop)
    (goodV : BlockCfg X (JBlocks X θ) N θ → ι → ℕ → Prop)
    (hbound : ∀ d : BlockCfg X (JBlocks X θ) N θ, ∀ z ∈ I,
      nuX X (E d z) ≤ ∑ v ∈ Finset.Icc 1 (C * X),
        if goodV d z v then ENNReal.ofReal (w z) * geoWeight (usePrimes X (JBlocks X θ) θ useK) v else 0)
    (hgood : ∀ d z v, v ∈ Finset.Icc 1 (C * X) → goodV d z v →
      IsSmooth (usePrimes X (JBlocks X θ) θ useK) v ∧
      ∀ kcfg : BlockCfg X (JBlocks X θ) N θ, matchesUseK useK v kcfg →
        demandOKPair9 s hs (pred z) useK useD (restrictSmooth (restPrimes X (JBlocks X θ) θ) v) kcfg d ∧
        elig z (v1Of s hs useK useD (restrictSmooth (restPrimes X (JBlocks X θ) θ) v) kcfg d)) :
    let K := JBlocks X θ
    let δ : Fin K → ℝ := fun l => deltaVal9 (l.val + 1)
    (∑' d : BlockCfg X K N θ, blockPMF X K N θ δ d * ∑ z ∈ I, nuX X (E d z)) ≤
      ENNReal.ofReal (decayFactor9 s * (Bfac * (c8Const * sqrtR β))) := by
  intro K δ
  have hX1 := goodX_X_ge_one hGood
  have hθ0 := hGood.hθ0.le
  have hθ1 := (goodX_theta_lt_one hGood).le
  rw [ENNReal.ofReal_mul (decayFactor9_pos s).le, ENNReal.ofReal_mul hBfac]
  calc _ = ∑ z ∈ I, ∑' d : BlockCfg X K N θ, blockPMF X K N θ δ d * nuX X (E d z) := by
        simp_rw [Finset.mul_sum]
        exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ ≤ ∑ z ∈ I, ENNReal.ofReal (w z) *
          ∑' u₀ : ℕ, ∑' kcfg : BlockCfg X K N θ, ∑' d : BlockCfg X K N θ,
            geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) kcfg *
              blockPMF X K N θ δ d *
              if demandOKPair9 s hs (pred z) useK useD u₀ kcfg d ∧
                elig z (v1Of s hs useK useD u₀ kcfg d) then 1 else 0 := by
        refine Finset.sum_le_sum fun z hz => ?_
        calc _ ≤ ∑' d : BlockCfg X K N θ, blockPMF X K N θ δ d * (ENNReal.ofReal (w z) *
              ∑' u₀ : ℕ, ∑' kcfg : BlockCfg X K N θ,
                geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) kcfg *
                  if demandOKPair9 s hs (pred z) useK useD u₀ kcfg d ∧
                    elig z (v1Of s hs useK useD u₀ kcfg d) then 1 else 0) :=
              tsum_le_tsum fun d => by
                refine mul_le_mul_right ((hbound d z hz).trans ((le_of_eq (b :=
                    ENNReal.ofReal (w z) * ∑ v ∈ Finset.Icc 1 (C * X),
                      if goodV d z v then geoWeight (usePrimes X K θ useK) v else 0) (by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> [rfl; simp])).trans ?_)) _
                convert mul_le_mul_right (sum_geoWeight_goodV_le9 hX1 hMN hθ0 hθ1 useK (goodV d z)
                  (fun u₀ kcfg => demandOKPair9 s hs (pred z) useK useD u₀ kcfg d ∧
                    elig z (v1Of s hs useK useD u₀ kcfg d)) (hgood d z)) (ENNReal.ofReal (w z))
          _ = _ := by
              have h1 : ∀ d, blockPMF X K N θ δ d * (ENNReal.ofReal (w z) *
                  ∑' u₀ : ℕ, ∑' kcfg : BlockCfg X K N θ,
                    geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) kcfg *
                      if demandOKPair9 s hs (pred z) useK useD u₀ kcfg d ∧
                        elig z (v1Of s hs useK useD u₀ kcfg d) then 1 else 0) =
                  ∑' u₀ : ℕ, ∑' kcfg : BlockCfg X K N θ,
                    ENNReal.ofReal (w z) * (geoWeight (restPrimes X K θ) u₀ *
                      blockPMF X K N θ (fun _ => 1) kcfg * blockPMF X K N θ δ d *
                      if demandOKPair9 s hs (pred z) useK useD u₀ kcfg d ∧
                        elig z (v1Of s hs useK useD u₀ kcfg d) then 1 else 0) := fun d => by
                rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
                exact tsum_congr fun u₀ => by
                  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
                  exact tsum_congr fun kcfg => by ring
              simp_rw [h1]; rw [swap_d_u0_k, ← ENNReal.tsum_mul_left]
              exact tsum_congr fun u₀ => by
                rw [← ENNReal.tsum_mul_left]
                exact tsum_congr fun kcfg => by rw [← ENNReal.tsum_mul_left]
    _ ≤ ∑ z ∈ I, ENNReal.ofReal (decayFactor9 s) * ENNReal.ofReal (w z) *
          ∑' u₀ : ℕ, ∑' k₂ : BlockTailCfg X K N s θ, ∑' d₂ : BlockTailCfg X K N s θ,
            ∑' c₁ : BlockCfg X s N θ,
              geoWeight (restPrimes X K θ) u₀ *
                blockTailPMF X K N s θ (fun _ => 1) k₂ *
                blockTailPMF X K N s θ δ d₂ *
                blockPMF X s N θ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
                if elig z (vOutTail X K N s θ useK useD u₀ k₂ d₂ * evalBlocks X s N θ c₁) then 1 else 0 := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [mul_assoc, mul_left_comm (ENNReal.ofReal (decayFactor9 s))]
        exact mul_le_mul_right (eq7_split_step hs (pred z) (elig z) useK useD) _
    _ ≤ ENNReal.ofReal (decayFactor9 s) * (ENNReal.ofReal Bfac *
          ∑' u₀ : ℕ, ∑' k₂ : BlockTailCfg X K N s θ, ∑' d₂ : BlockTailCfg X K N s θ,
            ∑' c₁ : BlockCfg X s N θ,
              geoWeight (restPrimes X K θ) u₀ *
                blockTailPMF X K N s θ (fun _ => 1) k₂ *
                blockTailPMF X K N s θ δ d₂ *
                blockPMF X s N θ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
                ENNReal.ofReal (prodAvg (fTestReal X k b
                  (vOutTail X K N s θ useK useD u₀ k₂ d₂ * evalBlocks X s N θ c₁)))) := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        refine tsum_le_tsum fun u₀ => ?_
        rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        refine tsum_le_tsum fun k₂ => ?_
        rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        refine tsum_le_tsum fun d₂ => ?_
        rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        refine tsum_le_tsum fun c₁ => ?_
        set P := geoWeight (restPrimes X K θ) u₀ *
            blockTailPMF X K N s θ (fun _ => 1) k₂ *
            blockTailPMF X K N s θ δ d₂ *
            blockPMF X s N θ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁
        set V := vOutTail X K N s θ useK useD u₀ k₂ d₂ * evalBlocks X s N θ c₁
        calc ∑ z ∈ I, ENNReal.ofReal (decayFactor9 s) * ENNReal.ofReal (w z) *
                (P * if elig z V then 1 else 0)
            = ENNReal.ofReal (decayFactor9 s) * P *
                ENNReal.ofReal (∑ z ∈ I, if elig z V then w z else 0) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun z _ => by split_ifs <;> [exact hw z; exact le_rfl],
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ => by split_ifs <;> [ring; simp]
          _ ≤ ENNReal.ofReal (decayFactor9 s) * P *
                ENNReal.ofReal (Bfac * prodAvg (fTestReal X k b V)) :=
              mul_le_mul_right (ENNReal.ofReal_le_ofReal (helig_sum V)) _
          _ = _ := by rw [ENNReal.ofReal_mul hBfac]; ring
    _ ≤ _ := mul_le_mul_right (mul_le_mul_right (tsum_split_enlarged_le hGood hXN hβ0 hs useK useD
          (prodAvg_fTestReal_bounds X k b) (fun _ _ h1 h2 hd => prodAvg_fTestReal_mono hb h1 h2 hd)
          hmean) _) _

/-! ### 5. Inductive heavy-projection Markov bound (uniform across `k = 0` and `k = k' + 1`) -/

private lemma exists_heavy_control {k : ℕ}
    (hIH : match k with | 0 => True | k' + 1 => MainInd k')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ βh : ℝ, 0 < βh ∧
      ∀ (C s₀ : ℕ) (α θ : ℝ), 1 ≤ C → 1 ≤ s₀ →
        ∃ Xh : ℕ, ∀ X ≥ Xh,
          GoodX k C α θ s₀ X →
          ∀ (c : ℕ) (b : UnitTuple → ℕ → Bool),
            1 ≤ c → IsValidTest X k b →
            expF X k b ≤ ENNReal.ofReal βh →
            let K := JBlocks X θ
            let N := C * X + X + 2
            let δ : Fin K → ℝ := fun l => deltaVal9 (l.val + 1)
            ∃ P : BlockCfg X K N θ → ℕ → Prop,
              (∑' d : BlockCfg X K N θ, blockPMF X K N θ δ d * nuX X (P d)) ≤
                ENNReal.ofReal (3 * ε / 16) ∧
              ∀ (d : BlockCfg X K N θ) (n m' : ℕ) (e' : UnitTuple),
                1 ≤ n → n ≤ X →
                IsValidTuple X k e' →
                IsSmooth (Nat.primesLE X) m' → Nat.Coprime m' e'.ue →
                m' ∣ n + c → m' * e'.ue ≤ C * n →
                (∀ p ∈ e'.supp, (n + c) % p ^ (e'.rOf p + e'.dOf p) = p ^ e'.rOf p * e'.cOf p) →
                ¬ P d n →
                IsLight X k b e' (m' * e'.Be * evalBlocks X K N θ d) := by
  cases k with
  | zero =>
    refine ⟨1, by norm_num, fun _ _ _ _ _ _ => ⟨1, fun _ _ _ _ b _ _ _ => ?_⟩⟩
    intro _ _ _
    exact ⟨fun _ _ => False,
      by simp only [nuX_eq_zero (fun _ _ _ h => h), mul_zero, tsum_zero]; exact zero_le,
      fun _ _ _ _ _ _ he' _ _ _ _ _ _ => isLight_zero b he' _⟩
  | succ k' =>
    obtain ⟨lam, hlam_pos, hlam_spec⟩ := hIH (ε / 16) (by linarith)
    set η : ℝ := etaConst (k' + 1)
    have hη_pos : 0 < η := etaConst_pos _
    set A : ℝ := (16 : ℝ) ^ k' / η ^ 2
    have hA_pos : 0 < A := by positivity
    set t : ℝ := min 1 ((ε / 16) * lam / (3 * A * c8Const + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (mul_pos (by linarith) hlam_pos)
      (by have := c8Const_pos; positivity))
    refine ⟨t ^ 2, by positivity, fun C s₀ α θ hC _ => ?_⟩
    obtain ⟨X₁, hX₁⟩ := hlam_spec C hC
    set X₂ : ℕ := max 1 (⌈3 * A / ((ε / 16) * lam)⌉₊ + 1)
    refine ⟨max X₁ X₂, fun X hX hGood c b hc hb hmean => ?_⟩
    intro K N δ
    let P : BlockCfg X K N θ → ℕ → Prop := fun d n =>
      hitsCond2 X k' C c (gTest X k' b η (evalBlocks X K N θ d)) n
    refine ⟨P, ?_, fun d n m' e' hn1 hnX he' hm'sm hm'cop hm'dvd hm'le hcong' hnp =>
      isLight_of_not_hitsCond2_gTest hn1 hnX (evalBlocks_pos d) (by omega) he' hm'sm hm'cop
        hm'dvd hm'le hcong' hnp⟩
    have hN2 : 2 * X ≤ N + 1 := by dsimp [N]; nlinarith
    have hXN : X + 1 ≤ N := by dsimp [N]; nlinarith
    have hδ : ∀ l : Fin K, 0 ≤ δ l := fun l => (deltaVal9_pos _).le
    have hpt : ∀ d : BlockCfg X K N θ,
        blockPMF X K N θ δ d * nuX X (P d) ≤
        blockPMF X K N θ δ d * ENNReal.ofReal (ε / 16) +
        (ENNReal.ofReal (3 / lam) *
          (blockPMF X K N θ δ d * expF X k' (gTest X k' b η (evalBlocks X K N θ d)))) := by
      intro d
      by_cases hexp : expF X k' (gTest X k' b η (evalBlocks X K N θ d)) ≤ ENNReal.ofReal lam
      · have hnu := hX₁ X ((le_max_left _ _).trans hX) c _ hc (gTest_valid hb η (evalBlocks_pos d)) hexp
        exact (mul_le_mul_right hnu _).trans le_self_add
      · have hgt : ENNReal.ofReal lam ≤ expF X k' (gTest X k' b η (evalBlocks X K N θ d)) :=
          le_of_not_ge hexp
        have h3 : (3 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / lam) *
            expF X k' (gTest X k' b η (evalBlocks X K N θ d)) := by
          calc (3 : ℝ≥0∞) = ENNReal.ofReal (3 / lam) * ENNReal.ofReal lam := by
                rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hlam_pos.ne']
                simp
            _ ≤ _ := mul_le_mul_right hgt _
        calc blockPMF X K N θ δ d * nuX X (P d)
            ≤ blockPMF X K N θ δ d * 3 := mul_le_mul_right (nuX_le_three (goodX_X_ge_two hGood) _) _
          _ ≤ blockPMF X K N θ δ d * (ENNReal.ofReal (3 / lam) *
                expF X k' (gTest X k' b η (evalBlocks X K N θ d))) := mul_le_mul_right h3 _
          _ = ENNReal.ofReal (3 / lam) *
                (blockPMF X K N θ δ d * expF X k' (gTest X k' b η (evalBlocks X K N θ d))) := by ring
          _ ≤ _ := le_add_self
    calc (∑' d : BlockCfg X K N θ, blockPMF X K N θ δ d * nuX X (P d))
        ≤ (∑' d : BlockCfg X K N θ, blockPMF X K N θ δ d * ENNReal.ofReal (ε / 16)) +
          ENNReal.ofReal (3 / lam) *
            ∑' d : BlockCfg X K N θ, blockPMF X K N θ δ d *
              expF X k' (gTest X k' b η (evalBlocks X K N θ d)) := by
          rw [← ENNReal.tsum_mul_left,
            ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
          exact tsum_le_tsum hpt
      _ ≤ ENNReal.ofReal (ε / 16) +
          ENNReal.ofReal (3 / lam) * ENNReal.ofReal (A * (c8Const * sqrtR (t ^ 2) + (X : ℝ)⁻¹)) := by
          rw [ENNReal.tsum_mul_right, tsum_blockPMF_eq_one X K N θ hδ, one_mul]
          exact add_le_add_right (mul_le_mul_right
            (tsum_expF_gTest_le hGood hb hN2 hXN (by positivity) hmean) _) _
      _ ≤ ENNReal.ofReal (3 * ε / 16) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by linarith) (by have := c8Const_pos; have := sqrtR_pos (t ^ 2); positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [sqrtR_sq_eq ht_pos]
          have hterm1 : (3 / lam) * (A * (c8Const * t)) ≤ ε / 16 := by
            have ht_le : t ≤ (ε / 16) * lam / (3 * A * c8Const + 1) := min_le_right _ _
            have hden : 0 < 3 * A * c8Const + 1 := by have := c8Const_pos; positivity
            have h1 : (3 * A * c8Const + 1) * t ≤ (ε / 16) * lam := by linarith [(le_div_iff₀ hden).mp ht_le]
            have h2 : 3 * A * c8Const * t ≤ (ε / 16) * lam := by linarith
            rw [div_mul_eq_mul_div, div_le_iff₀ hlam_pos]; linarith
          have hterm2 : (3 / lam) * (A * (X : ℝ)⁻¹) ≤ ε / 16 := by
            have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (goodX_X_ge_one hGood)
            have hXge : 3 * A / ((ε / 16) * lam) ≤ (X : ℝ) := by
              have hle : X₂ ≤ X := (le_max_right _ _).trans hX
              have hcl : 3 * A / ((ε / 16) * lam) ≤ (⌈3 * A / ((ε / 16) * lam)⌉₊ : ℝ) := Nat.le_ceil _
              have : (⌈3 * A / ((ε / 16) * lam)⌉₊ : ℝ) ≤ (X : ℝ) := by
                exact_mod_cast (show ⌈3 * A / ((ε / 16) * lam)⌉₊ ≤ X by omega)
              linarith
            have h3 : 3 * A ≤ (ε / 16) * lam * (X : ℝ) := by linarith [(div_le_iff₀ (show (0 : ℝ) < (ε / 16) * lam by positivity)).mp hXge]
            calc (3 / lam) * (A * (X : ℝ)⁻¹) = (3 * A) / (lam * (X : ℝ)) := by ring
              _ ≤ ε / 16 := (div_le_iff₀ (mul_pos hlam_pos hXpos)).mpr (by linarith)
          linarith

/-! ### 6. Window comparison definitions and the three regime bounds `(6a)`, `(6b)`, `(7)` -/

private lemma isRegWin_size_bounds {k C s₀ X c i n : ℕ} {α θ : ℝ} {b : UnitTuple → ℕ → Bool}
    {e' : UnitTuple} {ζ : LowUnit X}
    (hGood : GoodX k C α θ s₀ X) (hc : 1 ≤ c) (hi1 : 1 ≤ i) (hiJ : i ≤ JBlocks X θ)
    (hb : IsValidTest X k b) (hn : hitsCond2 X k C c b n)
    (hreg : isRegWin X θ i (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) n)
    (he'm : e' ∈ tupleGroup X k (sigmaOf X (chooseTuple X k C c b n)) ζ) :
    let e := chooseTuple X k C c b n
    let Zi := ZWin X θ i e (maxMatch X k C c b n) (n + c)
    Zi * e.Be ∈ Finset.Icc 1 (C * X) ∧ Zi * e'.ue ≤ C * n := by
  dsimp only
  set e := chooseTuple X k C c b n
  set m := maxMatch X k C c b n
  set ci := cWin X θ i m
  set Li := LWin X θ i e (n + c)
  set Zi := ZWin X θ i e m (n + c)
  have hZp := ZWin_props hGood hc hi1 hiJ hb hn
  have hhe := hZp.1
  have hLi1 : (1 : ℝ) ≤ (Li : ℝ) := by exact_mod_cast hZp.2.2.1
  have hci_nn : (0 : ℝ) ≤ (ci * e.ue : ℕ) := Nat.cast_nonneg _
  have hsq : ((Zi * e.ue : ℕ) : ℝ) * (yScale X θ i) ^ 320 ≤ (n : ℝ) := by
    have hprod : (((Zi * e.ue : ℕ) : ℝ) * (yScale X θ i) ^ 320) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have hid : (((Zi * e.ue : ℕ) : ℝ) * (yScale X θ i) ^ 320) ^ 2 =
          ((Li : ℝ) ^ 2 * ((ci * e.ue : ℕ) : ℝ)) *
          ((yScale X θ i) ^ B1Const * ((ci * e.ue : ℕ) : ℝ)) := by
        have hZ : Zi = ci * Li := rfl
        have hB1 : B1Const = 640 := rfl
        rw [hZ, hB1]; push_cast; ring
      rw [hid, sq (n : ℝ)]
      exact mul_le_mul hreg.2.2 hreg.1 (mul_nonneg (pow_nonneg (yScale_pos X θ i).le _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Zi * e.ue)) (pow_nonneg (yScale_pos X θ i).le 320),
      Nat.cast_nonneg (α := ℝ) n]
  have hyi_ge_1 : (1 : ℝ) ≤ yScale X θ i := by
    have h1 : (logX X) ^ 5 < yScale X θ (JBlocks X θ) := hGood.hL5_lt_yJ
    have h2 : (1 : ℝ) ≤ (logX X) ^ 5 := one_le_pow₀ (by linarith [hGood.hL_ge])
    exact (h2.trans h1.le).trans (yScale_anti (goodX_X_ge_one hGood) hGood.hθ0.le hiJ)
  have hyi_le_pow : yScale X θ i ≤ (yScale X θ i) ^ 320 := le_self_pow₀ hyi_ge_1 (by norm_num)
  have hZue_le_n : Zi * e.ue ≤ n := by
    have : ((Zi * e.ue : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ (yScale X θ i) ^ 320 := hyi_ge_1.trans hyi_le_pow
      nlinarith [Nat.cast_nonneg (α := ℝ) (Zi * e.ue)]
    exact_mod_cast this
  constructor
  · rw [Finset.mem_Icc]
    refine ⟨Nat.mul_pos hZp.2.2.2.1 hhe.Be_pos, ?_⟩
    have hBe := Be_le_ue hhe
    have h1 : Zi * e.Be ≤ Zi * e.ue := Nat.mul_le_mul_left _ hBe
    have h2 : n ≤ C * X := by have := hGood.hC; have := hn.2.1; nlinarith
    exact h1.trans (hZue_le_n.trans h2)
  · have hue' := tupleGroup_ue_le hGood hhe he'm
    have hL5k : (logX X) ^ (5 * k) ≤ yScale X θ (JBlocks X θ) := by
      have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hGood.hC
      have hnn : (0 : ℝ) ≤ (logX X) ^ (5 * k) := pow_nonneg (by linarith [hGood.hL_ge]) _
      nlinarith [hGood.hL5k_lt_yJ]
    have hL5k_y : (logX X) ^ (5 * k) ≤ (yScale X θ i) ^ 320 :=
      (hL5k.trans (yScale_anti (goodX_X_ge_one hGood) hGood.hθ0.le hiJ)).trans hyi_le_pow
    have hZue'_r : ((Zi * e'.ue : ℕ) : ℝ) ≤ ((C * n : ℕ) : ℝ) := by
      have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hGood.hC
      calc ((Zi * e'.ue : ℕ) : ℝ) = (Zi : ℝ) * (e'.ue : ℝ) := Nat.cast_mul _ _
        _ ≤ (Zi : ℝ) * ((e.ue : ℝ) * (logX X) ^ (5 * k)) := mul_le_mul_of_nonneg_left hue' (Nat.cast_nonneg _)
        _ = ((Zi * e.ue : ℕ) : ℝ) * (logX X) ^ (5 * k) := by push_cast; ring
        _ ≤ ((Zi * e.ue : ℕ) : ℝ) * (yScale X θ i) ^ 320 := mul_le_mul_of_nonneg_left hL5k_y (Nat.cast_nonneg _)
        _ ≤ (n : ℝ) := hsq
        _ ≤ (C : ℝ) * (n : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hC1
        _ = ((C * n : ℕ) : ℝ) := (Nat.cast_mul _ _).symm
    exact_mod_cast hZue'_r

private lemma markerJ_ge_pred_of_isRegWin {k C s₀ X c i n : ℕ} {α θ : ℝ} {b : UnitTuple → ℕ → Bool}
    (hGood : GoodX k C α θ s₀ X) (hc : 1 ≤ c) (hi1 : 1 ≤ i) (hiJ : i ≤ JBlocks X θ)
    (hb : IsValidTest X k b) (hn : hitsCond2 X k C c b n)
    (hreg : isRegWin X θ i (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) n) :
    i - 1 ≤ markerJ X k C c θ b n := by
  by_cases hi2 : i = 1
  · omega
  have hs1 : 1 ≤ i - 1 := by omega
  have hsJ : i - 1 ≤ JBlocks X θ := by omega
  have hZp := ZWin_props hGood hc hi1 hiJ hb hn
  have hspec := chooseTuple_maxMatch_spec hb hn
  have hm_pos : 0 < maxMatch X k C c b n := hspec.2.2.1.1.1
  have hci_le : cWin X θ i (maxMatch X k C c b n) ≤ maxMatch X k C c b n :=
    Nat.le_of_dvd hm_pos hZp.2.2.2.2.1
  have hy_eq : yScale X θ (i - 1 - 1) = (yScale X θ (i - 1)) ^ RConst := by
    rw [show i - 1 = (i - 1 - 1) + 1 by omega]; exact yScale_eq_pow_R X θ _
  have hmem : i - 1 ∈ (Finset.Icc 1 (JBlocks X θ)).filter (fun r =>
      (n : ℝ) ≤ ((maxMatch X k C c b n * (chooseTuple X k C c b n).ue : ℕ) : ℝ) * yScale X θ (r - 1)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hsJ⟩, ?_⟩
    rw [hy_eq, mul_comm]
    refine hreg.2.1.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (yScale_pos X θ _).le _))
    exact_mod_cast Nat.mul_le_mul_right _ hci_le
  exact Finset.le_sup (f := id) hmem

private lemma restrictSmooth_m_Be_block {k C s₀ X i m : ℕ} {α θ : ℝ} {e : UnitTuple}
    (hGood : GoodX k C α θ s₀ X) (he : IsValidTuple X k e) (hm : 0 < m)
    (hiJ : i ≤ JBlocks X θ) :
    restrictSmooth (blockPrimes X θ i) (m * e.Be) = restrictSmooth (blockPrimes X θ i) m := by
  have hS : ∀ p ∈ blockPrimes X θ i, Nat.Prime p := fun _ hp => blockPrimes_prime hp
  rw [← Nat.factorization_inj (restrictSmooth_pos hS _).ne' (restrictSmooth_pos hS _).ne']
  ext q
  rw [factorization_restrictSmooth hS, factorization_restrictSmooth hS]
  split_ifs with hq
  · rw [Nat.factorization_mul hm.ne' he.Be_pos.ne', add_apply,
      Be_factorization_eq_zero_of_mem_block hGood he hiJ hq, add_zero]
  · rfl

private lemma m_Be_erase_fac_le {k C s₀ X c i n : ℕ} {α θ : ℝ} {b : UnitTuple → ℕ → Bool}
    (hGood : GoodX k C α θ s₀ X) (hc : 1 ≤ c) (hi1 : 1 ≤ i) (hiJ : i ≤ JBlocks X θ)
    (hb : IsValidTest X k b) (hn : hitsCond2 X k C c b n)
    {q : ℕ} (hq : q ∈ erasePrimes X θ i) :
    let e := chooseTuple X k C c b n
    let m := maxMatch X k C c b n
    (m * e.Be).factorization q ≤ (ZWin X θ i e m (n + c) * e.Be).factorization q := by
  dsimp only
  set e := chooseTuple X k C c b n
  set m := maxMatch X k C c b n
  have hspec := chooseTuple_maxMatch_spec hb hn
  have hZp := ZWin_props hGood hc hi1 hiJ hb hn
  by_cases hqe : q ∈ e.supp
  · rw [hZp.2.2.2.2.2.2.2.2.2.1 q hqe,
      Nat.factorization_mul (Nat.one_le_iff_ne_zero.mp hspec.2.2.1.1.1) (Nat.one_le_iff_ne_zero.mp hspec.1.Be_pos), add_apply,
      factorization_Be hspec.1, ite_eq_left_iff.mpr fun h => absurd hqe h]
    have hpr := (Nat.mem_primesLE.mp (hspec.1.supp_subset hqe)).2
    have hcop_q : ¬ q ∣ m := fun hd => by
      have hd1 : q ∣ e.ue := by
        unfold UnitTuple.ue UnitTuple.De
        exact dvd_mul_of_dvd_right ((dvd_pow_self q (Nat.one_le_iff_ne_zero.mp (hspec.1.spec_of_mem hqe).2.1)).trans
          (Finset.dvd_prod_of_mem (fun p => p ^ e.dOf p) hqe)) _
      have := Nat.dvd_gcd hd hd1; rw [hspec.2.2.1.2.1.gcd_eq_one] at this; exact hpr.not_dvd_one this
    rw [Nat.factorization_eq_zero_of_not_dvd hcop_q, zero_add]
  · rw [Nat.factorization_mul (Nat.one_le_iff_ne_zero.mp hspec.2.2.1.1.1) (Nat.one_le_iff_ne_zero.mp hspec.1.Be_pos),
      Nat.factorization_mul (Nat.one_le_iff_ne_zero.mp hZp.2.2.2.1) (Nat.one_le_iff_ne_zero.mp hspec.1.Be_pos),
      add_apply, add_apply]
    refine add_le_add_left ?_ _
    unfold ZWin
    rw [Nat.factorization_mul (Nat.one_le_iff_ne_zero.mp hZp.2.1) (Nat.one_le_iff_ne_zero.mp hZp.2.2.1), add_apply]
    have hqX := (Finset.mem_sdiff.mp hq).1
    have hqI := (Finset.mem_sdiff.mp hq).2
    have hpr := (Nat.mem_primesLE.mp hqX).2
    by_cases hqle : q ≤ ⌊yScale X θ i⌋₊
    · have hqL : q ∈ Nat.primesLE ⌊yScale X θ i⌋₊ \ e.supp :=
        Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hqle, hpr⟩, hqe⟩
      have hSL : ∀ p ∈ Nat.primesLE ⌊yScale X θ i⌋₊ \ e.supp, Nat.Prime p :=
        fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
      rw [show (LWin X θ i e (n + c)).factorization q = (n + c).factorization q by
        unfold LWin; rw [factorization_restrictSmooth hSL, ite_eq_left_iff.mpr fun h => absurd hqL h]]
      have hdvd := (Nat.factorization_le_iff_dvd (Nat.one_le_iff_ne_zero.mp hspec.2.2.1.1.1) (by omega)).mpr hspec.2.2.1.2.2.1 q
      omega
    · have hqnot : q ∉ Nat.primesLE ⌊yScale X θ (i - 1)⌋₊ := fun h =>
        hqI (Finset.mem_sdiff.mpr ⟨h, fun h2 => hqle (Nat.mem_primesLE.mp h2).1⟩)
      have hqc : q ∈ Nat.primesLE X \ Nat.primesLE ⌊yScale X θ (i - 1)⌋₊ :=
        Finset.mem_sdiff.mpr ⟨hqX, hqnot⟩
      have hSc : ∀ p ∈ Nat.primesLE X \ Nat.primesLE ⌊yScale X θ (i - 1)⌋₊, Nat.Prime p :=
        fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
      change m.factorization q ≤ (cWin X θ i m).factorization q + (LWin X θ i e (n + c)).factorization q
      rw [show (cWin X θ i m).factorization q = m.factorization q by
        unfold cWin; rw [factorization_restrictSmooth hSc, ite_eq_left_iff.mpr fun h => absurd hqc h]]
      omega

private lemma ZWin_fac_le_of_lt {k C s₀ X c i i₀ n : ℕ} {α θ : ℝ} {b : UnitTuple → ℕ → Bool}
    (hGood : GoodX k C α θ s₀ X) (hc : 1 ≤ c) (hi1 : 1 ≤ i) (hii0 : i < i₀) (hi0J : i₀ ≤ JBlocks X θ)
    (hb : IsValidTest X k b) (hn : hitsCond2 X k C c b n) :
    let e := chooseTuple X k C c b n
    let m := maxMatch X k C c b n
    (∀ q ∈ blockPrimes X θ i, (ZWin X θ i₀ e m (n + c) * e.Be).factorization q = m.factorization q) ∧
    (∀ q ∈ erasePrimes X θ i, (ZWin X θ i₀ e m (n + c) * e.Be).factorization q ≤
      (ZWin X θ i e m (n + c) * e.Be).factorization q) := by
  dsimp only
  set e := chooseTuple X k C c b n
  set m := maxMatch X k C c b n
  have hX1 := goodX_X_ge_one hGood
  have hθ0 := hGood.hθ0.le
  have hθ1 := (goodX_theta_lt_one hGood).le
  have hZp := ZWin_props hGood hc hi1 (by omega) hb hn
  have hZp0 := ZWin_props hGood hc (by omega) hi0J hb hn
  have hSc0 : ∀ p ∈ Nat.primesLE X \ Nat.primesLE ⌊yScale X θ (i₀ - 1)⌋₊, Nat.Prime p :=
    fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hSL0 : ∀ p ∈ Nat.primesLE ⌊yScale X θ i₀⌋₊ \ e.supp, Nat.Prime p :=
    fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hSc : ∀ p ∈ Nat.primesLE X \ Nat.primesLE ⌊yScale X θ (i - 1)⌋₊, Nat.Prime p :=
    fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hSL : ∀ p ∈ Nat.primesLE ⌊yScale X θ i⌋₊ \ e.supp, Nat.Prime p :=
    fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  constructor
  · intro q hq
    have hpr := blockPrimes_prime hq
    have hqX := blockPrimes_subset_primesLE hX1 hθ0 hθ1 hq
    have hq_not_i : q ∉ Nat.primesLE ⌊yScale X θ i⌋₊ := (Finset.mem_sdiff.mp hq).2
    have hq_gt : ⌊yScale X θ i⌋₊ < q := by
      by_contra hle; exact hq_not_i (Nat.mem_primesLE.mpr ⟨by omega, hpr⟩)
    have hfl1 : ⌊yScale X θ (i₀ - 1)⌋₊ ≤ ⌊yScale X θ i⌋₊ := Nat.floor_mono (yScale_anti hX1 hθ0 (by omega))
    have hfl2 : ⌊yScale X θ i₀⌋₊ ≤ ⌊yScale X θ i⌋₊ := Nat.floor_mono (yScale_anti hX1 hθ0 (by omega))
    rw [Nat.factorization_mul (Nat.one_le_iff_ne_zero.mp hZp0.2.2.2.1) (Nat.one_le_iff_ne_zero.mp hZp0.1.Be_pos), add_apply,
      Be_factorization_eq_zero_of_mem_block hGood hZp0.1 (by omega) hq, add_zero]
    unfold ZWin
    rw [Nat.factorization_mul (Nat.one_le_iff_ne_zero.mp hZp0.2.1) (Nat.one_le_iff_ne_zero.mp hZp0.2.2.1), add_apply]
    unfold cWin LWin
    rw [
      factorization_restrictSmooth hSc0, factorization_restrictSmooth hSL0]
    have h1 : q ∈ Nat.primesLE X \ Nat.primesLE ⌊yScale X θ (i₀ - 1)⌋₊ :=
      Finset.mem_sdiff.mpr ⟨hqX, fun h => by have := (Nat.mem_primesLE.mp h).1; omega⟩
    have h2 : q ∉ Nat.primesLE ⌊yScale X θ i₀⌋₊ \ e.supp := fun h => by
      have := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp h).1).1; omega
    simp [h1, h2, m]
  · intro q hq
    by_cases hqe : q ∈ e.supp
    · rw [hZp0.2.2.2.2.2.2.2.2.2.1 q hqe, hZp.2.2.2.2.2.2.2.2.2.1 q hqe]
    · rw [Nat.factorization_mul (Nat.one_le_iff_ne_zero.mp hZp0.2.2.2.1) (Nat.one_le_iff_ne_zero.mp hZp0.1.Be_pos),
        Nat.factorization_mul (Nat.one_le_iff_ne_zero.mp hZp.2.2.2.1) (Nat.one_le_iff_ne_zero.mp hZp.1.Be_pos), add_apply, add_apply]
      refine add_le_add_left ?_ _
      have hqX := (Finset.mem_sdiff.mp hq).1
      have hqI := (Finset.mem_sdiff.mp hq).2
      have hpr := (Nat.mem_primesLE.mp hqX).2
      unfold ZWin
      rw [Nat.factorization_mul (Nat.one_le_iff_ne_zero.mp hZp.2.1) (Nat.one_le_iff_ne_zero.mp hZp.2.2.1), add_apply]
      by_cases hqle : q ≤ ⌊yScale X θ i⌋₊
      · have hqL : q ∈ Nat.primesLE ⌊yScale X θ i⌋₊ \ e.supp :=
          Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hqle, hpr⟩, hqe⟩
        have hLeq : (LWin X θ i e (n + c)).factorization q = (n + c).factorization q := by
          unfold LWin; rw [factorization_restrictSmooth hSL, ite_eq_left_iff.mpr fun h => absurd hqL h]
        have hdvd := (Nat.factorization_le_iff_dvd (Nat.one_le_iff_ne_zero.mp hZp0.2.2.2.1) (by omega)).mpr hZp0.2.2.2.2.2.2.1 q
        have hdvd' : (ZWin X θ i₀ e m (n + c)).factorization q ≤ (n + c).factorization q := hdvd
        change (ZWin X θ i₀ e m (n + c)).factorization q ≤ (cWin X θ i m).factorization q + (LWin X θ i e (n + c)).factorization q
        omega
      · have hqnot_im1 : q ∉ Nat.primesLE ⌊yScale X θ (i - 1)⌋₊ := fun h =>
          hqI (Finset.mem_sdiff.mpr ⟨h, fun h2 => hqle (Nat.mem_primesLE.mp h2).1⟩)
        have hfl1 : ⌊yScale X θ (i₀ - 1)⌋₊ ≤ ⌊yScale X θ i⌋₊ := Nat.floor_mono (yScale_anti hX1 hθ0 (by omega))
        have hfl2 : ⌊yScale X θ i₀⌋₊ ≤ ⌊yScale X θ i⌋₊ := Nat.floor_mono (yScale_anti hX1 hθ0 (by omega))
        rw [Nat.factorization_mul (Nat.one_le_iff_ne_zero.mp hZp0.2.1) (Nat.one_le_iff_ne_zero.mp hZp0.2.2.1), add_apply]
        unfold cWin LWin
        rw [factorization_restrictSmooth hSc0, factorization_restrictSmooth hSL0,
          factorization_restrictSmooth hSc]
        have h1 : q ∈ Nat.primesLE X \ Nat.primesLE ⌊yScale X θ (i₀ - 1)⌋₊ :=
          Finset.mem_sdiff.mpr ⟨hqX, fun h => by have := (Nat.mem_primesLE.mp h).1; omega⟩
        have h2 : q ∉ Nat.primesLE ⌊yScale X θ i₀⌋₊ \ e.supp := fun h => by
          have := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp h).1).1; omega
        have h3 : q ∈ Nat.primesLE X \ Nat.primesLE ⌊yScale X θ (i - 1)⌋₊ :=
          Finset.mem_sdiff.mpr ⟨hqX, hqnot_im1⟩
        simp [h1, h2, h3]

/-- Weight-sum adapter for `sigmaSet X k ×ˢ univ`. -/
private lemma sum_elig_long_prod_le {k C s₀ X : ℕ} {α θ : ℝ} {b : UnitTuple → ℕ → Bool}
    (hGood : GoodX k C α θ s₀ X) {cM : ℝ} (hcM : 0 ≤ cM) (V : ℕ) :
    ∑ z ∈ (sigmaSet X k ×ˢ (Finset.univ : Finset (LowUnit X))),
      (if eligLong X k θ b z.1 z.2 V then
        cM / ((Nat.totient (GMod X) : ℝ) * (z.1.Dplus X : ℝ)) else 0) ≤
      (cM * ((20 : ℝ) ^ k * (4 : ℝ) ^ (k + 1))) * prodAvg (fTestReal X k b V) := by
  rw [Finset.sum_product, mul_assoc]
  calc ∑ σ ∈ sigmaSet X k, ∑ ζ : LowUnit X,
        (if eligLong X k θ b σ ζ V then cM / ((Nat.totient (GMod X) : ℝ) * (σ.Dplus X : ℝ)) else 0)
      = cM * ∑ σ ∈ sigmaSet X k, ∑ ζ : LowUnit X,
          (if eligLong X k θ b σ ζ V then ((Nat.totient (GMod X) : ℝ) * (σ.Dplus X : ℝ))⁻¹ else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ζ _ => ?_
        split_ifs <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_elig_long_le hGood V) hcM

private lemma sum_elig_short_scaled_le {k C s₀ X : ℕ} {α θ : ℝ} {b : UnitTuple → ℕ → Bool}
    (hGood : GoodX k C α θ s₀ X) {cM : ℝ} (hcM : 0 ≤ cM) (V : ℕ) :
    ∑ e ∈ validTuples X k,
      (if eligShort X k θ b e V then cM / (e.De : ℝ) else 0) ≤
      (cM * (((1 + ⌊10 * loglogX X⌋₊ : ℕ) : ℝ) ^ k * (4 : ℝ) ^ (k + 1))) *
        prodAvg (fTestReal X k b V) := by
  rw [mul_assoc]
  calc ∑ e ∈ validTuples X k, (if eligShort X k θ b e V then cM / (e.De : ℝ) else 0)
      = cM * ∑ e ∈ validTuples X k, (if eligShort X k θ b e V then ((e.De : ℕ) : ℝ)⁻¹ else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_elig_short_le hGood V) hcM

/-- Regular-window success event `isSuccess` for block `i` (`1 ≤ i ≤ K`) and additions `d`. -/
private def isSuccess {k C X N : ℕ} {θ : ℝ} (c : ℕ) (b : UnitTuple → ℕ → Bool)
    (d : BlockCfg X (JBlocks X θ) N θ) (i n : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ JBlocks X θ ∧
  ∃ hn : hitsCond2 X k C c b n,
    let e := chooseTuple X k C c b n
    let m := maxMatch X k C c b n
    isRegWin X θ i e m (n + c) n ∧
    bGroup X k b (sigmaOf X e) (zetaOf X (n + c) (by have := hn.1; omega))
      (ZWin X θ i e m (n + c) * e.Be * dTailFrom d (i - 1)) = true

/-! ### 7. Unified main induction step and `mainInd_all` -/

set_option maxHeartbeats 800000 in
private lemma mainInd_step {k : ℕ}
    (hIH : match k with | 0 => True | k' + 1 => MainInd k') : MainInd k := by
  intro ε hε
  -- Step 1: Choose α, θ
  set α : ℝ := min (1 / 4) (ε / 64)
  have hα0 : 0 < α := lt_min (by norm_num) (by linarith)
  have hα1 : α < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  set θ : ℝ := min (α / (8 * (B1Const : ℝ))) (ε * α / 2048000)
  have hB1 : (B1Const : ℝ) = 640 := by unfold B1Const; norm_num
  have hθ0 : 0 < θ := lt_min (div_pos hα0 (by rw [hB1]; norm_num)) (by positivity)
  have hθ : θ < α / (4 * (B1Const : ℝ)) := by
    refine (min_le_left _ _).trans_lt ?_
    rw [hB1]; linarith
  have hθ1 : θ < 1 := by
    have : α / (4 * (B1Const : ℝ)) < 1 := by rw [hB1]; linarith
    exact hθ.trans this
  -- Step 2: Choose s₀
  set Clong : ℝ := (c6aConst k θ + c6bConst k) * ((20 : ℝ) ^ k * (4 : ℝ) ^ (k + 1))
  have hClong_pos : 0 < Clong :=
    mul_pos (add_pos (c6aConst_pos k hθ0 hθ1) (c6bConst_pos k)) (by positivity)
  set Ddec2 : ℝ := (Nat.factorial (4 * 2) : ℝ) * (2 / gammaConst) ^ (4 * 2)
  have hDdec2_pos : 0 < Ddec2 := by have := gammaConst_pos; positivity
  set M_bad : ℝ := 2359296 / c1Sec4
  set M_fhs : ℝ := Clong * ((16 / kappaConst) * Real.exp 1)
  set s₀ : ℕ := max 1 (max (⌈M_bad / (c1Sec4 * (ε / 32))⌉₊ + 1)
    (max (⌈M_fhs / ((kappaConst / 8) * (ε / 8))⌉₊ + 1)
      (⌈Clong * c8Const * Ddec2 * 2 / (ε / 8)⌉₊ + 1)))
  have hs0_1 : 1 ≤ s₀ := le_max_left _ _
  -- Step 3: Get βh from IH (independent of C) and pick β ≤ min 1 βh
  obtain ⟨βh, hβh_pos, hβh_spec⟩ := exists_heavy_control hIH hε
  set tβ : ℝ := min 1 (min (Real.sqrt βh) ((ε / 8) / ((s₀ : ℝ) * Clong * c8Const + 1)))
  have htβ_pos : 0 < tβ := lt_min (by norm_num) (lt_min (Real.sqrt_pos.mpr hβh_pos)
    (div_pos (by linarith) (by have := c8Const_pos; positivity)))
  set β : ℝ := tβ ^ 2
  have hβ_pos : 0 < β := by positivity
  have hβ_le_βh : β ≤ βh := by
    calc β = tβ ^ 2 := rfl
      _ ≤ (Real.sqrt βh) ^ 2 := pow_le_pow_left₀ htβ_pos.le
          ((min_le_right _ _).trans (min_le_left _ _)) 2
      _ = βh := Real.sq_sqrt hβh_pos.le
  have hsqrtβ_le_1 : sqrtR β ≤ 1 := by rw [sqrtR_sq_eq htβ_pos]; exact min_le_left _ _
  refine ⟨β, hβ_pos, fun C hC => ?_⟩
  -- Step 4: Given C, pick X₀
  obtain ⟨Xg, hXg⟩ := exists_goodX k C s₀ hC hs0_1 hα0 hα1 hθ0 hθ
  obtain ⟨Xh, hXh⟩ := hβh_spec C s₀ α θ hC hs0_1
  set cK : ℝ := kappaConst / (32 * logR)
  have hcK_pos : 0 < cK := div_pos kappaConst_pos (mul_pos (by norm_num) logR_pos)
  set C7f : ℝ := c7Const k C * (2 * (11 : ℝ) ^ k * (4 : ℝ) ^ (k + 1)) * Real.exp 1 *
    (Nat.factorial (k + 2) : ℝ) / cK ^ (k + 2)
  set DdecK : ℝ := (Nat.factorial (4 * (k + 2)) : ℝ) * (2 / gammaConst) ^ (4 * (k + 2))
  set C7d : ℝ := c7Const k C * (2 * (11 : ℝ) ^ k * (4 : ℝ) ^ (k + 1)) * DdecK * c8Const *
    (4 * logR) ^ (k + 2)
  have hC7f_nn : 0 ≤ C7f := by have := c7Const_pos k C; positivity
  have hC7d_nn : 0 ≤ C7d := by have := c7Const_pos k C; have := c8Const_pos; have := logR_pos; have := gammaConst_pos; positivity
  obtain ⟨Xl, hXl⟩ := exists_large_X_log_ge (Real.exp (max (C7f / (ε / 16)) (C7d / (ε / 16))))
  refine ⟨max Xg (max Xh Xl), fun X hX c b hc hb hmean => ?_⟩
  have hGood : GoodX k C α θ s₀ X := hXg X ((le_max_left _ _).trans hX)
  have hX_xh : Xh ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hL2_ge : max (C7f / (ε / 16)) (C7d / (ε / 16)) ≤ loglogX X := by
    have hlog := hXl X (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX)
    unfold loglogX
    calc _ = Real.log (Real.exp _) := (Real.log_exp _).symm
      _ ≤ Real.log (logX X) := Real.log_le_log (Real.exp_pos _) hlog
  set K := JBlocks X θ
  set N := C * X + X + 2
  set δ : Fin K → ℝ := fun l => deltaVal9 (l.val + 1)
  have hX1 := goodX_X_ge_one hGood
  have hθ0l := hGood.hθ0.le
  have hθ1l := hθ1.le
  have hN0 : 0 < N := by dsimp [N]; omega
  have hMN : C * X + 1 ≤ N := by dsimp [N]; omega
  have hXN : X + 1 ≤ N := by dsimp [N]; omega
  have hδ : ∀ l : Fin K, 0 ≤ δ l := fun l => (deltaVal9_pos _).le
  have hs0_K : s₀ ≤ K := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hGood.hJ_ge
  have hK1 : 1 ≤ K := hs0_1.trans hs0_K
  obtain ⟨Pheavy, hPheavy_avg, hPheavy_light⟩ := hXh X hX_xh hGood c b hc hb
    (hmean.trans (ENNReal.ofReal_le_ofReal hβ_le_βh))
  -- Define index set for (6a)/(6b)
  set pairs : Finset (UnitTuple × LowUnit X) := sigmaSet X k ×ˢ (Finset.univ : Finset (LowUnit X))
  -- Core predicates per d
  let okBase (d : BlockCfg X K N θ) (n : ℕ) : Prop :=
    hitsCond2 X k C c b n ∧ ¬ badW X s₀ θ (n + c) ∧ ¬ Pheavy d n
  let E6a (j : ℕ) (cond : BlockCfg X K N θ → ℕ → Prop) (d : BlockCfg X K N θ)
      (z : UnitTuple × LowUnit X) (n : ℕ) : Prop :=
    okBase d n ∧ markerJ X k C c θ b n = j ∧
    sigmaOf X (chooseTuple X k C c b n) = z.1 ∧
    zetaOf X (n + c) (by omega) = z.2 ∧
    (∀ i, 1 ≤ i → i ≤ K → ¬ isSuccess (k := k) (C := C) c b d i n) ∧
    cond d n
  let E6b (s : ℕ) (cond : BlockCfg X K N θ → ℕ → Prop) (d : BlockCfg X K N θ)
      (z : UnitTuple × LowUnit X) (n : ℕ) : Prop :=
    okBase d n ∧ isSuccess (k := k) (C := C) c b d (s + 1) n ∧
    (∀ i, 1 ≤ i → i ≤ s → ¬ isSuccess (k := k) (C := C) c b d i n) ∧
    sigmaOf X (chooseTuple X k C c b n) = z.1 ∧
    zetaOf X (n + c) (by omega) = z.2 ∧
    cond d n
  let E7 (cond : BlockCfg X K N θ → ℕ → Prop) (d : BlockCfg X K N θ)
      (e : UnitTuple) (n : ℕ) : Prop :=
    okBase d n ∧ markerJ X k C c θ b n = K ∧
    chooseTuple X k C c b n = e ∧
    (∀ i, 1 ≤ i → i ≤ K → ¬ isSuccess (k := k) (C := C) c b d i n) ∧
    cond d n
  -- Pointwise comparison & factorization helpers for (6a), (6b), (7)
  have hup_all := usePrimes_all_true (X := X) (K := K) (τ := θ) hX1 hθ0l hθ1l
  have hc6a_pos : 0 ≤ c6aConst k θ := (c6aConst_pos k hθ0 hθ1).le
  have hc6b_pos : 0 ≤ c6bConst k := (c6bConst_pos k).le
  have hc7_pos : 0 ≤ c7Const k C * (1 + loglogX X) :=
    mul_nonneg (c7Const_pos k C).le (by linarith [hGood.hK_ge])
  let w6a (z : UnitTuple × LowUnit X) : ℝ := c6aConst k θ / ((Nat.totient (GMod X) : ℝ) * (z.1.Dplus X : ℝ))
  let w6b (z : UnitTuple × LowUnit X) : ℝ := c6bConst k / ((Nat.totient (GMod X) : ℝ) * (z.1.Dplus X : ℝ))
  let w7 (e : UnitTuple) : ℝ := c7Const k C * (1 + loglogX X) / (e.De : ℝ)
  have hw6a : ∀ z, 0 ≤ w6a z := fun z => div_nonneg hc6a_pos (by positivity)
  have hw6b : ∀ z, 0 ≤ w6b z := fun z => div_nonneg hc6b_pos (by positivity)
  have hw7 : ∀ e, 0 ≤ w7 e := fun e => div_nonneg hc7_pos (by positivity)
  have h6a_bound : ∀ (j : ℕ) (hj : j < K) (cond : BlockCfg X K N θ → ℕ → Prop)
      (d : BlockCfg X K N θ) (z : UnitTuple × LowUnit X),
      nuX X (E6a j cond d z) ≤ ∑ v ∈ Finset.Icc 1 (C * X),
        if ∃ n, E6a j cond d z n ∧ maxMatch X k C c b n * (chooseTuple X k C c b n).Be = v
        then ENNReal.ofReal (w6a z) * geoWeight (usePrimes X K θ (fun _ => true)) v else 0 := by
    intro j hj cond d z
    refine (nuX_mono (E₂ := fun n => ∃ v ∈ Finset.Icc 1 (C * X),
      E6a j cond d z n ∧ maxMatch X k C c b n * (chooseTuple X k C c b n).Be = v) fun n _ hnX he => ?_).trans
      ((nuX_exists_le _ _).trans (Finset.sum_le_sum fun v _ => ?_))
    · have hsp := chooseTuple_maxMatch_spec hb he.1.1
      refine ⟨_, Finset.mem_Icc.mpr ⟨Nat.mul_pos hsp.2.2.1.1.1 hsp.1.Be_pos, ?_⟩, he, rfl⟩
      have := hsp.2.2.1.2.2.2.1
      have := Nat.mul_le_mul_left (maxMatch X k C c b n) (Be_le_ue hsp.1)
      nlinarith
    · split_ifs with hex
      · have hcmp := compare_6a_pointwise (σ := z.1) (ζ := z.2) (v := v) hGood hc hb hj
        refine (nuX_mono fun n _ _ h => ⟨h.1.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.2⟩).trans (hcmp.trans ?_)
        rw [hup_all]
        split_ifs <;> [exact le_rfl; exact zero_le]
      · rw [nuX_eq_zero fun n _ _ h => hex ⟨n, h⟩]
  have h6b_bound : ∀ (s : ℕ) (hs : s < K) (cond : BlockCfg X K N θ → ℕ → Prop)
      (d : BlockCfg X K N θ) (z : UnitTuple × LowUnit X),
      nuX X (E6b s cond d z) ≤ ∑ v ∈ Finset.Icc 1 (C * X),
        if ∃ n, E6b s cond d z n ∧ ZWin X θ (s + 1) (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) *
          (chooseTuple X k C c b n).Be = v
        then ENNReal.ofReal (w6b z) * geoWeight (usePrimes X K θ (fun l => decide (l.val ≠ s))) v else 0 := by
    intro s hs cond d z
    refine (nuX_mono (E₂ := fun n => ∃ v ∈ Finset.Icc 1 (C * X),
      E6b s cond d z n ∧ ZWin X θ (s + 1) (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) *
        (chooseTuple X k C c b n).Be = v) fun n _ _ he => ?_).trans
      ((nuX_exists_le _ _).trans (Finset.sum_le_sum fun v _ => ?_))
    · have hsp := chooseTuple_maxMatch_spec hb he.1.1
      rcases he.2.1.2.2 with ⟨_, hreg, _⟩
      have he_mem := e_mem_tupleGroup hGood hsp.1 (by omega : 1 ≤ n + c) hsp.2.1
      exact ⟨_, (isRegWin_size_bounds hGood hc (by omega) (by omega) hb he.1.1 hreg he_mem).1, he, rfl⟩
    · split_ifs with hex
      · have hcmp := compare_6b_pointwise (σ := z.1) (ζ := z.2) (v := v) hGood hc hb (i := s + 1) (by omega) (by omega)
        refine (nuX_mono fun n _ _ h => ⟨h.1.1.1, h.1.2.1.2.2.choose_spec.1, h.1.2.2.2.1, h.1.2.2.2.2.1, h.2⟩).trans (hcmp.trans ?_)
        rw [usePrimes_ne_eq_sdiff hX1 hθ0l hθ1l hs]; unfold erasePrimes
        split_ifs <;> [exact le_rfl; exact zero_le]
      · rw [nuX_eq_zero fun n _ _ h => hex ⟨n, h⟩]
  have h7_bound : ∀ (cond : BlockCfg X K N θ → ℕ → Prop)
      (d : BlockCfg X K N θ) (e : UnitTuple),
      nuX X (E7 cond d e) ≤ ∑ v ∈ Finset.Icc 1 (C * X),
        if ∃ n, E7 cond d e n ∧ maxMatch X k C c b n * (chooseTuple X k C c b n).Be = v
        then ENNReal.ofReal (w7 e) * geoWeight (usePrimes X K θ (fun _ => true)) v else 0 := by
    intro cond d e
    refine (nuX_mono (E₂ := fun n => ∃ v ∈ Finset.Icc 1 (C * X),
      E7 cond d e n ∧ maxMatch X k C c b n * (chooseTuple X k C c b n).Be = v) fun n _ hnX he => ?_).trans
      ((nuX_exists_le _ _).trans (Finset.sum_le_sum fun v _ => ?_))
    · have hsp := chooseTuple_maxMatch_spec hb he.1.1
      refine ⟨_, Finset.mem_Icc.mpr ⟨Nat.mul_pos hsp.2.2.1.1.1 hsp.1.Be_pos, ?_⟩, he, rfl⟩
      have := hsp.2.2.1.2.2.2.1
      have := Nat.mul_le_mul_left (maxMatch X k C c b n) (Be_le_ue hsp.1)
      nlinarith
    · split_ifs with hex
      · have hcmp := compare_7_pointwise (e := e) (v := v) hGood hc hb
        refine (nuX_mono fun n _ _ h => ⟨h.1.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.1 ▸ h.2⟩).trans (hcmp.trans ?_)
        rw [hup_all]
        split_ifs <;> [exact le_rfl; exact zero_le]
      · rw [nuX_eq_zero fun n _ _ h => hex ⟨n, h⟩]
  -- Core goodV witness lemma for (6a) & (7) (v = m * e.Be)
  have hmBe_good : ∀ (d : BlockCfg X K N θ) (n s v : ℕ) (hs : s ≤ K),
      okBase d n → maxMatch X k C c b n * (chooseTuple X k C c b n).Be = v →
      (∀ i, 1 ≤ i → i ≤ K → ¬ isSuccess (k := k) (C := C) c b d i n) →
      IsSmooth (usePrimes X K θ (fun _ => true)) v ∧
      ∀ kcfg : BlockCfg X K N θ, matchesUseK (fun _ => true) v kcfg →
        let u₀ := restrictSmooth (restPrimes X K θ) v
        let V₁ := v1Of s hs (fun _ => true) (fun _ => false) u₀ kcfg d
        let e := chooseTuple X k C c b n
        let σ := sigmaOf X e
        let ζ := zetaOf X (n + c) (by omega)
        eligLong X k θ b σ ζ V₁ ∧ eligShort X k θ b e V₁ ∧
        (fewHighSingletons X θ s (maxMatch X k C c b n) →
          fewHighSingletons X θ s (evalBlocks X K N θ kcfg)) ∧
        (s₀ ≤ s → s ≤ markerJ X k C c θ b n → ¬ fewHighSingletons X θ s (maxMatch X k C c b n) →
          demandOKPair9 s hs (bGroup X k b σ ζ) (fun _ => true) (fun _ => false) u₀ kcfg d ∧
          demandOKPair9 s hs (fun T => b e T) (fun _ => true) (fun _ => false) u₀ kcfg d) := by
    intro d n s v hs hok hv hnosuc
    set e := chooseTuple X k C c b n
    set m := maxMatch X k C c b n
    have hsp := chooseTuple_maxMatch_spec hb hok.1
    have hBe_sm : IsSmooth (Nat.primesLE X) e.Be := by
      refine ⟨hsp.1.Be_pos, fun p hp => ?_⟩
      obtain ⟨q, hq, hpq⟩ := Prime.exists_mem_finset_dvd (Nat.prime_of_mem_primeFactors hp).prime
        (Nat.dvd_of_mem_primeFactors hp)
      have hqp := (Nat.mem_primesLE.mp (hsp.1.supp_subset hq)).2
      rw [(Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) hqp).mp
        ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow hpq)]
      exact hsp.1.supp_subset hq
    have hv_sm : IsSmooth (usePrimes X K θ (fun _ => true)) v := by
      rw [hup_all, ← hv]; exact isSmooth_mul hsp.2.2.1.1 hBe_sm
    refine ⟨hv_sm, fun kcfg hmk => ?_⟩
    intro u₀ V₁ _ σ ζ
    have hu₀_pos : 1 ≤ u₀ := restrictSmooth_pos (fun _ hp => restPrimes_prime hp) v
    have hV₁_pos : 1 ≤ V₁ := v1Of_pos hs _ _ hu₀_pos kcfg d
    have hbase := vBase_eq_v_mul_tail (useD := fun _ => false) (d := d) hX1 hθ0l hs (fun _ _ => rfl) hv_sm hmk
    simp only [Bool.false_eq_true, and_false, ↓reduceIte, Finset.prod_const_one, mul_one] at hbase
    have hv_dvd_V₁ : v ∣ V₁ := hbase ▸ vBase_dvd_v1Of hs _ _ u₀ kcfg d
    have hV₁_dvd : V₁ ∣ v * evalBlocks X K N θ d := v1Of_dvd_v_mul_d hX1 hθ0l hs (fun _ _ => rfl) hv_sm hmk
    have hm_dvd_v : m ∣ v := hv ▸ dvd_mul_right _ _
    have hbe_v : b e v = true := hb.1 e hsp.1 m v hsp.2.2.1.1.1 hv_sm.1 hm_dvd_v hsp.2.2.1.2.2.2.2
    have hbe_V₁ : b e V₁ = true := hb.1 e hsp.1 v V₁ hv_sm.1 hV₁_pos hv_dvd_V₁ hbe_v
    have hlight_big : IsLight X k b e (v * evalBlocks X K N θ d) :=
      hv ▸ hPheavy_light d n m e hok.1.1 hok.1.2.1 hsp.1 hsp.2.2.1.1 hsp.2.2.1.2.1
        hsp.2.2.1.2.2.1 hsp.2.2.1.2.2.2.1 hsp.2.1 hok.2.2
    have hlight_V₁ : IsLight X k b e V₁ :=
      isLight_mono_dvd hb hV₁_pos (Nat.mul_pos hv_sm.1 (evalBlocks_pos d)) hV₁_dvd hlight_big
    have hsf := sigmaOf_fields hsp.1
    have hfac_V₁ : ∀ p ∈ e.supp, p ≤ ⌊yScale X θ K⌋₊ → V₁.factorization p = e.rOf p := by
      intro p hp hpy
      have hv_fac : v.factorization p = e.rOf p := by
        rw [← hv, Nat.factorization_mul (Nat.one_le_iff_ne_zero.mp hsp.2.2.1.1.1) (Nat.one_le_iff_ne_zero.mp hsp.1.Be_pos), add_apply,
          factorization_Be hsp.1, ite_eq_left_iff.mpr fun h => absurd hp h]
        have hpr := (Nat.mem_primesLE.mp (hsp.1.supp_subset hp)).2
        have hnd : ¬ p ∣ m := fun hd => by
          have hd1 : p ∣ e.ue := dvd_mul_of_dvd_right
            ((dvd_pow_self p (Nat.one_le_iff_ne_zero.mp (hsp.1.spec_of_mem hp).2.1)).trans
              (Finset.dvd_prod_of_mem (fun q => q ^ e.dOf q) hp)) _
          have := Nat.dvd_gcd hd hd1; rw [hsp.2.2.1.2.1.gcd_eq_one] at this; exact hpr.not_dvd_one this
        rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
      have h1 := (Nat.factorization_le_iff_dvd (Nat.one_le_iff_ne_zero.mp hv_sm.1) (Nat.one_le_iff_ne_zero.mp hV₁_pos)).mpr hv_dvd_V₁ p
      have h2 := (Nat.factorization_le_iff_dvd (Nat.one_le_iff_ne_zero.mp hV₁_pos) (Nat.mul_pos hv_sm.1 (evalBlocks_pos d)).ne').mpr hV₁_dvd p
      rw [Nat.factorization_mul (Nat.one_le_iff_ne_zero.mp hv_sm.1) (Nat.one_le_iff_ne_zero.mp (evalBlocks_pos d)), add_apply,
        factorization_evalBlocks_eq_zero_of_le_yK hX1 hθ0l d hpy, add_zero] at h2
      omega
    have he_mem : e ∈ tupleGroup X k σ ζ := e_mem_tupleGroup hGood hsp.1 (by omega : 1 ≤ n + c) hsp.2.1
    have hv_blk : ∀ i, 1 ≤ i → i ≤ s → restrictSmooth (blockPrimes X θ i) v = restrictSmooth (blockPrimes X θ i) m :=
      fun i _ his => hv ▸ restrictSmooth_m_Be_block hGood hsp.1 hsp.2.2.1.1.1 (his.trans hs)
    have hbg_v : bGroup X k b σ ζ v = true := by
      unfold bGroup; rw [decide_eq_true_eq]; exact ⟨e, he_mem, hbe_v⟩
    have hbg_false : ∀ i, 1 ≤ i → i ≤ s → isRegWin X θ i e m (n + c) n →
        bGroup X k b σ ζ (ZWin X θ i e m (n + c) * e.Be * dTailFrom d (i - 1)) = false := by
      intro i hi1 his hreg
      cases hval : bGroup X k b σ ζ (ZWin X θ i e m (n + c) * e.Be * dTailFrom d (i - 1))
      · rfl
      · exfalso; exact hnosuc i hi1 (his.trans hs) ⟨hi1, his.trans hs, hok.1, hreg, hval⟩
    refine ⟨⟨hV₁_pos, Finset.mem_image_of_mem _ (mem_validTuples_iff.mpr hsp.1),
        fun p hp hpy => by rw [hsf.2.1]; exact hfac_V₁ p (hsf.1 ▸ hp) hpy,
        e, he_mem, hbe_V₁, hlight_V₁⟩,
      ⟨hV₁_pos, hsp.1, hfac_V₁, hbe_V₁, hlight_V₁⟩,
      fun hfew => fewHS_evalBlocks_of_m hX1 hθ0l hs (fun _ _ => rfl) hmk hv_blk hfew,
      fun hs0' hsj' hnhs => ⟨?_, ?_⟩⟩
    · exact mk_demandOKPair9 hGood hb hN0 hc hs0' hs (fun _ _ => rfl)
        (fun _ _ h1 h2 hd => bGroup_mono hb σ ζ h1 h2 hd) hok.1 hok.2.1 hsj' hnhs hv_sm hmk
        hv_blk (fun i hi1 his q hq => hv ▸ m_Be_erase_fac_le hGood hc hi1 (his.trans hs) hb hok.1 hq)
        (hbase.symm ▸ hbg_v) hbg_false
    · exact mk_demandOKPair9 hGood hb hN0 hc hs0' hs (fun _ _ => rfl)
        (fun m₁ m₂ h1 h2 hd => hb.1 e hsp.1 m₁ m₂ h1 h2 hd) hok.1 hok.2.1 hsj' hnhs hv_sm hmk
        hv_blk (fun i hi1 his q hq => hv ▸ m_Be_erase_fac_le hGood hc hi1 (his.trans hs) hb hok.1 hq)
        (hbase.symm ▸ hbe_v) (fun i hi1 his hreg => by
          cases hval : b e (ZWin X θ i e m (n + c) * e.Be * dTailFrom d (i - 1))
          · rfl
          · exfalso
            have ht : bGroup X k b σ ζ (ZWin X θ i e m (n + c) * e.Be * dTailFrom d (i - 1)) = true := by
              unfold bGroup; rw [decide_eq_true_eq]; exact ⟨e, he_mem, hval⟩
            exact Bool.false_ne_true ((hbg_false i hi1 his hreg).symm.trans ht))
  -- Core goodV witness lemma for (6b) (v = ZWin (s+1) * e.Be)
  have h6b_good : ∀ (d : BlockCfg X K N θ) (n s v : ℕ) (hs : s < K),
      okBase d n →
      isSuccess (k := k) (C := C) c b d (s + 1) n →
      (∀ i, 1 ≤ i → i ≤ s → ¬ isSuccess (k := k) (C := C) c b d i n) →
      ZWin X θ (s + 1) (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) *
        (chooseTuple X k C c b n).Be = v →
      IsSmooth (usePrimes X K θ (fun l => decide (l.val ≠ s))) v ∧
      ∀ kcfg : BlockCfg X K N θ, matchesUseK (fun l => decide (l.val ≠ s)) v kcfg →
        let u₀ := restrictSmooth (restPrimes X K θ) v
        let V₁ := v1Of s hs.le (fun l => decide (l.val ≠ s)) (fun _ => true) u₀ kcfg d
        let e := chooseTuple X k C c b n
        let σ := sigmaOf X e
        let ζ := zetaOf X (n + c) (by omega)
        eligLong X k θ b σ ζ V₁ ∧
        (fewHighSingletons X θ s (maxMatch X k C c b n) →
          fewHighSingletons X θ s (evalBlocks X K N θ kcfg)) ∧
        (s₀ ≤ s → ¬ fewHighSingletons X θ s (maxMatch X k C c b n) →
          demandOKPair9 s hs.le (bGroup X k b σ ζ) (fun l => decide (l.val ≠ s)) (fun _ => true) u₀ kcfg d) := by
    intro d n s v hs hok hsuc hnosuc hv
    set e := chooseTuple X k C c b n
    set m := maxMatch X k C c b n
    set Zi := ZWin X θ (s + 1) e m (n + c)
    have hsp := chooseTuple_maxMatch_spec hb hok.1
    have hZp := ZWin_props hGood hc (by omega) (by omega : s + 1 ≤ K) hb hok.1
    have hv_sm : IsSmooth (usePrimes X K θ (fun l => decide (l.val ≠ s))) v := by
      rw [usePrimes_ne_eq_sdiff hX1 hθ0l hθ1l hs, ← hv]; exact hZp.2.2.2.2.2.2.2.2.1
    have huseK_lt : ∀ l : Fin K, l.val < s → decide (l.val ≠ s) = true :=
      fun l hl => decide_eq_true (by omega)
    refine ⟨hv_sm, fun kcfg hmk => ?_⟩
    intro u₀ V₁ _ σ ζ
    have hu₀_pos : 1 ≤ u₀ := restrictSmooth_pos (fun _ hp => restPrimes_prime hp) v
    have hV₁_pos : 1 ≤ V₁ := v1Of_pos hs.le _ _ hu₀_pos kcfg d
    have hbase := vBase_eq_v_mul_tail (useD := fun _ => true) (d := d) hX1 hθ0l hs.le huseK_lt hv_sm hmk
    have htail_eq : (∏ l : Fin K, if s ≤ l.val ∧ true = true then
        evalJump (blockPrimes X θ (l.val + 1)) N (d l) else 1) = dTailFrom d s :=
      Finset.prod_congr rfl fun l _ => by simp
    rw [htail_eq] at hbase
    have hbase_dvd_V₁ : v * dTailFrom d s ∣ V₁ := hbase ▸ vBase_dvd_v1Of hs.le _ _ u₀ kcfg d
    have hV₁_dvd : V₁ ∣ v * evalBlocks X K N θ d :=
      v1Of_dvd_v_mul_d hX1 hθ0l hs.le huseK_lt hv_sm hmk
    rcases hsuc.2.2 with ⟨_, hreg, hbg_true⟩
    have hbg_v : bGroup X k b σ ζ (v * dTailFrom d s) = true := by
      rw [Nat.add_sub_cancel] at hbg_true
      have hbg' : bGroup X k b σ ζ (Zi * e.Be * dTailFrom d s) = true := hbg_true
      rwa [hv] at hbg'
    obtain ⟨e', he'm, hbe'⟩ : ∃ e' ∈ tupleGroup X k σ ζ, b e' (v * dTailFrom d s) = true := by
      simpa only [bGroup, decide_eq_true_eq] using hbg_v
    have he'_val : IsValidTuple X k e' := mem_validTuples_iff.mp (Finset.mem_filter.mp he'm).1
    have he'_sig : sigmaOf X e' = σ := (Finset.mem_filter.mp he'm).2.1
    have hsf := sigmaOf_fields hsp.1
    have hsf' := sigmaOf_fields he'_val
    have hBe_eq : e'.Be = e.Be := by rw [← hsf'.2.2.2.1, he'_sig, hsf.2.2.2.1]
    have hsupp_eq : e'.supp = e.supp := by rw [← hsf'.1, he'_sig, hsf.1]
    have hbe'_V₁ : b e' V₁ = true :=
      hb.1 e' he'_val (v * dTailFrom d s) V₁ (Nat.mul_pos hv_sm.1 (dTailFrom_pos d s)) hV₁_pos hbase_dvd_V₁ hbe'
    have hZi_sm : IsSmooth (Nat.primesLE X) Zi :=
      isSmooth_of_dvd (isSmooth_mono_set (Finset.sdiff_subset) hZp.2.2.2.2.2.2.2.2.1) (dvd_mul_right _ _)
    have hZi_cop' : Nat.Coprime Zi e'.ue :=
      coprime_ue_of_same_supp hsp.1 he'_val hsupp_eq hZp.2.2.2.2.2.2.2.1
    have hZi_le' := (isRegWin_size_bounds hGood hc (by omega) (by omega : s + 1 ≤ K) hb hok.1 hreg he'm).2
    have hcong' := tupleGroup_cong hGood hsp.1 (by omega : 1 ≤ n + c) hsp.2.1 he'm
    have hlight_big : IsLight X k b e' (v * evalBlocks X K N θ d) := by
      rw [← hv, ← hBe_eq]
      exact hPheavy_light d n Zi e' hok.1.1 hok.1.2.1 he'_val hZi_sm hZi_cop'
        hZp.2.2.2.2.2.2.1 hZi_le' hcong' hok.2.2
    have hlight_V₁ : IsLight X k b e' V₁ :=
      isLight_mono_dvd hb hV₁_pos (Nat.mul_pos hv_sm.1 (evalBlocks_pos d)) hV₁_dvd hlight_big
    have hv_dvd_V₁ : v ∣ V₁ := (dvd_mul_right _ _).trans hbase_dvd_V₁
    have hfac_V₁ : ∀ p ∈ σ.supp, p ≤ ⌊yScale X θ K⌋₊ → V₁.factorization p = σ.rOf p := by
      intro p hp hpy
      have hpe : p ∈ e.supp := hsf.1 ▸ hp
      rw [hsf.2.1]
      have hv_fac : v.factorization p = e.rOf p := hv ▸ hZp.2.2.2.2.2.2.2.2.2.1 p hpe
      have h1 := (Nat.factorization_le_iff_dvd (Nat.one_le_iff_ne_zero.mp hv_sm.1) (Nat.one_le_iff_ne_zero.mp hV₁_pos)).mpr hv_dvd_V₁ p
      have h2 := (Nat.factorization_le_iff_dvd (Nat.one_le_iff_ne_zero.mp hV₁_pos) (Nat.mul_pos hv_sm.1 (evalBlocks_pos d)).ne').mpr hV₁_dvd p
      rw [Nat.factorization_mul (Nat.one_le_iff_ne_zero.mp hv_sm.1) (Nat.one_le_iff_ne_zero.mp (evalBlocks_pos d)), add_apply,
        factorization_evalBlocks_eq_zero_of_le_yK hX1 hθ0l d hpy, add_zero] at h2
      exact le_antisymm (h2.trans hv_fac.le) (hv_fac.ge.trans h1)
    have hv_blk : ∀ i, 1 ≤ i → i ≤ s → restrictSmooth (blockPrimes X θ i) v = restrictSmooth (blockPrimes X θ i) m := by
      intro i hi1 his
      have hSi : ∀ p ∈ blockPrimes X θ i, Nat.Prime p := fun _ h => blockPrimes_prime h
      rw [← Nat.factorization_inj (restrictSmooth_pos hSi _).ne' (restrictSmooth_pos hSi _).ne']
      ext q
      rw [factorization_restrictSmooth hSi, factorization_restrictSmooth hSi]
      split_ifs with hq
      · rw [← hv]; exact ((ZWin_fac_le_of_lt hGood hc hi1 (by omega : i < s + 1) (by omega : s + 1 ≤ JBlocks X θ) hb hok.1).1 q hq).symm
      · rfl
    refine ⟨⟨hV₁_pos, Finset.mem_image_of_mem _ (mem_validTuples_iff.mpr hsp.1), hfac_V₁,
        e', he'm, hbe'_V₁, hlight_V₁⟩,
      fun hfew => fewHS_evalBlocks_of_m hX1 hθ0l hs.le huseK_lt hmk hv_blk hfew,
      fun hs0' hnhs => ?_⟩
    have hsj' : s ≤ markerJ X k C c θ b n := by
      have := markerJ_ge_pred_of_isRegWin hGood hc (by omega) (by omega : s + 1 ≤ K) hb hok.1 hreg
      omega
    exact mk_demandOKPair9 hGood hb hN0 hc hs0' hs.le huseK_lt
      (fun _ _ h1 h2 hd => bGroup_mono hb σ ζ h1 h2 hd) hok.1 hok.2.1 hsj' hnhs hv_sm hmk hv_blk
      (fun i hi1 his q hq => by rw [← hv]; exact (ZWin_fac_le_of_lt hGood hc hi1 (by omega : i < s + 1) (by omega : s + 1 ≤ JBlocks X θ) hb hok.1).2 q hq)
      (hbase.symm ▸ hbg_v) (fun i hi1 his hreg_i => by
        cases hval : bGroup X k b σ ζ (ZWin X θ i e m (n + c) * e.Be * dTailFrom d (i - 1))
        · rfl
        · exfalso; exact hnosuc i hi1 his ⟨hi1, by omega, hok.1, hreg_i, hval⟩)
  -- Pointwise decomposition of `hitsCond2` for each fixed `d`
  let T_all (d : BlockCfg X K N θ) (n : ℕ) : Prop := True
  let T_fhs (s : ℕ) (_ : BlockCfg X K N θ) (n : ℕ) : Prop := fewHighSingletons X θ s (maxMatch X k C c b n)
  let T_dem (s : ℕ) (_ : BlockCfg X K N θ) (n : ℕ) : Prop := ¬ fewHighSingletons X θ s (maxMatch X k C c b n)
  let sumSlot (I : Finset ℕ) (F : BlockCfg X K N θ → ℕ → ℝ≥0∞) (d : BlockCfg X K N θ) : ℝ≥0∞ :=
    ∑ s ∈ I, F d s
  let S6a (cond : ℕ → BlockCfg X K N θ → ℕ → Prop) (d : BlockCfg X K N θ) (s : ℕ) : ℝ≥0∞ :=
    ∑ z ∈ pairs, nuX X (E6a s (cond s) d z)
  let S6b (cond : ℕ → BlockCfg X K N θ → ℕ → Prop) (d : BlockCfg X K N θ) (s : ℕ) : ℝ≥0∞ :=
    ∑ z ∈ pairs, nuX X (E6b s (cond s) d z)
  let S7 (cond : BlockCfg X K N θ → ℕ → Prop) (d : BlockCfg X K N θ) : ℝ≥0∞ :=
    ∑ e ∈ validTuples X k, nuX X (E7 cond d e)
  have hdecomp : ∀ d : BlockCfg X K N θ,
      nuX X (hitsCond2 X k C c b) ≤
      nuX X (fun n => badW X s₀ θ (n + c)) + nuX X (Pheavy d) +
      (sumSlot (Finset.range s₀) (S6a (fun _ => T_all)) d + sumSlot (Finset.range s₀) (S6b (fun _ => T_all)) d) +
      (sumSlot (Finset.Icc s₀ (K - 1)) (S6a T_fhs) d + sumSlot (Finset.Icc s₀ (K - 1)) (S6b T_fhs) d) +
      (sumSlot (Finset.Icc s₀ (K - 1)) (S6a T_dem) d + sumSlot (Finset.Icc s₀ (K - 1)) (S6b T_dem) d) +
      S7 (T_fhs K) d + S7 (T_dem K) d := by
    intro d
    let P1 n := badW X s₀ θ (n + c)
    let P2 n := Pheavy d n
    let P3 n := ∃ s ∈ Finset.range s₀, ∃ z ∈ pairs, E6a s T_all d z n
    let P4 n := ∃ s ∈ Finset.range s₀, ∃ z ∈ pairs, E6b s T_all d z n
    let P5 n := ∃ s ∈ Finset.Icc s₀ (K - 1), ∃ z ∈ pairs, E6a s (T_fhs s) d z n
    let P6 n := ∃ s ∈ Finset.Icc s₀ (K - 1), ∃ z ∈ pairs, E6b s (T_fhs s) d z n
    let P7 n := ∃ s ∈ Finset.Icc s₀ (K - 1), ∃ z ∈ pairs, E6a s (T_dem s) d z n
    let P8 n := ∃ s ∈ Finset.Icc s₀ (K - 1), ∃ z ∈ pairs, E6b s (T_dem s) d z n
    let P9 n := ∃ e ∈ validTuples X k, E7 (T_fhs K) d e n
    let P10 n := ∃ e ∈ validTuples X k, E7 (T_dem K) d e n
    have hcov : ∀ n, 1 ≤ n → n ≤ X → hitsCond2 X k C c b n →
        ((((P1 n ∨ P2 n) ∨ (P3 n ∨ P4 n)) ∨ (P5 n ∨ P6 n)) ∨ (P7 n ∨ P8 n)) ∨ P9 n ∨ P10 n := by
      intro n _ _ hn
      by_cases hbW : badW X s₀ θ (n + c)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hbW))))
      by_cases hPh : Pheavy d n
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hPh))))
      have hok : okBase d n := ⟨hn, hbW, hPh⟩
      have hsp := chooseTuple_maxMatch_spec hb hn
      let z : UnitTuple × LowUnit X := (sigmaOf X (chooseTuple X k C c b n), zetaOf X (n + c) (by omega))
      have hz_mem : z ∈ pairs := Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ (mem_validTuples_iff.mpr hsp.1), Finset.mem_univ _⟩
      by_cases hsuc_ex : ∃ i, 1 ≤ i ∧ i ≤ K ∧ isSuccess (k := k) (C := C) c b d i n
      · let S := (Finset.Icc 1 K).filter (fun i => isSuccess (k := k) (C := C) c b d i n)
        have hSne : S.Nonempty := by
          rcases hsuc_ex with ⟨i, hi1, hiK, hi⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hiK⟩, hi⟩⟩
        set i₀ := S.min' hSne
        have hi₀m := Finset.mem_filter.mp (Finset.min'_mem S hSne)
        have hi₀1 : 1 ≤ i₀ := (Finset.mem_Icc.mp hi₀m.1).1
        have hi₀K : i₀ ≤ K := (Finset.mem_Icc.mp hi₀m.1).2
        set s := i₀ - 1
        have hmin : ∀ i, 1 ≤ i → i ≤ s → ¬ isSuccess (k := k) (C := C) c b d i n := by
          intro i hi1 his hi
          have := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, by omega⟩, hi⟩)
          omega
        have hsuc_s : isSuccess (k := k) (C := C) c b d (s + 1) n := by
          rw [show s + 1 = i₀ by omega]; exact hi₀m.2
        by_cases hlt : s < s₀
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨s, Finset.mem_range.mpr hlt, z, hz_mem,
            hok, hsuc_s, hmin, rfl, rfl, trivial⟩))))
        · by_cases hfew : fewHighSingletons X θ s (maxMatch X k C c b n)
          · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              z, hz_mem, hok, hsuc_s, hmin, rfl, rfl, hfew⟩)))
          · exact Or.inl (Or.inr (Or.inr ⟨s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              z, hz_mem, hok, hsuc_s, hmin, rfl, rfl, hfew⟩))
      · have hnosuc : ∀ i, 1 ≤ i → i ≤ K → ¬ isSuccess (k := k) (C := C) c b d i n :=
          fun i hi1 hiK hi => hsuc_ex ⟨i, hi1, hiK, hi⟩
        set j := markerJ X k C c θ b n
        have hjK : j ≤ K := (markerJ_spec X k C c θ b n).1
        by_cases hjlt : j < K
        · by_cases hlt : j < s₀
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨j, Finset.mem_range.mpr hlt,
              z, hz_mem, hok, rfl, rfl, rfl, hnosuc, trivial⟩))))
          · by_cases hfew : fewHighSingletons X θ j (maxMatch X k C c b n)
            · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                z, hz_mem, hok, rfl, rfl, rfl, hnosuc, hfew⟩)))
            · exact Or.inl (Or.inr (Or.inl ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                z, hz_mem, hok, rfl, rfl, rfl, hnosuc, hfew⟩))
        · have hjeq : j = K := by omega
          by_cases hfew : fewHighSingletons X θ K (maxMatch X k C c b n)
          · exact Or.inr (Or.inl ⟨chooseTuple X k C c b n, mem_validTuples_iff.mpr hsp.1,
              hok, hjeq, rfl, hnosuc, hfew⟩)
          · exact Or.inr (Or.inr ⟨chooseTuple X k C c b n, mem_validTuples_iff.mpr hsp.1,
              hok, hjeq, rfl, hnosuc, hfew⟩)
    refine (nuX_mono hcov).trans ?_
    have hP3 : nuX X P3 ≤ sumSlot (Finset.range s₀) (S6a (fun _ => T_all)) d :=
      (nuX_exists_le _ _).trans (Finset.sum_le_sum fun _ _ => nuX_exists_le _ _)
    have hP4 : nuX X P4 ≤ sumSlot (Finset.range s₀) (S6b (fun _ => T_all)) d :=
      (nuX_exists_le _ _).trans (Finset.sum_le_sum fun _ _ => nuX_exists_le _ _)
    have hP5 : nuX X P5 ≤ sumSlot (Finset.Icc s₀ (K - 1)) (S6a T_fhs) d :=
      (nuX_exists_le _ _).trans (Finset.sum_le_sum fun _ _ => nuX_exists_le _ _)
    have hP6 : nuX X P6 ≤ sumSlot (Finset.Icc s₀ (K - 1)) (S6b T_fhs) d :=
      (nuX_exists_le _ _).trans (Finset.sum_le_sum fun _ _ => nuX_exists_le _ _)
    have hP7 : nuX X P7 ≤ sumSlot (Finset.Icc s₀ (K - 1)) (S6a T_dem) d :=
      (nuX_exists_le _ _).trans (Finset.sum_le_sum fun _ _ => nuX_exists_le _ _)
    have hP8 : nuX X P8 ≤ sumSlot (Finset.Icc s₀ (K - 1)) (S6b T_dem) d :=
      (nuX_exists_le _ _).trans (Finset.sum_le_sum fun _ _ => nuX_exists_le _ _)
    have hP9 : nuX X P9 ≤ S7 (T_fhs K) d := nuX_exists_le _ _
    have hP10 : nuX X P10 ≤ S7 (T_dem K) d := nuX_exists_le _ _
    have hu := fun {A B : ℕ → Prop} => @nuX_or_le X A B
    have hadd : ∀ {a b c d : ℝ≥0∞}, a ≤ b → c ≤ d → a + c ≤ b + d := add_le_add
    rw [add_assoc (nuX X P1 + nuX X P2 + _ + _ + _)]
    exact hu.trans (hadd (hu.trans (hadd (hu.trans (hadd (hu.trans (hadd hu (hu.trans (hadd hP3 hP4))))
      (hu.trans (hadd hP5 hP6)))) (hu.trans (hadd hP7 hP8)))) (hu.trans (hadd hP9 hP10)))
  -- Bound each of the 10 averaged terms
  let avg (F : BlockCfg X K N θ → ℝ≥0∞) : ℝ≥0∞ := ∑' d : BlockCfg X K N θ, blockPMF X K N θ δ d * F d
  have havg_add : ∀ F G, avg (fun d => F d + G d) = avg F + avg G := fun F G => by
    dsimp [avg]; simp_rw [mul_add]; exact Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
  have havg_sum : ∀ (I : Finset ℕ) (F : BlockCfg X K N θ → ℕ → ℝ≥0∞),
      avg (fun d => ∑ s ∈ I, F d s) = ∑ s ∈ I, avg (fun d => F d s) := fun I F => by
    dsimp [avg]; simp_rw [Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
  have h1_badW : avg (fun _ => nuX X (fun n => badW X s₀ θ (n + c))) ≤ ENNReal.ofReal (3 * ε / 32) := by
    dsimp [avg]; rw [ENNReal.tsum_mul_right, tsum_blockPMF_eq_one X K N θ hδ, one_mul]
    refine (nuX_badW_le hGood).trans (ENNReal.ofReal_le_ofReal ?_)
    have hα_e : 2 * α ≤ ε / 32 := by have := min_le_right (1 / 4 : ℝ) (ε / 64); linarith
    have hθ_e : 64000 * (θ / α) ≤ ε / 32 := by
      have hle : θ ≤ ε * α / 2048000 := min_le_right _ _
      calc 64000 * (θ / α) ≤ 64000 * (ε * α / 2048000 / α) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hα0.le) (by norm_num)
        _ = ε / 32 := by field_simp; ring
    have hs_e : M_bad * Real.exp (-(c1Sec4 * (s₀ : ℝ))) ≤ ε / 32 := by
      refine exp_neg_mul_le_of_ge (by have := c1Sec4_pos; positivity) c1Sec4_pos (by linarith) ?_
      have hcl := Nat.le_ceil (M_bad / (c1Sec4 * (ε / 32)))
      have hle : (⌈M_bad / (c1Sec4 * (ε / 32))⌉₊ : ℝ) ≤ (s₀ : ℝ) := by
        exact_mod_cast (show ⌈M_bad / (c1Sec4 * (ε / 32))⌉₊ ≤ s₀ by omega)
      linarith
    linarith [show M_bad * Real.exp (-(c1Sec4 * (s₀ : ℝ))) =
      2359296 / c1Sec4 * Real.exp (-c1Sec4 * (s₀ : ℝ)) by dsimp [M_bad]; ring_nf]
  -- Helper wrappers for single-s bounds on (6a) and (6b)
  set B6a : ℝ := c6aConst k θ * ((20 : ℝ) ^ k * (4 : ℝ) ^ (k + 1))
  set B6b : ℝ := c6bConst k * ((20 : ℝ) ^ k * (4 : ℝ) ^ (k + 1))
  have hB6a_nn : 0 ≤ B6a := mul_nonneg hc6a_pos (by positivity)
  have hB6b_nn : 0 ≤ B6b := mul_nonneg hc6b_pos (by positivity)
  have h6a_small : ∀ s ∈ Finset.range s₀, avg (fun d => S6a (fun _ => T_all) d s) ≤
      ENNReal.ofReal (B6a * (c8Const * sqrtR β)) := fun s hs => by
    have hsK : s < K := (Finset.mem_range.mp hs).trans_le hs0_K
    exact slot_small_le pairs w6a hw6a b hb hGood hMN hXN hβ_pos hmean hsK.le
      (fun _ => true) (fun _ => false) (fun z V => eligLong X k θ b z.1 z.2 V) hB6a_nn
      (sum_elig_long_prod_le hGood hc6a_pos) (E6a s T_all)
      (fun d z v => ∃ n, E6a s T_all d z n ∧ maxMatch X k C c b n * (chooseTuple X k C c b n).Be = v)
      (fun d z _ => h6a_bound s hsK T_all d z)
      (fun d z v _ ⟨n, he, hv⟩ => by
        have hg := hmBe_good d n s v hsK.le he.1 hv he.2.2.2.2.1
        refine ⟨hg.1, fun kcfg hmk => ?_⟩
        rw [← he.2.2.1, ← he.2.2.2.1]; exact (hg.2 kcfg hmk).1)
  have h6b_small : ∀ s ∈ Finset.range s₀, avg (fun d => S6b (fun _ => T_all) d s) ≤
      ENNReal.ofReal (B6b * (c8Const * sqrtR β)) := fun s hs => by
    have hsK : s < K := (Finset.mem_range.mp hs).trans_le hs0_K
    exact slot_small_le pairs w6b hw6b b hb hGood hMN hXN hβ_pos hmean hsK.le
      (fun l => decide (l.val ≠ s)) (fun _ => true) (fun z V => eligLong X k θ b z.1 z.2 V) hB6b_nn
      (sum_elig_long_prod_le hGood hc6b_pos) (E6b s T_all)
      (fun d z v => ∃ n, E6b s T_all d z n ∧
        ZWin X θ (s + 1) (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) *
          (chooseTuple X k C c b n).Be = v)
      (fun d z _ => h6b_bound s hsK T_all d z)
      (fun d z v _ ⟨n, he, hv⟩ => by
        have hg := h6b_good d n s v hsK he.1 he.2.1 he.2.2.1 hv
        refine ⟨hg.1, fun kcfg hmk => ?_⟩
        rw [← he.2.2.2.1, ← he.2.2.2.2.1]; exact (hg.2 kcfg hmk).1)
  have h6a_fhs : ∀ s ∈ Finset.Icc s₀ (K - 1), avg (fun d => S6a T_fhs d s) ≤
      ENNReal.ofReal (B6a * (Real.exp 1 * Real.exp (-(kappaConst * (s : ℝ) / 8)))) := fun s hs => by
    have hsK : s < K := by have := (Finset.mem_Icc.mp hs).2; omega
    exact slot_fewHS_le pairs w6a hw6a b hGood hMN hXN hsK.le
      (fun _ => true) (fun _ => false) (fun z V => eligLong X k θ b z.1 z.2 V) hB6a_nn
      (sum_elig_long_prod_le hGood hc6a_pos) (E6a s (T_fhs s))
      (fun d z v => ∃ n, E6a s (T_fhs s) d z n ∧ maxMatch X k C c b n * (chooseTuple X k C c b n).Be = v)
      (fun d z _ => h6a_bound s hsK (T_fhs s) d z)
      (fun d z v _ ⟨n, he, hv⟩ => by
        have hg := hmBe_good d n s v hsK.le he.1 hv he.2.2.2.2.1
        refine ⟨hg.1, fun kcfg hmk => ⟨(hg.2 kcfg hmk).2.2.1 he.2.2.2.2.2, ?_⟩⟩
        rw [← he.2.2.1, ← he.2.2.2.1]; exact (hg.2 kcfg hmk).1)
  have h6b_fhs : ∀ s ∈ Finset.Icc s₀ (K - 1), avg (fun d => S6b T_fhs d s) ≤
      ENNReal.ofReal (B6b * (Real.exp 1 * Real.exp (-(kappaConst * (s : ℝ) / 8)))) := fun s hs => by
    have hsK : s < K := by have := (Finset.mem_Icc.mp hs).2; omega
    exact slot_fewHS_le pairs w6b hw6b b hGood hMN hXN hsK.le
      (fun l => decide (l.val ≠ s)) (fun _ => true) (fun z V => eligLong X k θ b z.1 z.2 V) hB6b_nn
      (sum_elig_long_prod_le hGood hc6b_pos) (E6b s (T_fhs s))
      (fun d z v => ∃ n, E6b s (T_fhs s) d z n ∧
        ZWin X θ (s + 1) (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) *
          (chooseTuple X k C c b n).Be = v)
      (fun d z _ => h6b_bound s hsK (T_fhs s) d z)
      (fun d z v _ ⟨n, he, hv⟩ => by
        have hg := h6b_good d n s v hsK he.1 he.2.1 he.2.2.1 hv
        refine ⟨hg.1, fun kcfg hmk => ⟨(hg.2 kcfg hmk).2.1 he.2.2.2.2.2, ?_⟩⟩
        rw [← he.2.2.2.1, ← he.2.2.2.2.1]; exact (hg.2 kcfg hmk).1)
  have h6a_dem : ∀ s ∈ Finset.Icc s₀ (K - 1), avg (fun d => S6a T_dem d s) ≤
      ENNReal.ofReal (decayFactor9 s * (B6a * (c8Const * sqrtR β))) := fun s hs => by
    have hs0' : s₀ ≤ s := (Finset.mem_Icc.mp hs).1
    have hsK : s < K := by have := (Finset.mem_Icc.mp hs).2; omega
    exact slot_demand_le pairs w6a hw6a b hb hGood hMN hXN hβ_pos hmean hsK.le
      (fun _ => true) (fun _ => false) (fun z => bGroup X k b z.1 z.2)
      (fun z V => eligLong X k θ b z.1 z.2 V) hB6a_nn
      (sum_elig_long_prod_le hGood hc6a_pos) (E6a s (T_dem s))
      (fun d z v => ∃ n, E6a s (T_dem s) d z n ∧ maxMatch X k C c b n * (chooseTuple X k C c b n).Be = v)
      (fun d z _ => h6a_bound s hsK (T_dem s) d z)
      (fun d z v _ ⟨n, he, hv⟩ => by
        have hg := hmBe_good d n s v hsK.le he.1 hv he.2.2.2.2.1
        refine ⟨hg.1, fun kcfg hmk => ?_⟩
        rw [← he.2.2.1, ← he.2.2.2.1]
        exact ⟨((hg.2 kcfg hmk).2.2.2 hs0' he.2.1.symm.le he.2.2.2.2.2).1, (hg.2 kcfg hmk).1⟩)
  have h6b_dem : ∀ s ∈ Finset.Icc s₀ (K - 1), avg (fun d => S6b T_dem d s) ≤
      ENNReal.ofReal (decayFactor9 s * (B6b * (c8Const * sqrtR β))) := fun s hs => by
    have hs0' : s₀ ≤ s := (Finset.mem_Icc.mp hs).1
    have hsK : s < K := by have := (Finset.mem_Icc.mp hs).2; omega
    exact slot_demand_le pairs w6b hw6b b hb hGood hMN hXN hβ_pos hmean hsK.le
      (fun l => decide (l.val ≠ s)) (fun _ => true) (fun z => bGroup X k b z.1 z.2)
      (fun z V => eligLong X k θ b z.1 z.2 V) hB6b_nn
      (sum_elig_long_prod_le hGood hc6b_pos) (E6b s (T_dem s))
      (fun d z v => ∃ n, E6b s (T_dem s) d z n ∧
        ZWin X θ (s + 1) (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) *
          (chooseTuple X k C c b n).Be = v)
      (fun d z _ => h6b_bound s hsK (T_dem s) d z)
      (fun d z v _ ⟨n, he, hv⟩ => by
        have hg := h6b_good d n s v hsK he.1 he.2.1 he.2.2.1 hv
        refine ⟨hg.1, fun kcfg hmk => ?_⟩
        rw [← he.2.2.2.1, ← he.2.2.2.2.1]
        exact ⟨(hg.2 kcfg hmk).2.2 hs0' he.2.2.2.2.2, (hg.2 kcfg hmk).1⟩)
  -- Sum over s for (6a) + (6b)
  have hsmall_tot : avg (fun d => sumSlot (Finset.range s₀) (S6a (fun _ => T_all)) d) +
      avg (fun d => sumSlot (Finset.range s₀) (S6b (fun _ => T_all)) d) ≤ ENNReal.ofReal (ε / 8) := by
    rw [havg_sum, havg_sum, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ _s ∈ Finset.range s₀, ENNReal.ofReal (Clong * (c8Const * sqrtR β)) :=
          Finset.sum_le_sum fun s hs => (add_le_add (h6a_small s hs) (h6b_small s hs)).trans (le_of_eq (by
            rw [← ENNReal.ofReal_add (by have := c8Const_pos; have := sqrtR_pos β; positivity)
              (by have := c8Const_pos; have := sqrtR_pos β; positivity)]
            congr 1; dsimp [Clong, B6a, B6b]; ring))
      _ = ENNReal.ofReal ((s₀ : ℝ) * Clong * c8Const * sqrtR β) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (ε / 8) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [sqrtR_sq_eq htβ_pos]
          have hle : tβ ≤ (ε / 8) / ((s₀ : ℝ) * Clong * c8Const + 1) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hden : 0 < (s₀ : ℝ) * Clong * c8Const + 1 := by have := c8Const_pos; positivity
          have := (le_div_iff₀ hden).mp hle
          linarith
  have hfhs_tot : avg (fun d => sumSlot (Finset.Icc s₀ (K - 1)) (S6a T_fhs) d) +
      avg (fun d => sumSlot (Finset.Icc s₀ (K - 1)) (S6b T_fhs) d) ≤ ENNReal.ofReal (ε / 8) := by
    rw [havg_sum, havg_sum, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ s ∈ Finset.Icc s₀ (K - 1),
          ENNReal.ofReal (Clong * Real.exp 1 * Real.exp (-(kappaConst / 8) * (s : ℝ))) :=
          Finset.sum_le_sum fun s hs => (add_le_add (h6a_fhs s hs) (h6b_fhs s hs)).trans (le_of_eq (by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; dsimp [Clong, B6a, B6b]; ring_nf))
      _ = ENNReal.ofReal (Clong * Real.exp 1 *
            ∑ s ∈ Finset.Icc s₀ (K - 1), Real.exp (-(kappaConst / 8) * (s : ℝ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (ε / 8) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsum := sum_exp_neg_Icc_le (c := kappaConst / 8) (by linarith [kappaConst_pos])
            (by linarith [kappaConst_le_one]) s₀ (K - 1)
          have h1 : Clong * Real.exp 1 * ((2 / (kappaConst / 8)) * Real.exp (-(kappaConst / 8) * (s₀ : ℝ))) =
              M_fhs * Real.exp (-((kappaConst / 8) * (s₀ : ℝ))) := by dsimp [M_fhs]; ring_nf
          calc Clong * Real.exp 1 * _
              ≤ Clong * Real.exp 1 * ((2 / (kappaConst / 8)) * Real.exp (-(kappaConst / 8) * (s₀ : ℝ))) :=
                mul_le_mul_of_nonneg_left hsum (by have := c8Const_pos; positivity)
            _ = M_fhs * Real.exp (-((kappaConst / 8) * (s₀ : ℝ))) := h1
            _ ≤ ε / 8 := by
                refine exp_neg_mul_le_of_ge (by have := kappaConst_pos; positivity)
                  (by linarith [kappaConst_pos]) (by linarith) ?_
                have hcl := Nat.le_ceil (M_fhs / ((kappaConst / 8) * (ε / 8)))
                have hle : (⌈M_fhs / ((kappaConst / 8) * (ε / 8))⌉₊ : ℝ) ≤ (s₀ : ℝ) := by
                  exact_mod_cast (show ⌈M_fhs / ((kappaConst / 8) * (ε / 8))⌉₊ ≤ s₀ by omega)
                linarith
  have hdem_tot : avg (fun d => sumSlot (Finset.Icc s₀ (K - 1)) (S6a T_dem) d) +
      avg (fun d => sumSlot (Finset.Icc s₀ (K - 1)) (S6b T_dem) d) ≤ ENNReal.ofReal (ε / 8) := by
    rw [havg_sum, havg_sum, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ s ∈ Finset.Icc s₀ (K - 1),
          ENNReal.ofReal (Clong * c8Const * Ddec2 * ((s : ℝ) ^ 2)⁻¹) :=
          Finset.sum_le_sum fun s hs => (add_le_add (h6a_dem s hs) (h6b_dem s hs)).trans (by
            rw [← ENNReal.ofReal_add (by have := decayFactor9_pos s; have := c8Const_pos; have := sqrtR_pos β; positivity)
              (by have := decayFactor9_pos s; have := c8Const_pos; have := sqrtR_pos β; positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hdec := decayFactor9_le_inv_pow 2 s (by have := (Finset.mem_Icc.mp hs).1; omega)
            have hsum_eq : decayFactor9 s * (B6a * (c8Const * sqrtR β)) +
                decayFactor9 s * (B6b * (c8Const * sqrtR β)) =
                Clong * c8Const * sqrtR β * decayFactor9 s := by dsimp [Clong, B6a, B6b]; ring
            rw [hsum_eq]
            calc Clong * c8Const * sqrtR β * decayFactor9 s
                ≤ Clong * c8Const * 1 * decayFactor9 s :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrtβ_le_1 (by have := c8Const_pos; positivity)) (decayFactor9_pos s).le
              _ = Clong * c8Const * decayFactor9 s := by ring
              _ ≤ Clong * c8Const * (Ddec2 * ((s : ℝ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hdec (by have := c8Const_pos; positivity)
              _ = _ := by ring)
      _ = ENNReal.ofReal (Clong * c8Const * Ddec2 *
            ∑ s ∈ Finset.Icc s₀ (K - 1), ((s : ℝ) ^ 2)⁻¹) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by have := c8Const_pos; positivity),
            ← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (ε / 8) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsum := sum_inv_sq_le_two_div (b := K - 1) hs0_1
          have hs0_pos : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast hs0_1
          have hge : Clong * c8Const * Ddec2 * 2 / (ε / 8) ≤ (s₀ : ℝ) := by
            have hcl := Nat.le_ceil (Clong * c8Const * Ddec2 * 2 / (ε / 8))
            have hle : (⌈Clong * c8Const * Ddec2 * 2 / (ε / 8)⌉₊ : ℝ) ≤ (s₀ : ℝ) := by
              exact_mod_cast (show ⌈Clong * c8Const * Ddec2 * 2 / (ε / 8)⌉₊ ≤ s₀ by omega)
            linarith
          calc Clong * c8Const * Ddec2 * _
              ≤ Clong * c8Const * Ddec2 * (2 / (s₀ : ℝ)) := mul_le_mul_of_nonneg_left hsum (by have := c8Const_pos; positivity)
            _ = Clong * c8Const * Ddec2 * 2 / (s₀ : ℝ) := by ring
            _ ≤ ε / 8 := (div_le_iff₀ hs0_pos).mpr (by linarith [(div_le_iff₀ (by linarith : (0 : ℝ) < ε / 8)).mp hge])
  -- Terminal scale (7) bounds at s = K
  set B7 : ℝ := c7Const k C * (1 + loglogX X) *
    (((1 + ⌊10 * loglogX X⌋₊ : ℕ) : ℝ) ^ k * (4 : ℝ) ^ (k + 1))
  have hB7_nn : 0 ≤ B7 := mul_nonneg hc7_pos (by positivity)
  have hL2_1 : (1 : ℝ) ≤ loglogX X := by linarith [hGood.hK_ge]
  have hB7_le : B7 ≤ c7Const k C * (2 * (11 : ℝ) ^ k * (4 : ℝ) ^ (k + 1)) * (loglogX X) ^ (k + 1) := by
    have hfl : ((1 + ⌊10 * loglogX X⌋₊ : ℕ) : ℝ) ≤ 11 * loglogX X := by
      push_cast; linarith [Nat.floor_le (show 0 ≤ 10 * loglogX X by linarith)]
    have hpow : ((1 + ⌊10 * loglogX X⌋₊ : ℕ) : ℝ) ^ k ≤ (11 : ℝ) ^ k * (loglogX X) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hfl k
    have h1L : 1 + loglogX X ≤ 2 * loglogX X := by linarith
    calc B7 ≤ c7Const k C * (2 * loglogX X) * ((11 : ℝ) ^ k * (loglogX X) ^ k * (4 : ℝ) ^ (k + 1)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1L (c7Const_pos k C).le) (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity) ?_
          have := c7Const_pos k C; positivity
      _ = _ := by rw [pow_succ]; ring
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hL2_pos : 0 < loglogX X := by linarith
  have h7_fhs_le : avg (fun d => S7 (T_fhs K) d) ≤ ENNReal.ofReal (ε / 16) := by
    have hslot := slot_fewHS_le (validTuples X k) w7 hw7 b hGood hMN hXN le_rfl
      (fun _ => true) (fun _ => false) (fun e V => eligShort X k θ b e V) hB7_nn
      (sum_elig_short_scaled_le hGood hc7_pos) (E7 (T_fhs K))
      (fun d e v => ∃ n, E7 (T_fhs K) d e n ∧ maxMatch X k C c b n * (chooseTuple X k C c b n).Be = v)
      (fun d e _ => h7_bound (T_fhs K) d e)
      (fun d e v _ ⟨n, he, hv⟩ => by
        have hg := hmBe_good d n K v le_rfl he.1 hv he.2.2.2.1
        refine ⟨hg.1, fun kcfg hmk => ⟨(hg.2 kcfg hmk).2.2.1 he.2.2.2.2, ?_⟩⟩
        rw [← he.2.2.1]; exact (hg.2 kcfg hmk).2.1)
    refine hslot.trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : Real.exp (-(kappaConst * (K : ℝ) / 8)) ≤
        (Nat.factorial (k + 2) : ℝ) / (cK * loglogX X) ^ (k + 2) := by
      have h1 : cK * loglogX X ≤ kappaConst * (K : ℝ) / 8 := by
        have hKl := hGood.hJ_lower
        calc cK * loglogX X = kappaConst * (loglogX X / (4 * logR)) / 8 := by dsimp [cK]; ring
          _ ≤ kappaConst * (K : ℝ) / 8 := by
            have := kappaConst_pos; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKl this.le) (by norm_num)
      have h2 := Real.pow_div_factorial_le_exp (cK * loglogX X) (by positivity) (k + 2)
      rw [Real.exp_neg]
      have h3 : (cK * loglogX X) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) ≤
          Real.exp (kappaConst * (K : ℝ) / 8) := h2.trans (Real.exp_le_exp.mpr h1)
      calc (Real.exp (kappaConst * (K : ℝ) / 8))⁻¹
          ≤ ((cK * loglogX X) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ))⁻¹ :=
            (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h3
        _ = (Nat.factorial (k + 2) : ℝ) / (cK * loglogX X) ^ (k + 2) := inv_div _ _
    calc B7 * (Real.exp 1 * Real.exp (-(kappaConst * (K : ℝ) / 8)))
        ≤ (c7Const k C * (2 * (11 : ℝ) ^ k * (4 : ℝ) ^ (k + 1)) * (loglogX X) ^ (k + 1)) *
          (Real.exp 1 * ((Nat.factorial (k + 2) : ℝ) / (cK * loglogX X) ^ (k + 2))) :=
          mul_le_mul hB7_le (mul_le_mul_of_nonneg_left hexp (Real.exp_pos 1).le) (by positivity) (by have := c7Const_pos k C; positivity)
      _ = C7f / loglogX X := by
          dsimp [C7f]; rw [mul_pow, pow_succ (loglogX X)]; field_simp; ring
      _ ≤ ε / 16 := (div_le_iff₀ hL2_pos).mpr
          (by linarith [(div_le_iff₀ (by linarith : (0 : ℝ) < ε / 16)).mp ((le_max_left _ _).trans hL2_ge)])
  have h7_dem_le : avg (fun d => S7 (T_dem K) d) ≤ ENNReal.ofReal (ε / 16) := by
    have hslot := slot_demand_le (validTuples X k) w7 hw7 b hb hGood hMN hXN hβ_pos hmean le_rfl
      (fun _ => true) (fun _ => false) (fun e T => b e T)
      (fun e V => eligShort X k θ b e V) hB7_nn
      (sum_elig_short_scaled_le hGood hc7_pos) (E7 (T_dem K))
      (fun d e v => ∃ n, E7 (T_dem K) d e n ∧ maxMatch X k C c b n * (chooseTuple X k C c b n).Be = v)
      (fun d e _ => h7_bound (T_dem K) d e)
      (fun d e v _ ⟨n, he, hv⟩ => by
        have hg := hmBe_good d n K v le_rfl he.1 hv he.2.2.2.1
        refine ⟨hg.1, fun kcfg hmk => ?_⟩
        rw [← he.2.2.1]
        exact ⟨((hg.2 kcfg hmk).2.2.2 hs0_K he.2.1.symm.le he.2.2.2.2).2, (hg.2 kcfg hmk).2.1⟩)
    refine hslot.trans (ENNReal.ofReal_le_ofReal ?_)
    have hdec := decayFactor9_le_inv_pow (k + 2) K hK1
    have hKinv : ((K : ℝ) ^ (k + 2))⁻¹ ≤ (4 * logR) ^ (k + 2) / (loglogX X) ^ (k + 2) := by
      have hKl : loglogX X / (4 * logR) ≤ (K : ℝ) := hGood.hJ_lower
      have hpow : (loglogX X / (4 * logR)) ^ (k + 2) ≤ (K : ℝ) ^ (k + 2) :=
        pow_le_pow_left₀ (by have := logR_pos; positivity) hKl _
      calc ((K : ℝ) ^ (k + 2))⁻¹ ≤ ((loglogX X / (4 * logR)) ^ (k + 2))⁻¹ :=
            (inv_le_inv₀ (pow_pos hK_pos_r _) (by have := logR_pos; positivity)).mpr hpow
        _ = (4 * logR) ^ (k + 2) / (loglogX X) ^ (k + 2) := by rw [div_pow, inv_div]
    calc decayFactor9 K * (B7 * (c8Const * sqrtR β))
        ≤ (DdecK * ((K : ℝ) ^ (k + 2))⁻¹) *
          (c7Const k C * (2 * (11 : ℝ) ^ k * (4 : ℝ) ^ (k + 1)) * (loglogX X) ^ (k + 1) * (c8Const * 1)) := by
          refine mul_le_mul hdec (mul_le_mul hB7_le (mul_le_mul_of_nonneg_left hsqrtβ_le_1 c8Const_pos.le)
            (by have := c8Const_pos; have := sqrtR_pos β; positivity)
            (by have := c7Const_pos k C; positivity))
            (by have := c8Const_pos; have := sqrtR_pos β; positivity) (by have := gammaConst_pos; positivity)
      _ ≤ (DdecK * ((4 * logR) ^ (k + 2) / (loglogX X) ^ (k + 2))) *
          (c7Const k C * (2 * (11 : ℝ) ^ k * (4 : ℝ) ^ (k + 1)) * (loglogX X) ^ (k + 1) * c8Const) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKinv (by have := gammaConst_pos; positivity)) (by have := c7Const_pos k C; have := c8Const_pos; positivity)
      _ = C7d / loglogX X := by
          dsimp [C7d]; rw [pow_succ (loglogX X)]; field_simp
      _ ≤ ε / 16 := (div_le_iff₀ hL2_pos).mpr
          (by linarith [(div_le_iff₀ (by linarith : (0 : ℝ) < ε / 16)).mp ((le_max_right _ _).trans hL2_ge)])
  -- Assemble final average
  calc nuX X (hitsCond2 X k C c b)
      = avg (fun _ => nuX X (hitsCond2 X k C c b)) := by
        dsimp [avg]; rw [ENNReal.tsum_mul_right, tsum_blockPMF_eq_one X K N θ hδ, one_mul]
    _ ≤ avg (fun _ => nuX X (fun n => badW X s₀ θ (n + c))) + avg (fun d => nuX X (Pheavy d)) +
        (avg (fun d => sumSlot (Finset.range s₀) (S6a (fun _ => T_all)) d) +
          avg (fun d => sumSlot (Finset.range s₀) (S6b (fun _ => T_all)) d)) +
        (avg (fun d => sumSlot (Finset.Icc s₀ (K - 1)) (S6a T_fhs) d) +
          avg (fun d => sumSlot (Finset.Icc s₀ (K - 1)) (S6b T_fhs) d)) +
        (avg (fun d => sumSlot (Finset.Icc s₀ (K - 1)) (S6a T_dem) d) +
          avg (fun d => sumSlot (Finset.Icc s₀ (K - 1)) (S6b T_dem) d)) +
        avg (fun d => S7 (T_fhs K) d) + avg (fun d => S7 (T_dem K) d) := by
        refine (tsum_le_tsum fun d => mul_le_mul_right (hdecomp d) _).trans (le_of_eq ?_)
        simp only [← havg_add]; rfl
    _ ≤ ENNReal.ofReal (3 * ε / 32) + ENNReal.ofReal (3 * ε / 16) +
        ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) +
        ENNReal.ofReal (ε / 16) + ENNReal.ofReal (ε / 16) := by
        exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1_badW hPheavy_avg) hsmall_tot) hfhs_tot) hdem_tot) h7_fhs_le) h7_dem_le
    _ ≤ ENNReal.ofReal ε := by
        repeat rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Equation `(3)` holds unconditionally for every integer `k ≥ 0`. -/
theorem mainInd_all (k : ℕ) : MainInd k := by
  induction k with
  | zero => exact mainInd_step trivial
  | succ k' ih => exact mainInd_step ih

end Erdos25SdnbeInduct
