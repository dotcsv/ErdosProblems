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

public import Erdos25Kdyj4.Insert

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 4–6 Assembly: Uniform Reduced Tail Estimate

Combines the low-high domination inequalities (`Sieve.domination_low_high` and
`ArithComp.domination_terminal_J`), the simultaneous good-block MGF bound
(`Blocks.goodBlock_few_prob_le`), the collision-free reference test bound
(`Proposals.reference_test_prob_from_le` and `collision_discard_bound`), the
smooth-part and regularity discards (`ArithComp`), and the sequential insertion
supermartingale (`Insert.badDemand_full_ref_prob_le`) to prove the uniform
reduced tail bound `uniform_reduced_tail_bound` of DotCSV's submission `25/9kdyj4`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace Erdos25Kdyj4

/-! ### 1. Basic `logMass`, prime-set, and exponential-tail helpers -/

lemma logMass_nonneg (X : ℕ) (E : Set ℕ) : 0 ≤ logMass X E := by
  unfold logMass
  exact mul_nonneg (inv_nonneg.mpr (Real.log_natCast_nonneg X))
    (Finset.sum_nonneg fun _ _ => by positivity)

lemma logMass_mono (X : ℕ) {E F : Set ℕ} (h : ∀ n ∈ Finset.Icc 1 X, n ∈ E → n ∈ F) :
    logMass X E ≤ logMass X F := by
  unfold logMass
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => by positivity)
    (inv_nonneg.mpr (Real.log_natCast_nonneg X))
  rcases Finset.mem_filter.mp hn with ⟨hnI, hnE⟩
  exact Finset.mem_filter.mpr ⟨hnI, h n hnI hnE⟩

lemma logMass_subset_union (X : ℕ) {E F₁ F₂ : Set ℕ}
    (h : ∀ n ∈ Finset.Icc 1 X, n ∈ E → n ∈ F₁ ∨ n ∈ F₂) :
    logMass X E ≤ logMass X F₁ + logMass X F₂ := by
  unfold logMass
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.log_natCast_nonneg X))
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
    fun _ _ _ => by positivity).trans (sum_union_le_of_nonneg fun _ => by positivity)
  rcases Finset.mem_filter.mp hn with ⟨hnI, hnE⟩
  rcases h n hnI hnE with h1 | h2
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, h1⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, h2⟩)

lemma logMass_subset_biUnion {ι : Type*} (X : ℕ) (s : Finset ι) (E : Set ℕ) (F : ι → Set ℕ)
    (h : ∀ n ∈ Finset.Icc 1 X, n ∈ E → ∃ i ∈ s, n ∈ F i) :
    logMass X E ≤ ∑ i ∈ s, logMass X (F i) := by
  unfold logMass
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.log_natCast_nonneg X))
  have hsub : (Finset.Icc 1 X).filter (fun n => n ∈ E) ⊆
      s.biUnion (fun i => (Finset.Icc 1 X).filter (fun n => n ∈ F i)) := fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnE⟩
    rcases h n hnI hnE with ⟨i, hi, hnF⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hnI, hnF⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  clear hsub h E
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (sum_union_le_of_nonneg fun _ => by positivity).trans (by linarith)

lemma goodBlockCount_congr_above {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (ch : Fin s → Fin (HParam A k C)) {d₁ d₂ : Finset ℕ}
    (heq : ∀ p : ℕ, yScale X θ D s < (p : ℝ) → (p ∈ d₁ ↔ p ∈ d₂)) :
    goodBlockCount ρ A k C X θ D s ch d₁ = goodBlockCount ρ A k C X θ D s ch d₂ := by
  unfold goodBlockCount
  congr 1; ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨h1, h2, h3, h4, h5, _, _, _⟩ := block_chain hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l)
  exact isGoodBlockAt_congr_above h3 h4 h5 (by linarith) fun p hp => heq p (by linarith)

lemma avg_fin_succ_last {α : Type*} [Fintype α] [Nonempty α] (s : ℕ)
    (f : (Fin (s + 1) → α) → ℝ) :
    ((Fintype.card α : ℝ) ^ (s + 1))⁻¹ * ∑ ch : Fin (s + 1) → α, f ch =
      ((Fintype.card α : ℝ))⁻¹ * ∑ a : α,
        ((Fintype.card α : ℝ) ^ s)⁻¹ *
          ∑ ch' : Fin s → α, f (Fin.snoc ch' a) := by
  have heq : ∑ ch : Fin (s + 1) → α, f ch =
      ∑ a : α, ∑ ch' : Fin s → α, f (Fin.snoc ch' a) := by
    symm
    rw [show (∑ a : α, ∑ ch' : Fin s → α, f (Fin.snoc ch' a)) =
      ∑ x : α × (Fin s → α), f (Fin.snoc x.2 x.1) from
        (Fintype.sum_prod_type (fun x : α × (Fin s → α) => f (Fin.snoc x.2 x.1))).symm]
    exact Fintype.sum_equiv (Fin.snocEquiv (fun _ => α)) _ _ fun ⟨_, _⟩ => rfl
  rw [heq, pow_succ, mul_inv, mul_comm _ (((Fintype.card α : ℝ))⁻¹)]
  rw [mul_assoc, Finset.mul_sum]

/-- Tail decay of `(1 + log(s + 2)) * (exp(-c * s) + exp(-c * √√s))` for `s ≥ 1`. -/
lemma log_add_two_mul_exp_tail_le {c : ℝ} (hc : 0 < c) {s : ℕ} (hs : 1 ≤ s) :
    (1 + Real.log ((s : ℝ) + 2)) *
        (Real.exp (-c * (s : ℝ)) + Real.exp (-c * Real.sqrt (Real.sqrt (s : ℝ)))) ≤
      (6 * (Nat.factorial 12 : ℝ) / c ^ 12) / ((s : ℝ) ^ 2) := by
  have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < (s : ℝ) := by linarith
  set u := Real.sqrt (Real.sqrt (s : ℝ))
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu_le_s : u ≤ (s : ℝ) := by
    have h1 : Real.sqrt (s : ℝ) ≤ (s : ℝ) := by
      nlinarith [Real.sq_sqrt hs0.le, Real.sqrt_nonneg (s : ℝ)]
    have h2 : 0 ≤ Real.sqrt (s : ℝ) := Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt h2, Real.sqrt_nonneg (Real.sqrt (s : ℝ))]
  have hu4 : u ^ 4 = (s : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (s : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (s : ℝ) := Real.sq_sqrt hs0.le
  have hu12 : u ^ 12 = (s : ℝ) ^ 3 := by
    calc u ^ 12 = (u ^ 4) ^ 3 := by ring
      _ = (s : ℝ) ^ 3 := by rw [hu4]
  have hexp_u : Real.exp (-c * u) ≤ (Nat.factorial 12 : ℝ) / (c ^ 12 * (s : ℝ) ^ 3) := by
    have hfact := Real.pow_div_factorial_le_exp (c * u) (mul_nonneg hc.le hu0) 12
    rw [mul_pow, hu12] at hfact
    have hfpos : (0 : ℝ) < (Nat.factorial 12 : ℝ) := by exact_mod_cast Nat.factorial_pos 12
    have hden : 0 < c ^ 12 * (s : ℝ) ^ 3 := by positivity
    rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hden]
    have h1 := (div_le_iff₀ hfpos).mp hfact
    linarith
  have hexp_s : Real.exp (-c * (s : ℝ)) ≤ Real.exp (-c * u) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hlog_le : 1 + Real.log ((s : ℝ) + 2) ≤ 3 * (s : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (s : ℝ) + 2 by linarith)
    linarith
  have hsum_exp : Real.exp (-c * (s : ℝ)) + Real.exp (-c * u) ≤
      2 * ((Nat.factorial 12 : ℝ) / (c ^ 12 * (s : ℝ) ^ 3)) := by linarith
  calc (1 + Real.log ((s : ℝ) + 2)) * (Real.exp (-c * (s : ℝ)) + Real.exp (-c * u))
      ≤ (3 * (s : ℝ)) * (2 * ((Nat.factorial 12 : ℝ) / (c ^ 12 * (s : ℝ) ^ 3))) := by
        refine mul_le_mul hlog_le hsum_exp (by positivity) (by positivity)
    _ = (6 * (Nat.factorial 12 : ℝ) / c ^ 12) / ((s : ℝ) ^ 2) := by
        field_simp [hc.ne', hs0.ne']; ring

lemma sum_inv_sq_Ico_le {s₀ J : ℕ} (hs₀ : 2 ≤ s₀) :
    ∑ s ∈ Finset.Ico s₀ J, ((s : ℝ) ^ 2)⁻¹ ≤ 2 / (s₀ : ℝ) := by
  have hstep : ∀ s : ℕ, 2 ≤ s →
      ((s : ℝ) ^ 2)⁻¹ ≤ ((s - 1 : ℕ) : ℝ)⁻¹ - (s : ℝ)⁻¹ := by
    intro s hs
    have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hs1 : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - 1)
    have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ s)
    rw [hcast] at hs1 ⊢
    rw [inv_sub_inv hs1.ne' hs0.ne', show (s : ℝ) - ((s : ℝ) - 1) = 1 by ring,
      inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hs0) (mul_pos hs1 hs0)]
    nlinarith
  by_cases hJ : J ≤ s₀
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
  push Not at hJ
  have htele : ∑ s ∈ Finset.Ico s₀ J, (((s - 1 : ℕ) : ℝ)⁻¹ - (s : ℝ)⁻¹) =
      ((s₀ - 1 : ℕ) : ℝ)⁻¹ - ((J - 1 : ℕ) : ℝ)⁻¹ := by
    set f : ℕ → ℝ := fun k => (k : ℝ)⁻¹
    have : ∀ m : ℕ, s₀ ≤ m →
        ∑ s ∈ Finset.Ico s₀ (m + 1), (((s - 1 : ℕ) : ℝ)⁻¹ - (s : ℝ)⁻¹) =
          ((s₀ - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹ := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ J)] using this (J - 1) (by omega)
  have hle : ∑ s ∈ Finset.Ico s₀ J, ((s : ℝ) ^ 2)⁻¹ ≤ ((s₀ - 1 : ℕ) : ℝ)⁻¹ := by
    calc _ ≤ ∑ s ∈ Finset.Ico s₀ J, (((s - 1 : ℕ) : ℝ)⁻¹ - (s : ℝ)⁻¹) :=
          Finset.sum_le_sum fun s hs => hstep s (hs₀.trans (Finset.mem_Ico.mp hs).1)
      _ = ((s₀ - 1 : ℕ) : ℝ)⁻¹ - ((J - 1 : ℕ) : ℝ)⁻¹ := htele
      _ ≤ ((s₀ - 1 : ℕ) : ℝ)⁻¹ := by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (J - 1))]
  refine hle.trans ?_
  have hs0 : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast (by omega : 0 < s₀)
  have hs1 : (0 : ℝ) < ((s₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s₀ - 1)
  have hcast : ((s₀ - 1 : ℕ) : ℝ) + 1 = (s₀ : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ s₀)
  have hs2 : (2 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀
  rw [inv_eq_one_div, div_le_div_iff₀ hs1 hs0]
  linarith

/-! ### 2. `testMatches` at markers and `BadDemandEvent` deduction -/

lemma reduced_le_dvd_F {Y F q : ℕ} (hred : IsReducedModulus Y F q) (hqY : q ≤ Y) : q ∣ F := by
  have hfac := isReduced_factor_eq hred
  have hemp : highPrimes q (Y : ℝ) = ∅ := by
    ext p; simp only [highPrimes, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hpf
    have hle : (p : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (Nat.le_of_mem_primeFactors hpf).trans hqY
    linarith
  rw [hemp, Finset.prod_empty, mul_one] at hfac
  rw [hfac]; exact isReduced_lowPart_dvd hred

lemma mod_F_not_mem_fullCong {Q : Finset ℕ} {a : ℕ → ℤ} {Y F n : ℕ}
    (_hF : 1 ≤ F) (hQ : ∀ q ∈ Q, IsReducedModulus Y F q)
    (hn : n ∉ fullCong (Q.filter (fun q => q ≤ Y)) a) :
    n % F ∉ fullCong (Q.filter (fun q => q ≤ Y)) a := by
  have hper : IsPeriodic F (fullCong (Q.filter (fun q => q ≤ Y)) a) :=
    isPeriodic_fullCong fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqQ, hqY⟩
      exact reduced_le_dvd_F (hQ q hqQ) hqY
  exact fun h => hn ((hper n (n % F) (Nat.mod_mod n F).symm).mpr h)

lemma nat_mod_eq_int_mod_toNat {n p : ℕ} {b : ℤ} (_hp : 1 ≤ p)
    (h : (n : ℤ) ≡ b [ZMOD (p : ℤ)]) : n % p = (b % (p : ℤ)).toNat := by
  have h1 : ((n : ℤ) % (p : ℤ)).toNat = (b % (p : ℤ)).toNat := congrArg Int.toNat h
  rw [← h1, show (n : ℤ) % (p : ℤ) = ((n % p : ℕ) : ℤ) from (Int.natCast_emod n p).symm,
    Int.toNat_natCast]

lemma emitHigh_highPrimes_eq_realized {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Set ℕ} {a : ℕ → ℤ}
    (hreal : Realizes ρ Q a) {Y F q p : ℕ} {w : ℝ}
    (hqQ : q ∈ Q) (hred : IsReducedModulus Y F q) (hYw : (Y : ℝ) ≤ w)
    (hp : p ∈ q.primeFactors) (hpw : w < (p : ℝ)) :
    emitHigh ρ (highPrimes q w) p = some ((a q % (p : ℤ)).toNat) := by
  have hpm : p ∈ highPrimes q w := Finset.mem_filter.mpr ⟨hp, hpw⟩
  have hpY : Y < p := by exact_mod_cast (lt_of_le_of_lt hYw hpw)
  have hfilt : (highPrimes q w).filter (fun r => p < r) = q.primeFactors.filter (fun r => p < r) := by
    ext r; simp only [highPrimes, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hr, _⟩, hpr⟩; exact ⟨hr, hpr⟩
    · rintro ⟨hr, hpr⟩; exact ⟨⟨hr, lt_trans hpw (by exact_mod_cast hpr)⟩, hpr⟩
  simp only [emitHigh, hpm, ↓reduceIte, hfilt, realizes_high_prime hreal hqQ hred hp hpY]

lemma marker_test_matches {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Finset ℕ} {a : ℕ → ℤ}
    (hreal : Realizes ρ (Q : Set ℕ) a) {Y F q n : ℕ} {w : ℝ}
    (_hY : 2 ≤ Y) (hF : 1 ≤ F) (hYw : (Y : ℝ) ≤ w)
    (hQred : ∀ r ∈ Q, IsReducedModulus Y F r)
    (hqQ : q ∈ Q) (hn : (n : ℤ) ≡ a q [ZMOD (q : ℤ)])
    (hnot : n ∉ fullCong (Q.filter (fun r => r ≤ Y)) a) (extra : ℕ → Option ℕ) :
    testMatches Q a Y (n % F)
      (fillPat (emitHigh ρ (highPrimes q w)) (fillPat (obsPat ρ (primesIoc (Y : ℝ) w) n) extra)) := by
  have hred := hQred q hqQ
  refine ⟨mod_F_not_mem_fullCong hF hQred hnot, q, hqQ, ?_, fun p hp hpY => ?_⟩
  · have hmodF : ((n % F : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD (lowPart q (Y : ℝ) : ℤ)] := by
      have h1 : n % F ≡ n [MOD F] := Nat.mod_modEq n F
      exact_mod_cast h1.of_dvd (isReduced_lowPart_dvd hred)
    have hlow_dvd : lowPart q (Y : ℝ) ∣ q := ⟨highPrimes q (Y : ℝ) |>.prod id, isReduced_factor_eq hred⟩
    exact hmodF.trans (hn.of_dvd (by exact_mod_cast hlow_dvd))
  · by_cases hpw : w < (p : ℝ)
    · simp only [fillPat, emitHigh_highPrimes_eq_realized hreal (Finset.mem_coe.mpr hqQ) hred hYw hp hpw]
    · push Not at hpw
      have hne : p ∉ highPrimes q w := by simp [highPrimes, not_lt.mpr hpw]
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpS : p ∈ primesIoc (Y : ℝ) w :=
        (mem_primesIoc (by positivity) (by linarith)).mpr ⟨hpp, by exact_mod_cast hpY, hpw⟩
      have hmodp : (n : ℤ) ≡ a q [ZMOD (p : ℤ)] :=
        hn.of_dvd (by exact_mod_cast Nat.dvd_of_mem_primeFactors hp)
      have hdig := realizes_high_prime hreal (Finset.mem_coe.mpr hqQ) hred hp hpY
      have hnp : n % p = (a q % (p : ℤ)).toNat := nat_mod_eq_int_mod_toNat hpp.one_le hmodp
      have hpal_mem : n % p ∈ palette ρ p 1 := by
        rw [hnp, hdig]
        exact emittedDigit_mem_palette hpp.one_le
          (isDecPPWord_toPPWord (isDecPrimeWord_primeWord fun r hr =>
            Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1))
          fun pe hpe => by
            rcases List.mem_map.mp hpe with ⟨r, hr, rfl⟩
            exact (Finset.mem_filter.mp (mem_primeWord.mp hr)).2
      simp only [fillPat, emitHigh, hne, ↓reduceIte, obsPat, hpS, hpal_mem, and_self]; exact congrArg some hnp

private lemma foldFill_eq_some_exists : ∀ (t : ℕ) (g : Fin t → (ℕ → Option ℕ)) {p v : ℕ},
    foldFill g p = some v → ∃ r : Fin t, g r p = some v
  | 0, _, _, _, h => by simp [foldFill, emptyPat] at h
  | t + 1, g, p, v, h => by
    unfold foldFill at h; dsimp only [fillPat] at h
    cases h1 : foldFill (fun r : Fin t => g r.castSucc) p with
    | some u =>
      rw [h1] at h; cases h
      obtain ⟨r, hr⟩ := foldFill_eq_some_exists t (fun r => g r.castSucc) h1
      exact ⟨r.castSucc, hr⟩
    | none =>
      rw [h1] at h; exact ⟨Fin.last t, h⟩

private lemma foldFillFrom_eq_some_exists {J start : ℕ} {I : Fin J → Finset ℕ}
    {props : Fin J → (ℕ → Option ℕ)} (hmem : ∀ r : Fin J, ∀ p ∉ I r, props r p = none)
    {p v : ℕ} (h : foldFillFrom start props p = some v) :
    ∃ m : Fin J, start ≤ m.val ∧ p ∈ I m ∧ props m p = some v := by
  obtain ⟨r, hr⟩ := foldFill_eq_some_exists _ _ h
  refine ⟨⟨start + r.val, by omega⟩, by dsimp; omega, ?_, hr⟩
  by_contra hp
  rw [hmem ⟨start + r.val, by omega⟩ p hp] at hr
  simp at hr

/-- Window-`r` test pattern used in the deterministic selection step. -/
noncomputable def winTestPat (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X Y : ℕ) (θ : ℝ)
    (D J : ℕ) (ch : Fin J → Fin (HParam A k C)) (props : Fin J → (ℕ → Option ℕ))
    (q n : ℕ) (r : Fin J) : ℕ → Option ℕ :=
  fillPat (emitHigh ρ (highPrimes q (blockCut ρ A k C X θ D r.val (ch r))))
    (fillPat (obsPat ρ (primesIoc (Y : ℝ) (zPt X θ D r.val)) n) (foldFillFrom (r.val + 1) props))

/-- Core deterministic implication: if `(s, start, w_s, z_s)` matches, no regular window `r < s`
matches, `¬ HasCollision`, and `n` has `≥ κ s / (4 D)` good regular windows `< s`, then
`BadDemandEvent` holds at `(insState d, insBit d)`. -/
lemma badDemand_of_minimal_selection {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Finset ℕ} {a : ℕ → ℤ}
    (hreal : Realizes ρ (Q : Set ℕ) a) {A : ℝ} {k C Y F X D s start J q n : ℕ} {θ w_s z_s : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hsst : s ≤ start) (hstJ : start ≤ J)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D J) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D J)
    (_hYyJ : (Y : ℝ) ≤ yScale X θ D J)
    (hYw : (Y : ℝ) ≤ w_s) (hz_le_w : z_s ≤ w_s) (hw_le_ys : w_s ≤ yScale X θ D s)
    (hqQ : q ∈ Q) (hred : IsReducedModulus Y F q) (hqX : q ≤ X)
    (hn : (n : ℤ) ≡ a q [ZMOD (q : ℤ)])
    (ch : Fin J → Fin (HParam A k C))
    (hstart_le_w : ∀ m : Fin J, start ≤ m.val → ∀ p ∈ insInt ρ A k C X θ D m.val (ch m), (p : ℝ) ≤ w_s)
    {props : Fin J → (ℕ → Option ℕ)}
    (hprops : props ∈ propSpace ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r)))
    (hnocoll : ¬ HasCollision ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r)) props n)
    (hmatch : testMatches Q a Y (n % F)
      (fillPat (emitHigh ρ (highPrimes q w_s))
        (fillPat (obsPat ρ (primesIoc (Y : ℝ) z_s) n) (foldFillFrom start props))))
    (hmin : ∀ r : Fin s,
      IsRegularWindow ρ Y F X θ D r.val n
        (highPrimes q (blockCut ρ A k C X θ D r.val (ch ⟨r.val, by omega⟩))) →
      ¬ testMatches Q a Y (n % F)
        (winTestPat ρ A k C X Y θ D J ch props q n ⟨r.val, by omega⟩))
    (hcnt : kappaParam A k C * (s : ℝ) / (4 * (D : ℝ)) ≤
      ((Finset.univ.filter (fun r : Fin s =>
        IsGoodBlockAt ρ A k C X θ D r.val (ch ⟨r.val, by omega⟩) (highPrimes q (yScale X θ D s)) ∧
        IsRegularWindow ρ Y F X θ D r.val n
          (highPrimes q (blockCut ρ A k C X θ D r.val (ch ⟨r.val, by omega⟩))))).card : ℝ)) :
    let chs : Fin s → Fin (HParam A k C) := fun l => ch ⟨l.val, by omega⟩
    let props_s : Fin s → (ℕ → Option ℕ) := fun l => props ⟨l.val, by omega⟩
    let d := highPrimes q w_s
    BadDemandEvent ρ Q a Y A k C X θ D s chs
      (insState ρ A k C X θ D s chs props_s d) (n % F)
      (fillPat (obsPat ρ (primesIoc (Y : ℝ) z_s) n) (foldFillFrom start props))
      (insBit ρ A k C X θ D s chs props_s d) := by
  intro chs props_s d
  set IJ : Fin J → Finset ℕ := fun r => insInt ρ A k C X θ D r.val (ch r)
  set I : Fin s → Finset ℕ := fun l => insInt ρ A k C X θ D l.val (chs l)
  set DFin := insState ρ A k C X θ D s chs props_s d
  set b := insBit ρ A k C X θ D s chs props_s d
  set σ_supp := fillPat (obsPat ρ (primesIoc (Y : ℝ) z_s) n) (foldFillFrom start props)
  have hysJ : yScale X θ D J ≤ yScale X θ D s := yScale_antitone hX hθ hD (by omega)
  have hys2 : 2 ≤ yScale X θ D s := hy2.trans hysJ
  have hysH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s := hyH.trans hysJ
  have hw0 : 0 ≤ w_s := le_trans (by positivity) hYw
  have hysX : yScale X θ D s ≤ (X : ℝ) :=
    (yScale_antitone hX hθ hD (Nat.zero_le s)).trans (yScale_zero_le_X hX hθ1 D)
  have hd_sub : d ⊆ primesIoc w_s (X : ℝ) := highPrimes_subset_primesIoc hw0 hqX
  obtain ⟨hDF_sub, hd_orig, hb_supp, hec_d⟩ :=
    insState_eraseCompatible hpal hC hD hX hθ hθ1 hys2 hysH hw0 hw_le_ys
      (ch := chs) (props := props_s) hd_sub
  obtain ⟨hd_sub_DF, _, hdiff_DF, hinv_DF, _, _, _⟩ :=
    insStateAux_invariants hpal hC hD hX hθ hθ1 hys2 hysH hw0 hw_le_ys
      (ch := chs) (props := props_s) hd_sub s le_rfl
  have hpmem_J : ∀ r : Fin J, ∀ p ∉ IJ r, props r p = none := fun r =>
    (mem_patSet.mp (Fintype.mem_piFinset.mp hprops r)).2
  have hprops_s : props_s ∈ propSpace ρ I := Fintype.mem_piFinset.mpr fun l =>
    Fintype.mem_piFinset.mp hprops ⟨l.val, by omega⟩
  have hacc_all : ∀ l : Fin s, propAccepts ρ A k C X θ D s chs DFin b l (props_s l) := by
    have hiff := insState_eq_iff hpal hC hD hX hθ hθ1 hys2 hysH hw0 hw_le_ys hDF_sub hb_supp hprops_s
    exact hiff.mp ⟨by rw [← hd_orig], by rw [← hd_orig]⟩
  have hIJ_disj := insInt_pairwise_disjoint hpal hC hD hX hθ hθ1 hy2 hyH ch
  have hsupp_none_above : ∀ p : ℕ, w_s < (p : ℝ) → σ_supp p = none := by
    intro p hpw
    dsimp only [σ_supp, fillPat]
    have h1 : obsPat ρ (primesIoc (Y : ℝ) z_s) n p = none := by
      simp only [obsPat]; split_ifs with h
      · exfalso
        by_cases hz : 0 ≤ z_s
        · have := (mem_primesIoc (by positivity) hz).mp h.1; linarith
        · have hp0 : p ∈ (Finset.Ioc ⌊(Y : ℝ)⌋₊ ⌊z_s⌋₊).filter Nat.Prime := h.1
          have hfl : ⌊z_s⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
          simp [hfl] at hp0
      · rfl
    have h2 : foldFillFrom start props p = none :=
      foldFillFrom_apply_not_mem hpmem_J fun m hm hpm =>
        absurd (hstart_le_w m hm p hpm) (not_le.mpr hpw)
    rw [h1, h2]
  have hle_Pr : ∀ r : Fin s,
      lePat (fillPat (emitHigh ρ d) σ_supp)
        (fillPat (erasePat (erasedBefore I r.val b) (emitHigh ρ DFin)) σ_supp) := by
    intro r
    have hsub_er : erasedBefore I r.val b ⊆ erasedBefore I s b :=
      Finset.biUnion_subset_biUnion_of_subset_left I fun m hm => by
        rcases Finset.mem_filter.mp hm with ⟨hu, hmr, hbm⟩
        exact Finset.mem_filter.mpr ⟨hu, hmr.trans r.isLt, hbm⟩
    have hle_hi : lePat (emitHigh ρ d) (erasePat (erasedBefore I r.val b) (emitHigh ρ DFin)) := by
      rw [← emitHigh_orig_eq_eraseBefore hpal hC hD hX hθ hθ1 hys2 hysH hw0 hw_le_ys
        (ch := chs) (props := props_s) hd_sub]
      exact lePat_erasePat_subset hsub_er _
    intro p v hpv
    dsimp only [fillPat] at hpv ⊢
    cases hdp : emitHigh ρ d p with
    | some u =>
      rw [hdp] at hpv; rw [hle_hi p u hdp]; exact hpv
    | none =>
      rw [hdp] at hpv
      cases her : erasePat (erasedBefore I r.val b) (emitHigh ρ DFin) p with
      | none => exact hpv
      | some u =>
        exfalso
        have hpDF : p ∈ DFin := by
          dsimp [erasePat, emitHigh] at her; split_ifs at her; assumption
        have hpw : w_s < (p : ℝ) := ((mem_primesIoc hw0 (by positivity)).mp (hDF_sub hpDF)).2.1
        rw [hsupp_none_above p hpw] at hpv; simp at hpv
  constructor
  · -- Part 1: `DemAt ... r → b r = false`
    intro r hdem
    by_contra hbr_ne
    have hbr : b r = true := Bool.eq_true_of_not_eq_false hbr_ne
    have hinv_r := hinv_DF r r.isLt
    dsimp only [b, d, I, chs, props_s] at hbr ⊢
    rw [ite_eq_left hbr] at hinv_r
    have hd_disj : d ∩ I r = ∅ := hinv_r.1
    have hbase_le : lePat (fillPat (emitHigh ρ d) σ_supp)
        (erasePat (I r) (fillPat (erasePat (erasedBefore I r.val b) (emitHigh ρ DFin)) σ_supp)) := by
      intro p v hpv
      have hp_not : p ∉ I r := by
        intro hpI
        have hbr_bounds := insInt_mem_bounds hpal hC hD hX hθ hθ1 hys2 hysH r.isLt (chs r) hpI
        have hp_not_d : p ∉ d := fun hpd => by
          have : p ∈ d ∩ I r := Finset.mem_inter.mpr ⟨hpd, hpI⟩
          rw [hd_disj] at this; exact Finset.notMem_empty p this
        have hpw : w_s < (p : ℝ) := lt_of_le_of_lt hw_le_ys hbr_bounds.2.2.2.2.2.1
        dsimp only [fillPat] at hpv
        rw [show emitHigh ρ d p = none by simp [emitHigh, hp_not_d], hsupp_none_above p hpw] at hpv
        simp at hpv
      dsimp only [erasePat]; rw [ite_eq_right hp_not]
      exact hle_Pr r p v hpv
    exact hdem.2.2 (testMatches_mono hbase_le hmatch)
  · -- Part 2: every good regular window `r < s` satisfies `DemAt ... r`
    refine hcnt.trans (Nat.cast_le.mpr (Finset.card_le_card fun r hr => ?_))
    rcases Finset.mem_filter.mp hr with ⟨_, hgood_s, hreg⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, testMatches_mono (hle_Pr r) hmatch, ?_⟩
    · have hbc := block_chain hpal hC hD hX hθ hθ1 hys2 hysH r.isLt (chs r)
      have hgood_d : IsGoodBlockAt ρ A k C X θ D r.val (chs r) d :=
        (isGoodBlockAt_congr_above hbc.2.2.1 hbc.2.2.2.1 hbc.2.2.2.2.1 (by linarith) fun p hp => by
          simp only [d, highPrimes, Finset.mem_filter]
          exact and_congr_right fun _ => ⟨fun _ => by linarith, fun _ => by linarith⟩).mp hgood_s
      exact (isGoodBlockAt_imp_eligAt hpal hC hD hX hθ hθ1 hys2 hysH hw0 hw_le_ys hd_sub hgood_d).2
    · intro hmatch_er
      apply hmin r hreg
      obtain ⟨hec_Dr, her_eq⟩ := eraseBefore_eraseCompatible hpal hC hD hX hθ hθ1 hys2 hysH
        hw0 hw_le_ys hDF_sub hb_supp r.val
      set Dr := DFin \ erasedBefore I r.val b
      have hbc := block_chain hpal hC hD hX hθ hθ1 hys2 hysH r.isLt (chs r)
      refine testMatches_mono (fun p v hpv => ?_) hmatch_er
      by_cases hpI : p ∈ I r
      · have hpI' : p ∈ insInt ρ A k C X θ D r.val (chs r) := hpI
        simp [erasePat, hpI'] at hpv
      have hpI' : p ∉ insInt ρ A k C X θ D r.val (chs r) := hpI
      simp only [erasePat, hpI', ↓reduceIte] at hpv
      rw [show erasePat (erasedBefore I r.val b) (emitHigh ρ DFin) = emitHigh ρ Dr from her_eq] at hpv
      dsimp only [fillPat, winTestPat] at hpv ⊢
      set wr := blockCut ρ A k C X θ D r.val (ch ⟨r.val, by omega⟩)
      set zr := zPt X θ D r.val
      have hwr_eq : wr = blockCut ρ A k C X θ D r.val (chs r) := rfl
      cases hDrp : emitHigh ρ Dr p with
      | some u =>
        rw [hDrp] at hpv
        have huv : u = v := Option.some.inj hpv
        subst huv
        have hpDr : p ∈ Dr := by
          dsimp [emitHigh] at hDrp; split_ifs at hDrp with h; exact h
        have hpDF : p ∈ DFin := (Finset.mem_sdiff.mp hpDr).1
        have hp_not_er : p ∉ erasedBefore I r.val b := (Finset.mem_sdiff.mp hpDr).2
        have hpp := prime_of_mem_primesIoc (hDF_sub hpDF)
        have hDr_eq_DF : emitHigh ρ Dr p = emitHigh ρ DFin p :=
          eraseCompatible_emitHigh_eq hpal hC hD hX hθ hθ1 hys2 hysH hec_Dr hpDr
        by_cases hpwr : wr < (p : ℝ)
        · have hagree_ge : ∀ x : ℕ, p ≤ x → (x ∈ Dr ↔ x ∈ highPrimes q wr) := by
            intro x hpx
            have hxwr : wr < (x : ℝ) := lt_of_lt_of_le hpwr (by exact_mod_cast hpx)
            have hx_not_I : ∀ m : Fin s, r.val ≤ m.val → x ∉ I m := fun m hm hxI => by
              have hbm := insInt_mem_bounds hpal hC hD hX hθ hθ1 hys2 hysH m.isLt (chs m) hxI
              rcases eq_or_lt_of_le hm with hrm | hlt
              · have : m = r := Fin.ext hrm.symm; subst this; linarith
              · have := yScale_antitone hX hθ hD (show r.val + 1 ≤ m.val by omega); linarith
            constructor
            · intro hxDr
              have hxDF : x ∈ DFin := (Finset.mem_sdiff.mp hxDr).1
              have hxd : x ∈ d := by
                by_contra hnd
                rcases hdiff_DF x hxDF hnd with ⟨m, _, hbm, hxm⟩
                by_cases hmr : m.val < r.val
                · exact (Finset.mem_sdiff.mp hxDr).2 (Finset.mem_biUnion.mpr
                    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmr, hbm⟩, hxm⟩)
                · exact hx_not_I m (by omega) hxm
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxd).1, hxwr⟩
            · intro hxhi
              have hxd : x ∈ d := Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hxhi).1, by linarith⟩
              refine Finset.mem_sdiff.mpr ⟨hd_sub_DF hxd, fun hxer => ?_⟩
              rcases Finset.mem_biUnion.mp hxer with ⟨m, hm, hxm⟩
              have hbm := (Finset.mem_filter.mp hm).2.2
              have hinv_m := hinv_DF m m.isLt
              rw [ite_eq_left hbm] at hinv_m
              have : x ∈ d ∩ I m := Finset.mem_inter.mpr ⟨hxd, hxm⟩
              rw [hinv_m.1] at this; exact Finset.notMem_empty x this
          rw [← emitHigh_eq_of_agree_ge hagree_ge, hDrp]
        · push Not at hpwr
          have hpzr : (p : ℝ) ≤ zr := by
            by_contra hgt; push Not at hgt
            exact hpI ((mem_primesIoc (by linarith) (by linarith)).mpr ⟨hpp, hgt, hpwr⟩)
          have hhi_none : emitHigh ρ (highPrimes q wr) p = none := by
            simp [emitHigh, highPrimes, not_lt.mpr hpwr]
          rw [hhi_none]
          have hp_gt_Y : (Y : ℝ) < (p : ℝ) :=
            lt_of_le_of_lt hYw ((mem_primesIoc hw0 (by positivity)).mp (hDF_sub hpDF)).2.1
          by_cases hpd : p ∈ d
          · have hd_eq_DF : emitHigh ρ d p = emitHigh ρ DFin p :=
              eraseCompatible_emitHigh_eq hpal hC hD hX hθ hθ1 hys2 hysH hec_d hpd
            have hdp_eq : emitHigh ρ d p = some u := by rw [hd_eq_DF, ← hDr_eq_DF, hDrp]
            have hrm := ruleMatches_highPrimes hreal (Finset.mem_coe.mpr hqQ) hred hYw hn p hpd
            have hu_eq : n % p = u := by
              simp only [emitHigh, hpd, ↓reduceIte, Option.some.injEq] at hdp_eq
              rw [hrm, hdp_eq]
            have hpal_mem : n % p ∈ palette ρ p 1 := by
              rw [hrm]
              exact emittedDigit_mem_palette hpp.one_le
                (isDecPPWord_toPPWord (isDecPrimeWord_primeWord fun x hx =>
                  prime_of_mem_primesIoc (hd_sub (Finset.mem_filter.mp hx).1)))
                fun pe hpe => by
                  rcases List.mem_map.mp hpe with ⟨x, hx, rfl⟩
                  exact (Finset.mem_filter.mp (mem_primeWord.mp hx)).2
            have hpS : p ∈ primesIoc (Y : ℝ) zr :=
              (mem_primesIoc (by positivity) (by linarith)).mpr ⟨hpp, hp_gt_Y, hpzr⟩
            rw [show obsPat ρ (primesIoc (Y : ℝ) zr) n p = some u by
              simp only [obsPat, hpS, hpal_mem, and_self, ↓reduceIte]; exact congrArg some hu_eq]
          · rcases hdiff_DF p hpDF hpd with ⟨m, _, hbm, hpm⟩
            have hmr_ge : r.val ≤ m.val := by
              by_contra hlt; push Not at hlt
              exact hp_not_er (Finset.mem_biUnion.mpr
                ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hbm⟩, hpm⟩)
            have hmr_ne : m ≠ r := fun h => hpI (h ▸ hpm)
            have hmr_gt : r.val + 1 ≤ m.val := by
              have : m.val ≠ r.val := fun h => hmr_ne (Fin.ext h); omega
            have helm : eligAt ρ A k C X θ D s chs DFin m = true := by
              by_contra hne
              have := hb_supp m (Bool.eq_false_iff.mpr hne)
              rw [hbm] at this; exact Bool.noConfusion this
            have haccm : props_s m = restrictPat (I m) (emitHigh ρ DFin) := by
              have h := hacc_all m
              simp only [propAccepts, helm, ↓reduceIte] at h
              change if b m = true then _ else True at h
              split_ifs at h with hb'
              · exact h
              · exact absurd hbm hb'
            have hpm_val : props_s m p = some u := by
              rw [haccm, restrictPat, ite_eq_left hpm, ← hDr_eq_DF, hDrp]
            have hnot_pal : n % p ∉ palette ρ p 1 := fun hpal_mem =>
              hnocoll ⟨⟨m.val, by omega⟩, p, hpm, by simp [props_s] at hpm_val; rw [hpm_val]; rfl, hpal_mem⟩
            have hobs_none : obsPat ρ (primesIoc (Y : ℝ) zr) n p = none := by
              simp [obsPat, hnot_pal]
            rw [hobs_none, foldFillFrom_apply_mem hIJ_disj hpmem_J (l := ⟨m.val, by omega⟩) hmr_gt hpm]
            exact hpm_val
      | none =>
        rw [hDrp] at hpv
        dsimp only [σ_supp, fillPat] at hpv
        have hhi_none : emitHigh ρ (highPrimes q wr) p = none := by
          by_cases hgt : wr < (p : ℝ)
          · exfalso; have := hsupp_none_above p (by linarith)
            dsimp only [σ_supp, fillPat] at this; rw [this] at hpv; simp at hpv
          · simp [emitHigh, highPrimes, hgt]
        rw [hhi_none]
        cases hobs_s : obsPat ρ (primesIoc (Y : ℝ) z_s) n p with
        | some u =>
          rw [hobs_s] at hpv
          have huv : u = v := Option.some.inj hpv
          subst huv
          have hcond : p ∈ primesIoc (Y : ℝ) z_s ∧ n % p ∈ palette ρ p 1 := by
            dsimp [obsPat] at hobs_s; split_ifs at hobs_s with h; exact h
          have hu_eq : n % p = u := by
            simp only [obsPat, hcond, and_self, ↓reduceIte, Option.some.injEq] at hobs_s; exact hobs_s
          have hpS : p ∈ primesIoc (Y : ℝ) zr :=
            primesIoc_subset le_rfl (by linarith) hcond.1
          rw [show obsPat ρ (primesIoc (Y : ℝ) zr) n p = some u by
            simp only [obsPat, hpS, hcond.2, and_self, ↓reduceIte]; exact congrArg some hu_eq]
        | none =>
          rw [hobs_s] at hpv
          rcases foldFillFrom_eq_some_exists hpmem_J hpv with ⟨m, hm_ge, hpm, hpm_val⟩
          have hbm := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH m.isLt (ch m) hpm
          have hnot_pal : n % p ∉ palette ρ p 1 := fun hpal_mem =>
            hnocoll ⟨m, p, hpm, by rw [hpm_val]; rfl, hpal_mem⟩
          rw [show obsPat ρ (primesIoc (Y : ℝ) zr) n p = none by simp [obsPat, hnot_pal]]
          exact foldFillFrom_apply_mem hIJ_disj hpmem_J (l := m) (by omega) hpm |>.trans hpm_val

/-! ### 3. Event-level domination wrappers -/

private lemma logMass_eq_zero_of_not {X : ℕ} {E : Set ℕ} (h : ∀ n, n ∉ E) : logMass X E = 0 := by
  unfold logMass
  rw [Finset.sum_eq_zero (fun n hn => absurd (by simpa using hn : (1 ≤ n ∧ n ≤ X) ∧ n ∈ E).2 (h n)), mul_zero]

private lemma logMass_subset_five (X : ℕ) (E F₁ F₂ F₃ F₄ F₅ : Set ℕ)
    (h : ∀ n ∈ Finset.Icc 1 X, n ∈ E → n ∈ F₁ ∨ n ∈ F₂ ∨ n ∈ F₃ ∨ n ∈ F₄ ∨ n ∈ F₅) :
    logMass X E ≤ logMass X F₁ + logMass X F₂ + logMass X F₃ + logMass X F₄ + logMass X F₅ := by
  have h1 := logMass_subset_union X (E := E) (F₁ := F₁) (F₂ := F₂ ∪ F₃ ∪ F₄ ∪ F₅) fun n hnI hnE => by
    rcases h n hnI hnE with a | a | a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl (Or.inl (Or.inl a)))
    · exact Or.inr (Or.inl (Or.inl (Or.inr a)))
    · exact Or.inr (Or.inl (Or.inr a))
    · exact Or.inr (Or.inr a)
  have h2 := logMass_subset_union X (E := F₂ ∪ F₃ ∪ F₄ ∪ F₅) (F₁ := F₂ ∪ F₃ ∪ F₄) (F₂ := F₅) fun _ _ x => x
  have h3 := logMass_subset_union X (E := F₂ ∪ F₃ ∪ F₄) (F₁ := F₂ ∪ F₃) (F₂ := F₄) fun _ _ x => x
  have h4 := logMass_subset_union X (E := F₂ ∪ F₃) (F₁ := F₂) (F₂ := F₃) fun _ _ x => x
  linarith

lemma sum_inv_range_eq_one {F : ℕ} (hF : 1 ≤ F) :
    ∑ _r₀ ∈ Finset.range F, (F : ℝ)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast (by omega : F ≠ 0))]

lemma domination_event_low_high {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A)
    {Y F X : ℕ} (hY : 2 ≤ Y) (hF : 1 ≤ F) (hF_pr : ∀ p ∈ F.primeFactors, p ≤ Y) (hYX : Y ≤ X)
    {z w Mexp : ℝ} (hYz : (Y : ℝ) ≤ z) (hzw : z ≤ w) (hwX : w ≤ (X : ℝ)) (hM : 0 ≤ Mexp)
    (P : ℕ → Finset ℕ → (ℕ → Option ℕ) → Prop) :
    let S_hi := primesIoc w (X : ℝ)
    let S_lo := primesIoc (Y : ℝ) z
    logMass X {n : ℕ | ∃ d ∈ S_hi.powerset,
      ruleMatches ρ d n ∧
      z ^ B1 A ≤ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ∧
      (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ w ^ Mexp ∧
      ((F * obsProd ρ Y z n : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) ∧
      P (n % F) d (obsPat ρ S_lo n)} ≤
    (27 * cMert) * (1 + Mexp) *
      ∑ r₀ ∈ Finset.range F, ∑ d ∈ S_hi.powerset, ∑ σ ∈ patSet ρ S_lo,
        (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ * (if P r₀ d σ then 1 else 0) := by
  intro S_hi S_lo
  have hcov : logMass X {n : ℕ | ∃ d ∈ S_hi.powerset,
      ruleMatches ρ d n ∧
      z ^ B1 A ≤ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ∧
      (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ w ^ Mexp ∧
      ((F * obsProd ρ Y z n : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) ∧
      P (n % F) d (obsPat ρ S_lo n)} ≤
    ∑ r₀ ∈ Finset.range F, ∑ d ∈ S_hi.powerset, ∑ σ ∈ patSet ρ S_lo,
      if P r₀ d σ then
        logMass X {n : ℕ | ruleMatches ρ d n ∧ n % F = r₀ ∧ obsPat ρ S_lo n = σ ∧
          z ^ B1 A ≤ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ∧
          (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ w ^ Mexp ∧
          ((F * (suppPat S_lo σ).prod id : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / ((d.prod id : ℕ) : ℝ))}
      else 0 := by
    refine (logMass_subset_biUnion X (Finset.range F) _
      (fun r₀ => {n : ℕ | n % F = r₀ ∧ ∃ d ∈ S_hi.powerset, ruleMatches ρ d n ∧
        z ^ B1 A ≤ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ∧
        (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ w ^ Mexp ∧
        ((F * obsProd ρ Y z n : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) ∧
        P r₀ d (obsPat ρ S_lo n)}) fun n _ hn => by
        exact ⟨n % F, Finset.mem_range.mpr (Nat.mod_lt n hF), rfl, hn⟩).trans ?_
    refine Finset.sum_le_sum fun r₀ _ => ?_
    refine (logMass_subset_biUnion X S_hi.powerset _
      (fun d => {n : ℕ | ruleMatches ρ d n ∧ n % F = r₀ ∧
        z ^ B1 A ≤ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ∧
        (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ w ^ Mexp ∧
        ((F * obsProd ρ Y z n : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) ∧
        P r₀ d (obsPat ρ S_lo n)}) (fun n _ hn => by
        rcases hn with ⟨hr, d, hd, hrest⟩
        exact ⟨d, hd, hrest.1, hr, hrest.2⟩)).trans ?_
    refine Finset.sum_le_sum fun d _ => ?_
    refine (logMass_subset_biUnion X (patSet ρ S_lo) _
      (fun σ => {n : ℕ | P r₀ d σ ∧ ruleMatches ρ d n ∧ n % F = r₀ ∧ obsPat ρ S_lo n = σ ∧
        z ^ B1 A ≤ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ∧
        (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ w ^ Mexp ∧
        ((F * (suppPat S_lo σ).prod id : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / ((d.prod id : ℕ) : ℝ))})
      (fun n _ hn => by
        rcases hn with ⟨hrm, hr, h1, h2, h3, hP⟩
        exact ⟨obsPat ρ S_lo n, obsPat_mem_patSet ρ S_lo n, hP, hrm, hr, rfl, h1, h2, h3⟩)).trans ?_
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases hP : P r₀ d σ
    · rw [ite_eq_left hP]; exact logMass_mono X fun n _ hn => hn.2
    · rw [ite_eq_right hP]; exact le_of_eq (logMass_eq_zero_of_not fun _ hn => hP hn.1)
  refine hcov.trans ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r₀ hr₀ => Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun σ hσ => ?_
  by_cases hP : P r₀ d σ
  · rw [ite_eq_left hP, ite_eq_left hP, mul_one]
    have hdom := domination_low_high hpal hY hF hF_pr hYX hYz hzw hwX hM
      (Finset.mem_powerset.mp hd) (Finset.mem_range.mp hr₀) hσ
    have hle : logMass X {n : ℕ | ruleMatches ρ d n ∧ n % F = r₀ ∧ obsPat ρ S_lo n = σ ∧
        z ^ B1 A ≤ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ∧
        (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ w ^ Mexp ∧
        ((F * (suppPat S_lo σ).prod id : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / ((d.prod id : ℕ) : ℝ))} ≤
      (27 * cMert) * (1 + Mexp) * bernWeight (primesIoc w (X : ℝ)) d *
        ((F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) z) σ) := by
      unfold logMass; convert hdom
    exact hle.trans (le_of_eq (by ring))
  · rw [ite_eq_right hP, ite_eq_right hP]; ring_nf; exact le_rfl

lemma domination_event_terminal_J {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ}
    {Y F X D J : ℕ} (hY : 2 ≤ Y) (hF : 1 ≤ F) (hX : 2 ≤ X) (hD : 1 ≤ D) (hJ : 1 ≤ J)
    {θ Ys C₀ Cstar : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hYs : 2 ≤ Ys)
    (hY_Ys : (Y : ℝ) ≤ Ys) (hC₀ : 0 ≤ C₀) (hCstar : 0 ≤ Cstar)
    (hYs_le_yJ : Ys ≤ yScale X θ D J) (hyJ_lt : yScale X θ D J < Ys ^ (RParam D))
    (P : ℕ → Finset ℕ → (ℕ → Option ℕ) → Prop) :
    let yJ := yScale X θ D J
    let S_hi := primesIoc yJ (X : ℝ)
    let S_lo := primesIoc (Y : ℝ) yJ
    let Bterm := Real.exp (((RParam D : ℝ) ^ 2 * C₀ + (RParam D : ℝ) * (1 + Cstar)) *
      (1 + Real.log ((J : ℝ) + 2)) * Real.log Ys)
    logMass X {n : ℕ | ∃ d ∈ S_hi.powerset,
      ruleMatches ρ d n ∧
      ((d.prod id : ℕ) : ℝ) ≤ (n : ℝ) ∧
      (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ Bterm ∧
      P (n % F) d (obsPat ρ S_lo n)} ≤
    cTermConst Y F D Ys C₀ Cstar * (1 + Real.log ((J : ℝ) + 2)) *
      ∑ r₀ ∈ Finset.range F, ∑ d ∈ S_hi.powerset, ∑ σ ∈ patSet ρ S_lo,
        (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ * (if P r₀ d σ then 1 else 0) := by
  intro yJ S_hi S_lo Bterm
  have hcov : logMass X {n : ℕ | ∃ d ∈ S_hi.powerset,
      ruleMatches ρ d n ∧ ((d.prod id : ℕ) : ℝ) ≤ (n : ℝ) ∧
      (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ Bterm ∧ P (n % F) d (obsPat ρ S_lo n)} ≤
    ∑ r₀ ∈ Finset.range F, ∑ d ∈ S_hi.powerset, ∑ σ ∈ patSet ρ S_lo,
      if P r₀ d σ then
        logMass X {n : ℕ | ruleMatches ρ d n ∧ n % F = r₀ ∧ obsPat ρ S_lo n = σ ∧
          ((d.prod id : ℕ) : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ Bterm}
      else 0 := by
    refine (logMass_subset_biUnion X (Finset.range F) _
      (fun r₀ => {n : ℕ | n % F = r₀ ∧ ∃ d ∈ S_hi.powerset, ruleMatches ρ d n ∧
        ((d.prod id : ℕ) : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ Bterm ∧
        P r₀ d (obsPat ρ S_lo n)}) fun n _ hn =>
        ⟨n % F, Finset.mem_range.mpr (Nat.mod_lt n hF), rfl, hn⟩).trans ?_
    refine Finset.sum_le_sum fun r₀ _ => ?_
    refine (logMass_subset_biUnion X S_hi.powerset _
      (fun d => {n : ℕ | ruleMatches ρ d n ∧ n % F = r₀ ∧
        ((d.prod id : ℕ) : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ Bterm ∧
        P r₀ d (obsPat ρ S_lo n)}) (fun n _ hn => by
        rcases hn with ⟨hr, d, hd, hrest⟩
        exact ⟨d, hd, hrest.1, hr, hrest.2⟩)).trans ?_
    refine Finset.sum_le_sum fun d _ => ?_
    refine (logMass_subset_biUnion X (patSet ρ S_lo) _
      (fun σ => {n : ℕ | P r₀ d σ ∧ ruleMatches ρ d n ∧ n % F = r₀ ∧ obsPat ρ S_lo n = σ ∧
        ((d.prod id : ℕ) : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ Bterm})
      (fun n _ hn => by
        rcases hn with ⟨hrm, hr, h1, h2, hP⟩
        exact ⟨obsPat ρ S_lo n, obsPat_mem_patSet ρ S_lo n, hP, hrm, hr, rfl, h1, h2⟩)).trans ?_
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases hP : P r₀ d σ
    · rw [ite_eq_left hP]; exact logMass_mono X fun n _ hn => hn.2
    · rw [ite_eq_right hP]; exact le_of_eq (logMass_eq_zero_of_not fun _ hn => hP hn.1)
  refine hcov.trans ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r₀ hr₀ => Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun σ hσ => ?_
  by_cases hP : P r₀ d σ
  · rw [ite_eq_left hP, ite_eq_left hP, mul_one]
    have hdom := domination_terminal_J hY hF hX hD hJ hθ hθ1 hYs hY_Ys hC₀ hCstar
      hYs_le_yJ hyJ_lt (Finset.mem_powerset.mp hd) (Finset.mem_range.mp hr₀) hσ
    dsimp only at hdom
    have hle : logMass X {n : ℕ | ruleMatches ρ d n ∧ n % F = r₀ ∧ obsPat ρ S_lo n = σ ∧
        ((d.prod id : ℕ) : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ Bterm} ≤
      cTermConst Y F D Ys C₀ Cstar * (1 + Real.log ((J : ℝ) + 2)) *
        bernWeight (primesIoc yJ (X : ℝ)) d * ((F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) yJ) σ) := by
      unfold logMass; convert hdom
    exact hle.trans (le_of_eq (by ring))
  · rw [ite_eq_right hP, ite_eq_right hP]; ring_nf; exact le_rfl

lemma goodBlock_few_full_avg_marker {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    {k C Y F X D s J : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hcont : HasBoundedContinuations ρ k C)
    (hF : 1 ≤ F) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X) (hsJ : s ≤ J)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D J) (hYsH : 4 * ((HParam A k C + k : ℕ) : ℝ) ≤ yScale X θ D J) :
    let H := HParam A k C
    let ys := yScale X θ D s
    let S_hi := primesIoc ys (X : ℝ)
    let S_lo := primesIoc (Y : ℝ) ys
    ((H : ℝ) ^ J)⁻¹ * ∑ ch : Fin J → Fin H,
      ∑ props ∈ propSpace ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r)),
        propProdWeight ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r)) (fun r => deltaL r.val) props *
          ∑ _r₀ ∈ Finset.range F, ∑ d ∈ S_hi.powerset, ∑ σ ∈ patSet ρ S_lo,
            (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ *
              (if (goodBlockCount ρ A k C X θ D s (fun l => ch (Fin.castLE hsJ l)) d : ℝ) ≤
                  kappaParam A k C * (s : ℝ) / (2 * (D : ℝ)) then 1 else 0) ≤
    Real.exp (-((1 - Real.log 2) * kappaParam A k C / (2 * (D : ℝ))) * (s : ℝ)) := by
  intro H ys S_hi S_lo
  have : Nonempty (Fin H) := ⟨⟨0, HParam_pos A k hC⟩⟩
  have hyH : 4 * (H : ℝ) ≤ yScale X θ D J := by
    have : (H : ℝ) ≤ ((H + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right H k
    linarith
  have hysJ : yScale X θ D J ≤ ys := yScale_antitone hX hθ hD hsJ
  have hS_lo1 : ∀ p ∈ S_lo, 1 ≤ p := fun p hp => (prime_of_mem_primesIoc hp).one_le
  have hinner : ∀ ch : Fin J → Fin H,
      ∑ props ∈ propSpace ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r)),
        propProdWeight ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r)) (fun r => deltaL r.val) props *
          ∑ _r₀ ∈ Finset.range F, ∑ d ∈ S_hi.powerset, ∑ σ ∈ patSet ρ S_lo,
            (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ *
              (if (goodBlockCount ρ A k C X θ D s (fun l => ch (Fin.castLE hsJ l)) d : ℝ) ≤
                  kappaParam A k C * (s : ℝ) / (2 * (D : ℝ)) then 1 else 0) =
      ∑ d ∈ S_hi.powerset, bernWeight S_hi d *
        (if (goodBlockCount ρ A k C X θ D s (fun l => ch (Fin.castLE hsJ l)) d : ℝ) ≤
            kappaParam A k C * (s : ℝ) / (2 * (D : ℝ)) then 1 else 0) := by
    intro ch
    rw [← Finset.sum_mul, sum_propProdWeight_eq_one ρ (fun r p hp =>
      (insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH r.isLt (ch r) hp).1.one_le), one_mul]
    have hr_const : ∀ r₀ : ℕ, ∑ d ∈ S_hi.powerset, ∑ σ ∈ patSet ρ S_lo,
        (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ *
          (if (goodBlockCount ρ A k C X θ D s (fun l => ch (Fin.castLE hsJ l)) d : ℝ) ≤
              kappaParam A k C * (s : ℝ) / (2 * (D : ℝ)) then 1 else 0) =
        (F : ℝ)⁻¹ * ∑ d ∈ S_hi.powerset, bernWeight S_hi d *
          (if (goodBlockCount ρ A k C X θ D s (fun l => ch (Fin.castLE hsJ l)) d : ℝ) ≤
              kappaParam A k C * (s : ℝ) / (2 * (D : ℝ)) then 1 else 0) := by
      intro _
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      have : ∀ σ, (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ *
          (if (goodBlockCount ρ A k C X θ D s (fun l => ch (Fin.castLE hsJ l)) d : ℝ) ≤
              kappaParam A k C * (s : ℝ) / (2 * (D : ℝ)) then 1 else 0) =
          patWeight ρ S_lo σ * ((F : ℝ)⁻¹ * (bernWeight S_hi d *
            (if (goodBlockCount ρ A k C X θ D s (fun l => ch (Fin.castLE hsJ l)) d : ℝ) ≤
                kappaParam A k C * (s : ℝ) / (2 * (D : ℝ)) then 1 else 0))) := fun _ => by ring
      simp_rw [this]; rw [← Finset.sum_mul, sum_patWeight_eq_one ρ hS_lo1, one_mul]
    rw [Finset.sum_congr rfl fun r₀ _ => hr_const r₀, ← Finset.sum_mul, sum_inv_range_eq_one hF, one_mul]
  simp_rw [hinner]
  have havg := avg_fin_castLE (α := Fin H) hsJ (fun ch' =>
    ∑ d ∈ S_hi.powerset, bernWeight S_hi d *
      (if (goodBlockCount ρ A k C X θ D s ch' d : ℝ) ≤
          kappaParam A k C * (s : ℝ) / (2 * (D : ℝ)) then 1 else 0))
  simp only [Fintype.card_fin] at havg
  rw [havg]
  exact goodBlock_few_prob_le hpal hcont hC hD hX hθ hθ1 (hy2.trans hysJ) (hYsH.trans hysJ)
    (by linarith) le_rfl

lemma goodBlock_few_full_avg_window {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    {k C Y F X D i J : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hcont : HasBoundedContinuations ρ k C)
    (hF : 1 ≤ F) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X) (hiJ : i < J)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D J) (hYsH : 4 * ((HParam A k C + k : ℕ) : ℝ) ≤ yScale X θ D J) :
    let H := HParam A k C
    let zi := zPt X θ D i
    let S_lo := primesIoc (Y : ℝ) zi
    ((H : ℝ) ^ J)⁻¹ * ∑ ch : Fin J → Fin H,
      (let S_hi := primesIoc (blockCut ρ A k C X θ D i (ch ⟨i, hiJ⟩)) (X : ℝ)
      ∑ props ∈ propSpace ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r)),
        propProdWeight ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r)) (fun r => deltaL r.val) props *
          ∑ _r₀ ∈ Finset.range F, ∑ d ∈ S_hi.powerset, ∑ σ ∈ patSet ρ S_lo,
            (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ *
              (if (goodBlockCount ρ A k C X θ D i (fun l => ch ⟨l.val, by omega⟩) d : ℝ) ≤
                  kappaParam A k C * (i : ℝ) / (2 * (D : ℝ)) then 1 else 0)) ≤
    Real.exp (-((1 - Real.log 2) * kappaParam A k C / (2 * (D : ℝ))) * (i : ℝ)) := by
  intro H zi S_lo
  have : Nonempty (Fin H) := ⟨⟨0, HParam_pos A k hC⟩⟩
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (HParam_pos A k hC)
  have hyH : 4 * (H : ℝ) ≤ yScale X θ D J := by
    have : (H : ℝ) ≤ ((H + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right H k
    linarith
  have hyiJ : yScale X θ D J ≤ yScale X θ D i := yScale_antitone hX hθ hD hiJ.le
  have hS_lo1 : ∀ p ∈ S_lo, 1 ≤ p := fun p hp => (prime_of_mem_primesIoc hp).one_le
  have hinner : ∀ ch : Fin J → Fin H,
      let S_hi := primesIoc (blockCut ρ A k C X θ D i (ch ⟨i, hiJ⟩)) (X : ℝ)
      ∑ props ∈ propSpace ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r)),
        propProdWeight ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r)) (fun r => deltaL r.val) props *
          ∑ _r₀ ∈ Finset.range F, ∑ d ∈ S_hi.powerset, ∑ σ ∈ patSet ρ S_lo,
            (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ *
              (if (goodBlockCount ρ A k C X θ D i (fun l => ch ⟨l.val, by omega⟩) d : ℝ) ≤
                  kappaParam A k C * (i : ℝ) / (2 * (D : ℝ)) then 1 else 0) =
      ∑ d ∈ (primesIoc (blockCut ρ A k C X θ D i (ch ⟨i, hiJ⟩)) (X : ℝ)).powerset,
        bernWeight (primesIoc (blockCut ρ A k C X θ D i (ch ⟨i, hiJ⟩)) (X : ℝ)) d *
          (if (goodBlockCount ρ A k C X θ D i (fun l => ch ⟨l.val, by omega⟩) d : ℝ) ≤
              kappaParam A k C * (i : ℝ) / (2 * (D : ℝ)) then 1 else 0) := by
    intro ch S_hi
    rw [← Finset.sum_mul, sum_propProdWeight_eq_one ρ (fun r p hp =>
      (insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH r.isLt (ch r) hp).1.one_le), one_mul]
    have hr_const : ∀ r₀ : ℕ, ∑ d ∈ S_hi.powerset, ∑ σ ∈ patSet ρ S_lo,
        (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ *
          (if (goodBlockCount ρ A k C X θ D i (fun l => ch ⟨l.val, by omega⟩) d : ℝ) ≤
              kappaParam A k C * (i : ℝ) / (2 * (D : ℝ)) then 1 else 0) =
        (F : ℝ)⁻¹ * ∑ d ∈ S_hi.powerset, bernWeight S_hi d *
          (if (goodBlockCount ρ A k C X θ D i (fun l => ch ⟨l.val, by omega⟩) d : ℝ) ≤
              kappaParam A k C * (i : ℝ) / (2 * (D : ℝ)) then 1 else 0) := by
      intro _
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      have : ∀ σ, (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ *
          (if (goodBlockCount ρ A k C X θ D i (fun l => ch ⟨l.val, by omega⟩) d : ℝ) ≤
              kappaParam A k C * (i : ℝ) / (2 * (D : ℝ)) then 1 else 0) =
          patWeight ρ S_lo σ * ((F : ℝ)⁻¹ * (bernWeight S_hi d *
            (if (goodBlockCount ρ A k C X θ D i (fun l => ch ⟨l.val, by omega⟩) d : ℝ) ≤
                kappaParam A k C * (i : ℝ) / (2 * (D : ℝ)) then 1 else 0))) := fun _ => by ring
      simp_rw [this]; rw [← Finset.sum_mul, sum_patWeight_eq_one ρ hS_lo1, one_mul]
    rw [Finset.sum_congr rfl fun r₀ _ => hr_const r₀, ← Finset.sum_mul, sum_inv_range_eq_one hF, one_mul]
  dsimp only
  simp_rw [hinner]
  let g : (Fin (i + 1) → Fin H) → ℝ := fun ch1 =>
    let S_hi := primesIoc (blockCut ρ A k C X θ D i (ch1 (Fin.last i))) (X : ℝ)
    ∑ d ∈ S_hi.powerset, bernWeight S_hi d *
      (if (goodBlockCount ρ A k C X θ D i (fun l => ch1 l.castSucc) d : ℝ) ≤
          kappaParam A k C * (i : ℝ) / (2 * (D : ℝ)) then 1 else 0)
  have havg1 := avg_fin_castLE (α := Fin H) (show i + 1 ≤ J by omega) g
  have havg2 := avg_fin_succ_last (α := Fin H) i g
  simp only [Fintype.card_fin] at havg1 havg2
  have hch_eq : ((H : ℝ) ^ J)⁻¹ * ∑ ch : Fin J → Fin H,
      ∑ d ∈ (primesIoc (blockCut ρ A k C X θ D i (ch ⟨i, hiJ⟩)) (X : ℝ)).powerset,
        bernWeight (primesIoc (blockCut ρ A k C X θ D i (ch ⟨i, hiJ⟩)) (X : ℝ)) d *
          (if (goodBlockCount ρ A k C X θ D i (fun l => ch ⟨l.val, by omega⟩) d : ℝ) ≤
              kappaParam A k C * (i : ℝ) / (2 * (D : ℝ)) then 1 else 0) =
    ((H : ℝ) ^ J)⁻¹ * ∑ ch : Fin J → Fin H,
      g (fun l => ch (Fin.castLE (show i + 1 ≤ J by omega) l)) := rfl
  rw [hch_eq, havg1, havg2]
  calc ((H : ℝ))⁻¹ * ∑ a : Fin H, ((H : ℝ) ^ i)⁻¹ * ∑ ch' : Fin i → Fin H, g (Fin.snoc ch' a)
      ≤ ((H : ℝ))⁻¹ * ∑ _a : Fin H,
          Real.exp (-((1 - Real.log 2) * kappaParam A k C / (2 * (D : ℝ))) * (i : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
        have hbc := block_chain hpal hC hD hX hθ hθ1 hy2 hyH hiJ a
        have hsnoc : ∀ ch' : Fin i → Fin H, g (Fin.snoc ch' a) =
            ∑ d ∈ (primesIoc (blockCut ρ A k C X θ D i a) (X : ℝ)).powerset,
              bernWeight (primesIoc (blockCut ρ A k C X θ D i a) (X : ℝ)) d *
                (if (goodBlockCount ρ A k C X θ D i ch' d : ℝ) ≤
                    kappaParam A k C * (i : ℝ) / (2 * (D : ℝ)) then 1 else 0) := by
          intro ch'; dsimp only [g]; simp [Fin.snoc_last, Fin.snoc_castSucc]
        simp_rw [hsnoc]
        exact goodBlock_few_prob_le hpal hcont hC hD hX hθ hθ1 (hy2.trans hyiJ) (hYsH.trans hyiJ)
          (by linarith) hbc.2.2.2.2.2.1
    _ = Real.exp (-((1 - Real.log 2) * kappaParam A k C / (2 * (D : ℝ))) * (i : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hHpos.ne', one_mul]

/-! ### 4. Modular helpers for the uniform reduced tail bound -/

private lemma exists_log_gt (M : ℝ) : ∃ N : ℕ, 2 ≤ N ∧ ∀ X : ℕ, N ≤ X → M < Real.log (X : ℝ) := by
  refine ⟨max 2 (Nat.ceil (Real.exp M) + 2), le_max_left _ _, fun X hX => ?_⟩
  rw [← Real.log_exp M]
  refine Real.log_lt_log (Real.exp_pos M) ?_
  have h1 := Nat.le_ceil (Real.exp M)
  have h2 : (Nat.ceil (Real.exp M) : ℝ) + 2 ≤ (X : ℝ) := by exact_mod_cast (le_max_right _ _).trans hX
  linarith

private lemma one_sub_log_two_pos : 0 < 1 - Real.log 2 := by
  have h : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have := Real.log_lt_log (by norm_num) h
  rw [Real.log_exp] at this; linarith

private noncomputable def RefSum (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (Y F X : ℕ) (w z : ℝ)
    (P : ℕ → Finset ℕ → (ℕ → Option ℕ) → Prop) : ℝ :=
  ∑ r₀ ∈ Finset.range F, ∑ d ∈ (primesIoc w (X : ℝ)).powerset,
    ∑ σ ∈ patSet ρ (primesIoc (Y : ℝ) z),
      (F : ℝ)⁻¹ * bernWeight (primesIoc w (X : ℝ)) d * patWeight ρ (primesIoc (Y : ℝ) z) σ *
        (if P r₀ d σ then 1 else 0)

private lemma refSum_congr {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Y F X : ℕ} {w z : ℝ}
    {P₁ P₂ : ℕ → Finset ℕ → (ℕ → Option ℕ) → Prop} (h : ∀ r₀ d σ, P₁ r₀ d σ ↔ P₂ r₀ d σ) :
    RefSum ρ Y F X w z P₁ = RefSum ρ Y F X w z P₂ := by
  unfold RefSum
  exact Finset.sum_congr rfl fun r₀ _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun σ _ => by simp only [h r₀ d σ]

private lemma refSum_or_le (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (Y F X : ℕ) (w z : ℝ)
    (P₁ P₂ : ℕ → Finset ℕ → (ℕ → Option ℕ) → Prop) :
    RefSum ρ Y F X w z (fun r₀ d σ => P₁ r₀ d σ ∨ P₂ r₀ d σ) ≤
      RefSum ρ Y F X w z P₁ + RefSum ρ Y F X w z P₂ := by
  dsimp only [RefSum]; simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r₀ _ => Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun σ _ => ?_
  have hw_nn : 0 ≤ (F : ℝ)⁻¹ * bernWeight (primesIoc w (X : ℝ)) d * patWeight ρ (primesIoc (Y : ℝ) z) σ :=
    mul_nonneg (mul_nonneg (by positivity)
      (bernWeight_nonneg (fun p hp => (prime_of_mem_primesIoc hp).one_le) d))
      (patWeight_nonneg ρ (fun p hp => (prime_of_mem_primesIoc hp).one_le) σ)
  by_cases h1 : P₁ r₀ d σ <;> by_cases h2 : P₂ r₀ d σ <;> simp [h1, h2]
  linarith

private def WinEv (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (Q : Finset ℕ) (a : ℕ → ℤ)
    (Y : ℕ) (A : ℝ) (k C X D s₀ J : ℕ) (θ : ℝ)
    (ch : Fin J → Fin (HParam A k C)) (props : Fin J → (ℕ → Option ℕ)) (i : ℕ) (hi : i < J)
    (r₀ : ℕ) (d : Finset ℕ) (σ : ℕ → Option ℕ) : Prop :=
  if i < s₀ then
    testMatches Q a Y r₀ (fillPat (emitHigh ρ d) (fillPat σ (foldFillFrom (i + 1) props)))
  else
    (goodBlockCount ρ A k C X θ D i (fun l => ch ⟨l.val, by omega⟩) d : ℝ) ≤
      kappaParam A k C * (i : ℝ) / (2 * (D : ℝ)) ∨
    BadDemandEvent ρ Q a Y A k C X θ D i (fun l => ch ⟨l.val, by omega⟩)
      (insState ρ A k C X θ D i (fun l => ch ⟨l.val, by omega⟩) (fun l => props ⟨l.val, by omega⟩) d)
      r₀ (fillPat σ (foldFillFrom (i + 1) props))
      (insBit ρ A k C X θ D i (fun l => ch ⟨l.val, by omega⟩) (fun l => props ⟨l.val, by omega⟩) d)

private def MrkEv (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (Q : Finset ℕ) (a : ℕ → ℤ)
    (Y : ℕ) (A : ℝ) (k C X D s₀ J : ℕ) (θ : ℝ)
    (ch : Fin J → Fin (HParam A k C)) (props : Fin J → (ℕ → Option ℕ)) (j : ℕ) (hj : j ≤ J)
    (r₀ : ℕ) (d : Finset ℕ) (σ : ℕ → Option ℕ) : Prop :=
  if j < s₀ then
    testMatches Q a Y r₀ (fillPat (emitHigh ρ d) (fillPat σ (foldFillFrom j props)))
  else
    (goodBlockCount ρ A k C X θ D j (fun l => ch ⟨l.val, by omega⟩) d : ℝ) ≤
      kappaParam A k C * (j : ℝ) / (2 * (D : ℝ)) ∨
    BadDemandEvent ρ Q a Y A k C X θ D j (fun l => ch ⟨l.val, by omega⟩)
      (insState ρ A k C X θ D j (fun l => ch ⟨l.val, by omega⟩) (fun l => props ⟨l.val, by omega⟩) d)
      r₀ (fillPat σ (foldFillFrom j props))
      (insBit ρ A k C X θ D j (fun l => ch ⟨l.val, by omega⟩) (fun l => props ⟨l.val, by omega⟩) d)

private noncomputable def AvgCP (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X D J : ℕ) (θ : ℝ)
    (G : (Fin J → Fin (HParam A k C)) → (Fin J → (ℕ → Option ℕ)) → ℝ) : ℝ :=
  ((HParam A k C : ℝ) ^ J)⁻¹ * ∑ ch : Fin J → Fin (HParam A k C),
    ∑ props ∈ propSpace ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r)),
      propProdWeight ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r))
        (fun r => deltaL r.val) props * G ch props

private def SurvSet (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (Q : Finset ℕ) (a : ℕ → ℤ)
    (Y : ℕ) (A : ℝ) (k C X D s₀ J : ℕ) (α θ Cstar : ℝ) : Set ℕ :=
  {n | n ∈ delayedHit (Q : Set ℕ) a \ fullCong (Q.filter (fun q => q ≤ Y)) a ∧
    Real.exp (Real.log (X : ℝ) * α) ≤ (n : ℝ) ∧
    (obsProd ρ Y (yScale X θ D 0) n : ℝ) ^ 3 ≤ (n : ℝ) ∧
    IsGoodW X θ D Y Cstar J (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D 0)) n) ∧
    IsGoodZ5 A k C X θ D Y s₀ J (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D 0)) n)}

set_option maxHeartbeats 400000 in
private lemma surv_pointwise_bound {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Finset ℕ} {a : ℕ → ℤ}
    {Y F : ℕ} {A : ℝ} {k C X D s₀ J : ℕ} {α θ Ys C₀ Cstar : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hreal : Realizes ρ (Q : Set ℕ) a)
    (hY : 2 ≤ Y) (hF : 1 ≤ F) (hF_pr : ∀ p ∈ F.primeFactors, p ≤ Y) (hYX : Y ≤ X)
    (hC : 1 ≤ C) (hD4 : 4 ≤ D) (hDB1 : B1 A ≤ D) (hX2 : 2 ≤ X) (hJ1 : 1 ≤ J)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hYs2 : 2 ≤ Ys) (hYYs : (Y : ℝ) ≤ Ys)
    (hCstar0 : 0 ≤ Cstar) (hC0_B1 : (B1 A : ℝ) ≤ C₀) (hC0_Cs : 2 * (1 + Cstar) ≤ C₀)
    (hYs_yJ : Ys ≤ yScale X θ D J) (hyJ_lt : yScale X θ D J < Ys ^ (RParam D))
    (hyJH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D J)
    (hFyJ : (F : ℝ) ≤ yScale X θ D J)
    (hF6_le : (F : ℝ) ^ 6 ≤ Real.exp (Real.log (X : ℝ) * α))
    (hy0_B1 : yScale X θ D 0 ^ B1 A ≤ Real.exp (Real.log (X : ℝ) * α))
    (hQ : ∀ q ∈ Q, q ≤ X ∧ IsReducedModulus Y F q)
    (ch : Fin J → Fin (HParam A k C)) (props : Fin J → (ℕ → Option ℕ))
    (hprops : props ∈ propSpace ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r))) :
    logMass X (SurvSet ρ Q a Y A k C X D s₀ J α θ Cstar) ≤
      logMass X {n : ℕ | yScale X θ D 0 ^ B1 A ≤ (n : ℝ) ∧
        ((F * obsProd ρ Y (yScale X θ D 0) n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧
        HasCollision ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r)) props n} +
      ∑ i : Fin J, (27 * cMert) * (1 + MWindow C₀ Cstar i.val) *
        RefSum ρ Y F X (blockCut ρ A k C X θ D i.val (ch i)) (zPt X θ D i.val)
          (WinEv ρ Q a Y A k C X D s₀ J θ ch props i.val i.isLt) +
      ∑ j : Fin J, (27 * cMert) * (1 + MMarker (RParam D) θ C₀ Cstar j.val) *
        RefSum ρ Y F X (yScale X θ D j.val) (yScale X θ D j.val)
          (MrkEv ρ Q a Y A k C X D s₀ J θ ch props j.val j.isLt.le) +
      cTermConst Y F D Ys C₀ Cstar * (1 + Real.log ((J : ℝ) + 2)) *
        RefSum ρ Y F X (yScale X θ D J) (yScale X θ D J)
          (MrkEv ρ Q a Y A k C X D s₀ J θ ch props J le_rfl) := by
  have hD1 : 1 ≤ D := by omega
  have hX1 : 1 ≤ X := by omega
  have hyJ2 : 2 ≤ yScale X θ D J := hYs2.trans hYs_yJ
  have hYyJ : (Y : ℝ) ≤ yScale X θ D J := hYYs.trans hYs_yJ
  have hy0X : yScale X θ D 0 ≤ (X : ℝ) := yScale_zero_le_X hX1 hθ1 D
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) hC0_B1
  have hQred : ∀ q ∈ Q, IsReducedModulus Y F q := fun q hq => (hQ q hq).2
  set IJ : Fin J → Finset ℕ := fun r => insInt ρ A k C X θ D r.val (ch r)
  let E_coll : Set ℕ := {n | yScale X θ D 0 ^ B1 A ≤ (n : ℝ) ∧
    ((F * obsProd ρ Y (yScale X θ D 0) n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧
    HasCollision ρ IJ props n}
  let E_win (i : Fin J) : Set ℕ :=
    let w := blockCut ρ A k C X θ D i.val (ch i)
    let z := zPt X θ D i.val
    {n | ∃ d ∈ (primesIoc w (X : ℝ)).powerset,
      ruleMatches ρ d n ∧ z ^ B1 A ≤ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ∧
      (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ w ^ MWindow C₀ Cstar i.val ∧
      ((F * obsProd ρ Y z n : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) ∧
      WinEv ρ Q a Y A k C X D s₀ J θ ch props i.val i.isLt (n % F) d (obsPat ρ (primesIoc (Y : ℝ) z) n)}
  let E_mrk (j : Fin J) : Set ℕ :=
    let yj := yScale X θ D j.val
    {n | ∃ d ∈ (primesIoc yj (X : ℝ)).powerset,
      ruleMatches ρ d n ∧ yj ^ B1 A ≤ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ∧
      (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ yj ^ MMarker (RParam D) θ C₀ Cstar j.val ∧
      ((F * obsProd ρ Y yj n : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / ((d.prod id : ℕ) : ℝ)) ∧
      MrkEv ρ Q a Y A k C X D s₀ J θ ch props j.val j.isLt.le (n % F) d (obsPat ρ (primesIoc (Y : ℝ) yj) n)}
  let E_term : Set ℕ :=
    let yJ := yScale X θ D J
    let Bterm := Real.exp (((RParam D : ℝ) ^ 2 * C₀ + (RParam D : ℝ) * (1 + Cstar)) *
      (1 + Real.log ((J : ℝ) + 2)) * Real.log Ys)
    {n | ∃ d ∈ (primesIoc yJ (X : ℝ)).powerset,
      ruleMatches ρ d n ∧ ((d.prod id : ℕ) : ℝ) ≤ (n : ℝ) ∧
      (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ Bterm ∧
      MrkEv ρ Q a Y A k C X D s₀ J θ ch props J le_rfl (n % F) d (obsPat ρ (primesIoc (Y : ℝ) yJ) n)}
  have hsplit : logMass X (SurvSet ρ Q a Y A k C X D s₀ J α θ Cstar) ≤ logMass X E_coll +
      (∑ i : Fin J, logMass X (E_win i)) + (∑ j : Fin J, logMass X (E_mrk j)) + logMass X E_term := by
    refine (logMass_subset_union X (F₁ := E_coll)
      (F₂ := {n | (∃ i : Fin J, n ∈ E_win i) ∨ (∃ j : Fin J, n ∈ E_mrk j) ∨ n ∈ E_term}) ?_).trans ?_
    · intro n hnI hnS
      rcases hnS with ⟨⟨⟨_, q, hqQ, hqn, hmod⟩, hnotQ₀⟩, hnα, hnobs, hGW, hZ5⟩
      by_cases hcoll : HasCollision ρ IJ props n
      · left
        refine ⟨hy0_B1.trans hnα, ?_, hcoll⟩
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hpow : ((F * obsProd ρ Y (yScale X θ D 0) n : ℕ) : ℝ) ^ 6 ≤ (Real.sqrt (n : ℝ)) ^ 6 := by
          push_cast
          calc ((F : ℝ) * (obsProd ρ Y (yScale X θ D 0) n : ℝ)) ^ 6
              = (F : ℝ) ^ 6 * ((obsProd ρ Y (yScale X θ D 0) n : ℝ) ^ 3) ^ 2 := by ring
            _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul (hF6_le.trans hnα)
                (pow_le_pow_left₀ (by positivity) hnobs 2) (by positivity) hn0
            _ = ((Real.sqrt (n : ℝ)) ^ 2) ^ 3 := by rw [Real.sq_sqrt hn0]; ring
            _ = (Real.sqrt (n : ℝ)) ^ 6 := by ring
        exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (Real.sqrt_nonneg _) hpow
      right
      have hqQf : q ∈ Q := Finset.mem_coe.mp hqQ
      obtain ⟨hqX, hred⟩ := hQ q hqQf
      have hnX : n ≤ X := (Finset.mem_Icc.mp hnI).2
      set j := markerOf X θ D C₀ J ((n : ℝ) / (q : ℝ))
      have hjJ : j ≤ J := (markerOf_spec X θ D C₀ J ((n : ℝ) / (q : ℝ))).1
      let WinOk (r : ℕ) : Prop := ∃ hr : r < J, r < j ∧
        IsRegularWindow ρ Y F X θ D r n (highPrimes q (blockCut ρ A k C X θ D r (ch ⟨r, hr⟩))) ∧
        testMatches Q a Y (n % F) (winTestPat ρ A k C X Y θ D J ch props q n ⟨r, hr⟩)
      by_cases hex : ∃ r : ℕ, WinOk r
      · left
        set i := Nat.find hex
        obtain ⟨hiJ, hij, hreg_i, hmatch_i⟩ := Nat.find_spec hex
        have hbc := block_chain hpal hC hD1 hX1 hθ.le hθ1 hyJ2 hyJH hiJ (ch ⟨i, hiJ⟩)
        have hrc := regular_window_conds hreal hpal hC hY hF hX1 hD1 hDB1 hθ hCstar0 hC0_nn
          hqQ hred hqn hmod hFyJ hYyJ hyJH hGW hij (ch ⟨i, hiJ⟩) hreg_i
        refine ⟨⟨i, hiJ⟩, highPrimes q (blockCut ρ A k C X θ D i (ch ⟨i, hiJ⟩)),
          Finset.mem_powerset.mpr (highPrimes_subset_primesIoc (by linarith) hqX),
          ruleMatches_highPrimes hreal hqQ hred (by linarith) hmod,
          hrc.1, hrc.2.1, hrc.2.2, ?_⟩
        dsimp only [WinEv]
        split_ifs with his
        · exact hmatch_i
        · push Not at his
          set wi := blockCut ρ A k C X θ D i (ch ⟨i, hiJ⟩)
          by_cases hfew : (goodBlockCount ρ A k C X θ D i (fun l => ch ⟨l.val, by omega⟩)
              (highPrimes q wi) : ℝ) ≤ kappaParam A k C * (i : ℝ) / (2 * (D : ℝ))
          · exact Or.inl hfew
          · right; push Not at hfew
            have hyiJ := yScale_antitone hX1 hθ.le hD1 hiJ.le
            have hgb_eq : goodBlockCount ρ A k C X θ D i (fun l => ch ⟨l.val, by omega⟩) (highPrimes q wi) =
                goodBlockCount ρ A k C X θ D i (fun l => ch ⟨l.val, by omega⟩) (highPrimes q (yScale X θ D i)) :=
              goodBlockCount_congr_above hpal hC hD1 hX1 hθ.le hθ1 (hyJ2.trans hyiJ) (hyJH.trans hyiJ) _ fun p hp => by
                simp only [highPrimes, Finset.mem_filter]
                exact and_congr_right fun _ => ⟨fun _ => hp, fun _ => lt_of_le_of_lt hbc.2.2.2.2.2.1 hp⟩
            rw [hgb_eq] at hfew
            have hcnt := good_regular_count_ge hpal hC hY hF hX1 hD4 hθ hred hqn
              hFyJ hYyJ hyJH his hiJ.le (fun l => ch ⟨l.val, by omega⟩) hfew hZ5
            exact badDemand_of_minimal_selection hreal hpal hC hD1 hX1 (by omega : i ≤ i + 1) hiJ
              hθ.le hθ1 hyJ2 hyJH hYyJ (by linarith) (by linarith) hbc.2.2.2.2.2.1
              hqQf hred hqX hmod ch (fun m hm p hpm => by
                have hbm := insInt_mem_bounds hpal hC hD1 hX1 hθ.le hθ1 hyJ2 hyJH m.isLt (ch m) hpm
                have := yScale_antitone hX1 hθ.le hD1 hm; linarith)
              hprops hcoll hmatch_i (fun r hreg_r hm_r =>
                Nat.find_min hex r.isLt ⟨by omega, r.isLt.trans hij, hreg_r, hm_r⟩) hcnt
      · right
        have hys_j_J := yScale_antitone hX1 hθ.le hD1 hjJ
        have hmatch_j : testMatches Q a Y (n % F)
            (fillPat (emitHigh ρ (highPrimes q (yScale X θ D j)))
              (fillPat (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D j)) n) (foldFillFrom j props))) :=
          marker_test_matches hreal hY hF (hYyJ.trans hys_j_J) hQred hqQf hmod hnotQ₀ _
        have hmrk_ev : MrkEv ρ Q a Y A k C X D s₀ J θ ch props j hjJ (n % F)
            (highPrimes q (yScale X θ D j)) (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D j)) n) := by
          dsimp only [MrkEv]; split_ifs with hjs
          · exact hmatch_j
          · push Not at hjs
            by_cases hfew : (goodBlockCount ρ A k C X θ D j (fun l => ch ⟨l.val, by omega⟩)
                (highPrimes q (yScale X θ D j)) : ℝ) ≤ kappaParam A k C * (j : ℝ) / (2 * (D : ℝ))
            · exact Or.inl hfew
            · right; push Not at hfew
              have hcnt := good_regular_count_ge hpal hC hY hF hX1 hD4 hθ hred hqn
                hFyJ hYyJ hyJH hjs hjJ (fun l => ch ⟨l.val, by omega⟩) hfew hZ5
              exact badDemand_of_minimal_selection hreal hpal hC hD1 hX1 le_rfl hjJ
                hθ.le hθ1 hyJ2 hyJH hYyJ (hYyJ.trans hys_j_J) le_rfl le_rfl
                hqQf hred hqX hmod ch (fun m hm p hpm => by
                  have hbm := insInt_mem_bounds hpal hC hD1 hX1 hθ.le hθ1 hyJ2 hyJH m.isLt (ch m) hpm
                  have := yScale_antitone hX1 hθ.le hD1 hm; linarith)
                hprops hcoll hmatch_j (fun r hreg_r hm_r =>
                  hex ⟨r.val, by omega, r.isLt, hreg_r, hm_r⟩) hcnt
        rcases lt_or_eq_of_le hjJ with hj_lt | hj_eq
        · left
          have hc := marker_lt_J_conds hreal hY hF hX1 hD1 hθ hCstar0 hC0_B1 hC0_Cs
            hqQ hred hqn hnX hmod hFyJ hYyJ hGW hj_lt
          exact ⟨⟨j, hj_lt⟩, highPrimes q (yScale X θ D j),
            Finset.mem_powerset.mpr (highPrimes_subset_primesIoc (by linarith) hqX),
            ruleMatches_highPrimes hreal hqQ hred (hYyJ.trans hys_j_J) hmod,
            hc.1, hc.2.1, hc.2.2, hmrk_ev⟩
        · right
          have hc := terminal_J_ratio_le hreal hY hF hX1 hD1 hJ1 hθ hYs2 hC0_nn hCstar0
            hqQ hred hqn hmod hFyJ hYyJ hYs_yJ hyJ_lt hGW hj_eq
          have hcast : ∀ (j' : ℕ) (hj' : j' ≤ J), j' = J →
              MrkEv ρ Q a Y A k C X D s₀ J θ ch props j' hj' (n % F)
                (highPrimes q (yScale X θ D j')) (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D j')) n) →
              MrkEv ρ Q a Y A k C X D s₀ J θ ch props J le_rfl (n % F)
                (highPrimes q (yScale X θ D J)) (obsPat ρ (primesIoc (Y : ℝ) (yScale X θ D J)) n) := by
            intro _ _ h hm; subst h; exact hm
          exact ⟨highPrimes q (yScale X θ D J),
            Finset.mem_powerset.mpr (highPrimes_subset_primesIoc (by linarith) hqX),
            ruleMatches_highPrimes hreal hqQ hred hYyJ hmod, hc.1, hc.2, hcast j hjJ hj_eq hmrk_ev⟩
    · have h2 := logMass_subset_union X
        (E := {n | (∃ i : Fin J, n ∈ E_win i) ∨ (∃ j : Fin J, n ∈ E_mrk j) ∨ n ∈ E_term})
        (F₁ := {n | ∃ i : Fin J, n ∈ E_win i})
        (F₂ := {n | (∃ j : Fin J, n ∈ E_mrk j) ∨ n ∈ E_term}) (fun _ _ h => h)
      have h3 := logMass_subset_union X
        (E := {n | (∃ j : Fin J, n ∈ E_mrk j) ∨ n ∈ E_term})
        (F₁ := {n | ∃ j : Fin J, n ∈ E_mrk j}) (F₂ := E_term) (fun _ _ h => h)
      have h4 := logMass_subset_biUnion X (Finset.univ : Finset (Fin J))
        {n | ∃ i : Fin J, n ∈ E_win i} E_win (fun _ _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ _, hi⟩)
      have h5 := logMass_subset_biUnion X (Finset.univ : Finset (Fin J))
        {n | ∃ j : Fin J, n ∈ E_mrk j} E_mrk (fun _ _ ⟨j, hj⟩ => ⟨j, Finset.mem_univ _, hj⟩)
      linarith
  refine hsplit.trans (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_)
  · refine Finset.sum_le_sum fun i _ => ?_
    have hbc := block_chain hpal hC hD1 hX1 hθ.le hθ1 hyJ2 hyJH i.isLt (ch i)
    have hM0 : 0 ≤ MWindow C₀ Cstar i.val := by
      dsimp [MWindow]
      have := Real.log_nonneg (show (1 : ℝ) ≤ (i.val : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) i.val])
      positivity
    exact domination_event_low_high hpal hY hF hF_pr hYX
      (z := zPt X θ D i.val) (w := blockCut ρ A k C X θ D i.val (ch i))
      (by linarith) (by linarith) (by linarith) hM0
      (WinEv ρ Q a Y A k C X D s₀ J θ ch props i.val i.isLt)
  · refine Finset.sum_le_sum fun j _ => ?_
    have hjJ := yScale_antitone hX1 hθ.le hD1 j.isLt.le
    have hj0 := yScale_antitone hX1 hθ.le hD1 (Nat.zero_le j.val)
    have hM0 : 0 ≤ MMarker (RParam D) θ C₀ Cstar j.val := by
      dsimp [MMarker]
      have := Real.log_nonneg (show (1 : ℝ) ≤ (j.val : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) j.val])
      positivity
    exact domination_event_low_high hpal hY hF hF_pr hYX
      (z := yScale X θ D j.val) (w := yScale X θ D j.val)
      (hYyJ.trans hjJ) le_rfl (hj0.trans hy0X) hM0
      (MrkEv ρ Q a Y A k C X D s₀ J θ ch props j.val j.isLt.le)
  · exact domination_event_terminal_J hY hF hX2 hD1 hJ1 hθ hθ1 hYs2 hYYs hC0_nn hCstar0 hYs_yJ hyJ_lt _

private lemma avgCP_props_ref {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Y F X : ℕ}
    {I : Fin J → Finset ℕ} (w z : ℝ)
    (P : (Fin J → (ℕ → Option ℕ)) → ℕ → Finset ℕ → (ℕ → Option ℕ) → Prop) :
    ∑ props ∈ propSpace ρ I, propProdWeight ρ I (fun r => deltaL r.val) props *
        RefSum ρ Y F X w z (P props) =
    ∑ r₀ ∈ Finset.range F, ∑ d ∈ (primesIoc w (X : ℝ)).powerset,
      ∑ σ ∈ patSet ρ (primesIoc (Y : ℝ) z), ∑ props ∈ propSpace ρ I,
        (F : ℝ)⁻¹ * bernWeight (primesIoc w (X : ℝ)) d * patWeight ρ (primesIoc (Y : ℝ) z) σ *
          propProdWeight ρ I (fun r => deltaL r.val) props * (if P props r₀ d σ then 1 else 0) := by
  dsimp only [RefSum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₀ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun props _ => by ring

private lemma avgCP_const {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D J : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD1 : 1 ≤ D) (hX1 : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hyJ2 : 2 ≤ yScale X θ D J)
    (hyJH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D J) (c : ℝ) :
    AvgCP ρ A k C X D J θ (fun _ _ => c) = c := by
  dsimp only [AvgCP]
  have hHp : (0 : ℝ) < (HParam A k C : ℝ) ^ J := pow_pos (Nat.cast_pos.mpr (HParam_pos A k hC)) J
  have hc : ∀ ch : Fin J → Fin (HParam A k C),
      ∑ props ∈ propSpace ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r)),
        propProdWeight ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r))
          (fun r => deltaL r.val) props * c = c := fun ch => by
    rw [← Finset.sum_mul, sum_propProdWeight_eq_one ρ (fun r p hp =>
      (insInt_mem_bounds hpal hC hD1 hX1 hθ hθ1 hyJ2 hyJH r.isLt (ch r) hp).1.one_le), one_mul]
  rw [Finset.sum_congr rfl fun ch _ => hc ch, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    ← mul_assoc, inv_mul_cancel₀ hHp.ne', one_mul]

private lemma avgCP_pt_ch {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {C : ℕ} {A : ℝ} {k X D J : ℕ} {θ : ℝ}
    (hC : 1 ≤ C)
    (G : (Fin J → Fin (HParam A k C)) → (Fin J → (ℕ → Option ℕ)) → ℝ) (B : ℝ)
    (hB : ∀ ch : Fin J → Fin (HParam A k C),
      ∑ props ∈ propSpace ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r)),
        propProdWeight ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r))
          (fun r => deltaL r.val) props * G ch props ≤ B) :
    AvgCP ρ A k C X D J θ G ≤ B := by
  have hHp : (0 : ℝ) < (HParam A k C : ℝ) ^ J := pow_pos (Nat.cast_pos.mpr (HParam_pos A k hC)) J
  calc AvgCP ρ A k C X D J θ G
      ≤ ((HParam A k C : ℝ) ^ J)⁻¹ * ∑ _ch : Fin J → Fin (HParam A k C), B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ch _ => hB ch) (by positivity)
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc,
          inv_mul_cancel₀ hHp.ne', one_mul]

private lemma avgCP_mono {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D J : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD1 : 1 ≤ D) (hX1 : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hyJ2 : 2 ≤ yScale X θ D J)
    (hyJH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D J)
    (G₁ G₂ : (Fin J → Fin (HParam A k C)) → (Fin J → (ℕ → Option ℕ)) → ℝ)
    (hG : ∀ ch props, props ∈ propSpace ρ (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r)) →
      G₁ ch props ≤ G₂ ch props) :
    AvgCP ρ A k C X D J θ G₁ ≤ AvgCP ρ A k C X D J θ G₂ :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ch _ => Finset.sum_le_sum fun props hp =>
    mul_le_mul_of_nonneg_left (hG ch props hp)
      (propProdWeight_nonneg ρ (fun r p hp' =>
        (insInt_mem_bounds hpal hC hD1 hX1 hθ hθ1 hyJ2 hyJH r.isLt (ch r) hp').1.one_le)
        (fun r => (deltaL_pos r.val).le) (fun r => deltaL_le_one r.val) props)) (by positivity)

private lemma avgCP_add {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D J : ℕ} {θ : ℝ}
    (G₁ G₂ : (Fin J → Fin (HParam A k C)) → (Fin J → (ℕ → Option ℕ)) → ℝ) :
    AvgCP ρ A k C X D J θ (fun ch props => G₁ ch props + G₂ ch props) =
      AvgCP ρ A k C X D J θ G₁ + AvgCP ρ A k C X D J θ G₂ := by
  dsimp only [AvgCP]; simp_rw [mul_add, Finset.sum_add_distrib, mul_add]

private lemma avgCP_win_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Finset ℕ} {a : ℕ → ℤ}
    {Y F : ℕ} {A : ℝ} {k C X D s₀ J : ℕ} {θ cExp : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hcont : HasBoundedContinuations ρ k C)
    (hreal : Realizes ρ (Q : Set ℕ) a)
    (hF : 1 ≤ F) (hF_pr : ∀ p ∈ F.primeFactors, p ≤ Y)
    (hC : 1 ≤ C) (hD1 : 1 ≤ D) (hX1 : 1 ≤ X) (hs₀2 : 2 ≤ s₀)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hyJ2 : 2 ≤ yScale X θ D J)
    (hyJHk : 4 * ((HParam A k C + k : ℕ) : ℝ) ≤ yScale X θ D J)
    (hYyJ : (Y : ℝ) ≤ yScale X θ D J)
    (hcExp_gb : cExp ≤ (1 - Real.log 2) * kappaParam A k C / (2 * (D : ℝ)))
    (hcExp_bd : cExp ≤ c2Param A k C D)
    (hQ : ∀ q ∈ Q, q ≤ X ∧ IsReducedModulus Y F q) (i : Fin J) :
    AvgCP ρ A k C X D J θ (fun ch props =>
      RefSum ρ Y F X (blockCut ρ A k C X θ D i.val (ch i)) (zPt X θ D i.val)
        (WinEv ρ Q a Y A k C X D s₀ J θ ch props i.val i.isLt)) ≤
    if i.val < s₀ then
      Real.exp (3 * cMert * (D : ℝ) * (LBand : ℝ) / 2) *
        Real.sqrt (tailHaar Q (Q.filter (fun q => q ≤ Y)) a)
    else
      Real.exp (-cExp * (i.val : ℝ)) + Real.exp (-cExp * Real.sqrt (Real.sqrt (i.val : ℝ))) := by
  have hyJH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D J := by
    have : (HParam A k C : ℝ) ≤ ((HParam A k C + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith
  by_cases his : i.val < s₀
  · rw [ite_eq_left his]
    refine avgCP_pt_ch hC _ _ fun ch => ?_
    rw [avgCP_props_ref]
    have hbc := block_chain hpal hC hD1 hX1 hθ hθ1 hyJ2 hyJH i.isLt (ch i)
    have hsub := reference_test_prob_from_le
      (z := zPt X θ D i.val) (w := blockCut ρ A k C X θ D i.val (ch i))
      hF hF_pr hQ hreal (by linarith) (by linarith) (by linarith)
      (show i.val + 1 ≤ J by omega) (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r))
      (fun r p hp => (insInt_mem_bounds hpal hC hD1 hX1 hθ hθ1 hyJ2 hyJH r.isLt (ch r) hp).1.one_le)
      (fun r hr p hp => by
        have hb := insInt_mem_bounds hpal hC hD1 hX1 hθ hθ1 hyJ2 hyJH r.isLt (ch r) hp
        have := yScale_antitone hX1 hθ hD1 hr
        exact (mem_primesIoc (by positivity) (by linarith)).mpr ⟨hb.1, by linarith, by linarith⟩)
      (insInt_pairwise_disjoint hpal hC hD1 hX1 hθ hθ1 hyJ2 hyJH ch)
      (fun r _ => by
        have hbr := block_chain hpal hC hD1 hX1 hθ hθ1 hyJ2 hyJH r.isLt (ch r)
        exact ⟨zPt X θ D r.val, blockCut ρ A k C X θ D r.val (ch r), by linarith, by linarith,
          Finset.Subset.rfl, insInt_log_ratio_le hD1 (by linarith) (ch r) hbr.2.2.2.2.2.1 (by linarith)⟩)
    dsimp only at hsub
    dsimp only [WinEv]
    rw [Finset.sum_congr rfl fun r₀ _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun props _ => by simp only [his, ↓reduceIte]; rfl]
    exact hsub
  · rw [ite_eq_right his]
    have hi1 : 1 ≤ i.val := by omega
    have hsplit : AvgCP ρ A k C X D J θ (fun ch props =>
        RefSum ρ Y F X (blockCut ρ A k C X θ D i.val (ch i)) (zPt X θ D i.val)
          (WinEv ρ Q a Y A k C X D s₀ J θ ch props i.val i.isLt)) ≤
      AvgCP ρ A k C X D J θ (fun ch _ =>
        RefSum ρ Y F X (blockCut ρ A k C X θ D i.val (ch i)) (zPt X θ D i.val)
          (fun _ d _ => (goodBlockCount ρ A k C X θ D i.val (fun l => ch ⟨l.val, by omega⟩) d : ℝ) ≤
            kappaParam A k C * (i.val : ℝ) / (2 * (D : ℝ)))) +
      AvgCP ρ A k C X D J θ (fun ch props =>
        RefSum ρ Y F X (blockCut ρ A k C X θ D i.val (ch i)) (zPt X θ D i.val)
          (fun r₀ d σ => BadDemandEvent ρ Q a Y A k C X θ D i.val (fun l => ch ⟨l.val, by omega⟩)
            (insState ρ A k C X θ D i.val (fun l => ch ⟨l.val, by omega⟩) (fun l => props ⟨l.val, by omega⟩) d)
            r₀ (fillPat σ (foldFillFrom (i.val + 1) props))
            (insBit ρ A k C X θ D i.val (fun l => ch ⟨l.val, by omega⟩) (fun l => props ⟨l.val, by omega⟩) d))) := by
      rw [← avgCP_add]
      refine avgCP_mono hpal hC hD1 hX1 hθ hθ1 hyJ2 hyJH _ _ fun ch props _ => ?_
      rw [refSum_congr fun r₀ d σ => by simp only [WinEv, his, ↓reduceIte]; exact Iff.rfl]
      exact refSum_or_le ρ Y F X _ _ _ _
    refine hsplit.trans (add_le_add ?_ ?_)
    · exact (goodBlock_few_full_avg_window hpal hcont hF hC hD1 hX1 i.isLt hθ hθ1 hyJ2 hyJHk).trans
        (Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_right hcExp_gb (Nat.cast_nonneg (α := ℝ) i.val); linarith))
    · have hbd : AvgCP ρ A k C X D J θ (fun ch props =>
          RefSum ρ Y F X (blockCut ρ A k C X θ D i.val (ch i)) (zPt X θ D i.val)
            (fun r₀ d σ => BadDemandEvent ρ Q a Y A k C X θ D i.val (fun l => ch ⟨l.val, by omega⟩)
              (insState ρ A k C X θ D i.val (fun l => ch ⟨l.val, by omega⟩) (fun l => props ⟨l.val, by omega⟩) d)
              r₀ (fillPat σ (foldFillFrom (i.val + 1) props))
              (insBit ρ A k C X θ D i.val (fun l => ch ⟨l.val, by omega⟩) (fun l => props ⟨l.val, by omega⟩) d))) ≤
          Real.exp (-c2Param A k C D * Real.sqrt (Real.sqrt (i.val : ℝ))) :=
        avgCP_pt_ch hC _ _ fun ch => by
          rw [avgCP_props_ref]
          have hbc := block_chain hpal hC hD1 hX1 hθ hθ1 hyJ2 hyJH i.isLt (ch i)
          exact badDemand_full_ref_prob_le hpal hF hC hD1 hX1 hi1 (by omega) i.isLt
            hθ hθ1 hyJ2 hyJH (by linarith) hbc.2.2.2.2.2.1 ch
      exact hbd.trans (Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_right hcExp_bd (Real.sqrt_nonneg (Real.sqrt (i.val : ℝ))); linarith))

private lemma avgCP_mrk_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Finset ℕ} {a : ℕ → ℤ}
    {Y F : ℕ} {A : ℝ} {k C X D s₀ J : ℕ} {θ cExp : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hcont : HasBoundedContinuations ρ k C)
    (hreal : Realizes ρ (Q : Set ℕ) a)
    (hF : 1 ≤ F) (hF_pr : ∀ p ∈ F.primeFactors, p ≤ Y)
    (hC : 1 ≤ C) (hD1 : 1 ≤ D) (hX1 : 1 ≤ X) (hs₀2 : 2 ≤ s₀)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hyJ2 : 2 ≤ yScale X θ D J)
    (hyJHk : 4 * ((HParam A k C + k : ℕ) : ℝ) ≤ yScale X θ D J)
    (hYyJ : (Y : ℝ) ≤ yScale X θ D J)
    (hcExp_gb : cExp ≤ (1 - Real.log 2) * kappaParam A k C / (2 * (D : ℝ)))
    (hcExp_bd : cExp ≤ c2Param A k C D)
    (hQ : ∀ q ∈ Q, q ≤ X ∧ IsReducedModulus Y F q) (j : ℕ) (hj : j ≤ J) :
    AvgCP ρ A k C X D J θ (fun ch props =>
      RefSum ρ Y F X (yScale X θ D j) (yScale X θ D j)
        (MrkEv ρ Q a Y A k C X D s₀ J θ ch props j hj)) ≤
    if j < s₀ then
      Real.exp (3 * cMert * (D : ℝ) * (LBand : ℝ) / 2) *
        Real.sqrt (tailHaar Q (Q.filter (fun q => q ≤ Y)) a)
    else
      Real.exp (-cExp * (j : ℝ)) + Real.exp (-cExp * Real.sqrt (Real.sqrt (j : ℝ))) := by
  have hyJH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D J := by
    have : (HParam A k C : ℝ) ≤ ((HParam A k C + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith
  have hjJ := yScale_antitone hX1 hθ hD1 hj
  have hj0 := yScale_antitone hX1 hθ hD1 (Nat.zero_le j)
  have hy0X : yScale X θ D 0 ≤ (X : ℝ) := yScale_zero_le_X hX1 hθ1 D
  by_cases hjs : j < s₀
  · rw [ite_eq_left hjs]
    refine avgCP_pt_ch hC _ _ fun ch => ?_
    rw [avgCP_props_ref]
    have hsub := reference_test_prob_from_le
      (z := yScale X θ D j) (w := yScale X θ D j)
      hF hF_pr hQ hreal (hYyJ.trans hjJ) le_rfl (hj0.trans hy0X)
      hj (fun r : Fin J => insInt ρ A k C X θ D r.val (ch r))
      (fun r p hp => (insInt_mem_bounds hpal hC hD1 hX1 hθ hθ1 hyJ2 hyJH r.isLt (ch r) hp).1.one_le)
      (fun r hr p hp => by
        have hb := insInt_mem_bounds hpal hC hD1 hX1 hθ hθ1 hyJ2 hyJH r.isLt (ch r) hp
        have := yScale_antitone hX1 hθ hD1 hr
        exact (mem_primesIoc (by positivity) (by linarith)).mpr ⟨hb.1, by linarith, by linarith⟩)
      (insInt_pairwise_disjoint hpal hC hD1 hX1 hθ hθ1 hyJ2 hyJH ch)
      (fun r _ => by
        have hbr := block_chain hpal hC hD1 hX1 hθ hθ1 hyJ2 hyJH r.isLt (ch r)
        exact ⟨zPt X θ D r.val, blockCut ρ A k C X θ D r.val (ch r), by linarith, by linarith,
          Finset.Subset.rfl, insInt_log_ratio_le hD1 (by linarith) (ch r) hbr.2.2.2.2.2.1 (by linarith)⟩)
    dsimp only at hsub
    dsimp only [MrkEv]
    rw [Finset.sum_congr rfl fun r₀ _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun props _ => by simp only [hjs, ↓reduceIte]; rfl]
    exact hsub
  · rw [ite_eq_right hjs]
    have hj1 : 1 ≤ j := by omega
    have hsplit : AvgCP ρ A k C X D J θ (fun ch props =>
        RefSum ρ Y F X (yScale X θ D j) (yScale X θ D j)
          (MrkEv ρ Q a Y A k C X D s₀ J θ ch props j hj)) ≤
      AvgCP ρ A k C X D J θ (fun ch _ =>
        RefSum ρ Y F X (yScale X θ D j) (yScale X θ D j)
          (fun _ d _ => (goodBlockCount ρ A k C X θ D j (fun l => ch ⟨l.val, by omega⟩) d : ℝ) ≤
            kappaParam A k C * (j : ℝ) / (2 * (D : ℝ)))) +
      AvgCP ρ A k C X D J θ (fun ch props =>
        RefSum ρ Y F X (yScale X θ D j) (yScale X θ D j)
          (fun r₀ d σ => BadDemandEvent ρ Q a Y A k C X θ D j (fun l => ch ⟨l.val, by omega⟩)
            (insState ρ A k C X θ D j (fun l => ch ⟨l.val, by omega⟩) (fun l => props ⟨l.val, by omega⟩) d)
            r₀ (fillPat σ (foldFillFrom j props))
            (insBit ρ A k C X θ D j (fun l => ch ⟨l.val, by omega⟩) (fun l => props ⟨l.val, by omega⟩) d))) := by
      rw [← avgCP_add]
      refine avgCP_mono hpal hC hD1 hX1 hθ hθ1 hyJ2 hyJH _ _ fun ch props _ => ?_
      rw [refSum_congr fun r₀ d σ => by simp only [MrkEv, hjs, ↓reduceIte]; exact Iff.rfl]
      exact refSum_or_le ρ Y F X _ _ _ _
    refine hsplit.trans (add_le_add ?_ ?_)
    · exact (goodBlock_few_full_avg_marker hpal hcont hF hC hD1 hX1 hj hθ hθ1 hyJ2 hyJHk).trans
        (Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_right hcExp_gb (Nat.cast_nonneg (α := ℝ) j); linarith))
    · have hbd : AvgCP ρ A k C X D J θ (fun ch props =>
          RefSum ρ Y F X (yScale X θ D j) (yScale X θ D j)
            (fun r₀ d σ => BadDemandEvent ρ Q a Y A k C X θ D j (fun l => ch ⟨l.val, by omega⟩)
              (insState ρ A k C X θ D j (fun l => ch ⟨l.val, by omega⟩) (fun l => props ⟨l.val, by omega⟩) d)
              r₀ (fillPat σ (foldFillFrom j props))
              (insBit ρ A k C X θ D j (fun l => ch ⟨l.val, by omega⟩) (fun l => props ⟨l.val, by omega⟩) d))) ≤
          Real.exp (-c2Param A k C D * Real.sqrt (Real.sqrt (j : ℝ))) :=
        avgCP_pt_ch hC _ _ fun ch => by
          rw [avgCP_props_ref]
          exact badDemand_full_ref_prob_le hpal hF hC hD1 hX1 hj1 le_rfl hj
            hθ hθ1 hyJ2 hyJH (by linarith) le_rfl ch
      exact hbd.trans (Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_right hcExp_bd (Real.sqrt_nonneg (Real.sqrt (j : ℝ))); linarith))

private lemma surv_avg_bound {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Finset ℕ} {a : ℕ → ℤ}
    {Y F : ℕ} {A : ℝ} {k C X D s₀ J : ℕ} {α θ Ys C₀ Cstar Mtop cExp : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hcont : HasBoundedContinuations ρ k C)
    (hreal : Realizes ρ (Q : Set ℕ) a)
    (hY : 2 ≤ Y) (hF : 1 ≤ F) (hF_pr : ∀ p ∈ F.primeFactors, p ≤ Y) (hYX : Y ≤ X)
    (hC : 1 ≤ C) (hD4 : 4 ≤ D) (hDB1 : B1 A ≤ D) (hX2 : 2 ≤ X)
    (hs₀2 : 2 ≤ s₀) (hs₀_lt_J : s₀ < J)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hYs3 : 3 ≤ Ys) (hYYs : (Y : ℝ) ≤ Ys)
    (hCstar0 : 0 ≤ Cstar) (hC0_B1 : (B1 A : ℝ) ≤ C₀) (hC0_Cs : 2 * (1 + Cstar) ≤ C₀)
    (hYs_yJ : Ys ≤ yScale X θ D J) (hyJ_lt : yScale X θ D J < Ys ^ (RParam D))
    (hyJHk : 4 * ((HParam A k C + k : ℕ) : ℝ) ≤ yScale X θ D J)
    (hFyJ : (F : ℝ) ≤ yScale X θ D J)
    (hF6_le : (F : ℝ) ^ 6 ≤ Real.exp (Real.log (X : ℝ) * α))
    (hy0_B1 : yScale X θ D 0 ^ B1 A ≤ Real.exp (Real.log (X : ℝ) * α))
    (hM_win : ∀ i : ℕ, 1 + MWindow C₀ Cstar i ≤ Mtop * (1 + Real.log ((i : ℝ) + 2)))
    (hM_mrk : ∀ j : ℕ, 1 + MMarker (RParam D) θ C₀ Cstar j ≤ Mtop * (1 + Real.log ((j : ℝ) + 2)))
    (hcExp_gb : cExp ≤ (1 - Real.log 2) * kappaParam A k C / (2 * (D : ℝ)))
    (hcExp_bd : cExp ≤ c2Param A k C D)
    (hQ : ∀ q ∈ Q, q ≤ X ∧ IsReducedModulus Y F q) :
    logMass X (SurvSet ρ Q a Y A k C X D s₀ J α θ Cstar) ≤
      (108 * cMert) * A / Ys +
      (∑ s ∈ Finset.range s₀, (54 * cMert) * Mtop * (1 + Real.log ((s : ℝ) + 2)) *
        (Real.exp (3 * cMert * (D : ℝ) * (LBand : ℝ) / 2) *
          Real.sqrt (tailHaar Q (Q.filter (fun q => q ≤ Y)) a))) +
      (∑ s ∈ Finset.Ico s₀ J, (54 * cMert) * Mtop * (1 + Real.log ((s : ℝ) + 2)) *
        (Real.exp (-cExp * (s : ℝ)) + Real.exp (-cExp * Real.sqrt (Real.sqrt (s : ℝ))))) +
      cTermConst Y F D Ys C₀ Cstar * (1 + Real.log ((J : ℝ) + 2)) *
        (Real.exp (-cExp * (J : ℝ)) + Real.exp (-cExp * Real.sqrt (Real.sqrt (J : ℝ)))) := by
  have hD1 : 1 ≤ D := by omega
  have hX1 : 1 ≤ X := by omega
  have hJ1 : 1 ≤ J := by omega
  have hYs2 : 2 ≤ Ys := by linarith
  have hyJ2 : 2 ≤ yScale X θ D J := hYs2.trans hYs_yJ
  have hYyJ : (Y : ℝ) ≤ yScale X θ D J := hYYs.trans hYs_yJ
  have hy0X : yScale X θ D 0 ≤ (X : ℝ) := yScale_zero_le_X hX1 hθ1 D
  have hYs_y0 : Ys ≤ yScale X θ D 0 := hYs_yJ.trans (yScale_antitone hX1 hθ.le hD1 (Nat.zero_le J))
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) hC0_B1
  have hHpos : 1 ≤ HParam A k C := HParam_pos A k hC
  have hH_pow_pos : (0 : ℝ) < (HParam A k C : ℝ) ^ J := pow_pos (Nat.cast_pos.mpr hHpos) J
  have hyJH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D J := by
    have : (HParam A k C : ℝ) ≤ ((HParam A k C + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith
  have hcm := cMert_pos
  have hcTerm_nn : 0 ≤ cTermConst Y F D Ys C₀ Cstar := by
    dsimp [cTermConst]; have : 0 ≤ Real.log Ys := Real.log_nonneg (by linarith); positivity
  let IJ : (Fin J → Fin (HParam A k C)) → Fin J → Finset ℕ :=
    fun ch r => insInt ρ A k C X θ D r.val (ch r)
  let δJ : Fin J → ℝ := fun r => deltaL r.val
  have hIJ1 : ∀ ch r p, p ∈ IJ ch r → 1 ≤ p := fun ch r p hp =>
    (insInt_mem_bounds hpal hC hD1 hX1 hθ.le hθ1 hyJ2 hyJH r.isLt (ch r) hp).1.one_le
  have hAvg_const := avgCP_const hpal hC hD1 hX1 hθ.le hθ1 hyJ2 hyJH
  have hAvg_mono := avgCP_mono hpal hC hD1 hX1 hθ.le hθ1 hyJ2 hyJH
  have hAvg_add : ∀ G₁ G₂, AvgCP ρ A k C X D J θ (fun ch props => G₁ ch props + G₂ ch props) =
      AvgCP ρ A k C X D J θ G₁ + AvgCP ρ A k C X D J θ G₂ := avgCP_add
  have hAvg_mul : ∀ c G, AvgCP ρ A k C X D J θ (fun ch props => c * G ch props) =
      c * AvgCP ρ A k C X D J θ G := fun c G => by
    dsimp only [AvgCP]
    simp_rw [show ∀ u v : ℝ, u * (c * v) = c * (u * v) from fun _ _ => by ring, ← Finset.mul_sum]
    ring
  have hAvg_sum_fin : ∀ G : Fin J → (Fin J → Fin (HParam A k C)) → (Fin J → (ℕ → Option ℕ)) → ℝ,
      AvgCP ρ A k C X D J θ (fun ch props => ∑ s : Fin J, G s ch props) =
        ∑ s : Fin J, AvgCP ρ A k C X D J θ (G s) := fun G => by
    have haux : ∀ S : Finset (Fin J),
        AvgCP ρ A k C X D J θ (fun ch props => ∑ s ∈ S, G s ch props) =
          ∑ s ∈ S, AvgCP ρ A k C X D J θ (G s) := by
      intro S; induction S using Finset.induction_on with
      | empty => simpa using hAvg_const 0
      | insert x t hx ih => simp_rw [Finset.sum_insert hx]; rw [hAvg_add, ih]
    exact haux Finset.univ
  have hAvg_pt_ch := avgCP_pt_ch (ρ := ρ) (A := A) (k := k) (X := X) (D := D) (J := J) (θ := θ) hC
  have hcoll_avg : AvgCP ρ A k C X D J θ (fun ch props =>
      logMass X {n : ℕ | yScale X θ D 0 ^ B1 A ≤ (n : ℝ) ∧
        ((F * obsProd ρ Y (yScale X θ D 0) n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧
        HasCollision ρ (IJ ch) props n}) ≤ (108 * cMert) * A / Ys :=
    hAvg_pt_ch _ _ fun ch =>
      collision_discard_bound hpal hY hF hF_pr hYX hYs3 hYYs hYs_y0 hy0X (IJ ch)
        (fun r p hp => by
          have hb := insInt_mem_bounds hpal hC hD1 hX1 hθ.le hθ1 hyJ2 hyJH r.isLt (ch r) hp
          exact (mem_primesIoc (by linarith) (by linarith)).mpr ⟨hb.1, by linarith, hb.2.2.2.2.2.2.1⟩)
        (insInt_pairwise_disjoint hpal hC hD1 hX1 hθ.le hθ1 hyJ2 hyJH ch)
        δJ (fun r => (deltaL_pos r.val).le) (fun r => deltaL_le_one r.val)
  let Bnd (s : ℕ) : ℝ :=
    if s < s₀ then
      Real.exp (3 * cMert * (D : ℝ) * (LBand : ℝ) / 2) *
        Real.sqrt (tailHaar Q (Q.filter (fun q => q ≤ Y)) a)
    else
      Real.exp (-cExp * (s : ℝ)) + Real.exp (-cExp * Real.sqrt (Real.sqrt (s : ℝ)))
  have hAvg_win : ∀ i : Fin J,
      AvgCP ρ A k C X D J θ (fun ch props =>
        RefSum ρ Y F X (blockCut ρ A k C X θ D i.val (ch i)) (zPt X θ D i.val)
          (WinEv ρ Q a Y A k C X D s₀ J θ ch props i.val i.isLt)) ≤ Bnd i.val := fun i =>
    avgCP_win_le hpal hcont hreal hF hF_pr hC hD1 hX1 hs₀2 hθ.le hθ1 hyJ2 hyJHk hYyJ hcExp_gb hcExp_bd hQ i
  have hAvg_mrk : ∀ (j : ℕ) (hj : j ≤ J),
      AvgCP ρ A k C X D J θ (fun ch props =>
        RefSum ρ Y F X (yScale X θ D j) (yScale X θ D j)
          (MrkEv ρ Q a Y A k C X D s₀ J θ ch props j hj)) ≤ Bnd j := fun j hj =>
    avgCP_mrk_le hpal hcont hreal hF hF_pr hC hD1 hX1 hs₀2 hθ.le hθ1 hyJ2 hyJHk hYyJ hcExp_gb hcExp_bd hQ j hj
  have h1 := (le_of_eq (hAvg_const (logMass X (SurvSet ρ Q a Y A k C X D s₀ J α θ Cstar))).symm).trans
    (hAvg_mono _ _ fun ch props hp => surv_pointwise_bound hpal hreal hY hF hF_pr hYX hC hD4 hDB1 hX2
      hJ1 hθ hθ1 hYs2 hYYs hCstar0 hC0_B1 hC0_Cs hYs_yJ hyJ_lt hyJH hFyJ hF6_le hy0_B1 hQ ch props hp)
  rw [hAvg_add, hAvg_add, hAvg_add, hAvg_sum_fin, hAvg_sum_fin, hAvg_mul] at h1
  simp_rw [hAvg_mul] at h1
  have hterm_s : ∀ s : Fin J,
      (27 * cMert) * (1 + MWindow C₀ Cstar s.val) *
        AvgCP ρ A k C X D J θ (fun ch props =>
          RefSum ρ Y F X (blockCut ρ A k C X θ D s.val (ch s)) (zPt X θ D s.val)
            (WinEv ρ Q a Y A k C X D s₀ J θ ch props s.val s.isLt)) +
      (27 * cMert) * (1 + MMarker (RParam D) θ C₀ Cstar s.val) *
        AvgCP ρ A k C X D J θ (fun ch props =>
          RefSum ρ Y F X (yScale X θ D s.val) (yScale X θ D s.val)
            (MrkEv ρ Q a Y A k C X D s₀ J θ ch props s.val s.isLt.le)) ≤
      (54 * cMert) * Mtop * (1 + Real.log ((s.val : ℝ) + 2)) * Bnd s.val := by
    intro s
    have hlog : 0 ≤ Real.log ((s.val : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s.val])
    have hMw : 0 ≤ (27 * cMert) * (1 + MWindow C₀ Cstar s.val) := by
      dsimp [MWindow]; positivity
    have hMm : 0 ≤ (27 * cMert) * (1 + MMarker (RParam D) θ C₀ Cstar s.val) := by
      dsimp [MMarker]; positivity
    have hbn : 0 ≤ Bnd s.val := by dsimp [Bnd]; split_ifs <;> positivity
    calc _ ≤ (27 * cMert) * (1 + MWindow C₀ Cstar s.val) * Bnd s.val +
            (27 * cMert) * (1 + MMarker (RParam D) θ C₀ Cstar s.val) * Bnd s.val :=
          add_le_add (mul_le_mul_of_nonneg_left (hAvg_win s) hMw)
            (mul_le_mul_of_nonneg_left (hAvg_mrk s.val s.isLt.le) hMm)
      _ ≤ (27 * cMert) * (Mtop * (1 + Real.log ((s.val : ℝ) + 2))) * Bnd s.val +
            (27 * cMert) * (Mtop * (1 + Real.log ((s.val : ℝ) + 2))) * Bnd s.val :=
          add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM_win s.val) (by positivity)) hbn)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM_mrk s.val) (by positivity)) hbn)
      _ = _ := by ring
  have hsum_split : ∑ s : Fin J, (54 * cMert) * Mtop * (1 + Real.log ((s.val : ℝ) + 2)) * Bnd s.val =
      (∑ s ∈ Finset.range s₀, (54 * cMert) * Mtop * (1 + Real.log ((s : ℝ) + 2)) *
        (Real.exp (3 * cMert * (D : ℝ) * (LBand : ℝ) / 2) *
          Real.sqrt (tailHaar Q (Q.filter (fun q => q ≤ Y)) a))) +
      (∑ s ∈ Finset.Ico s₀ J, (54 * cMert) * Mtop * (1 + Real.log ((s : ℝ) + 2)) *
        (Real.exp (-cExp * (s : ℝ)) + Real.exp (-cExp * Real.sqrt (Real.sqrt (s : ℝ))))) := by
    rw [Fin.sum_univ_eq_sum_range (fun s => (54 * cMert) * Mtop * (1 + Real.log ((s : ℝ) + 2)) * Bnd s), ← Finset.sum_range_add_sum_Ico _ hs₀_lt_J.le]
    congr 1
    · exact Finset.sum_congr rfl fun s hs => by simp [Bnd, Finset.mem_range.mp hs]
    · exact Finset.sum_congr rfl fun s hs => by simp [Bnd, not_lt.mpr (Finset.mem_Ico.mp hs).1]
  have hsum_le := (Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm_s s).trans (le_of_eq hsum_split)
  rw [Finset.sum_add_distrib] at hsum_le
  have hlogJ : 0 ≤ 1 + Real.log ((J : ℝ) + 2) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (J : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) J])
    linarith
  have hterm_J : cTermConst Y F D Ys C₀ Cstar * (1 + Real.log ((J : ℝ) + 2)) *
      AvgCP ρ A k C X D J θ (fun ch props =>
        RefSum ρ Y F X (yScale X θ D J) (yScale X θ D J)
          (MrkEv ρ Q a Y A k C X D s₀ J θ ch props J le_rfl)) ≤
      cTermConst Y F D Ys C₀ Cstar * (1 + Real.log ((J : ℝ) + 2)) *
        (Real.exp (-cExp * (J : ℝ)) + Real.exp (-cExp * Real.sqrt (Real.sqrt (J : ℝ)))) := by
    have hm := hAvg_mrk J le_rfl
    simp only [Bnd, not_lt.mpr hs₀_lt_J.le, ↓reduceIte] at hm
    exact mul_le_mul_of_nonneg_left hm (mul_nonneg hcTerm_nn hlogJ)
  linarith

private lemma uniform_tail_sum_bounds {Mtop cExp Kexp Cref cTerm τ ε : ℝ}
    {D s₀ J : ℕ} (hMtop : 0 ≤ Mtop) (hcExp : 0 < cExp) (hKexp : 0 < Kexp)
    (hCref : 0 < Cref) (hcTerm : 0 ≤ cTerm) (hε : 0 < ε)
    (hs₀2 : 2 ≤ s₀) (hJ1 : 1 ≤ J) (hτ : τ ≤ (ε / (8 * Cref)) ^ 2)
    (hCref_eq : Cref = (54 * cMert) * Mtop * (1 + Real.log ((s₀ : ℝ) + 2)) *
      (s₀ : ℝ) * Real.exp (3 * cMert * (D : ℝ) * (LBand : ℝ) / 2))
    (hKexp_eq : Kexp = 6 * (Nat.factorial 12 : ℝ) / cExp ^ 12)
    (htail_eps : (54 * cMert) * Mtop * Kexp * (2 / (s₀ : ℝ)) ≤ ε / 8)
    (hJ_big : 8 * (cTerm + 1) * Kexp / ε < (J : ℝ)) :
    (∑ s ∈ Finset.range s₀, (54 * cMert) * Mtop * (1 + Real.log ((s : ℝ) + 2)) *
      (Real.exp (3 * cMert * (D : ℝ) * (LBand : ℝ) / 2) * Real.sqrt τ)) +
    (∑ s ∈ Finset.Ico s₀ J, (54 * cMert) * Mtop * (1 + Real.log ((s : ℝ) + 2)) *
      (Real.exp (-cExp * (s : ℝ)) + Real.exp (-cExp * Real.sqrt (Real.sqrt (s : ℝ))))) +
    cTerm * (1 + Real.log ((J : ℝ) + 2)) *
      (Real.exp (-cExp * (J : ℝ)) + Real.exp (-cExp * Real.sqrt (Real.sqrt (J : ℝ)))) ≤
    3 * (ε / 8) := by
  have hcm := cMert_pos
  have hb6 : ∑ s ∈ Finset.range s₀, (54 * cMert) * Mtop * (1 + Real.log ((s : ℝ) + 2)) *
      (Real.exp (3 * cMert * (D : ℝ) * (LBand : ℝ) / 2) * Real.sqrt τ) ≤ ε / 8 := by
    calc _ ≤ ∑ _s ∈ Finset.range s₀, (54 * cMert) * Mtop * (1 + Real.log ((s₀ : ℝ) + 2)) *
            (Real.exp (3 * cMert * (D : ℝ) * (LBand : ℝ) / 2) * Real.sqrt τ) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hlog : Real.log ((s : ℝ) + 2) ≤ Real.log ((s₀ : ℝ) + 2) :=
            Real.log_le_log (by positivity)
              (by exact_mod_cast (by have := Finset.mem_range.mp hs; omega : s + 2 ≤ s₀ + 2))
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      _ = Cref * Real.sqrt τ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hCref_eq]; ring
      _ ≤ Cref * Real.sqrt ((ε / (8 * Cref)) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hτ) hCref.le
      _ = Cref * (ε / (8 * Cref)) := by rw [Real.sqrt_sq (by positivity)]
      _ = ε / 8 := by field_simp [hCref.ne']
  have hb7 : ∑ s ∈ Finset.Ico s₀ J, (54 * cMert) * Mtop * (1 + Real.log ((s : ℝ) + 2)) *
      (Real.exp (-cExp * (s : ℝ)) + Real.exp (-cExp * Real.sqrt (Real.sqrt (s : ℝ)))) ≤ ε / 8 := by
    calc _ ≤ ∑ s ∈ Finset.Ico s₀ J, (54 * cMert) * Mtop * (Kexp * ((s : ℝ) ^ 2)⁻¹) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have h1 := log_add_two_mul_exp_tail_le hcExp (show 1 ≤ s by have := (Finset.mem_Ico.mp hs).1; omega)
          rw [← hKexp_eq, div_eq_mul_inv] at h1
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (54 * cMert) * Mtop * Kexp * ∑ s ∈ Finset.Ico s₀ J, ((s : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (54 * cMert) * Mtop * Kexp * (2 / (s₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le hs₀2) (by positivity)
      _ ≤ ε / 8 := htail_eps
  have hb8 : cTerm * (1 + Real.log ((J : ℝ) + 2)) *
      (Real.exp (-cExp * (J : ℝ)) + Real.exp (-cExp * Real.sqrt (Real.sqrt (J : ℝ)))) ≤ ε / 8 := by
    have hJr1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
    have hJr0 : (0 : ℝ) < (J : ℝ) := by linarith
    have hJ2 := (div_lt_iff₀ hε).mp hJ_big
    calc _ = cTerm * ((1 + Real.log ((J : ℝ) + 2)) *
            (Real.exp (-cExp * (J : ℝ)) + Real.exp (-cExp * Real.sqrt (Real.sqrt (J : ℝ))))) := by ring
      _ ≤ cTerm * (Kexp / (J : ℝ) ^ 2) := by
          have h1 := log_add_two_mul_exp_tail_le hcExp hJ1
          rw [← hKexp_eq] at h1
          exact mul_le_mul_of_nonneg_left h1 hcTerm
      _ ≤ (cTerm + 1) * Kexp / (J : ℝ) := by
          rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hJr0) hJr0]
          have h1 : cTerm * Kexp * (J : ℝ) ≤ cTerm * Kexp * (J : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          have h2 : 0 ≤ Kexp * (J : ℝ) ^ 2 := by positivity
          linarith
      _ ≤ ε / 8 := by rw [div_le_div_iff₀ hJr0 (by norm_num)]; linarith
  linarith

set_option maxHeartbeats 400000 in
/-- Uniform reduced tail estimate (main proposition driving Sections 1 and 4–6 of `25/9kdyj4`):
given `(A, k, C)` and `ε > 0`, there is `τ₀ > 0` (independent of `Y, F, X, Q, a, ρ`) such that
for every `Y ≥ 2` and `Y`-smooth `F ≥ 1`, all sufficiently large `X` satisfy
`logMass X (delayedHit Q a \ fullCong (Q.filter (· ≤ Y)) a) ≤ ε` whenever `(Q, a)` is
`Y, F`-reduced, supported in `[1, X]`, realized by `ρ`, and has `tailHaar ≤ τ₀`. -/
theorem uniform_reduced_tail_bound (A : ℝ) (k C : ℕ) (hA : 0 ≤ A) (hC : 1 ≤ C) :
    ∀ ε > 0, ∃ τ₀ > 0, ∀ (Y F : ℕ), 2 ≤ Y → 1 ≤ F → (∀ p ∈ F.primeFactors, p ≤ Y) →
      ∃ X₀ : ℕ, ∀ (X : ℕ) (Q : Finset ℕ) (a : ℕ → ℤ) (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ),
        X₀ ≤ X →
        HasBoundedPrimePalette ρ A →
        HasBoundedContinuations ρ k C →
        (∀ q ∈ Q, q ≤ X ∧ IsReducedModulus Y F q) →
        Realizes ρ (Q : Set ℕ) a →
        tailHaar Q (Q.filter (fun q => q ≤ Y)) a ≤ τ₀ →
        logMass X (delayedHit (Q : Set ℕ) a \ fullCong (Q.filter (fun q => q ≤ Y)) a) ≤ ε := by
  intro ε hε
  obtain ⟨D, hD8, hDB1, hD_mean⟩ := exists_good_D A k hC
  have hD1 : 1 ≤ D := by omega
  have hD4 : 4 ≤ D := by omega
  have hκ : 0 < kappaParam A k C := kappaParam_pos A k hC
  have hB1_pos : (0 : ℝ) < (B1 A : ℝ) := by exact_mod_cast (by unfold B1; omega : 0 < B1 A)
  have hcm := cMert_pos
  let α : ℝ := min (1 / 2) (ε / 16)
  have hα : 0 < α := lt_min (by norm_num) (by linarith)
  have hα1 : α ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hα_eps : α ≤ ε / 16 := min_le_right _ _
  let θ : ℝ := min (1 / 2) (min (α / 4) (min (α / (B1 A : ℝ)) (α * ε / (144 * (4 * A + 2)))))
  have hθ : 0 < θ := lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have h4θ : 4 * θ ≤ α := by
    have h : θ ≤ α / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hB1θ : (B1 A : ℝ) * θ ≤ α := by
    have h : θ ≤ α / (B1 A : ℝ) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (le_div_iff₀' hB1_pos).mp h
  have hθ_sy : 18 * (4 * A + 2) * θ / α ≤ ε / 8 := by
    have h : θ ≤ α * ε / (144 * (4 * A + 2)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 144 * (4 * A + 2) by linarith)).mp h
    rw [div_le_div_iff₀ hα (by norm_num)]; linarith
  let Cstar : ℝ := max 2 (Real.log (432 * cMert * cMGF A / ε) + 1)
  have hCstar2 : 2 ≤ Cstar := le_max_left _ _
  have hCstar0 : 0 ≤ Cstar := by linarith
  have hGW_eps : (54 * cMert) * (cMGF A * Real.exp (-Cstar)) ≤ ε / 8 := by
    have hmgf := cMGF_pos A
    have hgt : Real.log (432 * cMert * cMGF A / ε) ≤ Cstar := by
      linarith [le_max_right 2 (Real.log (432 * cMert * cMGF A / ε) + 1)]
    have hexp := Real.exp_le_exp.mpr hgt
    rw [Real.exp_log (by positivity)] at hexp
    rw [Real.exp_neg]
    have h1 := (div_le_iff₀ hε).mp hexp
    have h2 : (Real.exp Cstar)⁻¹ * (432 * cMert * cMGF A) ≤ (Real.exp Cstar)⁻¹ * (Real.exp Cstar * ε) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.exp_pos Cstar).le)
    rw [inv_mul_cancel_left₀ (Real.exp_pos Cstar).ne'] at h2
    linarith
  let C₀ : ℝ := max (B1 A : ℝ) (2 * (1 + Cstar))
  have hC0_B1 : (B1 A : ℝ) ≤ C₀ := le_max_left _ _
  have hC0_Cs : 2 * (1 + Cstar) ≤ C₀ := le_max_right _ _
  have hC0_nn : 0 ≤ C₀ := le_trans (by positivity) hC0_B1
  let Mtop : ℝ := (RParam D : ℝ) * C₀ + 1 + Cstar + θ⁻¹ + (LBand : ℝ) * (C₀ + 1 + Cstar) + 1
  have hMtop_pos : 1 ≤ Mtop := by
    dsimp [Mtop]
    have h1 : 0 ≤ θ⁻¹ := (inv_pos.mpr hθ).le
    have h2 : 0 ≤ (RParam D : ℝ) * C₀ := by positivity
    have h3 : 0 ≤ (LBand : ℝ) * (C₀ + 1 + Cstar) := by positivity
    linarith
  let cExp : ℝ := min ((1 - Real.log 2) * kappaParam A k C / (2 * (D : ℝ))) (c2Param A k C D)
  have hcExp : 0 < cExp := lt_min
    (div_pos (mul_pos one_sub_log_two_pos hκ) (by positivity)) (c2Param_pos A hC hD1)
  let Kexp : ℝ := 6 * (Nat.factorial 12 : ℝ) / cExp ^ 12
  have hKexp : 0 < Kexp := by
    have : (0 : ℝ) < (Nat.factorial 12 : ℝ) := by exact_mod_cast Nat.factorial_pos 12
    positivity
  let Kz5 : ℝ := (54 * cMert) * (768 * (12 * A + 3) * (D : ℝ) ^ 2 / kappaParam A k C ^ 2)
  let s₀ : ℕ := max 2 (max (Nat.ceil (8 * Kz5 / ε) + 1)
    (Nat.ceil (864 * cMert * Mtop * Kexp / ε) + 1))
  have hs₀2 : 2 ≤ s₀ := le_max_left _ _
  have hs₀1 : 1 ≤ s₀ := by omega
  have hs₀r : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast hs₀1
  have hZ5_eps : (54 * cMert) * (768 * (12 * A + 3) * (D : ℝ) ^ 2 /
      (kappaParam A k C ^ 2 * (s₀ : ℝ))) ≤ ε / 8 := by
    have h1 : 8 * Kz5 / ε < (s₀ : ℝ) := by
      have hc := Nat.le_ceil (8 * Kz5 / ε)
      have hs : (Nat.ceil (8 * Kz5 / ε) : ℝ) + 1 ≤ (s₀ : ℝ) := by
        exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    have heq : (54 * cMert) * (768 * (12 * A + 3) * (D : ℝ) ^ 2 /
        (kappaParam A k C ^ 2 * (s₀ : ℝ))) = Kz5 / (s₀ : ℝ) := by dsimp [Kz5]; ring
    rw [heq, div_le_div_iff₀ hs₀r (by norm_num)]; linarith
  have htail_eps : (54 * cMert) * Mtop * Kexp * (2 / (s₀ : ℝ)) ≤ ε / 8 := by
    have h1 : 864 * cMert * Mtop * Kexp / ε < (s₀ : ℝ) := by
      have hc := Nat.le_ceil (864 * cMert * Mtop * Kexp / ε)
      have hs : (Nat.ceil (864 * cMert * Mtop * Kexp / ε) : ℝ) + 1 ≤ (s₀ : ℝ) := by
        exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
      linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    rw [show (54 * cMert) * Mtop * Kexp * (2 / (s₀ : ℝ)) =
      (108 * cMert * Mtop * Kexp) / (s₀ : ℝ) by ring, div_le_div_iff₀ hs₀r (by norm_num)]
    linarith
  let Cref : ℝ := (54 * cMert) * Mtop * (1 + Real.log ((s₀ : ℝ) + 2)) *
    (s₀ : ℝ) * Real.exp (3 * cMert * (D : ℝ) * (LBand : ℝ) / 2)
  have hCref : 0 < Cref := by
    dsimp [Cref]; have : 0 ≤ Real.log ((s₀ : ℝ) + 2) := Real.log_nonneg (by linarith); positivity
  have hM_win : ∀ i : ℕ, 1 + MWindow C₀ Cstar i ≤ Mtop * (1 + Real.log ((i : ℝ) + 2)) := fun i => by
    have hl : 0 ≤ Real.log ((i : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])
    have hR : 0 ≤ (RParam D : ℝ) * C₀ := by positivity
    have hti : 0 ≤ θ⁻¹ := (inv_pos.mpr hθ).le
    have hprod : 0 ≤ ((RParam D : ℝ) * C₀ + 1 + Cstar + θ⁻¹ + 1) * Real.log ((i : ℝ) + 2) := by positivity
    dsimp [MWindow, Mtop]; linarith
  have hM_mrk : ∀ j : ℕ, 1 + MMarker (RParam D) θ C₀ Cstar j ≤ Mtop * (1 + Real.log ((j : ℝ) + 2)) := fun j => by
    have hl : 0 ≤ Real.log ((j : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hL : 0 ≤ (LBand : ℝ) * (C₀ + 1 + Cstar) := by positivity
    have hti : 0 ≤ θ⁻¹ := (inv_pos.mpr hθ).le
    have hprod : 0 ≤ (1 + (LBand : ℝ) * (C₀ + 1 + Cstar) + θ⁻¹) * Real.log ((j : ℝ) + 2) := by positivity
    dsimp [MMarker, Mtop]; linarith
  refine ⟨(ε / (8 * Cref)) ^ 2, by positivity, ?_⟩
  intro Y F hY hF hF_pr
  let Ys : ℝ := max (max 3 (max (Y : ℝ) (F : ℝ)))
    (max (4 * ((HParam A k C + k : ℕ) : ℝ)) (Nat.ceil (864 * cMert * (A + 1) / ε) + 1 : ℕ))
  have hYs3 : 3 ≤ Ys := (le_max_left _ _).trans (le_max_left _ _)
  have hYs2 : 2 ≤ Ys := by linarith
  have hYYs : (Y : ℝ) ≤ Ys := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hFYs : (F : ℝ) ≤ Ys := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hYsHk : 4 * ((HParam A k C + k : ℕ) : ℝ) ≤ Ys := (le_max_left _ _).trans (le_max_right _ _)
  have hcoll_eps : (108 * cMert) * A / Ys ≤ ε / 8 := by
    have h1 : 864 * cMert * (A + 1) / ε < Ys := by
      have hc := Nat.le_ceil (864 * cMert * (A + 1) / ε)
      have hy : ((Nat.ceil (864 * cMert * (A + 1) / ε) + 1 : ℕ) : ℝ) ≤ Ys :=
        (le_max_right _ _).trans (le_max_right _ _)
      push_cast at hy; linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  let cTerm : ℝ := cTermConst Y F D Ys C₀ Cstar
  have hcTerm_nn : 0 ≤ cTerm := by
    dsimp [cTerm, cTermConst]; have : 0 ≤ Real.log Ys := Real.log_nonneg (by linarith); positivity
  let J₁ : ℕ := max (s₀ + 1) (Nat.ceil (8 * (cTerm + 1) * Kexp / ε) + 1)
  have hJ₁_gt : s₀ < J₁ := Nat.lt_of_succ_le (le_max_left _ _)
  let Lneed : ℝ := max (max (16 / ε) (2 / α))
    (max (6 * Real.log (F : ℝ) / α) (Real.log Ys * (RParam D : ℝ) ^ J₁ / θ))
  obtain ⟨Nlog, _, hNlog⟩ := exists_log_gt Lneed
  refine ⟨max (max 3 Y) Nlog, ?_⟩
  intro X Q a ρ hX hpal hcont hQ hreal htau
  have hX3 : 3 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hYX : Y ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hlogX : Lneed < Real.log (X : ℝ) := hNlog X ((le_max_right _ _).trans hX)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hinv_logX : 1 / Real.log (X : ℝ) ≤ ε / 16 := by
    have h1 : 16 / ε < Real.log (X : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hlogX
    have h2 := (div_lt_iff₀ hε).mp h1
    rw [div_le_div_iff₀ hlogX_pos (by norm_num)]; linarith
  have hlogX_α : 2 / α ≤ Real.log (X : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hlogX.le
  have hF6_le : (F : ℝ) ^ 6 ≤ Real.exp (Real.log (X : ℝ) * α) := by
    have h1 : 6 * Real.log (F : ℝ) / α ≤ Real.log (X : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlogX.le
    have h2 := (div_le_iff₀ hα).mp h1
    have hFr : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr hF
    calc (F : ℝ) ^ 6 = Real.exp (((6 : ℕ) : ℝ) * Real.log (F : ℝ)) := by
          rw [Real.exp_natCast_mul, Real.exp_log hFr]
      _ ≤ Real.exp (Real.log (X : ℝ) * α) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have hRpos : (0 : ℝ) < (RParam D : ℝ) ^ J₁ := by
    have : 2 ≤ RParam D := RParam_ge_two hD1; positivity
  have hYs_J₁ : Ys ≤ yScale X θ D J₁ := by
    unfold yScale
    have h1 : Real.log Ys * (RParam D : ℝ) ^ J₁ / θ ≤ Real.log (X : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hlogX.le
    have h2 := (div_le_iff₀ hθ).mp h1
    have h3 : Real.log Ys ≤ Real.log (X : ℝ) * θ / (RParam D : ℝ) ^ J₁ :=
      (le_div_iff₀ hRpos).mpr (by linarith)
    calc Ys = Real.exp (Real.log Ys) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Real.log (X : ℝ) * θ / (RParam D : ℝ) ^ J₁) := Real.exp_le_exp.mpr h3
  have hYs_y0 : Ys ≤ yScale X θ D 0 :=
    hYs_J₁.trans (yScale_antitone hX1 hθ.le hD1 (Nat.zero_le J₁))
  set J := JScale X θ D Ys
  have hJ_ge : J₁ ≤ J := JScale_ge_of_le hX1 hD1 hθ.le hYs2 hYs_J₁
  have hs₀_lt_J : s₀ < J := lt_of_lt_of_le hJ₁_gt hJ_ge
  have hJ1 : 1 ≤ J := by omega
  obtain ⟨hYs_yJ, _⟩ := JScale_spec hD1 hYs2 hYs_y0
  have hyJ_lt : yScale X θ D J < Ys ^ (RParam D) := yScale_J_lt hD1 hYs2 hYs_y0
  have hyJHk : 4 * ((HParam A k C + k : ℕ) : ℝ) ≤ yScale X θ D J := hYsHk.trans hYs_yJ
  have hYyJ : (Y : ℝ) ≤ yScale X θ D J := hYYs.trans hYs_yJ
  have hFyJ : (F : ℝ) ≤ yScale X θ D J := hFYs.trans hYs_yJ
  set y₀ := yScale X θ D 0
  have hy₀_eq : y₀ = Real.exp (Real.log (X : ℝ) * θ) := yScale_zero hX1 θ D
  have hYy0 : (Y : ℝ) ≤ y₀ := hYYs.trans hYs_y0
  have hy0X : y₀ ≤ (X : ℝ) := yScale_zero_le_X hX1 hθ1 D
  have hy0_B1 : y₀ ^ B1 A ≤ Real.exp (Real.log (X : ℝ) * α) := by
    rw [hy₀_eq, ← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr (by have h := mul_le_mul_of_nonneg_left hB1θ hlogX_pos.le; linarith)
  have hbase_conds : ∀ n : ℕ, Real.exp (Real.log (X : ℝ) * α) ≤ (n : ℝ) →
      (obsProd ρ Y y₀ n : ℝ) ^ 3 ≤ (n : ℝ) →
      y₀ ^ B1 A ≤ (n : ℝ) ∧ ((F * obsProd ρ Y y₀ n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
    intro n hnα hnS
    refine ⟨hy0_B1.trans hnα, ?_⟩
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow : ((F * obsProd ρ Y y₀ n : ℕ) : ℝ) ^ 6 ≤ (Real.sqrt (n : ℝ)) ^ 6 := by
      push_cast
      calc ((F : ℝ) * (obsProd ρ Y y₀ n : ℝ)) ^ 6
          = (F : ℝ) ^ 6 * ((obsProd ρ Y y₀ n : ℝ) ^ 3) ^ 2 := by ring
        _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul (hF6_le.trans hnα)
            (pow_le_pow_left₀ (by positivity) hnS 2) (by positivity) hn0
        _ = ((Real.sqrt (n : ℝ)) ^ 2) ^ 3 := by rw [Real.sq_sqrt hn0]; ring
        _ = (Real.sqrt (n : ℝ)) ^ 6 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (Real.sqrt_nonneg _) hpow
  let E_all := delayedHit (Q : Set ℕ) a \ fullCong (Q.filter (fun q => q ≤ Y)) a
  let E_small : Set ℕ := {n | (n : ℝ) < Real.exp (Real.log (X : ℝ) * α)}
  let E_bigS : Set ℕ := {n | Real.exp (Real.log (X : ℝ) * α) ≤ (n : ℝ) ∧
    (n : ℝ) < (obsProd ρ Y y₀ n : ℝ) ^ 3}
  let E_badW : Set ℕ := {n | y₀ ^ B1 A ≤ (n : ℝ) ∧
    ((F * obsProd ρ Y y₀ n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧
    ¬ IsGoodW X θ D Y Cstar J (obsPat ρ (primesIoc (Y : ℝ) y₀) n)}
  let E_badZ5 : Set ℕ := {n | y₀ ^ B1 A ≤ (n : ℝ) ∧
    ((F * obsProd ρ Y y₀ n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧
    ¬ IsGoodZ5 A k C X θ D Y s₀ J (obsPat ρ (primesIoc (Y : ℝ) y₀) n)}
  have hb1 : logMass X E_small ≤ ε / 8 :=
    (logMass_small_n hX2 hα.le).trans (by linarith)
  have hb2 : logMass X E_bigS ≤ ε / 8 :=
    (logMass_large_Sy0 hpal hY hX3 hα hα1 hθ h4θ hlogX_α hy₀_eq hYy0).trans hθ_sy
  have hb3 : logMass X E_badW ≤ ε / 8 := by
    have h1 := domination_y0_event hpal hY hF hF_pr hYX hYy0 hy0X
      (fun σ => ¬ IsGoodW X θ D Y Cstar J σ)
    have h2 := patWeight_not_isGoodW_le hpal hY hX1 hD1 hθ.le hCstar2 hYyJ
    dsimp only at h1
    refine (h1.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun σ _ => by
      by_cases h : IsGoodW X θ D Y Cstar J σ <;> simp [h, y₀]).trans h2) (by positivity))).trans hGW_eps
  have hb4 : logMass X E_badZ5 ≤ ε / 8 := by
    have h1 := domination_y0_event hpal hY hF hF_pr hYX hYy0 hy0X
      (fun σ => ¬ IsGoodZ5 A k C X θ D Y s₀ J σ)
    have h2 := patWeight_not_isGoodZ5_le hpal hC hD1 hY hX1 hθ hs₀1 hYyJ hD_mean
    dsimp only at h1 h2
    refine (h1.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun σ _ => by
      by_cases h : IsGoodZ5 A k C X θ D Y s₀ J σ <;> simp [h, y₀]).trans h2) (by positivity))).trans hZ5_eps
  have hsurv := surv_avg_bound (α := α) (Ys := Ys) (Mtop := Mtop) (cExp := cExp)
    hpal hcont hreal hY hF hF_pr hYX hC hD4 hDB1 hX2 hs₀2 hs₀_lt_J hθ hθ1 hYs3 hYYs
    hCstar0 hC0_B1 hC0_Cs hYs_yJ hyJ_lt hyJHk hFyJ hF6_le hy0_B1 hM_win hM_mrk
    (min_le_left _ _) (min_le_right _ _) hQ
  have hJ_big : 8 * (cTerm + 1) * Kexp / ε < (J : ℝ) := by
    have hc := Nat.le_ceil (8 * (cTerm + 1) * Kexp / ε)
    have hj : (Nat.ceil (8 * (cTerm + 1) * Kexp / ε) : ℝ) + 1 ≤ (J : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans hJ_ge
    linarith
  have hb68 := uniform_tail_sum_bounds (by linarith : 0 ≤ Mtop) hcExp hKexp hCref hcTerm_nn hε
    hs₀2 hJ1 htau rfl rfl htail_eps hJ_big
  dsimp only [cTerm] at hb68
  have hfinal : logMass X E_all ≤ logMass X E_small + logMass X E_bigS +
      logMass X E_badW + logMass X E_badZ5 +
      logMass X (SurvSet ρ Q a Y A k C X D s₀ J α θ Cstar) := by
    refine logMass_subset_five X _ _ _ _ _ _ fun n _ hn => ?_
    by_cases h1 : (n : ℝ) < Real.exp (Real.log (X : ℝ) * α)
    · exact Or.inl h1
    push Not at h1
    by_cases h2 : (n : ℝ) < (obsProd ρ Y y₀ n : ℝ) ^ 3
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    push Not at h2
    by_cases h3 : IsGoodW X θ D Y Cstar J (obsPat ρ (primesIoc (Y : ℝ) y₀) n)
    · by_cases h4 : IsGoodZ5 A k C X θ D Y s₀ J (obsPat ρ (primesIoc (Y : ℝ) y₀) n)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hn, h1, h2, h3, h4⟩)))
      · obtain ⟨a1, a2⟩ := hbase_conds n h1 h2; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a1, a2, h4⟩)))
    · obtain ⟨a1, a2⟩ := hbase_conds n h1 h2; exact Or.inr (Or.inr (Or.inl ⟨a1, a2, h3⟩))
  linarith

end Erdos25Kdyj4
