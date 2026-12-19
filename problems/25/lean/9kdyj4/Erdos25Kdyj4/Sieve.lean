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

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: General Selberg Sieve, Arithmetic Domination `(4)`, and True Law `ν`

Proves:
1. `selberg_sieve_multi`: explicit upper-bound Selberg sieve avoiding `k_p ≤ r_p`
   forbidden residues per prime `p ≤ z` in any integer interval `[a, a + H)` with
   `H ≥ z^{B₀(A)}`, giving count `≤ 3 H ∏_{p ≤ z} (1 - k_p / p)`.
2. `dyadic_sieve_count`: single-dyadic-scale count on `[N D, 2 N D)` fixing high
   digits on `d`, residue `r₀ mod F`, and observed low pattern `σ` on `(Y, z]`.
3. `domination_low_high`: inequality `(4)` of Section 2.
4. `domination_y0`: the `d = 1` domination through `y₀` used in Section 4.
5. `sum_nu_testMatches_eq_tailHaar`: exact identification `𝔼_ν[f] = tailHaar Q Q_Y a`.
-/

@[expose] public section

open scoped BigOperators Classical
open Erdos25Arith

namespace Erdos25Kdyj4

/-! ### 1. Sieve exponents and Möbius inclusion-exclusion on `Finset` -/

/-- Selberg sieve exponent `B₀(A) = 64 ⌈A⌉ + 16`. -/
noncomputable def B0 (A : ℝ) : ℕ :=
  64 * Nat.ceil A + 16

/-- Domination exponent `B₁(A) = 2 B₀(A) + 8`. -/
noncomputable def B1 (A : ℝ) : ℕ :=
  2 * B0 A + 8

private lemma sum_powerset_neg_one {α : Type*} [DecidableEq α] (U : Finset α) :
    ∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card = if U = ∅ then 1 else 0 := by
  have h := sum_powerset_prod U (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ))
  have hlhs : ∑ S ∈ U.powerset, ∏ x ∈ U, (if x ∈ S then (-1 : ℝ) else 1) =
      ∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS)]
  rw [hlhs] at h
  rw [h]
  split_ifs with hU
  · simp [hU]
  · obtain ⟨u, hu⟩ := Finset.ne_empty_iff_nonempty.mp hU
    exact Finset.prod_eq_zero hu (by norm_num)

private lemma sum_powerset_between_neg_one {α : Type*} [DecidableEq α] {L T : Finset α}
    (hLT : L ⊆ T) :
    ∑ S ∈ T.powerset.filter (fun S => L ⊆ S), (-1 : ℝ) ^ S.card =
      if L = T then (-1 : ℝ) ^ L.card else 0 := by
  have hbij : ∑ S ∈ T.powerset.filter (fun S => L ⊆ S), (-1 : ℝ) ^ S.card =
      ∑ U ∈ (T \ L).powerset, (-1 : ℝ) ^ (L.card + U.card) := by
    refine Finset.sum_nbij' (fun S => S \ L) (fun U => L ∪ U) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) le_rfl)
    · intro U hU
      have hUT := Finset.mem_powerset.mp hU
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset hLT (hUT.trans Finset.sdiff_subset)), Finset.subset_union_left⟩
    · intro S hS
      exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS).2
    · intro U hU
      have hUT := Finset.mem_powerset.mp hU
      rw [Finset.union_sdiff_cancel_left (Finset.disjoint_left.mpr fun x hxL hxU =>
        (Finset.mem_sdiff.mp (hUT hxU)).2 hxL)]
    · intro S hS
      have hLS := (Finset.mem_filter.mp hS).2
      rw [Finset.card_sdiff_of_subset hLS, Nat.add_sub_cancel' (Finset.card_le_card hLS)]
  rw [hbij]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, sum_powerset_neg_one]
  split_ifs with h1 h2 h2
  · simp [h2]
  · exact absurd (Finset.Subset.antisymm hLT (Finset.sdiff_eq_empty_iff_subset.mp h1)) h2
  · exact absurd (h2 ▸ Finset.sdiff_self L) h1
  · simp

private lemma card_crt_Ico_forb (a : ℤ) (H : ℕ) {M : Finset ℕ} (hM : ∀ p ∈ M, Nat.Prime p)
    (forb : ℕ → Finset ℕ) (hforb : ∀ p ∈ M, forb p ⊆ Finset.range p) :
    |(((Finset.Ico a (a + (H : ℤ))).filter
        (fun u => ∀ p ∈ M, (u % (p : ℤ)).toNat ∈ forb p)).card : ℝ) -
      (H : ℝ) * ∏ p ∈ M, ((forb p).card : ℝ) / (p : ℝ)| ≤
      ∏ p ∈ M, ((forb p).card : ℝ) := by
  set m := M.prod id
  have hm_pos : 0 < m := prod_primes_pos hM
  have hmz_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm_pos
  set R := (Finset.range m).filter (fun r => ∀ p ∈ M, r % p ∈ forb p)
  have hRcard : R.card = ∏ p ∈ M, (forb p).card := card_crt_primes hM forb hforb
  have hR_disj : Set.PairwiseDisjoint (R : Set ℕ)
      (fun r => (Finset.Ico a (a + (H : ℤ))).filter (fun u => (u % (m : ℤ)).toNat = r)) := by
    intro r₁ _ r₂ _ hne
    exact Finset.disjoint_left.mpr fun u h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hR_eq : (Finset.Ico a (a + (H : ℤ))).filter
      (fun u => ∀ p ∈ M, (u % (p : ℤ)).toNat ∈ forb p) =
      R.biUnion (fun r => (Finset.Ico a (a + (H : ℤ))).filter (fun u => (u % (m : ℤ)).toNat = r)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion, R, Finset.mem_range]
    have hmod_nn : 0 ≤ u % (m : ℤ) := Int.emod_nonneg u hmz_pos.ne'
    have hmod_lt : u % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos u hmz_pos
    have hproj : ∀ p ∈ M, (u % (m : ℤ)).toNat % p = (u % (p : ℤ)).toNat := by
      intro p hp
      have hpd : (p : ℤ) ∣ (m : ℤ) := Nat.cast_dvd_cast (Finset.dvd_prod_of_mem id hp)
      have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr (hM p hp).pos
      have h1 : (((u % (m : ℤ)).toNat % p : ℕ) : ℤ) = (u % (m : ℤ)) % (p : ℤ) := by
        rw [Int.natCast_emod, Int.toNat_of_nonneg hmod_nn]
      rw [Int.emod_emod_of_dvd u hpd] at h1
      have h2 := Int.emod_nonneg u hp_pos.ne'
      omega
    constructor
    · rintro ⟨huI, huf⟩
      exact ⟨(u % (m : ℤ)).toNat, ⟨by omega, fun p hp => by rw [hproj p hp]; exact huf p hp⟩, huI, rfl⟩
    · rintro ⟨r, ⟨_, hrf⟩, huI, rfl⟩
      exact ⟨huI, fun p hp => by rw [← hproj p hp]; exact hrf p hp⟩
  have hfiber : ∀ r ∈ R,
      (((Finset.Ico a (a + (H : ℤ))).filter (fun u => (u % (m : ℤ)).toNat = r)).card : ℝ) =
      (((Finset.Ico (a - (r : ℤ)) ((a - (r : ℤ)) + (H : ℤ))).filter
        (fun v => (m : ℤ) ∣ v)).card : ℝ) := by
    intro r hr
    have hr_lt : r < m := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    congr 1
    refine Finset.card_bij (fun u _ => u - (r : ℤ)) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, hur⟩
      rcases Finset.mem_Ico.mp huI with ⟨h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      have hmod_nn := Int.emod_nonneg u hmz_pos.ne'
      have hum : u % (m : ℤ) = (r : ℤ) := by omega
      exact ⟨u / (m : ℤ), by have := Int.emod_add_mul_ediv u (m : ℤ); omega⟩
    · intro u₁ _ u₂ _ heq; omega
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvI, hvd⟩
      rcases Finset.mem_Ico.mp hvI with ⟨h1, h2⟩
      refine ⟨v + (r : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      have hmod : (v + (r : ℤ)) % (m : ℤ) = (r : ℤ) := by
        rcases hvd with ⟨q, rfl⟩
        rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr_lt)]
      omega
  have hmain_eq : (H : ℝ) * ∏ p ∈ M, ((forb p).card : ℝ) / (p : ℝ) =
      ∑ _r ∈ R, (H : ℝ) / (m : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hRcard, Nat.cast_prod, Finset.prod_div_distrib]
    simp only [m, Nat.cast_prod, id_eq]; ring
  rw [hR_eq, Finset.card_biUnion hR_disj, Nat.cast_sum, hmain_eq, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ R, ((((Finset.Ico a (a + (H : ℤ))).filter
          (fun u => (u % (m : ℤ)).toNat = r)).card : ℝ) - (H : ℝ) / (m : ℝ))|
      ≤ ∑ r ∈ R, |(((Finset.Ico a (a + (H : ℤ))).filter
          (fun u => (u % (m : ℤ)).toNat = r)).card : ℝ) - (H : ℝ) / (m : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (1 : ℝ) := Finset.sum_le_sum fun r hr => by
        rw [hfiber r hr]; exact abs_card_multiples_Ico_sub_le_one (a - r) H m hm_pos
    _ = ∏ p ∈ M, ((forb p).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hRcard, Nat.cast_prod]

private lemma prod_one_add_inv_h {P₀ : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ p ∈ P₀, 0 < g p ∧ g p < 1) {M : Finset ℕ} (hM : M ⊆ P₀) :
    (∏ p ∈ M, g p)⁻¹ = ∑ L ∈ M.powerset, (∏ p ∈ L, g p / (1 - g p))⁻¹ := by
  have h := sum_powerset_prod M (fun p => (g p / (1 - g p))⁻¹) (fun _ => (1 : ℝ))
  have hlhs : ∑ L ∈ M.powerset, ∏ x ∈ M, (if x ∈ L then (g x / (1 - g x))⁻¹ else 1) =
      ∑ L ∈ M.powerset, (∏ p ∈ L, g p / (1 - g p))⁻¹ := by
    refine Finset.sum_congr rfl fun L hL => ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hL), Finset.prod_inv_distrib]
  rw [hlhs] at h; rw [h, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have ⟨hp0, hp1⟩ := hg p (hM hp)
  have h1 : 1 - g p ≠ 0 := by linarith
  field_simp [hp0.ne', h1]; ring

set_option maxHeartbeats 800000 in
/-- General Selberg upper-bound sieve (Section 2, lines 51–63): avoids `k_p ≤ r_p` forbidden
residues modulo each prime `p ≤ z` in `[a, a + H)` for `H ≥ z^{B₀(A)}`. -/
theorem selberg_sieve_multi {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) {z : ℝ} (hz : 2 ≤ z)
    (forb : ℕ → Finset ℕ)
    (hforb : ∀ p ∈ Nat.primesLE ⌊z⌋₊, forb p ⊆ Finset.range p ∧ (forb p).card ≤ paletteCard ρ p 1)
    (a : ℤ) (H : ℕ) (hH : z ^ B0 A ≤ (H : ℝ)) :
    (((Finset.Ico a (a + (H : ℤ))).filter
        (fun u => ∀ p ∈ Nat.primesLE ⌊z⌋₊, (u % (p : ℤ)).toNat ∉ forb p)).card : ℝ) ≤
      3 * (H : ℝ) * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - ((forb p).card : ℝ) / (p : ℝ)) := by
  have hA0 := palette_A_nonneg hpal
  set P := Nat.primesLE ⌊z⌋₊
  set V₀ := ∏ p ∈ P, (1 - ((forb p).card : ℝ) / (p : ℝ))
  have hP_pr : ∀ p ∈ P, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp hp).2
  have hcard_le_p : ∀ p ∈ P, (forb p).card ≤ p := fun p hp =>
    (Finset.card_le_card (hforb p hp).1).trans (by simp)
  by_cases hfull : ∃ p ∈ P, (forb p).card = p
  · rcases hfull with ⟨p, hpP, hpc⟩
    have hV₀ : V₀ = 0 := Finset.prod_eq_zero hpP (by
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hP_pr p hpP).ne_zero
      rw [hpc, div_self hp0, sub_self])
    have hempty : (Finset.Ico a (a + (H : ℤ))).filter
        (fun u => ∀ q ∈ P, (u % (q : ℤ)).toNat ∉ forb q) = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hall
      have hfeq : forb p = Finset.range p :=
        Finset.eq_of_subset_of_card_le (hforb p hpP).1 (by simp [hpc])
      have hpz : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr (hP_pr p hpP).pos
      have hmem : (u % (p : ℤ)).toNat ∈ Finset.range p := by
        rw [Finset.mem_range]; have := Int.emod_lt_of_pos u hpz; omega
      exact hall p hpP (hfeq ▸ hmem)
    rw [hempty, hV₀]; simp
  push Not at hfull
  have hcard_lt : ∀ p ∈ P, (forb p).card < p := fun p hp =>
    lt_of_le_of_ne (hcard_le_p p hp) (hfull p hp)
  set P₀ := P.filter (fun p => 0 < (forb p).card)
  let g : ℕ → ℝ := fun p => ((forb p).card : ℝ) / (p : ℝ)
  let h : ℕ → ℝ := fun p => g p / (1 - g p)
  have hg_bnd : ∀ p ∈ P₀, 0 < g p ∧ g p < 1 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hpos⟩
    have hpr : (0 : ℝ) < p := Nat.cast_pos.mpr (hP_pr p hpP).pos
    exact ⟨div_pos (Nat.cast_pos.mpr hpos) hpr, (div_lt_one hpr).mpr (by exact_mod_cast hcard_lt p hpP)⟩
  have hh_pos : ∀ p ∈ P₀, 0 < h p := fun p hp => by
    have ⟨h1, h2⟩ := hg_bnd p hp; exact div_pos h1 (by linarith)
  have hV₀_eq : V₀ = ∏ p ∈ P₀, (1 - g p) := by
    unfold V₀
    rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => 0 < (forb p).card)]
    have hrest : ∏ p ∈ P.filter (fun p => ¬ 0 < (forb p).card), (1 - g p) = 1 :=
      Finset.prod_eq_one fun p hp => by
        have h0 : (forb p).card = 0 := by have := (Finset.mem_filter.mp hp).2; omega
        simp [g, h0]
    rw [hrest, mul_one]
  have hV₀_pos : 0 < V₀ := by
    rw [hV₀_eq]; exact Finset.prod_pos fun p hp => by linarith [(hg_bnd p hp).2]
  have hsum_log : ∑ p ∈ P, g p * Real.log (p : ℝ) ≤ (4 * A + 1) * Real.log z := by
    calc _ ≤ ∑ p ∈ P, (paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          dsimp [g]; rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast (hforb p hp).2)
              (Real.log_nonneg (by exact_mod_cast (hP_pr p hp).one_le))) (Nat.cast_nonneg _)
      _ ≤ (4 * A + 1) * Real.log z := sum_palette_log_div_le hpal hz
  have hlog_V₀ : -Real.log V₀ ≤ (16 * A + 4) * Real.log z := by
    have hV : -Real.log V₀ = ∑ p ∈ P, -Real.log (1 - g p) := by
      rw [show V₀ = ∏ p ∈ P, (1 - g p) from rfl, Real.log_prod]
      · rw [← Finset.sum_neg_distrib]
      · intro p hp
        have hlt : g p < 1 := (div_lt_one (Nat.cast_pos.mpr (hP_pr p hp).pos)).mpr (by exact_mod_cast hcard_lt p hp)
        linarith
    rw [hV]
    calc ∑ p ∈ P, -Real.log (1 - g p)
        ≤ ∑ p ∈ P, 4 * g p * Real.log (p : ℝ) :=
          Finset.sum_le_sum fun p hp => neg_log_one_sub_le (hP_pr p hp).two_le (hcard_lt p hp)
      _ = 4 * ∑ p ∈ P, g p * Real.log (p : ℝ) := by rw [Finset.mul_sum]; congr 1; ext p; ring
      _ ≤ 4 * ((4 * A + 1) * Real.log z) := by linarith
      _ = (16 * A + 4) * Real.log z := by ring
  let aExp : ℕ := 8 * Nat.ceil A + 2
  set W : ℝ := z ^ aExp
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hW_ge1 : 1 ≤ W := one_le_pow₀ (by linarith)
  have hA_le_ceil : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
  have haExp_ge : 2 * (4 * A + 1) ≤ (aExp : ℝ) := by dsimp [aExp]; push_cast; linarith
  have hV₀_lb : W ^ 6 ≤ (H : ℝ) * V₀ := by
    have h1 : V₀⁻¹ ≤ z ^ (16 * Nat.ceil A + 4) := by
      rw [← Real.exp_log (inv_pos.mpr hV₀_pos), Real.log_inv]
      calc Real.exp (-Real.log V₀)
          ≤ Real.exp ((16 * (Nat.ceil A : ℝ) + 4) * Real.log z) := by
            refine Real.exp_le_exp.mpr ?_; nlinarith
        _ = z ^ (16 * Nat.ceil A + 4) := by
            rw [show (16 * (Nat.ceil A : ℝ) + 4) = ((16 * Nat.ceil A + 4 : ℕ) : ℝ) by push_cast; ring, ← Real.log_pow, Real.exp_log (by positivity)]
    have hexp_eq : aExp * 6 + (16 * Nat.ceil A + 4) = B0 A := by dsimp [aExp, B0]; ring
    have h2 : W ^ 6 * V₀⁻¹ ≤ z ^ B0 A := by
      dsimp [W]; rw [← pow_mul, ← hexp_eq, pow_add]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    calc W ^ 6 = (W ^ 6 * V₀⁻¹) * V₀ := by field_simp [hV₀_pos.ne']
      _ ≤ (H : ℝ) * V₀ := mul_le_mul_of_nonneg_right (h2.trans hH) hV₀_pos.le
  set D := P₀.powerset.filter (fun S => ((S.prod id : ℕ) : ℝ) ≤ W)
  have hsum_h_all : ∑ S ∈ P₀.powerset, ∏ p ∈ S, h p = V₀⁻¹ := by
    have hs := sum_powerset_prod P₀ h (fun _ => 1)
    have hlhs : ∑ S ∈ P₀.powerset, ∏ p ∈ P₀, (if p ∈ S then h p else 1) =
        ∑ S ∈ P₀.powerset, ∏ p ∈ S, h p := Finset.sum_congr rfl fun S hS => by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS)]
    rw [hlhs] at hs; rw [hs, hV₀_eq, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1 : 1 - g p ≠ 0 := by linarith [(hg_bnd p hp).2]
    dsimp [h]; field_simp [h1]; ring
  have hsum_h_log : ∑ S ∈ P₀.powerset, (∏ p ∈ S, h p) * Real.log ((S.prod id : ℕ) : ℝ) =
      V₀⁻¹ * ∑ p ∈ P₀, g p * Real.log (p : ℝ) := by
    have hlog_prod : ∀ S ∈ P₀.powerset, Real.log ((S.prod id : ℕ) : ℝ) =
        ∑ p ∈ S, Real.log (p : ℝ) := fun S hS => by
      simp only [Nat.cast_prod, id_eq]
      exact Real.log_prod fun p hp =>
        Nat.cast_ne_zero.mpr (hP_pr p (Finset.filter_subset _ _ (Finset.mem_powerset.mp hS hp))).ne_zero
    calc ∑ S ∈ P₀.powerset, (∏ p ∈ S, h p) * Real.log ((S.prod id : ℕ) : ℝ)
        = ∑ S ∈ P₀.powerset, ∑ p ∈ P₀, if p ∈ S then (∏ q ∈ S, h q) * Real.log (p : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [hlog_prod S hS, Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS)]
      _ = ∑ p ∈ P₀, Real.log (p : ℝ) * ∑ S ∈ P₀.powerset.filter (fun S => p ∈ S), ∏ q ∈ S, h q := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
      _ = ∑ p ∈ P₀, Real.log (p : ℝ) * (h p * (1 + h p)⁻¹ * V₀⁻¹) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          congr 1
          have hsub_sum : ∑ S ∈ P₀.powerset.filter (fun S => p ∈ S), ∏ q ∈ S, h q =
              h p * ∑ U ∈ (P₀.erase p).powerset, ∏ q ∈ U, h q := by
            rw [Finset.mul_sum]
            refine Finset.sum_nbij' (fun S => S.erase p) (fun U => insert p U) ?_ ?_ ?_ ?_ ?_
            · intro S hS; exact Finset.mem_powerset.mpr (Finset.erase_subset_erase p (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1))
            · intro U hU; exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
                (Finset.insert_subset hp ((Finset.mem_powerset.mp hU).trans (Finset.erase_subset _ _))),
                Finset.mem_insert_self _ _⟩
            · intro S hS; exact Finset.insert_erase (Finset.mem_filter.mp hS).2
            · intro U hU; exact Finset.erase_insert (fun h' => Finset.notMem_erase p P₀ (Finset.mem_powerset.mp hU h'))
            · intro S hS; rw [← Finset.mul_prod_erase S h (Finset.mem_filter.mp hS).2]
          have herase_sum : ∑ U ∈ (P₀.erase p).powerset, ∏ q ∈ U, h q =
              (1 + h p)⁻¹ * V₀⁻¹ := by
            have hs := sum_powerset_prod (P₀.erase p) h (fun _ => 1)
            have hlhs : ∑ U ∈ (P₀.erase p).powerset, ∏ q ∈ P₀.erase p, (if q ∈ U then h q else 1) =
                ∑ U ∈ (P₀.erase p).powerset, ∏ q ∈ U, h q := Finset.sum_congr rfl fun U hU => by
              rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hU)]
            rw [hlhs] at hs; rw [hs, ← hsum_h_all]
            have htot := sum_powerset_prod P₀ h (fun _ => 1)
            have htotl : ∑ S ∈ P₀.powerset, ∏ q ∈ P₀, (if q ∈ S then h q else 1) =
                ∑ S ∈ P₀.powerset, ∏ q ∈ S, h q := Finset.sum_congr rfl fun S hS => by
              rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS)]
            rw [htotl] at htot; rw [htot, ← Finset.mul_prod_erase P₀ (fun q => h q + 1) hp]
            have h1h : 0 < 1 + h p := by linarith [hh_pos p hp]
            field_simp [h1h.ne']; ring
          rw [hsub_sum, herase_sum]; ring
      _ = V₀⁻¹ * ∑ p ∈ P₀, g p * Real.log (p : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          have ⟨hp0, hp1⟩ := hg_bnd p hp
          have h1 : 1 - g p ≠ 0 := by linarith
          have h2 : 1 + h p ≠ 0 := by linarith [hh_pos p hp]
          have hhg : h p * (1 + h p)⁻¹ = g p := by dsimp [h]; field_simp [h1, h2]; ring
          rw [hhg]; ring
  set J₀ := ∑ S ∈ D, ∏ p ∈ S, h p
  have hJ₀_ge : V₀⁻¹ / 2 ≤ J₀ := by
    have hsplit : V₀⁻¹ = J₀ + ∑ S ∈ P₀.powerset.filter (fun S => ¬ ((S.prod id : ℕ) : ℝ) ≤ W), ∏ p ∈ S, h p := by
      rw [← hsum_h_all]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hlogW_pos : 0 < Real.log W := by dsimp [W]; rw [Real.log_pow]; positivity
    have htail : Real.log W * ∑ S ∈ P₀.powerset.filter (fun S => ¬ ((S.prod id : ℕ) : ℝ) ≤ W), ∏ p ∈ S, h p ≤
        V₀⁻¹ * (Real.log W / 2) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ S ∈ P₀.powerset.filter (fun S => ¬ ((S.prod id : ℕ) : ℝ) ≤ W),
              (∏ p ∈ S, h p) * Real.log ((S.prod id : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hgt : W < ((S.prod id : ℕ) : ℝ) := not_le.mp (Finset.mem_filter.mp hS).2
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hgt.le)
              (Finset.prod_nonneg fun p hp => (hh_pos p (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hp)).le)
        _ ≤ ∑ S ∈ P₀.powerset, (∏ p ∈ S, h p) * Real.log ((S.prod id : ℕ) : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S hS _ => ?_
            refine mul_nonneg (Finset.prod_nonneg fun p hp => (hh_pos p (Finset.mem_powerset.mp hS hp)).le)
              (Real.log_nonneg (by exact_mod_cast prod_primes_pos fun p hp => hP_pr p (Finset.filter_subset _ _ (Finset.mem_powerset.mp hS hp))))
        _ = V₀⁻¹ * ∑ p ∈ P₀, g p * Real.log (p : ℝ) := hsum_h_log
        _ ≤ V₀⁻¹ * ∑ p ∈ P, g p * Real.log (p : ℝ) := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
              mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                (Real.log_nonneg (by exact_mod_cast (hP_pr p hp).one_le))) (inv_nonneg.mpr hV₀_pos.le)
        _ ≤ V₀⁻¹ * ((4 * A + 1) * Real.log z) := mul_le_mul_of_nonneg_left hsum_log (inv_nonneg.mpr hV₀_pos.le)
        _ ≤ V₀⁻¹ * (Real.log W / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hV₀_pos.le)
            dsimp [W]; rw [Real.log_pow]; nlinarith
    have htail2 : ∑ S ∈ P₀.powerset.filter (fun S => ¬ ((S.prod id : ℕ) : ℝ) ≤ W), ∏ p ∈ S, h p ≤ V₀⁻¹ / 2 := by
      nlinarith
    linarith
  have hJ₀_pos : 0 < J₀ := lt_of_lt_of_le (by positivity) hJ₀_ge
  let lam : Finset ℕ → ℝ := fun S =>
    (-1 : ℝ) ^ S.card / ((∏ p ∈ S, g p) * J₀) *
      ∑ T ∈ D.filter (fun T => S ⊆ T), ∏ p ∈ T, h p
  have hD_sub : ∀ S ∈ D, S ⊆ P₀ := fun S hS => Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hD_down : ∀ {S T : Finset ℕ}, T ∈ D → S ⊆ T → S ∈ D := fun {S T} hT hST => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hST.trans (hD_sub _ hT)), ?_⟩
    have hle : S.prod id ≤ T.prod id :=
      Nat.le_of_dvd (prod_primes_pos fun p hp => hP_pr p (Finset.filter_subset _ _ (hD_sub _ hT hp)))
        (Finset.prod_dvd_prod_of_subset S T id hST)
    exact (by exact_mod_cast hle : ((S.prod id : ℕ) : ℝ) ≤ ((T.prod id : ℕ) : ℝ)).trans
      (Finset.mem_filter.mp hT).2
  have hlam_empty : lam ∅ = 1 := by
    dsimp [lam]
    simp only [pow_zero, one_mul, Finset.empty_subset, Finset.filter_true]
    exact one_div_mul_cancel hJ₀_pos.ne'
  have hlam_inv : ∀ L ∈ D, ∑ S ∈ D.filter (fun S => L ⊆ S), lam S * ∏ p ∈ S, g p =
      (-1 : ℝ) ^ L.card * (∏ p ∈ L, h p) / J₀ := by
    intro L hL
    have hterm : ∀ S ∈ D.filter (fun S => L ⊆ S), lam S * ∏ p ∈ S, g p =
        J₀⁻¹ * ∑ T ∈ D, if S ⊆ T then (-1 : ℝ) ^ S.card * ∏ p ∈ T, h p else 0 := by
      intro S hS
      have hgS : ∏ p ∈ S, g p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
        (hg_bnd p (hD_sub S (Finset.mem_filter.mp hS).1 hp)).1.ne'
      dsimp [lam]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
      field_simp [hgS, hJ₀_pos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ T ∈ D, ∑ S ∈ D.filter (fun S => L ⊆ S),
        (if S ⊆ T then (-1 : ℝ) ^ S.card * ∏ p ∈ T, h p else 0) =
        if L = T then (-1 : ℝ) ^ L.card * ∏ p ∈ T, h p else 0 := by
      intro T hT
      by_cases hLT : L ⊆ T
      · rw [Finset.sum_filter]
        have hf : ∑ S ∈ D, (if L ⊆ S then if S ⊆ T then (-1 : ℝ) ^ S.card * ∏ p ∈ T, h p else 0 else 0) =
            (∑ S ∈ T.powerset.filter (fun S => L ⊆ S), (-1 : ℝ) ^ S.card) * ∏ p ∈ T, h p := by
          rw [Finset.sum_mul]
          trans ∑ S ∈ D.filter (fun S => L ⊆ S ∧ S ⊆ T), (-1 : ℝ) ^ S.card * ∏ p ∈ T, h p
          · symm; rw [Finset.sum_filter (s := D) (p := fun S => L ⊆ S ∧ S ⊆ T)]
            refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp_all
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨fun ⟨_, hLS, hST⟩ => ⟨hST, hLS⟩, fun ⟨hST, hLS⟩ => ⟨hD_down hT hST, hLS, hST⟩⟩
        rw [hf, sum_powerset_between_neg_one hLT]; split_ifs <;> ring
      · have hneLT : L ≠ T := fun heq => hLT (heq ▸ le_rfl)
        simp only [hneLT, ↓reduceIte]
        exact Finset.sum_eq_zero fun S hS => by
          have : ¬ S ⊆ T := fun hST => hLT ((Finset.mem_filter.mp hS).2.trans hST)
          simp [this]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq D L]
    simp only [hL, ↓reduceIte]
    ring
  have hlam_abs : ∀ S ∈ D, |lam S| ≤ ((S.prod id : ℕ) : ℝ) := by
    intro S hS
    have hgS_pos : 0 < ∏ p ∈ S, g p := Finset.prod_pos fun p hp => (hg_bnd p (hD_sub S hS hp)).1
    have hsum_nn : 0 ≤ ∑ T ∈ D.filter (fun T => S ⊆ T), ∏ p ∈ T, h p :=
      Finset.sum_nonneg fun T hT => Finset.prod_nonneg fun p hp => (hh_pos p (hD_sub T (Finset.mem_filter.mp hT).1 hp)).le
    have hsum_le : ∑ T ∈ D.filter (fun T => S ⊆ T), ∏ p ∈ T, h p ≤ J₀ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun T hT _ => Finset.prod_nonneg fun p hp => (hh_pos p (hD_sub T hT hp)).le
    dsimp [lam]
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (mul_pos hgS_pos hJ₀_pos),
      abs_of_nonneg hsum_nn]
    have h1 : 1 / ((∏ p ∈ S, g p) * J₀) * ∑ T ∈ D.filter (fun T => S ⊆ T), ∏ p ∈ T, h p ≤
        (∏ p ∈ S, g p)⁻¹ := by
      have : 1 / ((∏ p ∈ S, g p) * J₀) * J₀ = (∏ p ∈ S, g p)⁻¹ := by field_simp [hgS_pos.ne', hJ₀_pos.ne']
      linarith [mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one (mul_pos hgS_pos hJ₀_pos).le)]
    have h2 : (∏ p ∈ S, g p)⁻¹ ≤ ((S.prod id : ℕ) : ℝ) := by
      rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_le_prod₀ (fun p hp => (inv_pos.mpr (hg_bnd p (hD_sub S hS hp)).1).le) fun p hp => ?_
      have hpP₀ := hD_sub S hS hp
      have hpos : (1 : ℝ) ≤ (forb p).card := by exact_mod_cast (Finset.mem_filter.mp hpP₀).2
      dsimp [g, id]; rw [inv_div]
      exact div_le_self (Nat.cast_nonneg _) hpos
    exact h1.trans h2
  have hmain_quad : ∑ S ∈ D, ∑ T ∈ D, lam S * lam T * ∏ p ∈ S ∪ T, g p = J₀⁻¹ := by
    have hsplit_g : ∀ S ∈ D, ∀ T ∈ D, ∏ p ∈ S ∪ T, g p =
        (∏ p ∈ S, g p) * (∏ p ∈ T, g p) * ∑ L ∈ (S ∩ T).powerset, (∏ p ∈ L, h p)⁻¹ := by
      intro S hS T hT
      have hui := Finset.prod_union_inter (s₁ := S) (s₂ := T) (f := g)
      have hi_pos : 0 < ∏ p ∈ S ∩ T, g p := Finset.prod_pos fun p hp => (hg_bnd p (hD_sub S hS (Finset.mem_inter.mp hp).1)).1
      rw [← prod_one_add_inv_h hg_bnd (Finset.inter_subset_left.trans (hD_sub S hS))]
      field_simp [hi_pos.ne']; linarith
    calc ∑ S ∈ D, ∑ T ∈ D, lam S * lam T * ∏ p ∈ S ∪ T, g p
        = ∑ S ∈ D, ∑ T ∈ D, ∑ L ∈ D,
            if L ⊆ S ∧ L ⊆ T then (∏ p ∈ L, h p)⁻¹ * (lam S * ∏ p ∈ S, g p) * (lam T * ∏ p ∈ T, g p) else 0 := by
          refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => ?_
          rw [hsplit_g S hS T hT, Finset.mul_sum, Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr ?_ fun L _ => by ring
          ext L; simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
          exact ⟨fun ⟨hLS, hLT⟩ => ⟨hD_down hS hLS, hLS, hLT⟩, fun ⟨_, h⟩ => h⟩
      _ = ∑ L ∈ D, (∏ p ∈ L, h p)⁻¹ *
            (∑ S ∈ D.filter (fun S => L ⊆ S), lam S * ∏ p ∈ S, g p) ^ 2 := by
          rw [show ∀ f : Finset ℕ → Finset ℕ → Finset ℕ → ℝ,
              ∑ S ∈ D, ∑ T ∈ D, ∑ L ∈ D, f S T L = ∑ L ∈ D, ∑ S ∈ D, ∑ T ∈ D, f S T L from by
            intro f
            calc _ = ∑ S ∈ D, ∑ L ∈ D, ∑ T ∈ D, f S T L := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ L ∈ D, ∑ S ∈ D, ∑ T ∈ D, f S T L := Finset.sum_comm]
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [sq, Finset.sum_mul_sum]
          simp_rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hLS : L ⊆ S
          · simp only [hLS, true_and, ↓reduceIte]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ => by ring
          · simp [hLS]
      _ = ∑ L ∈ D, (∏ p ∈ L, h p) / J₀ ^ 2 := by
          refine Finset.sum_congr rfl fun L hL => ?_
          rw [hlam_inv L hL]
          have hhL : ∏ p ∈ L, h p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hh_pos p (hD_sub L hL hp)).ne'
          have hsq1 : (-1 : ℝ) ^ (L.card * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
          have hsq2 : ((-1 : ℝ) ^ L.card) ^ 2 = 1 := by rw [← pow_mul]; exact hsq1
          rw [div_pow, mul_pow, hsq2, one_mul]
          field_simp [hhL, hJ₀_pos.ne']
      _ = J₀⁻¹ := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          change J₀ * (J₀ ^ 2)⁻¹ = J₀⁻¹
          field_simp [hJ₀_pos.ne']
  have hD_card : (D.card : ℝ) ≤ W := by
    have hinj : Set.InjOn (fun S : Finset ℕ => S.prod id) (D : Set (Finset ℕ)) := by
      intro S₁ h1 S₂ h2 heq
      have p1 := primeFactors_prod_primes fun p hp => hP_pr p (Finset.filter_subset _ _ (hD_sub S₁ h1 hp))
      have p2 := primeFactors_prod_primes fun p hp => hP_pr p (Finset.filter_subset _ _ (hD_sub S₂ h2 hp))
      dsimp at heq; rw [← p1, ← p2, heq]
    have himg : D.image (fun S : Finset ℕ => S.prod id) ⊆ Finset.Icc 1 ⌊W⌋₊ := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨S, hS, rfl⟩
      exact Finset.mem_Icc.mpr ⟨prod_primes_pos fun p hp => hP_pr p (Finset.filter_subset _ _ (hD_sub S hS hp)),
        Nat.le_floor (Finset.mem_filter.mp hS).2⟩
    have hcle : D.card ≤ ⌊W⌋₊ := by
      calc D.card = (D.image (fun S : Finset ℕ => S.prod id)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 ⌊W⌋₊).card := Finset.card_le_card himg
        _ = ⌊W⌋₊ := by simp
    exact (by exact_mod_cast hcle : (D.card : ℝ) ≤ (⌊W⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  have herr_sum : ∑ S ∈ D, ∑ T ∈ D, |lam S| * |lam T| * ∏ p ∈ S ∪ T, ((forb p).card : ℝ) ≤ W ^ 6 := by
    have h1 : ∀ S ∈ D, |lam S| * ((S.prod id : ℕ) : ℝ) ≤ W ^ 2 := fun S hS => by
      have hSW := (Finset.mem_filter.mp hS).2
      have hlam := hlam_abs S hS
      nlinarith [abs_nonneg (lam S)]
    have h2 : ∑ S ∈ D, |lam S| * ((S.prod id : ℕ) : ℝ) ≤ W ^ 3 := by
      calc _ ≤ ∑ _S ∈ D, W ^ 2 := Finset.sum_le_sum h1
        _ = (D.card : ℝ) * W ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ W * W ^ 2 := mul_le_mul_of_nonneg_right hD_card (by positivity)
        _ = W ^ 3 := by ring
    calc _ ≤ ∑ S ∈ D, ∑ T ∈ D, (|lam S| * ((S.prod id : ℕ) : ℝ)) * (|lam T| * ((T.prod id : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun T hT => ?_
          have hfp : ∏ p ∈ S ∪ T, ((forb p).card : ℝ) ≤ ((S.prod id : ℕ) : ℝ) * ((T.prod id : ℕ) : ℝ) := by
            have hle1 : ∏ p ∈ S ∪ T, ((forb p).card : ℝ) ≤ ∏ p ∈ S ∪ T, (p : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hp => by
                have hpP : p ∈ P := Finset.filter_subset _ _ (by
                  rcases Finset.mem_union.mp hp with h' | h'; exact hD_sub S hS h'; exact hD_sub T hT h')
                exact_mod_cast hcard_le_p p hpP
            have hle2 : ∏ p ∈ S ∪ T, (p : ℝ) ≤ (∏ p ∈ S, (p : ℝ)) * (∏ p ∈ T, (p : ℝ)) := by
              have hui := Finset.prod_union_inter (s₁ := S) (s₂ := T) (f := fun p : ℕ => (p : ℝ))
              have hi1 : (1 : ℝ) ≤ ∏ p ∈ S ∩ T, (p : ℝ) := Finset.one_le_prod₀ fun p hp => by
                exact_mod_cast (hP_pr p (Finset.filter_subset _ _ (hD_sub S hS (Finset.mem_inter.mp hp).1))).one_le
              nlinarith [Finset.prod_nonneg (s := S ∪ T) fun p _ => Nat.cast_nonneg (α := ℝ) p]
            simpa [Nat.cast_prod] using hle1.trans hle2
          have hnn : 0 ≤ |lam S| * |lam T| := by positivity
          calc |lam S| * |lam T| * ∏ p ∈ S ∪ T, ((forb p).card : ℝ)
              ≤ |lam S| * |lam T| * (((S.prod id : ℕ) : ℝ) * ((T.prod id : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hfp hnn
            _ = _ := by ring
      _ = (∑ S ∈ D, |lam S| * ((S.prod id : ℕ) : ℝ)) ^ 2 := by rw [sq, Finset.sum_mul_sum]
      _ ≤ (W ^ 3) ^ 2 := by
        have hs_nn : 0 ≤ ∑ S ∈ D, |lam S| * ((S.prod id : ℕ) : ℝ) := Finset.sum_nonneg fun S _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
        nlinarith
      _ = W ^ 6 := by ring
  let viol : ℤ → Finset ℕ := fun u => P₀.filter (fun p => (u % (p : ℤ)).toNat ∈ forb p)
  have hcount_le : (((Finset.Ico a (a + (H : ℤ))).filter
      (fun u => ∀ p ∈ P, (u % (p : ℤ)).toNat ∉ forb p)).card : ℝ) ≤
      ∑ u ∈ Finset.Ico a (a + (H : ℤ)), (∑ S ∈ D, if S ⊆ viol u then lam S else 0) ^ 2 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with hu
    · have hv_empty : viol u = ∅ := by
        ext p; simp only [viol, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun hp => hu p (Finset.filter_subset _ _ hp)
      have h1 : ∑ S ∈ D, (if S ⊆ viol u then lam S else 0) = lam ∅ := by
        rw [hv_empty, Finset.sum_eq_single ∅]
        · simp
        · intro S _ hne; have : ¬ S ⊆ ∅ := fun hsub => hne (Finset.subset_empty.mp hsub); simp [this]
        · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simpa using hW_ge1⟩) hmem
      rw [h1, hlam_empty]; norm_num
    · rw [Nat.cast_zero]; exact sq_nonneg _
  have hexpand : ∑ u ∈ Finset.Ico a (a + (H : ℤ)), (∑ S ∈ D, if S ⊆ viol u then lam S else 0) ^ 2 =
      ∑ S ∈ D, ∑ T ∈ D, lam S * lam T *
        (((Finset.Ico a (a + (H : ℤ))).filter (fun u => ∀ p ∈ S ∪ T, (u % (p : ℤ)).toNat ∈ forb p)).card : ℝ) := by
    simp_rw [sq, Finset.sum_mul_sum]
    have hsw : ∀ f : ℤ → Finset ℕ → Finset ℕ → ℝ,
        ∑ u ∈ Finset.Ico a (a + (H : ℤ)), ∑ S ∈ D, ∑ T ∈ D, f u S T =
        ∑ S ∈ D, ∑ T ∈ D, ∑ u ∈ Finset.Ico a (a + (H : ℤ)), f u S T := by
      intro f
      calc _ = ∑ S ∈ D, ∑ u ∈ Finset.Ico a (a + (H : ℤ)), ∑ T ∈ D, f u S T := Finset.sum_comm
        _ = ∑ S ∈ D, ∑ T ∈ D, ∑ u ∈ Finset.Ico a (a + (H : ℤ)), f u S T := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hiff : (S ⊆ viol u ∧ T ⊆ viol u) ↔ (∀ p ∈ S ∪ T, (u % (p : ℤ)).toNat ∈ forb p) := by
      rw [← Finset.union_subset_iff]
      exact ⟨fun hsub p hp => (Finset.mem_filter.mp (hsub hp)).2,
        fun hall p hp => Finset.mem_filter.mpr ⟨by
          rcases Finset.mem_union.mp hp with h' | h'; exact hD_sub S hS h'; exact hD_sub T hT h',
          hall p hp⟩⟩
    split_ifs <;> simp_all
  have hdiff_le : ∑ S ∈ D, ∑ T ∈ D, lam S * lam T *
        (((Finset.Ico a (a + (H : ℤ))).filter (fun u => ∀ p ∈ S ∪ T, (u % (p : ℤ)).toNat ∈ forb p)).card : ℝ) -
      (H : ℝ) * J₀⁻¹ ≤ W ^ 6 := by
    rw [← hmain_quad, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ S ∈ D, ∑ T ∈ D, |lam S * lam T *
              (((Finset.Ico a (a + (H : ℤ))).filter (fun u => ∀ p ∈ S ∪ T, (u % (p : ℤ)).toNat ∈ forb p)).card : ℝ) -
              (H : ℝ) * (lam S * lam T * ∏ p ∈ S ∪ T, g p)| := by
            refine Finset.sum_le_sum fun S _ => ?_
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_le_sum fun T _ => le_abs_self _
      _ ≤ ∑ S ∈ D, ∑ T ∈ D, |lam S| * |lam T| * ∏ p ∈ S ∪ T, ((forb p).card : ℝ) := by
            refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun T hT => ?_
            set cnt : ℝ := (((Finset.Ico a (a + (H : ℤ))).filter (fun u => ∀ p ∈ S ∪ T, (u % (p : ℤ)).toNat ∈ forb p)).card : ℝ)
            rw [show lam S * lam T * cnt - (H : ℝ) * (lam S * lam T * ∏ p ∈ S ∪ T, g p) =
                (lam S * lam T) * (cnt - (H : ℝ) * ∏ p ∈ S ∪ T, g p) by ring, abs_mul, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact card_crt_Ico_forb a H
              (fun p hp => hP_pr p (Finset.filter_subset _ _ (by
                rcases Finset.mem_union.mp hp with h' | h'; exact hD_sub S hS h'; exact hD_sub T hT h')))
              forb (fun p hp => (hforb p (Finset.filter_subset _ _ (by
                rcases Finset.mem_union.mp hp with h' | h'; exact hD_sub S hS h'; exact hD_sub T hT h'))).1)
      _ ≤ W ^ 6 := herr_sum
  have hJ₀_inv : J₀⁻¹ ≤ 2 * V₀ := by
    rw [inv_le_comm₀ hJ₀_pos (by positivity)]
    linarith [show (2 * V₀)⁻¹ = V₀⁻¹ / 2 by field_simp [hV₀_pos.ne']]
  calc _ ≤ (H : ℝ) * J₀⁻¹ + W ^ 6 := by linarith
    _ ≤ (H : ℝ) * (2 * V₀) + (H : ℝ) * V₀ := by nlinarith [Nat.cast_nonneg (α := ℝ) H]
    _ = 3 * (H : ℝ) * V₀ := by ring

/-! ### 2. Dyadic sieve count and domination inequalities -/

/-- Whether integer `n` agrees with the descending emission of `ρ` at every prime in `d`. -/
def ruleMatches (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (d : Finset ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ d, n % p = emittedDigit ρ (toPPWord (primeWord (d.filter (fun r => p < r)))) p 1

private lemma card_affine_forb {p : ℕ} (hp : Nat.Prime p) {m₀ step : ℕ}
    (hcop : Nat.Coprime step p) (pal : Finset ℕ) (hpal : pal ⊆ Finset.range p) :
    ∃ Fp : Finset ℕ, Fp ⊆ Finset.range p ∧ Fp.card = pal.card ∧
      ∀ u : ℤ, ((u % (p : ℤ)).toNat ∈ Fp ↔ (m₀ + step * (u % (p : ℤ)).toNat) % p ∈ pal) := by
  let φ : ℕ → ℕ := fun r => (m₀ + step * r) % p
  have hinj : Set.InjOn φ (Finset.range p : Set ℕ) := by
    intro r₁ h1 r₂ h2 heq
    have hmod : step * r₁ ≡ step * r₂ [MOD p] := by
      have hm : m₀ + step * r₁ ≡ m₀ + step * r₂ [MOD p] := heq
      exact Nat.ModEq.add_left_cancel' m₀ hm
    have hr := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp h1),
      Nat.mod_eq_of_lt (Finset.mem_range.mp h2)] at hr
    exact hr
  have himg_eq : (Finset.range p).image φ = Finset.range p :=
    Finset.eq_of_subset_of_card_le
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))
      (by rw [Finset.card_image_of_injOn hinj])
  let Fp := (Finset.range p).filter (fun r => φ r ∈ pal)
  refine ⟨Fp, Finset.filter_subset _ _, ?_, fun u => ?_⟩
  · have hfeq : Fp.image φ = pal := by
      ext y; simp only [Finset.mem_image, Fp, Finset.mem_filter]
      constructor
      · rintro ⟨r, ⟨_, hφ⟩, rfl⟩; exact hφ
      · intro hy
        have hyr : y ∈ (Finset.range p).image φ := himg_eq.symm ▸ hpal hy
        rcases Finset.mem_image.mp hyr with ⟨r, hr, rfl⟩
        exact ⟨r, ⟨hr, hy⟩, rfl⟩
    rw [← hfeq, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
  · have hpz : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
    have hlt : (u % (p : ℤ)).toNat < p := by have := Int.emod_lt_of_pos u hpz; omega
    simp [Fp, Finset.mem_range.mpr hlt, φ]

lemma dyadic_sieve_count {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A)
    {Y F : ℕ} (hY : 2 ≤ Y) (hF : 1 ≤ F) (hF_pr : ∀ p ∈ F.primeFactors, p ≤ Y)
    {z : ℝ} (hz : (Y : ℝ) ≤ z)
    {d : Finset ℕ} (hd : ∀ p ∈ d, Nat.Prime p ∧ z < (p : ℝ))
    {r₀ : ℕ} (hr₀ : r₀ < F)
    {σ : ℕ → Option ℕ} (hσ : σ ∈ patSet ρ (primesIoc (Y : ℝ) z))
    (N : ℕ) (hN_ge : z ^ B0 A ≤ (N : ℝ) / ((F * (suppPat (primesIoc (Y : ℝ) z) σ).prod id : ℕ) : ℝ)) :
    let D := d.prod id
    (((Finset.Ico (N * D) (2 * N * D)).filter
        (fun n => ruleMatches ρ d n ∧ n % F = r₀ ∧ obsPat ρ (primesIoc (Y : ℝ) z) n = σ)).card : ℝ) ≤
      9 * (N : ℝ) * (F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) z) σ := by
  intro D
  have hz2 : 2 ≤ z := (by exact_mod_cast hY : (2 : ℝ) ≤ Y).trans hz
  set S := primesIoc (Y : ℝ) z
  set E := suppPat S σ
  set e := E.prod id
  have hS_pr : ∀ p ∈ S, Nat.Prime p := fun _ hp => prime_of_mem_primesIoc hp
  have hE_sub : E ⊆ S := Finset.filter_subset _ _
  have hD_pos : 1 ≤ D := prod_primes_pos fun p hp => (hd p hp).1
  have he_pos : 1 ≤ e := prod_primes_pos fun p hp => hS_pr p (hE_sub hp)
  have hFe_pos : 0 < ((F * e : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hF he_pos)
  have hNz_ge1 : 1 ≤ z ^ B0 A := one_le_pow₀ (by linarith)
  have hNF_ge1 : 1 ≤ (N : ℝ) / ((F * e : ℕ) : ℝ) := hNz_ge1.trans hN_ge
  have hd_disj_E : Disjoint d E := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    have h1 := (hd p hp1).2
    have h2 := ((mem_primesIoc (by positivity) (by linarith)).mp (hE_sub hp2)).2.2
    linarith
  have hdE_pr : ∀ p ∈ d ∪ E, Nat.Prime p := fun p hp => by
    rcases Finset.mem_union.mp hp with h1 | h2; exact (hd p h1).1; exact hS_pr p (hE_sub h2)
  let c : ℕ → ℕ := fun p =>
    if p ∈ d then emittedDigit ρ (toPPWord (primeWord (d.filter (fun r => p < r)))) p 1
    else (σ p).getD 0
  have hc_lt : ∀ p ∈ d ∪ E, c p < p := by
    intro p hp; dsimp [c]; split_ifs with hpd
    · simpa using emittedDigit_lt (ρ := ρ) (h := toPPWord (primeWord (d.filter (fun r => p < r))))
        (p := p) (e := 1) (hd p hpd).1.one_le
    · have hpE : p ∈ E := by rcases Finset.mem_union.mp hp with h | h; exact absurd h hpd; exact h
      have hmem := (mem_patSet.mp hσ).1 p (hE_sub hpE)
      cases hs : σ p with
      | none => simp [E, suppPat, hs] at hpE
      | some r =>
        have hr := mem_coordSet.mp (hs ▸ hmem)
        simpa using Finset.mem_range.mp (palette_subset_range ρ p 1 hr)
  obtain ⟨m_de, hm_de_lt, hm_de⟩ := exists_crt_primes hdE_pr c hc_lt
  have hcop_de_F : Nat.Coprime ((d ∪ E).prod id) F := by
    refine coprime_prod_of_forall fun p hp => ?_
    have hpr := hdE_pr p hp
    refine hpr.coprime_iff_not_dvd.mpr fun hdiv => ?_
    have hle := hF_pr p (Nat.mem_primeFactors.mpr ⟨hpr, hdiv, by omega⟩)
    rcases Finset.mem_union.mp hp with h1 | h2
    · have h1' := (hd p h1).2
      have h2' : (p : ℝ) ≤ Y := by exact_mod_cast hle
      linarith
    · have h1' := ((mem_primesIoc (by positivity) (by linarith)).mp (hE_sub h2)).2.1
      have h2' : (p : ℝ) ≤ Y := by exact_mod_cast hle
      linarith
  set step := D * F * e
  have hstep_eq : step = (d ∪ E).prod id * F := by
    dsimp [step, D, e]; rw [Finset.prod_union hd_disj_E]; ring
  have hstep_pos : 0 < step := Nat.mul_pos (Nat.mul_pos hD_pos hF) he_pos
  let cr := Nat.chineseRemainder hcop_de_F m_de r₀
  set n₀ := cr.val % step
  have hn₀_lt : n₀ < step := Nat.mod_lt _ hstep_pos
  have hn₀_F : n₀ % F = r₀ := by
    dsimp [n₀]; rw [hstep_eq, Nat.mod_mul_left_mod, cr.property.2, Nat.mod_eq_of_lt hr₀]
  have hn₀_p : ∀ p ∈ d ∪ E, n₀ % p = c p := by
    intro p hp
    have hpd : p ∣ (d ∪ E).prod id := Finset.dvd_prod_of_mem id hp
    have h1 : n₀ % (d ∪ E).prod id = m_de := by
      dsimp [n₀]; rw [hstep_eq, Nat.mod_mul_right_mod, cr.property.1, Nat.mod_eq_of_lt hm_de_lt]
    have h2 : n₀ % p = m_de % p := Nat.ModEq.of_dvd hpd (show n₀ ≡ m_de [MOD (d ∪ E).prod id] by rw [Nat.ModEq, h1, Nat.mod_eq_of_lt hm_de_lt])
    rw [h2, hm_de p hp]
  have hcop_blank : ∀ p ∈ S \ E, Nat.Coprime step p := by
    intro p hp
    have hpS := (Finset.mem_sdiff.mp hp).1
    have hpE := (Finset.mem_sdiff.mp hp).2
    have hpr := hS_pr p hpS
    have hpd : p ∉ d := fun h => by
      have := (hd p h).2
      have := ((mem_primesIoc (by positivity) (by linarith)).mp hpS).2.2; linarith
    have hp_not_F : ¬ p ∣ F := fun hdiv => by
      have h1' := hF_pr p (Nat.mem_primeFactors.mpr ⟨hpr, hdiv, by omega⟩)
      have h2' := ((mem_primesIoc (by positivity) (by linarith)).mp hpS).2.1
      have h3' : (p : ℝ) ≤ Y := by exact_mod_cast h1'
      linarith
    rw [hstep_eq]
    refine Nat.Coprime.mul_left ?_ (hpr.coprime_iff_not_dvd.mpr hp_not_F).symm
    exact coprime_prod_of_forall fun q hq =>
      (Nat.coprime_primes (hdE_pr q hq) hpr).mpr fun heq => by
        subst heq; rcases Finset.mem_union.mp hq with h | h <;> contradiction
  let forb : ℕ → Finset ℕ := fun p =>
    if hp : p ∈ S \ E then
      (card_affine_forb (m₀ := n₀) (hS_pr p (Finset.mem_sdiff.mp hp).1) (hcop_blank p hp)
        (palette ρ p 1) (by simpa using palette_subset_range ρ p 1)).choose
    else ∅
  have hS_sub_P : S ⊆ Nat.primesLE ⌊z⌋₊ := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2, prime_of_mem_primesIoc hp⟩
  have hforb_spec : ∀ p ∈ S \ E, forb p ⊆ Finset.range p ∧ (forb p).card = paletteCard ρ p 1 ∧
      ∀ u : ℤ, ((u % (p : ℤ)).toNat ∈ forb p ↔ (n₀ + step * (u % (p : ℤ)).toNat) % p ∈ palette ρ p 1) := by
    intro p hp
    dsimp [forb]; simp only [hp, ↓reduceDIte]
    exact (card_affine_forb (m₀ := n₀) (hS_pr p (Finset.mem_sdiff.mp hp).1) (hcop_blank p hp)
      (palette ρ p 1) (by simpa using palette_subset_range ρ p 1)).choose_spec
  set a_u : ℤ := ((if n₀ ≤ N * D then (N * D - n₀ + step - 1) / step else 0 : ℕ) : ℤ)
  set H_u : ℕ := Nat.ceil ((N : ℝ) / ((F * e : ℕ) : ℝ)) + 1
  have hforb_not : ∀ p, p ∉ S \ E → forb p = ∅ := fun p hp => by dsimp [forb]; simp only [hp, ↓reduceDIte]
  have hHu_ge : z ^ B0 A ≤ (H_u : ℝ) := by
    have h1 := Nat.le_ceil ((N : ℝ) / ((F * e : ℕ) : ℝ))
    have h2 : (H_u : ℝ) = (Nat.ceil ((N : ℝ) / ((F * e : ℕ) : ℝ)) : ℝ) + 1 := by
      dsimp [H_u]; rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hHu_le : (H_u : ℝ) ≤ 3 * ((N : ℝ) / ((F * e : ℕ) : ℝ)) := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ) / ((F * e : ℕ) : ℝ) by linarith)
    have h2 : (H_u : ℝ) = (Nat.ceil ((N : ℝ) / ((F * e : ℕ) : ℝ)) : ℝ) + 1 := by
      dsimp [H_u]; rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hmod_step : ∀ n, ruleMatches ρ d n → n % F = r₀ → obsPat ρ S n = σ → n % step = n₀ := by
    intro n hrm hnF hobs
    have hdvd : ((d ∪ E).prod id : ℕ) ∣ (Int.natAbs ((m_de : ℤ) - n)) := by
      have hdz : ((d ∪ E).prod id : ℕ) * (1 : ℤ) ∣ ((m_de : ℤ) - n) := by
        rw [mul_one, Nat.cast_prod]
        refine Finset.prod_dvd_of_coprime
          (fun p₁ h1 p₂ h2 hne => Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hdE_pr p₁ h1) (hdE_pr p₂ h2)).mpr hne))
          fun p hp => ?_
        dsimp only [id_eq]
        have hnp : n % p = c p := by
          dsimp [c]; split_ifs with hpd
          · exact hrm p hpd
          · have hpE : p ∈ E := by rcases Finset.mem_union.mp hp with h | h; exact absurd h hpd; exact h
            have hpeq := congrFun hobs p; dsimp [obsPat] at hpeq
            split_ifs at hpeq
            · rw [← hpeq]; rfl
            · simp [E, suppPat, ← hpeq] at hpE
        exact Int.modEq_iff_dvd.mp (show (n : ℤ) ≡ (m_de : ℤ) [ZMOD p] by
          rw [Int.ModEq, ← Int.natCast_emod, ← Int.natCast_emod, hm_de p hp, hnp])
      rw [mul_one] at hdz
      exact Int.natCast_dvd.mp hdz
    have hn_de : n ≡ m_de [MOD (d ∪ E).prod id] := by
      have hdz : (((d ∪ E).prod id : ℕ) : ℤ) ∣ ((m_de : ℤ) - n) := Int.natCast_dvd.mpr hdvd
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdz)
    have hn_step : n ≡ n₀ [MOD step] := by
      rw [hstep_eq]
      refine (Nat.modEq_and_modEq_iff_modEq_mul hcop_de_F).mp ⟨?_, ?_⟩
      · exact hn_de.trans (Nat.ModEq.symm (by
          dsimp [n₀]; rw [hstep_eq, Nat.ModEq, Nat.mod_mul_right_mod, cr.property.1]))
      · rw [Nat.ModEq, hnF, hn₀_F]
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hn₀_lt] at hn_step
  have hcard_le_u : ((Finset.Ico (N * D) (2 * N * D)).filter
      (fun n => ruleMatches ρ d n ∧ n % F = r₀ ∧ obsPat ρ S n = σ)).card ≤
      ((Finset.Ico a_u (a_u + (H_u : ℤ))).filter
        (fun u => ∀ p ∈ Nat.primesLE ⌊z⌋₊, (u % (p : ℤ)).toNat ∉ forb p)).card := by
    refine Finset.card_le_card_of_injOn (fun n => ((n / step : ℕ) : ℤ)) ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hn) with ⟨hnI, hrm, hnF, hobs⟩
      rcases Finset.mem_Ico.mp hnI with ⟨hn1, hn2⟩
      have hns := hmod_step n hrm hnF hobs
      have hn_eq : n = n₀ + step * (n / step) := by
        linarith [Nat.div_add_mod n step]
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩)
      · dsimp [a_u]; split_ifs with hle
        · exact_mod_cast Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by
            have h1 : N * D - n₀ ≤ step * (n / step) := by omega
            rw [Nat.mul_succ]; omega))
        · exact_mod_cast Nat.zero_le _
      · set q := n / step
        have hau_ge : (N : ℝ) * D - n₀ ≤ (step : ℝ) * (a_u : ℝ) := by
          dsimp [a_u]; split_ifs with hle
          · have hdiv : N * D - n₀ ≤ step * ((N * D - n₀ + step - 1) / step) := by
              have h1 := Nat.div_add_mod (N * D - n₀ + step - 1) step
              have h2 := Nat.mod_lt (N * D - n₀ + step - 1) hstep_pos
              omega
            have hdivr : ((N * D - n₀ : ℕ) : ℝ) ≤ (step : ℝ) * (((N * D - n₀ + step - 1) / step : ℕ) : ℝ) := by
              exact_mod_cast hdiv
            rw [Nat.cast_sub hle, Nat.cast_mul] at hdivr
            rw [Int.cast_natCast]; exact hdivr
          · simp only [Nat.cast_zero, Int.cast_zero, mul_zero]; have : (N : ℝ) * D < n₀ := by exact_mod_cast not_le.mp hle
            linarith
        have hqr : (step : ℝ) * (q : ℝ) < (step : ℝ) * ((a_u : ℝ) + (H_u : ℝ)) := by
          have hn2r : (n₀ : ℝ) + (step : ℝ) * (q : ℝ) < 2 * (N : ℝ) * D := by
            have : n₀ + step * q < 2 * N * D := by omega
            exact_mod_cast this
          have hstep_r : (step : ℝ) = (D : ℝ) * ((F * e : ℕ) : ℝ) := by
            dsimp [step]; push_cast; ring
          have hHu_r : (N : ℝ) / ((F * e : ℕ) : ℝ) ≤ (H_u : ℝ) := by
            have h1 := Nat.le_ceil ((N : ℝ) / ((F * e : ℕ) : ℝ))
            have h2 : (H_u : ℝ) = (Nat.ceil ((N : ℝ) / ((F * e : ℕ) : ℝ)) : ℝ) + 1 := by
              dsimp [H_u]; rw [Nat.cast_add, Nat.cast_one]
            linarith
          have hprod : (N : ℝ) * D ≤ (step : ℝ) * (H_u : ℝ) := by
            rw [hstep_r]
            have := mul_le_mul_of_nonneg_left hHu_r hFe_pos.le
            rw [mul_div_cancel₀ _ hFe_pos.ne'] at this
            nlinarith [Nat.cast_nonneg (α := ℝ) D]
          linarith
        have hstep_pos_r : (0 : ℝ) < step := Nat.cast_pos.mpr hstep_pos
        have hqlt : (q : ℝ) < (a_u : ℝ) + (H_u : ℝ) := by nlinarith
        exact_mod_cast hqlt
      · intro p _ hmem
        by_cases hpSE : p ∈ S \ E
        · have hmod := ((hforb_spec p hpSE).2.2 ((n / step : ℕ) : ℤ)).mp hmem
          have hnp : (n₀ + step * ((((n / step : ℕ) : ℤ) % (p : ℤ)).toNat)) % p = n % p := by
            conv_rhs => rw [hn_eq]
            simp only [← Int.natCast_emod, Int.toNat_natCast, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
          rw [hnp] at hmod
          have hpeq := congrFun hobs p
          dsimp [obsPat] at hpeq
          have hcond : p ∈ S ∧ n % p ∈ palette ρ p 1 := ⟨(Finset.mem_sdiff.mp hpSE).1, hmod⟩
          simp only [hcond.1, hcond.2, and_self, ↓reduceIte] at hpeq
          exact (Finset.mem_sdiff.mp hpSE).2 (Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp hpSE).1, by rw [← hpeq]; rfl⟩)
        · rw [hforb_not p hpSE] at hmem; exact absurd hmem (Finset.notMem_empty _)
    · intro n₁ h1 n₂ h2 heq
      have hq : n₁ / step = n₂ / step := Int.ofNat.inj heq
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp h1) with ⟨_, hrm1, hnF1, hobs1⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp h2) with ⟨_, hrm2, hnF2, hobs2⟩
      have hm1 := hmod_step n₁ hrm1 hnF1 hobs1
      have hm2 := hmod_step n₂ hrm2 hnF2 hobs2
      have hmul : step * (n₁ / step) = step * (n₂ / step) := congrArg (step * ·) hq
      linarith [Nat.div_add_mod n₁ step, Nat.div_add_mod n₂ step]
  have hsieve := selberg_sieve_multi hpal hz2 forb (fun p _ => by
    by_cases hp : p ∈ S \ E
    · exact ⟨(hforb_spec p hp).1, (hforb_spec p hp).2.1.le⟩
    · rw [hforb_not p hp]; exact ⟨Finset.empty_subset _, by simp⟩) a_u H_u hHu_ge
  have hprod_eq : ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - ((forb p).card : ℝ) / (p : ℝ)) =
      ∏ p ∈ S \ E, (1 - (paletteCard ρ p 1 : ℝ) / (p : ℝ)) := by
    rw [← Finset.prod_sdiff (Finset.sdiff_subset.trans hS_sub_P)]
    have h1 : ∏ p ∈ Nat.primesLE ⌊z⌋₊ \ (S \ E), (1 - ((forb p).card : ℝ) / (p : ℝ)) = 1 :=
      Finset.prod_eq_one fun p hp => by rw [hforb_not p (Finset.mem_sdiff.mp hp).2]; simp
    rw [h1, one_mul]
    exact Finset.prod_congr rfl fun p hp => by rw [(hforb_spec p hp).2.1]
  have hpw_eq : patWeight ρ S σ = ((e : ℝ)⁻¹) * ∏ p ∈ S \ E, (1 - (paletteCard ρ p 1 : ℝ) / (p : ℝ)) := by
    rw [patWeight, ← Finset.prod_sdiff hE_sub, mul_comm]
    congr 1
    · dsimp [e]; rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hmem := (mem_patSet.mp hσ).1 p (hE_sub hp)
      cases hs : σ p with
      | none => simp [E, suppPat, hs] at hp
      | some r => simp [nuCoord, mem_coordSet.mp (hs ▸ hmem)]
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hnone : σ p = none := by
        have := (Finset.mem_sdiff.mp hp).2
        simp [E, suppPat, (Finset.mem_sdiff.mp hp).1] at this
        exact this
      simp [nuCoord, hnone]
  have hprod_nn : 0 ≤ ∏ p ∈ S \ E, (1 - (paletteCard ρ p 1 : ℝ) / (p : ℝ)) :=
    Finset.prod_nonneg fun p hp => by
      have := nuCoord_nonneg ρ (hS_pr p (Finset.mem_sdiff.mp hp).1).one_le none
      simpa [nuCoord] using this
  calc (((Finset.Ico (N * D) (2 * N * D)).filter _).card : ℝ)
      ≤ (((Finset.Ico a_u (a_u + (H_u : ℤ))).filter _).card : ℝ) := Nat.cast_le.mpr hcard_le_u
    _ ≤ 3 * (H_u : ℝ) * ∏ p ∈ S \ E, (1 - (paletteCard ρ p 1 : ℝ) / (p : ℝ)) := by
        rwa [hprod_eq] at hsieve
    _ ≤ 3 * (3 * ((N : ℝ) / ((F * e : ℕ) : ℝ))) *
          ∏ p ∈ S \ E, (1 - (paletteCard ρ p 1 : ℝ) / (p : ℝ)) := by
        gcongr
    _ = 9 * (N : ℝ) * (F : ℝ)⁻¹ * patWeight ρ S σ := by
        rw [hpw_eq, Nat.cast_mul]; ring

/-- Section 2 arithmetic domination `(4)` (lines 65–73). -/
theorem domination_low_high {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A)
    {Y F X : ℕ} (hY : 2 ≤ Y) (hF : 1 ≤ F) (hF_pr : ∀ p ∈ F.primeFactors, p ≤ Y) (hYX : Y ≤ X)
    {z w Mexp : ℝ} (hYz : (Y : ℝ) ≤ z) (hzw : z ≤ w) (hwX : w ≤ (X : ℝ)) (hM : 0 ≤ Mexp)
    {d : Finset ℕ} (hd : d ⊆ primesIoc w (X : ℝ))
    {r₀ : ℕ} (hr₀ : r₀ < F)
    {σ : ℕ → Option ℕ} (hσ : σ ∈ patSet ρ (primesIoc (Y : ℝ) z)) :
    (Real.log (X : ℝ))⁻¹ *
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n =>
        ruleMatches ρ d n ∧ n % F = r₀ ∧ obsPat ρ (primesIoc (Y : ℝ) z) n = σ ∧
        z ^ B1 A ≤ (n : ℝ) / ((d.prod id : ℕ) : ℝ) ∧
        (n : ℝ) / ((d.prod id : ℕ) : ℝ) ≤ w ^ Mexp ∧
        ((F * (suppPat (primesIoc (Y : ℝ) z) σ).prod id : ℕ) : ℝ) ≤
          Real.sqrt ((n : ℝ) / ((d.prod id : ℕ) : ℝ))),
      (n : ℝ)⁻¹ ≤
      (27 * cMert) * (1 + Mexp) * bernWeight (primesIoc w (X : ℝ)) d *
        ((F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) z) σ) := by
  have hz2 : 2 ≤ z := (by exact_mod_cast hY : (2 : ℝ) ≤ Y).trans hYz
  have hw2 : 2 ≤ w := hz2.trans hzw
  have hX2 : 2 ≤ X := hY.trans hYX
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogw_gt : (1 / 2 : ℝ) < Real.log w := log_two_gt_half.trans_le (Real.log_le_log (by norm_num) hw2)
  set D := d.prod id
  have hd_pr : ∀ p ∈ d, Nat.Prime p ∧ z < (p : ℝ) := fun p hp => by
    have hm := (mem_primesIoc (by linarith) (by positivity)).mp (hd hp)
    exact ⟨hm.1, hzw.trans_lt hm.2.1⟩
  have hD_pos : 1 ≤ D := prod_primes_pos fun p hp => (hd_pr p hp).1
  have hDr_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  set e := (suppPat (primesIoc (Y : ℝ) z) σ).prod id
  have he_pos : 1 ≤ e := prod_primes_pos fun p hp => prime_of_mem_primesIoc (Finset.filter_subset _ _ hp)
  have hFe_pos : (0 : ℝ) < ((F * e : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hF he_pos)
  set K : ℕ := Nat.floor (2 * Mexp * Real.log w)
  let tgt := (Finset.Icc 1 X).filter (fun n =>
    ruleMatches ρ d n ∧ n % F = r₀ ∧ obsPat ρ (primesIoc (Y : ℝ) z) n = σ ∧
    z ^ B1 A ≤ (n : ℝ) / (D : ℝ) ∧ (n : ℝ) / (D : ℝ) ≤ w ^ Mexp ∧
    ((F * e : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / (D : ℝ)))
  have hcover : tgt ⊆ (Finset.range (K + 1)).biUnion (fun j =>
      tgt.filter (fun n => 2 ^ j * D ≤ n ∧ n < 2 * 2 ^ j * D)) := by
    intro n hn
    have hnd_ge : z ^ B1 A ≤ (n : ℝ) / (D : ℝ) := (Finset.mem_filter.mp hn).2.2.2.2.1
    have hnd_le : (n : ℝ) / (D : ℝ) ≤ w ^ Mexp := (Finset.mem_filter.mp hn).2.2.2.2.2.1
    have h1 : 1 ≤ n / D := Nat.div_pos (by
      have : (D : ℝ) ≤ n := by
        have h1z : (1 : ℝ) ≤ z ^ B1 A := one_le_pow₀ (by linarith)
        rw [le_div_iff₀ hDr_pos] at hnd_ge; nlinarith
      exact_mod_cast this) hD_pos
    let j := Nat.log 2 (n / D)
    have hj_lo : 2 ^ j ≤ n / D := Nat.pow_log_le_self 2 (by omega)
    have hj_hi : n / D < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hj_K : j < K + 1 := by
      have h2j_le : (2 : ℝ) ^ j ≤ w ^ Mexp :=
        (by exact_mod_cast hj_lo : (2 : ℝ) ^ j ≤ (n / D : ℕ)).trans
          ((Nat.cast_div_le).trans hnd_le)
      have hlog : (j : ℝ) * Real.log 2 ≤ Mexp * Real.log w := by
        rw [← Real.log_pow, ← Real.log_rpow (by linarith)]
        exact Real.log_le_log (by positivity) h2j_le
      have hj_le : (j : ℝ) ≤ 2 * Mexp * Real.log w := by
        nlinarith [log_two_gt_half, Nat.cast_nonneg (α := ℝ) j]
      have := Nat.le_floor hj_le
      omega
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_K, Finset.mem_filter.mpr ⟨hn, ?_, ?_⟩⟩
    · exact (Nat.mul_le_mul_right D hj_lo).trans (Nat.div_mul_le_self n D)
    · have : n / D + 1 ≤ 2 * 2 ^ j := by rw [pow_succ'] at hj_hi; omega
      have hlt : n < D * (n / D + 1) := by linarith [Nat.div_add_mod n D, Nat.mod_lt n hD_pos]
      nlinarith
  have hscale : ∀ j : ℕ,
      ∑ n ∈ tgt.filter (fun n => 2 ^ j * D ≤ n ∧ n < 2 * 2 ^ j * D), (n : ℝ)⁻¹ ≤
      9 * (D : ℝ)⁻¹ * ((F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) z) σ) := by
    intro j
    set blk := tgt.filter (fun n => 2 ^ j * D ≤ n ∧ n < 2 * 2 ^ j * D)
    by_cases hne : blk.Nonempty
    · obtain ⟨n₀, hn₀⟩ := hne
      have ht0 := Finset.mem_filter.mp (Finset.mem_filter.mp hn₀).1
      have hnd_ge := ht0.2.2.2.2.1
      have hFe_le := ht0.2.2.2.2.2.2
      have hn₀_lt : (n₀ : ℝ) < 2 * (2 ^ j : ℕ) * D := by
        exact_mod_cast (Finset.mem_filter.mp hn₀).2.2
      have hnd_lt : (n₀ : ℝ) / (D : ℝ) < 2 * ((2 ^ j : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hDr_pos]; exact hn₀_lt
      have hFe_le2 : ((F * e : ℕ) : ℝ) ≤ Real.sqrt (2 * ((2 ^ j : ℕ) : ℝ)) :=
        hFe_le.trans (Real.sqrt_le_sqrt hnd_lt.le)
      have hN_ge : z ^ B0 A ≤ ((2 ^ j : ℕ) : ℝ) / ((F * e : ℕ) : ℝ) := by
        have hN2 : z ^ B1 A / 2 ≤ ((2 ^ j : ℕ) : ℝ) := by linarith
        have hsq_pos : 0 < Real.sqrt (2 * ((2 ^ j : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
        have h1 : Real.sqrt (((2 ^ j : ℕ) : ℝ) / 2) ≤ ((2 ^ j : ℕ) : ℝ) / ((F * e : ℕ) : ℝ) := by
          calc Real.sqrt (((2 ^ j : ℕ) : ℝ) / 2)
              = ((2 ^ j : ℕ) : ℝ) / Real.sqrt (2 * ((2 ^ j : ℕ) : ℝ)) := by
                rw [eq_div_iff hsq_pos.ne', ← Real.sqrt_mul (by positivity)]
                have : ((2 ^ j : ℕ) : ℝ) / 2 * (2 * ((2 ^ j : ℕ) : ℝ)) = ((2 ^ j : ℕ) : ℝ) ^ 2 := by ring
                rw [this, Real.sqrt_sq (by positivity)]
            _ ≤ ((2 ^ j : ℕ) : ℝ) / ((F * e : ℕ) : ℝ) := div_le_div_of_nonneg_left (by positivity) hFe_pos hFe_le2
        have h2 : (z ^ B0 A) ^ 2 ≤ ((2 ^ j : ℕ) : ℝ) / 2 := by
          have hz4 : (4 : ℝ) ≤ z ^ 8 := by
            calc (4 : ℝ) ≤ 2 ^ 8 := by norm_num
              _ ≤ z ^ 8 := pow_le_pow_left₀ (by norm_num) hz2 8
          have hb1 : z ^ B1 A = (z ^ B0 A) ^ 2 * z ^ 8 := by dsimp [B1]; ring
          rw [hb1] at hN2
          nlinarith [sq_nonneg (z ^ B0 A)]
        exact (Real.le_sqrt (by positivity) (by positivity)).mpr h2 |>.trans h1
      have hcnt := dyadic_sieve_count hpal hY hF hF_pr hYz hd_pr hr₀ hσ (2 ^ j) hN_ge
      have hblk_sub : blk ⊆ (Finset.Ico (2 ^ j * D) (2 * 2 ^ j * D)).filter
          (fun n => ruleMatches ρ d n ∧ n % F = r₀ ∧ obsPat ρ (primesIoc (Y : ℝ) z) n = σ) := by
        intro n hn
        have hf1 := Finset.mem_filter.mp hn
        have hf2 := Finset.mem_filter.mp hf1.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hf1.2, hf2.2.1, hf2.2.2.1, hf2.2.2.2.1⟩
      have hNpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      calc ∑ n ∈ blk, (n : ℝ)⁻¹
          ≤ ∑ _n ∈ blk, (((2 ^ j : ℕ) : ℝ) * (D : ℝ))⁻¹ := by
            refine Finset.sum_le_sum fun n hn => inv_anti₀ (mul_pos hNpos hDr_pos) ?_
            exact_mod_cast (Finset.mem_filter.mp hn).2.1
        _ = (blk.card : ℝ) * (((2 ^ j : ℕ) : ℝ) * (D : ℝ))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (9 * ((2 ^ j : ℕ) : ℝ) * (F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) z) σ) *
              (((2 ^ j : ℕ) : ℝ) * (D : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hblk_sub)).trans hcnt) (by positivity)
        _ = 9 * (D : ℝ)⁻¹ * ((F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) z) σ) := by
            field_simp [hNpos.ne', hDr_pos.ne']
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (patWeight_nonneg ρ (fun p hp => (prime_of_mem_primesIoc hp).one_le) σ))
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 3 * (1 + Mexp) * Real.log w := by
    push_cast; have := Nat.floor_le (show 0 ≤ 2 * Mexp * Real.log w by positivity)
    nlinarith
  have hbern := bernWeight_ge_log_ratio hw2 hwX hd
  have hpw_nn : 0 ≤ (F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) z) σ :=
    mul_nonneg (by positivity) (patWeight_nonneg ρ (fun p hp => (prime_of_mem_primesIoc hp).one_le) σ)
  have hlogw_ratio : Real.log w / ((D : ℝ) * Real.log (X : ℝ)) ≤
      cMert * bernWeight (primesIoc w (X : ℝ)) d := by
    have : Real.log w / ((D : ℝ) * (cMert * Real.log (X : ℝ))) * cMert =
        Real.log w / ((D : ℝ) * Real.log (X : ℝ)) := by field_simp [cMert_pos.ne']
    nlinarith [cMert_pos]
  calc (Real.log (X : ℝ))⁻¹ * ∑ n ∈ tgt, (n : ℝ)⁻¹
      ≤ (Real.log (X : ℝ))⁻¹ *
          ∑ j ∈ Finset.range (K + 1),
            ∑ n ∈ tgt.filter (fun n => 2 ^ j * D ≤ n ∧ n < 2 * 2 ^ j * D), (n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity).trans
          (sum_biUnion_le_of_nonneg fun _ => by positivity)) (by positivity)
    _ ≤ (Real.log (X : ℝ))⁻¹ *
          (((K + 1 : ℕ) : ℝ) * (9 * (D : ℝ)⁻¹ * ((F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) z) σ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ ∑ _j ∈ Finset.range (K + 1),
              (9 * (D : ℝ)⁻¹ * ((F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) z) σ)) :=
              Finset.sum_le_sum fun j _ => hscale j
          _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (Real.log (X : ℝ))⁻¹ *
          ((3 * (1 + Mexp) * Real.log w) * (9 * (D : ℝ)⁻¹ * ((F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) z) σ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK1_le (by positivity)) (by positivity)
    _ = 27 * (1 + Mexp) * (Real.log w / ((D : ℝ) * Real.log (X : ℝ))) *
          ((F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) z) σ) := by ring
    _ ≤ (27 * cMert) * (1 + Mexp) * bernWeight (primesIoc w (X : ℝ)) d *
          ((F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) z) σ) := by
        have h1 : 0 ≤ 27 * (1 + Mexp) := by linarith
        have h2 := mul_le_mul_of_nonneg_left hlogw_ratio h1
        have h3 := mul_le_mul_of_nonneg_right h2 hpw_nn
        linarith

/-- Section 4 domination through `y₀` (`d = 1` case of `(4)`). -/
theorem domination_y0 {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A)
    {Y F X : ℕ} (hY : 2 ≤ Y) (hF : 1 ≤ F) (hF_pr : ∀ p ∈ F.primeFactors, p ≤ Y) (hYX : Y ≤ X)
    {y₀ : ℝ} (hYy : (Y : ℝ) ≤ y₀) (hyX : y₀ ≤ (X : ℝ))
    {r₀ : ℕ} (hr₀ : r₀ < F)
    {σ : ℕ → Option ℕ} (hσ : σ ∈ patSet ρ (primesIoc (Y : ℝ) y₀)) :
    (Real.log (X : ℝ))⁻¹ *
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n =>
        n % F = r₀ ∧ obsPat ρ (primesIoc (Y : ℝ) y₀) n = σ ∧
        y₀ ^ B1 A ≤ (n : ℝ) ∧
        ((F * (suppPat (primesIoc (Y : ℝ) y₀) σ).prod id : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ)),
      (n : ℝ)⁻¹ ≤
      (54 * cMert) * ((F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) y₀) σ) := by
  have hdom := domination_low_high hpal hY hF hF_pr hYX hYy hyX (le_refl (X : ℝ)) zero_le_one
    (d := ∅) (Finset.empty_subset _) hr₀ hσ
  have hemp : primesIoc (X : ℝ) (X : ℝ) = ∅ := by simp [primesIoc]
  rw [hemp, bernWeight_empty_set] at hdom
  refine le_trans ?_ (hdom.trans_eq (by ring))
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => by positivity)
    (inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))))
  rcases Finset.mem_filter.mp hn with ⟨hnI, hnF, hobs, hge, hsq⟩
  refine Finset.mem_filter.mpr ⟨hnI, fun _ hp => by simp at hp, hnF, hobs, ?_, ?_, ?_⟩
  · simpa using hge
  · simpa using (show (n : ℝ) ≤ X by exact_mod_cast (Finset.mem_Icc.mp hnI).2)
  · simpa using hsq

/-! ### 3. Periodic density basics and `𝔼_ν[f] = tailHaar` -/

lemma lcm_id_pos {Q : Finset ℕ} (hQ : ∀ q ∈ Q, 1 ≤ q) : 1 ≤ Q.lcm id :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun q hq => Nat.one_le_iff_ne_zero.mp (hQ q hq))

lemma isPeriodic_fullCong {Q : Finset ℕ} {a : ℕ → ℤ} {M : ℕ} (hM : ∀ q ∈ Q, q ∣ M) :
    IsPeriodic M (fullCong Q a) := by
  intro x y hxy
  have hmod : ∀ q ∈ Q, ((x : ℤ) ≡ a q [ZMOD q]) ↔ ((y : ℤ) ≡ a q [ZMOD q]) := by
    intro q hq
    have hqxy : (x : ℤ) ≡ (y : ℤ) [ZMOD q] := by exact_mod_cast Nat.ModEq.of_dvd (hM q hq) hxy
    exact ⟨fun hx => hqxy.symm.trans hx, fun hy => hqxy.trans hy⟩
  constructor
  · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (hmod q hq).1 h⟩
  · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (hmod q hq).2 h⟩

lemma isPeriodic_sdiff {M : ℕ} {E F : Set ℕ} (hE : IsPeriodic M E) (hF : IsPeriodic M F) :
    IsPeriodic M (E \ F) := fun x y hxy =>
  ⟨fun ⟨he, hf⟩ => ⟨(hE x y hxy).mp he, fun h => hf ((hF x y hxy).mpr h)⟩,
   fun ⟨he, hf⟩ => ⟨(hE x y hxy).mpr he, fun h => hf ((hF x y hxy).mp h)⟩⟩

lemma card_filter_shift_block {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) (a : ℕ) :
    ((Finset.Icc (a + 1) (a + M)).filter (· ∈ E)).card =
      ((Finset.range M).filter (· ∈ E)).card := by
  refine Finset.card_bij (fun n _ => n % M)
    (fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨_, hne⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hM),
        (hE n (n % M) (Nat.mod_mod n M).symm).mp hne⟩)
    (fun x hx y hy hmod => by
      have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
      have hq : x / M = y / M := by
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h
        · have := Nat.mul_le_mul_left M h; rw [Nat.mul_succ] at this
          linarith [Nat.div_add_mod x M, Nat.div_add_mod y M]
        · have := Nat.mul_le_mul_left M h; rw [Nat.mul_succ] at this
          linarith [Nat.div_add_mod x M, Nat.div_add_mod y M]
      have hm : M * (x / M) = M * (y / M) := congrArg (M * ·) hq
      linarith [Nat.div_add_mod x M, Nat.div_add_mod y M])
    (fun r hr => by
      rcases Finset.mem_filter.mp hr with ⟨hrM, hre⟩
      have hrlt := Finset.mem_range.mp hrM
      let t := if (a + 1) % M ≤ r then (a + 1) + (r - (a + 1) % M)
        else (a + 1) + (M + r - (a + 1) % M)
      have hdiv := Nat.div_add_mod (a + 1) M
      have hmlt := Nat.mod_lt (a + 1) hM
      have htm : t % M = r := by
        dsimp [t]; split_ifs with h
        · rw [show a + 1 + (r - (a + 1) % M) = r + M * ((a + 1) / M) by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
        · rw [show a + 1 + (M + r - (a + 1) % M) = r + M * ((a + 1) / M + 1) by
            rw [Nat.mul_add, mul_one]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [t]; split_ifs <;> omega,
        by dsimp [t]; split_ifs <;> omega⟩,
        (hE r t (by rw [htm, Nat.mod_eq_of_lt hrlt])).mp hre⟩, htm⟩)

lemma card_filter_Icc_mul {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) (q : ℕ) :
    ((Finset.Icc 1 (q * M)).filter (· ∈ E)).card =
      q * ((Finset.range M).filter (· ∈ E)).card := by
  induction q with
  | zero => simp
  | succ m ih =>
    have hunion : Finset.Icc 1 ((m + 1) * M) = Finset.Icc 1 (m * M) ∪ Finset.Icc (m * M + 1) (m * M + M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; rw [Nat.succ_mul]; omega
    have hdisj : Disjoint (Finset.Icc 1 (m * M)) (Finset.Icc (m * M + 1) (m * M + M)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, card_filter_shift_block hM hE (m * M), Nat.succ_mul]

lemma card_filter_range_eq_Icc {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) :
    ((Finset.Icc 1 M).filter (· ∈ E)).card = ((Finset.range M).filter (· ∈ E)).card := by
  simpa using card_filter_shift_block hM hE 0

theorem periodicDensityOf_mul_eq {M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) {E : Set ℕ}
    (hE : IsPeriodic M E) :
    periodicDensityOf (d * M) E = periodicDensityOf M E := by
  unfold periodicDensityOf
  have hMd : IsPeriodic (d * M) E := fun x y hxy => hE x y (Nat.ModEq.of_dvd (dvd_mul_left M d) hxy)
  rw [← card_filter_range_eq_Icc (Nat.mul_pos hd hM) hMd, card_filter_Icc_mul hM hE d]
  push_cast
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  field_simp [hMr, hdr]

private lemma nat_prod_dvd_of_pairwise_coprime {S : Finset ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hcop : Set.Pairwise (S : Set ℕ) fun i j => Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ S, f i ∣ m) : ∏ i ∈ S, f i ∣ m := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    have hca : Nat.Coprime (f a) (∏ i ∈ T, f i) := by
      have : ∀ U : Finset ℕ, (∀ i ∈ U, Nat.Coprime (f a) (f i)) → Nat.Coprime (f a) (∏ i ∈ U, f i) := by
        intro U; induction U using Finset.induction_on with
        | empty => intro _; simp
        | insert b V hb ihV =>
          intro h; rw [Finset.prod_insert hb]
          exact (h b (Finset.mem_insert_self _ _)).mul_right (ihV fun i hi => h i (Finset.mem_insert_of_mem hi))
      exact this T fun i hi => hcop (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hi) (fun heq => ha (heq ▸ hi))
    exact hca.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self _ _))
      (ih (fun i hi j hj hij => hcop (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij)
        (fun i hi => hdvd i (Finset.mem_insert_of_mem hi)))

lemma isReduced_factor_w {Y F q : ℕ} (hred : IsReducedModulus Y F q) {w : ℝ} (hYw : (Y : ℝ) ≤ w) :
    q = lowPart q w * (highPrimes q w).prod id := by
  have hq0 : q ≠ 0 := by have := hred.1; omega
  have hfac : q.factorization.prod (fun p e => p ^ e) = q := Nat.prod_factorization_pow_eq_self hq0
  rw [Finsupp.prod, Nat.support_factorization,
    ← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p : ℕ => (p : ℝ) ≤ w)] at hfac
  refine hfac.symm.trans ?_
  rw [lowPart, highPrimes]
  congr 1
  have hfilt : q.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ w) =
      q.primeFactors.filter (fun p : ℕ => w < (p : ℝ)) := by ext p; simp [not_le]
  rw [hfilt]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h1 := Finset.mem_filter.mp hp
  have hpY : Y < p := by exact_mod_cast hYw.trans_lt h1.2
  rw [hred.2.2 p h1.1 hpY, pow_one, id_eq]

lemma isReduced_factor_eq {Y F q : ℕ} (hred : IsReducedModulus Y F q) :
    q = lowPart q (Y : ℝ) * (highPrimes q (Y : ℝ)).prod id :=
  isReduced_factor_w hred le_rfl

lemma isReduced_lowPart_dvd {Y F q : ℕ} (hred : IsReducedModulus Y F q) :
    lowPart q (Y : ℝ) ∣ F := by
  rw [lowPart]
  refine nat_prod_dvd_of_pairwise_coprime ?_ ?_
  · intro p₁ h1 p₂ h2 hne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1)).mpr hne).pow _ _
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpq, hple⟩
    exact hred.2.1 p hpq (by exact_mod_cast hple)

lemma isReduced_lowPart_w_dvd {Y F q : ℕ} (hred : IsReducedModulus Y F q)
    {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Set ℕ} {a : ℕ → ℤ} (hreal : Realizes ρ Q a)
    (hqQ : q ∈ Q) {n : ℕ} (hn : (n : ℤ) ≡ a q [ZMOD (q : ℤ)])
    {w : ℝ} (hYw : (Y : ℝ) ≤ w) :
    lowPart q w ∣ F * (suppPat (primesIoc (Y : ℝ) w) (obsPat ρ (primesIoc (Y : ℝ) w) n)).prod id := by
  rw [lowPart]
  have hsplit : q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w) =
      q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ (Y : ℝ)) ∪
      q.primeFactors.filter (fun p : ℕ => (Y : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ w) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp, hpw⟩; by_cases h : (p : ℝ) ≤ Y; exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, not_le.mp h, hpw⟩
    · rintro (⟨hp, hpY⟩ | ⟨hp, _, hpw⟩); exact ⟨hp, hpY.trans hYw⟩; exact ⟨hp, hpw⟩
  rw [hsplit, Finset.prod_union (Finset.disjoint_left.mpr fun p h1 h2 =>
    not_lt.mpr (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1)]
  refine mul_dvd_mul (isReduced_lowPart_dvd hred) ?_
  have hsub : q.primeFactors.filter (fun p : ℕ => (Y : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ w) ⊆
      suppPat (primesIoc (Y : ℝ) w) (obsPat ρ (primesIoc (Y : ℝ) w) n) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpq, hpY, hpw⟩
    have hpr := Nat.prime_of_mem_primeFactors hpq
    have hpS : p ∈ primesIoc (Y : ℝ) w :=
      (mem_primesIoc (Nat.cast_nonneg Y) ((Nat.cast_nonneg Y).trans hYw)).mpr ⟨hpr, hpY, hpw⟩
    have hmod_p : n % p = (a q % (p : ℤ)).toNat := by
      have hpd : (p : ℤ) ∣ (q : ℤ) := Nat.cast_dvd_cast (Nat.dvd_of_mem_primeFactors hpq)
      have hm := hn.of_dvd hpd
      rw [Int.ModEq, ← Int.natCast_emod] at hm
      have hnn := Int.emod_nonneg (a q) (Nat.cast_pos.mpr hpr.pos).ne'
      omega
    have hpal_mem : n % p ∈ palette ρ p 1 := by
      rw [hmod_p, realizes_high_prime hreal hqQ hred hpq (by exact_mod_cast hpY)]
      refine emittedDigit_mem_palette hpr.one_le
        (isDecPPWord_toPPWord (isDecPrimeWord_primeWord fun r hr =>
          Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)) ?_
      intro pe hpe; rcases List.mem_map.mp hpe with ⟨r, hr, rfl⟩
      exact (Finset.mem_filter.mp (mem_primeWord.mp hr)).2
    exact Finset.mem_filter.mpr ⟨hpS, by simp [obsPat, hpS, hpal_mem]⟩
  calc _ = ∏ p ∈ q.primeFactors.filter (fun p : ℕ => (Y : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ w), p :=
        Finset.prod_congr rfl fun p hp => by
          rw [hred.2.2 p (Finset.mem_filter.mp hp).1 (by exact_mod_cast (Finset.mem_filter.mp hp).2.1), pow_one]
    _ ∣ _ := Finset.prod_dvd_prod_of_subset _ _ id hsub

/-- Pushforward of uniform measure on `Finset.range (F * S.prod id)` under `(· % F, obsPat ρ S)`
equals the exact true law `ν_S`. -/
lemma card_range_obsPat {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ}
    {Y F : ℕ} (hF : 1 ≤ F) (hF_pr : ∀ p ∈ F.primeFactors, p ≤ Y)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p ∧ Y < p)
    {r₀ : ℕ} (hr₀ : r₀ < F) {σ : ℕ → Option ℕ} (hσ : σ ∈ patSet ρ S) :
    (((Finset.range (F * S.prod id)).filter (fun n => n % F = r₀ ∧ obsPat ρ S n = σ)).card : ℝ) /
      ((F * S.prod id : ℕ) : ℝ) =
      (F : ℝ)⁻¹ * patWeight ρ S σ := by
  have hcop : Nat.Coprime F (S.prod id) := by
    refine (coprime_prod_of_forall fun p hp => ?_).symm
    exact (hS p hp).1.coprime_iff_not_dvd.mpr fun hdiv =>
      not_le.mpr (hS p hp).2 (hF_pr p (Nat.mem_primeFactors.mpr ⟨(hS p hp).1, hdiv, by omega⟩))
  let R : ℕ → Finset ℕ := fun p =>
    match σ p with
    | none => Finset.range p \ palette ρ p 1
    | some r => if r ∈ palette ρ p 1 then {r} else ∅
  have hobs_iff : ∀ n, obsPat ρ S n = σ ↔ ∀ p ∈ S, n % p ∈ R p := by
    intro n; constructor
    · intro heq p hp
      have hpeq := congrFun heq p; dsimp [obsPat] at hpeq; dsimp [R]
      split_ifs at hpeq with hcond
      · rw [← hpeq]; simp [hcond.2]
      · rw [← hpeq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (hS p hp).1.pos),
          fun h => hcond ⟨hp, h⟩⟩
    · intro hall; funext p; dsimp [obsPat]
      by_cases hp : p ∈ S
      · have hr := hall p hp; dsimp [R] at hr
        cases hs : σ p with
        | none =>
          rw [hs] at hr
          have hnot : ¬ (p ∈ S ∧ n % p ∈ palette ρ p 1) := fun h => (Finset.mem_sdiff.mp hr).2 h.2
          simp [hnot]
        | some r =>
          rw [hs] at hr
          have hmem : r ∈ palette ρ p 1 := by
            have := (mem_patSet.mp hσ).1 p hp; rw [hs, mem_coordSet] at this; exact this
          simp only [hmem, ↓reduceIte, Finset.mem_singleton] at hr
          simp [hp, hr, hmem]
      · simp [hp, (mem_patSet.mp hσ).2 p hp]
  have hper_S : IsPeriodic (S.prod id) {n | obsPat ρ S n = σ} := fun x y hxy => by
    simp only [Set.mem_ofPred_eq, hobs_iff]
    refine forall₂_congr fun p hp => ?_
    rw [show x % p = y % p from Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem id hp) hxy]
  have hcrt : ((Finset.range (F * S.prod id)).filter (fun n => n % F = r₀ ∧ obsPat ρ S n = σ)).card =
      ((Finset.range F).filter (fun n => n % F = r₀)).card *
        ((Finset.range (S.prod id)).filter (fun n => obsPat ρ S n = σ)).card := by
    convert card_crt_range_mul hcop (fun n => n % F = r₀) (fun n => obsPat ρ S n = σ)
      (fun x y hxy => by simp [hxy]) hper_S
  rw [hcrt]
  have hFcard : ((Finset.range F).filter (fun n => n % F = r₀)).card = 1 := by
    rw [show (Finset.range F).filter (fun n => n % F = r₀) = {r₀} by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨hn, heq⟩ => by rwa [Nat.mod_eq_of_lt hn] at heq,
        fun h => by subst h; exact ⟨hr₀, Nat.mod_eq_of_lt hr₀⟩⟩, Finset.card_singleton]
  have hScard : ((Finset.range (S.prod id)).filter (fun n => obsPat ρ S n = σ)).card =
      ∏ p ∈ S, (R p).card := by
    rw [show (Finset.range (S.prod id)).filter (fun n => obsPat ρ S n = σ) =
        (Finset.range (S.prod id)).filter (fun n => ∀ p ∈ S, n % p ∈ R p) by
      ext n; simp [hobs_iff]]
    exact card_crt_primes (fun p hp => (hS p hp).1) R fun p hp => by
      dsimp [R]; cases hs : σ p with
      | none => exact Finset.sdiff_subset
      | some r =>
        dsimp only; split_ifs with hr
        · exact Finset.singleton_subset_iff.mpr (by simpa using palette_subset_range ρ p 1 hr)
        · exact Finset.empty_subset _
  rw [hFcard, hScard, one_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, patWeight]
  have hdiv : ∀ p ∈ S, ((R p).card : ℝ) / (p : ℝ) = nuCoord ρ p (σ p) := by
    intro p hp; dsimp [R, nuCoord]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (hS p hp).1.pos
    cases hs : σ p with
    | none =>
      have hsub : palette ρ p 1 ⊆ Finset.range p := by simpa using palette_subset_range ρ p 1
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_range,
        Nat.cast_sub ((Finset.card_le_card hsub).trans (by simp)), sub_div, div_self hp_pos.ne']
      rfl
    | some r => dsimp only; split_ifs <;> simp
  simp only [id_eq]
  rw [← Finset.prod_congr rfl hdiv, Finset.prod_div_distrib,
    div_mul_eq_div_div, inv_mul_eq_div, div_right_comm]

set_option maxHeartbeats 800000 in
/-- Exact identification `𝔼_ν[f] = tailHaar Q Q_Y a` for a reduced system `(Q, a)` realized by `ρ`. -/
theorem sum_nu_testMatches_eq_tailHaar {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ}
    {Q : Finset ℕ} {a : ℕ → ℤ} {Y F X : ℕ}
    (hF : 1 ≤ F) (hF_pr : ∀ p ∈ F.primeFactors, p ≤ Y)
    (hQ : ∀ q ∈ Q, q ≤ X ∧ IsReducedModulus Y F q) (hreal : Realizes ρ (Q : Set ℕ) a) :
    ∑ r₀ ∈ Finset.range F, ∑ σ ∈ patSet ρ (primesIoc (Y : ℝ) (X : ℝ)),
      (F : ℝ)⁻¹ * patWeight ρ (primesIoc (Y : ℝ) (X : ℝ)) σ *
        (if testMatches Q a Y r₀ σ then 1 else 0) =
      tailHaar Q (Q.filter (fun q => q ≤ Y)) a := by
  set S := primesIoc (Y : ℝ) (X : ℝ)
  set Q₀ := Q.filter (fun q => q ≤ Y)
  have hS : ∀ p ∈ S, Nat.Prime p ∧ Y < p := fun p hp => by
    have hm := (mem_primesIoc (Nat.cast_nonneg Y) (Nat.cast_nonneg X)).mp hp
    exact ⟨hm.1, by exact_mod_cast hm.2.1⟩
  set M := F * S.prod id
  have hM_pos : 1 ≤ M := Nat.mul_pos hF (prod_primes_pos fun p hp => (hS p hp).1)
  have hMr_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hsum_eq : ∑ r₀ ∈ Finset.range F, ∑ σ ∈ patSet ρ S,
      (F : ℝ)⁻¹ * patWeight ρ S σ * (if testMatches Q a Y r₀ σ then 1 else 0) =
      (((Finset.range M).filter (fun n => testMatches Q a Y (n % F) (obsPat ρ S n))).card : ℝ) / (M : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    have hpart : ∀ n ∈ Finset.range M,
        (if testMatches Q a Y (n % F) (obsPat ρ S n) then (1 : ℝ) else 0) =
        ∑ r₀ ∈ Finset.range F, ∑ σ ∈ patSet ρ S,
          if n % F = r₀ ∧ obsPat ρ S n = σ then (if testMatches Q a Y r₀ σ then 1 else 0) else 0 := by
      intro n _
      rw [Finset.sum_eq_single (n % F)]
      · rw [Finset.sum_eq_single (obsPat ρ S n)]
        · simp
        · intro σ _ hne; simp only [hne.symm, and_false, ↓reduceIte]
        · intro hmem; exact absurd (obsPat_mem_patSet ρ S n) hmem
      · intro r₀ _ hne; exact Finset.sum_eq_zero fun σ _ => by
          have : ¬ (n % F = r₀ ∧ obsPat ρ S n = σ) := fun h => hne h.1.symm; simp [this]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.mod_lt n hF)) hmem
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_congr rfl hpart]
    have hsw : ∀ f : ℕ → ℕ → (ℕ → Option ℕ) → ℝ,
        ∑ n ∈ Finset.range M, ∑ r₀ ∈ Finset.range F, ∑ σ ∈ patSet ρ S, f n r₀ σ =
        ∑ r₀ ∈ Finset.range F, ∑ σ ∈ patSet ρ S, ∑ n ∈ Finset.range M, f n r₀ σ := by
      intro f
      calc _ = ∑ r₀ ∈ Finset.range F, ∑ n ∈ Finset.range M, ∑ σ ∈ patSet ρ S, f n r₀ σ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [← card_range_obsPat hF hF_pr hS (Finset.mem_range.mp hr₀) hσ,
      Finset.card_filter, Nat.cast_sum, div_eq_mul_inv, mul_right_comm, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
  rw [hsum_eq]
  have hiff : ∀ n, testMatches Q a Y (n % F) (obsPat ρ S n) ↔ n ∈ fullCong Q a \ fullCong Q₀ a := by
    intro n; constructor
    · rintro ⟨hnot, q, hqQ, hlow, hhi⟩
      refine ⟨⟨q, hqQ, ?_⟩, fun h0 => hnot ?_⟩
      · rcases hQ q hqQ with ⟨_, hred⟩
        have hcop : Nat.Coprime (lowPart q (Y : ℝ)) ((highPrimes q (Y : ℝ)).prod id) := by
          refine (coprime_prod_of_forall fun p hp => ?_).symm
          have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hpY : Y < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
          exact hpr.coprime_iff_not_dvd.mpr fun hdiv =>
            not_le.mpr hpY (hF_pr p (Nat.mem_primeFactors.mpr ⟨hpr, hdiv.trans (isReduced_lowPart_dvd hred), by omega⟩))
        have hboth : (n : ℤ) ≡ a q [ZMOD ((lowPart q (Y : ℝ) : ℕ) : ℤ) * ((highPrimes q (Y : ℝ)).prod id : ℕ)] := by
          refine (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop)).mp ⟨?_, ?_⟩
          · have hd : ((lowPart q (Y : ℝ) : ℕ) : ℤ) ∣ (F : ℤ) := Nat.cast_dvd_cast (isReduced_lowPart_dvd hred)
            have h1 : (n : ℤ) ≡ ((n % F : ℕ) : ℤ) [ZMOD ((lowPart q (Y : ℝ) : ℕ) : ℤ)] := by
              rw [Int.ModEq, Int.natCast_emod, Int.emod_emod_of_dvd _ hd]
            exact h1.trans hlow
          · rw [Nat.cast_prod]
            refine Int.modEq_iff_dvd.mpr (Finset.prod_dvd_of_coprime
              (fun p₁ h1 p₂ h2 hne => Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes
                (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
                (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1)).mpr hne))
              fun p hp => ?_)
            dsimp only [id_eq]
            have hpq := (Finset.mem_filter.mp hp).1
            have hpY : Y < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
            have hpr := Nat.prime_of_mem_primeFactors hpq
            have heq := hhi p hpq hpY
            dsimp [obsPat] at heq
            by_cases hcond : p ∈ S ∧ n % p ∈ palette ρ p 1
            · simp only [hcond.1, hcond.2, and_self, ↓reduceIte, Option.some.injEq] at heq
              exact Int.modEq_iff_dvd.mp (show (n : ℤ) ≡ a q [ZMOD p] by
                rw [Int.ModEq, ← Int.natCast_emod, heq, Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_pos.mpr hpr.pos).ne')])
            · simp [hcond] at heq
        have hq_eq : ((q : ℕ) : ℤ) = ((lowPart q (Y : ℝ) : ℕ) : ℤ) * ((highPrimes q (Y : ℝ)).prod id : ℕ) := by
          exact_mod_cast isReduced_factor_eq hred
        rwa [hq_eq]
      · rcases h0 with ⟨q', hq', hmod⟩
        have hq'Q := (Finset.mem_filter.mp hq').1
        have hq'Y := (Finset.mem_filter.mp hq').2
        have hq'dvd : q' ∣ F := by
          have hred := (hQ q' hq'Q).2
          have hhp : highPrimes q' (Y : ℝ) = ∅ := by
            ext p; simp only [highPrimes, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
            intro hpq; exact_mod_cast (Nat.le_of_dvd hred.1 (Nat.dvd_of_mem_primeFactors hpq)).trans hq'Y
          have h1 := isReduced_factor_eq hred; rw [hhp, Finset.prod_empty, mul_one] at h1
          exact h1 ▸ isReduced_lowPart_dvd hred
        refine ⟨q', hq', ?_⟩
        have h1 : ((n % F : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD q'] := by
          rw [Int.ModEq, Int.natCast_emod, Int.emod_emod_of_dvd _ (Nat.cast_dvd_cast hq'dvd)]
        exact h1.trans hmod
    · rintro ⟨⟨q, hqQ, hmod⟩, hnot⟩
      rcases hQ q hqQ with ⟨hqX, hred⟩
      refine ⟨fun h0 => hnot ?_, q, hqQ, ?_, ?_⟩
      · rcases h0 with ⟨q', hq', hm'⟩
        have hq'Q := (Finset.mem_filter.mp hq').1
        have hq'Y := (Finset.mem_filter.mp hq').2
        have hq'dvd : q' ∣ F := by
          have hr' := (hQ q' hq'Q).2
          have hhp : highPrimes q' (Y : ℝ) = ∅ := by
            ext p; simp only [highPrimes, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
            intro hpq; exact_mod_cast (Nat.le_of_dvd hr'.1 (Nat.dvd_of_mem_primeFactors hpq)).trans hq'Y
          have h1 := isReduced_factor_eq hr'; rw [hhp, Finset.prod_empty, mul_one] at h1
          exact h1 ▸ isReduced_lowPart_dvd hr'
        exact ⟨q', hq', (show (n : ℤ) ≡ ((n % F : ℕ) : ℤ) [ZMOD q'] by
          rw [Int.ModEq, Int.natCast_emod, Int.emod_emod_of_dvd _ (Nat.cast_dvd_cast hq'dvd)]).trans hm'⟩
      · have h1 : ((n % F : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD ((lowPart q (Y : ℝ) : ℕ) : ℤ)] := by
          rw [Int.ModEq, Int.natCast_emod, Int.emod_emod_of_dvd _ (Nat.cast_dvd_cast (isReduced_lowPart_dvd hred))]
        exact h1.trans (hmod.of_dvd (Nat.cast_dvd_cast ⟨_, (isReduced_factor_eq hred).symm |> fun h => h.symm⟩))
      · intro p hpq hpY
        have hpr := Nat.prime_of_mem_primeFactors hpq
        have hpX : p ≤ X := (Nat.le_of_dvd hred.1 (Nat.dvd_of_mem_primeFactors hpq)).trans hqX
        have hpS : p ∈ S := (mem_primesIoc (Nat.cast_nonneg Y) (Nat.cast_nonneg X)).mpr
          ⟨hpr, by exact_mod_cast hpY, by exact_mod_cast hpX⟩
        have hnp : n % p = (a q % (p : ℤ)).toNat := by
          have hm := hmod.of_dvd (Nat.cast_dvd_cast (Nat.dvd_of_mem_primeFactors hpq))
          rw [Int.ModEq, ← Int.natCast_emod] at hm
          have hnn := Int.emod_nonneg (a q) (Nat.cast_pos.mpr hpr.pos).ne'
          omega
        have hpm : n % p ∈ palette ρ p 1 := by
          rw [hnp, realizes_high_prime hreal hqQ hred hpq hpY]
          refine emittedDigit_mem_palette hpr.one_le
            (isDecPPWord_toPPWord (isDecPrimeWord_primeWord fun r hr =>
              Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)) ?_
          intro pe hpe; rcases List.mem_map.mp hpe with ⟨r, hr, rfl⟩
          exact (Finset.mem_filter.mp (mem_primeWord.mp hr)).2
        have hpm' : (a q % (p : ℤ)).toNat ∈ palette ρ p 1 := hnp ▸ hpm
        simp [obsPat, hpS, hnp, hpm']
  have hfilt_eq : ((Finset.range M).filter (fun n => testMatches Q a Y (n % F) (obsPat ρ S n))).card =
      ((Finset.range M).filter (fun n => n ∈ fullCong Q a \ fullCong Q₀ a)).card := by
    congr 1; ext n; simp only [Finset.mem_filter, hiff]
  rw [hfilt_eq]
  have hlhs_pd : (((Finset.range M).filter (fun n => n ∈ fullCong Q a \ fullCong Q₀ a)).card : ℝ) / (M : ℝ) =
      periodicDensityOf M (fullCong Q a \ fullCong Q₀ a) := by
    unfold periodicDensityOf; convert rfl
  rw [hlhs_pd]
  have hun : Q ∪ Q₀ = Q := Finset.union_eq_left.mpr (Finset.filter_subset _ _)
  unfold tailHaar; rw [hun]
  have hQ_pos : 1 ≤ Q.lcm id := lcm_id_pos fun q hq => (hQ q hq).2.1
  have hQdvd : Q.lcm id ∣ M := by
    refine Finset.lcm_dvd fun q hq => ?_
    rcases hQ q hq with ⟨hqX, hred⟩
    rw [isReduced_factor_eq hred]
    refine mul_dvd_mul (isReduced_lowPart_dvd hred) (Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_)
    have hpq := (Finset.mem_filter.mp hp).1
    have hpY : Y < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact (mem_primesIoc (Nat.cast_nonneg Y) (Nat.cast_nonneg X)).mpr
      ⟨Nat.prime_of_mem_primeFactors hpq, by exact_mod_cast hpY,
       by exact_mod_cast (Nat.le_of_dvd hred.1 (Nat.dvd_of_mem_primeFactors hpq)).trans hqX⟩
  rcases hQdvd with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  rw [hk, mul_comm]
  exact periodicDensityOf_mul_eq hQ_pos hk1 (isPeriodic_sdiff
    (isPeriodic_fullCong fun q hq => Finset.dvd_lcm hq)
    (isPeriodic_fullCong fun q hq => Finset.dvd_lcm (Finset.filter_subset _ _ hq)))

end Erdos25Kdyj4
