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

public import Erdos25Agxd3y.Sec6
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 7: Closing Summation and Exponent Inequality

This module formalizes Section 7 of `25/agxd3y`:
1. The closing exponent inequality `closing_exponent_lt`:
   `(2/32 + 0.04) * log 2 - 0.9 * (0.99 - 1.2 * log 2) < -0.06`.
2. The `z`-free count bound `card_zFree_Ico_le` via `selberg_multi_sieve 1`.
3. The dyadic Hölder summation `sec7_dyadic_sum_bound` applying `sec6_moment_bound`
   (`b = 32`) without needing `Finset.sup` (using the `ℓ^{32}` domination
   `G ≤ (∑ G^{32})^{1/32}`).
4. The full summation `sec7_sum_bound` over `E_set ⊆ primesIoc w z`,
   `V_set ⊆ primesIoc z Z`, `S_lo ⊆ E_set ∩ primesIoc w P2`, and dyadic `W = 2^k`.
-/

@[expose] public section

open scoped BigOperators Classical
open Finset Erdos25Arith Erdos25Agxd3y.Mertens Erdos25Agxd3y.Sieve Erdos25Agxd3y.Sec2
  Erdos25Agxd3y.Sec6

namespace Erdos25Agxd3y.Sec7

/-! ### 1. Closing exponent inequality and power-mean helper -/

/-- Positive margin `0.99 - 1.2 * log 2 > 0` in the `b = 32` moment estimate. -/
lemma moment_eta_pos : 0 < (99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2 := by
  linarith [Real.log_two_lt_d9]

/-- Closing exponent inequality of Section 7 (`b = 32`, value `≈ -0.07135 < -0.06`). -/
theorem closing_exponent_lt :
    ((2 : ℝ) / 32 + 4 / 100) * Real.log 2 -
      (9 / 10 : ℝ) * ((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) < -(6 / 100 : ℝ) := by
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma sum_pow_two_pow_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) : ∀ k : ℕ,
    (∑ x ∈ s, f x) ^ (2 ^ k) ≤ (s.card : ℝ) ^ (2 ^ k - 1) * ∑ x ∈ s, f x ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    have ih := sum_pow_two_pow_le s f hf k
    have hsum_nn : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg hf
    have hpow_nn : 0 ≤ (∑ x ∈ s, f x) ^ (2 ^ k) := pow_nonneg hsum_nn _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun x => f x ^ (2 ^ k))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    calc (∑ x ∈ s, f x) ^ (2 ^ (k + 1))
        = ((∑ x ∈ s, f x) ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ ((s.card : ℝ) ^ (2 ^ k - 1) * ∑ x ∈ s, f x ^ (2 ^ k)) ^ 2 :=
          pow_le_pow_left₀ hpow_nn ih 2
      _ = (s.card : ℝ) ^ (2 * (2 ^ k - 1)) * (∑ x ∈ s, f x ^ (2 ^ k)) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm (2 ^ k - 1) 2]
      _ ≤ (s.card : ℝ) ^ (2 * (2 ^ k - 1)) * ((s.card : ℝ) * ∑ x ∈ s, (f x ^ (2 ^ k)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (s.card : ℝ) ^ (2 ^ (k + 1) - 1) * ∑ x ∈ s, f x ^ (2 ^ (k + 1)) := by
          rw [← mul_assoc, ← pow_succ]
          congr 1
          · congr 1; rw [pow_succ]; omega
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [← pow_mul, ← pow_succ]

/-! ### 2. `z`-free count on a dyadic interval -/

/-- Selberg sieve constant for `b = 1`. -/
noncomputable def Cs1 : ℝ := Classical.choose (selberg_multi_sieve 1 (by omega))

/-- Selberg sieve exponent for `b = 1`. -/
noncomputable def B0_1 : ℕ := Classical.choose (Classical.choose_spec (selberg_multi_sieve 1 (by omega)))

lemma Cs1_B0_1_spec : 0 < Cs1 ∧ 2 ≤ B0_1 ∧
    ∀ (z H : ℕ) (a : ℤ) (F : ℕ → Finset ℤ),
      2 ≤ z → (z : ℝ) ^ B0_1 ≤ (H : ℝ) →
      (∀ p ∈ Nat.primesLE z, IsDistinctMod p (F p) ∧ (F p).card ≤ 1 ∧ (F p).card < p) →
      (((Ico a (a + (H : ℤ))).filter (fun n => ∀ p ∈ Nat.primesLE z, ¬ hitsClass F p n)).card : ℝ) ≤
        Cs1 * (H : ℝ) * ∏ p ∈ Nat.primesLE z, (1 - ((F p).card : ℝ) / (p : ℝ)) :=
  Classical.choose_spec (Classical.choose_spec (selberg_multi_sieve 1 (by omega)))

/-- Combined sieve exponent for Section 7. -/
noncomputable def B7 : ℕ := max B6 B0_1

lemma B6_le_B7 : B6 ≤ B7 := le_max_left _ _

lemma B0_1_le_B7 : B0_1 ≤ B7 := le_max_right _ _

/-- Number of `z`-free integers in `[W, 2W)` is `≤ Cs1 * W / log z`. -/
lemma card_zFree_Ico_le {z : ℝ} {W : ℕ} (hz : 2 ≤ z) (hW : z ^ B0_1 ≤ (W : ℝ)) :
    (((Ico W (W + W)).filter (fun x => isZFree z x)).card : ℝ) ≤
      Cs1 * (W : ℝ) / Real.log z := by
  let zf := Nat.floor z
  have hzf2 : 2 ≤ zf := Nat.le_floor (by norm_cast)
  have hzf_le : (zf : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hW_zf : (zf : ℝ) ^ B0_1 ≤ (W : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hzf_le B0_1).trans hW
  let F : ℕ → Finset ℤ := fun _ => {0}
  have hF : ∀ p ∈ Nat.primesLE zf, IsDistinctMod p (F p) ∧ (F p).card ≤ 1 ∧ (F p).card < p := by
    intro p hp
    have hpr := (Nat.mem_primesLE.mp hp).2
    refine ⟨?_, by simp [F], by simp [F]; exact hpr.one_lt⟩
    intro a ha b hb _
    simp only [F, mem_singleton] at ha hb
    rw [ha, hb]
  have hsieve := Cs1_B0_1_spec.2.2 zf W (W : ℤ) F hzf2 hW_zf hF
  have hcard_le : ((Ico W (W + W)).filter (fun x => isZFree z x)).card ≤
      ((Ico (W : ℤ) ((W : ℤ) + (W : ℤ))).filter
        (fun n => ∀ p ∈ Nat.primesLE zf, ¬ hitsClass F p n)).card := by
    refine Finset.card_le_card_of_injOn (fun x : ℕ => (x : ℤ)) ?_ (fun a _ b _ h => Int.ofNat.inj h)
    intro x hx
    rcases mem_filter.mp hx with ⟨hxI, hxz⟩
    rcases mem_Ico.mp hxI with ⟨hlo, hhi⟩
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp only; exact_mod_cast hlo, by dsimp only; omega⟩, ?_⟩)
    intro p hp ⟨r, hr, hmod⟩
    simp only [F, mem_singleton] at hr
    subst hr
    have hdvd_z : (p : ℤ) ∣ (x : ℤ) := Int.modEq_zero_iff_dvd.mp hmod
    exact hxz p hp (Int.natCast_dvd_natCast.mp hdvd_z)
  have hprod : ∏ p ∈ Nat.primesLE zf, (1 - ((F p).card : ℝ) / (p : ℝ)) ≤ (Real.log z)⁻¹ := by
    have heq : ∏ p ∈ Nat.primesLE zf, (1 - ((F p).card : ℝ) / (p : ℝ)) = (eulerProd zf)⁻¹ := by
      unfold eulerProd
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp [F, one_div]
    rw [heq]
    have hlog_pos : 0 < Real.log z := Real.log_pos (by linarith)
    have hlb := (eulerProd_floor_bounds hz).1
    exact inv_anti₀ hlog_pos hlb
  have hCs_nn : 0 ≤ Cs1 * (W : ℝ) := mul_nonneg Cs1_B0_1_spec.1.le (Nat.cast_nonneg W)
  calc (((Ico W (W + W)).filter (fun x => isZFree z x)).card : ℝ)
      ≤ (((Ico (W : ℤ) ((W : ℤ) + (W : ℤ))).filter
          (fun n => ∀ p ∈ Nat.primesLE zf, ¬ hitsClass F p n)).card : ℝ) := by
        exact_mod_cast hcard_le
    _ ≤ Cs1 * (W : ℝ) * ∏ p ∈ Nat.primesLE zf, (1 - ((F p).card : ℝ) / (p : ℝ)) := hsieve
    _ ≤ Cs1 * (W : ℝ) * (Real.log z)⁻¹ := mul_le_mul_of_nonneg_left hprod hCs_nn
    _ = Cs1 * (W : ℝ) / Real.log z := by ring

/-! ### 3. `ℓ^{32}` majorant over high subsets and dyadic summation -/

/-- `ℓ^{32}` envelope of `Gfun` over all subsets `S_hi ⊆ E_set \ primesIoc w P2`. -/
noncomputable def maxGhi (E_set V_set S_lo : Finset ℕ) (e : ℤ)
    (P1 P2 R0 z N S w : ℝ) (x : ℕ) : ℝ :=
  (∑ S_hi ∈ (E_set \ primesIoc w P2).powerset,
    Gfun (∏ p ∈ S_lo ∪ S_hi, p) (∏ p ∈ (E_set \ (S_lo ∪ S_hi)) ∪ V_set, p)
      e P1 P2 R0 z N S E_set x ^ 32) ^ ((1 : ℝ) / 32)

lemma maxGhi_nonneg (E_set V_set S_lo : Finset ℕ) (e : ℤ)
    (P1 P2 R0 z N S w : ℝ) (x : ℕ) :
    0 ≤ maxGhi E_set V_set S_lo e P1 P2 R0 z N S w x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Gfun_nonneg ..) 32) _

lemma maxGhi_pow_32 (E_set V_set S_lo : Finset ℕ) (e : ℤ)
    (P1 P2 R0 z N S w : ℝ) (x : ℕ) :
    maxGhi E_set V_set S_lo e P1 P2 R0 z N S w x ^ 32 =
      ∑ S_hi ∈ (E_set \ primesIoc w P2).powerset,
        Gfun (∏ p ∈ S_lo ∪ S_hi, p) (∏ p ∈ (E_set \ (S_lo ∪ S_hi)) ∪ V_set, p)
          e P1 P2 R0 z N S E_set x ^ 32 := by
  unfold maxGhi
  have hnn : 0 ≤ ∑ S_hi ∈ (E_set \ primesIoc w P2).powerset,
      Gfun (∏ p ∈ S_lo ∪ S_hi, p) (∏ p ∈ (E_set \ (S_lo ∪ S_hi)) ∪ V_set, p)
        e P1 P2 R0 z N S E_set x ^ 32 :=
    Finset.sum_nonneg fun _ _ => pow_nonneg (Gfun_nonneg ..) 32
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

lemma Gfun_le_maxGhi {E_set V_set S_lo S_hi : Finset ℕ} {w P2 : ℝ}
    (hShi : S_hi ⊆ E_set \ primesIoc w P2) (e : ℤ)
    (P1 R0 z N S : ℝ) (x : ℕ) :
    Gfun (∏ p ∈ S_lo ∪ S_hi, p) (∏ p ∈ (E_set \ (S_lo ∪ S_hi)) ∪ V_set, p)
        e P1 P2 R0 z N S E_set x ≤
      maxGhi E_set V_set S_lo e P1 P2 R0 z N S w x := by
  refine le_of_pow_le_pow_left₀ (by norm_num : 32 ≠ 0) (maxGhi_nonneg ..) ?_
  rw [maxGhi_pow_32]
  exact Finset.single_le_sum
    (f := fun S_hi : Finset ℕ =>
      Gfun (∏ p ∈ S_lo ∪ S_hi, p) (∏ p ∈ (E_set \ (S_lo ∪ S_hi)) ∪ V_set, p)
        e P1 P2 R0 z N S E_set x ^ 32)
    (fun _ _ => pow_nonneg (Gfun_nonneg ..) 32) (mem_powerset.mpr hShi)

private lemma two_pow_card_le_exp {s : Finset ℕ} {t : ℝ} (hc : (s.card : ℝ) ≤ t) :
    (s.powerset.card : ℝ) ≤ Real.exp (t * Real.log 2) := by
  rw [Finset.card_powerset]
  push_cast
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (Real.log_pos (by norm_num)).le)

private lemma prod_E_le_z_pow {E_set : Finset ℕ} {z T : ℝ}
    (hz : 1 ≤ z)
    (hEz : ∀ q ∈ E_set, (q : ℝ) ≤ z) (hEc : (E_set.card : ℝ) ≤ 2 * T) :
    ∏ p ∈ E_set, (p : ℝ) ≤ z ^ Nat.floor (2 * T) := by
  have h1 : ∏ p ∈ E_set, (p : ℝ) ≤ ∏ _p ∈ E_set, z :=
    prod_le_prod_real (fun p _ => Nat.cast_nonneg p) hEz
  rw [Finset.prod_const] at h1
  have hcn : E_set.card ≤ Nat.floor (2 * T) := Nat.le_floor hEc
  exact h1.trans (pow_le_pow_right₀ hz hcn)

private lemma coprime_and_dvd_split {E_set V_set S_a : Finset ℕ} {w z Z : ℝ}
    (hE : E_set ⊆ primesIoc w z) (hV : V_set ⊆ primesIoc z Z) (hSa : S_a ⊆ E_set) :
    let A := ∏ p ∈ S_a, p
    let B := ∏ p ∈ (E_set \ S_a) ∪ V_set, p
    1 ≤ A ∧ 1 ≤ B ∧ Nat.Coprime A B ∧
      ∀ q ∈ Nat.primesLE (Nat.floor z), q ∣ A * B → q ∈ E_set := by
  intro A B
  have hE_pr : ∀ p ∈ E_set, Nat.Prime p := fun p hp => primesIoc_prime (hE hp)
  have hV_pr : ∀ p ∈ V_set, Nat.Prime p := fun p hp => primesIoc_prime (hV hp)
  have hSa_pr : ∀ p ∈ S_a, Nat.Prime p := fun p hp => hE_pr p (hSa hp)
  have hBset_pr : ∀ p ∈ (E_set \ S_a) ∪ V_set, Nat.Prime p := by
    intro p hp
    rcases mem_union.mp hp with hp1 | hp2
    · exact hE_pr p (mem_sdiff.mp hp1).1
    · exact hV_pr p hp2
  have hEV_disj : Disjoint E_set V_set :=
    (primesIoc_disjoint le_rfl).mono hE hV
  have hdisj : Disjoint S_a ((E_set \ S_a) ∪ V_set) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_sdiff, hEV_disj.mono_left hSa⟩
  refine ⟨prod_primes_pos _ hSa_pr, prod_primes_pos _ hBset_pr,
    coprime_prod_primes_of_disjoint hSa_pr hBset_pr hdisj, ?_⟩
  intro q hq hdvd
  have hq_pr := (Nat.mem_primesLE.mp hq).2
  rcases hq_pr.dvd_mul.mp hdvd with hA | hB
  · exact hSa ((prime_dvd_prod_primes hSa_pr hq_pr).mp hA)
  · rcases mem_union.mp ((prime_dvd_prod_primes hBset_pr hq_pr).mp hB) with h1 | h2
    · exact (mem_sdiff.mp h1).1
    · exfalso
      have hz_lt : z < (q : ℝ) := (mem_primesIoc.mp (hV h2)).2.1
      have hq_le_f : (q : ℝ) ≤ (Nat.floor z : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hq).1
      have hz_nn : 0 ≤ z := by
        by_contra hneg
        push Not at hneg
        rw [Nat.floor_of_nonpos hneg.le] at hq_le_f
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
        push_cast at hq_le_f; linarith
      linarith [Nat.floor_le hz_nn]

/-- Dyadic sum of `maxGhi` over `[W, 2W)` for fixed `E_set, V_set, S_lo`. -/
lemma sec7_dyadic_sum_bound {C6 : ℝ} (hC6_pos : 0 < C6)
    (hsec6 : ∀ {A B W : ℕ} {e : ℤ} {w P1 P2 R0 z N S T : ℝ} {E_set : Finset ℕ},
      1 ≤ A → 1 ≤ B → Nat.Coprime A B → (e = 1 ∨ e = -1) →
      2 ≤ w → 4 ≤ P1 → P1 ≤ P2 → P2 * N < R0 → 2000 ≤ R0 → R0 ≤ z →
      1 ≤ N → 0 ≤ S → 1 ≤ T → 2 * T ≤ R0 →
      Real.log z * Real.exp (32 * S) ≤ P1 →
      S ≤ Real.log (Real.log z / Real.log R0) →
      Real.log (Real.log P2 / Real.log P1) ≤ T →
      (∀ q ∈ E_set, Nat.Prime q ∧ (q : ℝ) ≤ z) →
      (E_set.card : ℝ) ≤ 2 * T →
      (∀ q ∈ Nat.primesLE (Nat.floor z), q ∣ A * B → q ∈ E_set) →
      2 ≤ W → (B : ℝ) * z ^ B6 ≤ (W : ℝ) → z ^ B6 ≤ (B : ℝ) →
      ∑ x ∈ (Ico W (W + W)).filter (fun x => isZFree z x),
          Gfun A B e P1 P2 R0 z N S E_set x ^ 32 ≤
        C6 * (W : ℝ) * (1 + Real.log N) ^ 32 / Real.log z *
          (1 + T) ^ 33 * Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S))
    {W : ℕ} {e : ℤ} {w P1 P2 R0 z Z N S T H12 : ℝ} {E_set V_set S_lo : Finset ℕ}
    (he : e = 1 ∨ e = -1)
    (hw : 2 ≤ w) (hP1 : 4 ≤ P1) (hP12 : P1 ≤ P2) (hP2N : P2 * N < R0)
    (hR0 : 2000 ≤ R0) (hR0z : R0 ≤ z)
    (hN : 1 ≤ N) (hS_lo : (9 / 10 : ℝ) * T ≤ S) (hT1 : 1 ≤ T) (h2T : 2 * T ≤ R0)
    (hP1_big : Real.log z * Real.exp (32 * S) ≤ P1)
    (hS_mert : S ≤ Real.log (Real.log z / Real.log R0))
    (hP12_mert : Real.log (Real.log P2 / Real.log P1) ≤ T)
    (hE : E_set ⊆ primesIoc w z) (hV : V_set ⊆ primesIoc z Z)
    (hEc : (E_set.card : ℝ) ≤ 2 * T) (hSlo : S_lo ⊆ E_set ∩ primesIoc w P2)
    (hzB7 : z ^ B7 ≤ H12) (hV_lb : H12 ≤ ∏ p ∈ V_set, (p : ℝ))
    (hW2 : 2 ≤ W) (hW_ub : (∏ p ∈ E_set, (p : ℝ)) * (∏ p ∈ V_set, (p : ℝ)) * z ^ B7 ≤ (W : ℝ)) :
    let K := 1 + Real.log N
    let η := (99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2
    ∑ x ∈ (Ico W (W + W)).filter (fun x => isZFree z x),
        maxGhi E_set V_set S_lo e P1 P2 R0 z N S w x ≤
      (1 + Cs1 + C6) * ((W : ℝ) * K / Real.log z) * (1 + T) ^ 2 *
        Real.exp (((2 : ℝ) / 32 * Real.log 2 - (9 / 10 : ℝ) * η) * T) := by
  intro K η
  have hz2 : 2 ≤ z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hη : 0 < η := moment_eta_pos
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hK_nn : 0 ≤ K := by dsimp [K]; linarith [Real.log_nonneg hN]
  have hCs1_pos : 0 < Cs1 := Cs1_B0_1_spec.1
  let Xf := (Ico W (W + W)).filter (fun x => isZFree z x)
  let E_hi := E_set \ primesIoc w P2
  have hE_pr : ∀ q ∈ E_set, Nat.Prime q ∧ (q : ℝ) ≤ z := fun q hq =>
    let ⟨h1, _, h2⟩ := mem_primesIoc.mp (hE hq); ⟨h1, h2⟩
  have hV_pr : ∀ q ∈ V_set, Nat.Prime q := fun q hq => primesIoc_prime (hV hq)
  have hE_prod_ge : 1 ≤ ∏ p ∈ E_set, (p : ℝ) :=
    one_le_prod_real (fun q hq => by exact_mod_cast (hE_pr q hq).1.one_le)
  have hV_prod_ge : 1 ≤ ∏ p ∈ V_set, (p : ℝ) :=
    one_le_prod_real (fun q hq => by exact_mod_cast (hV_pr q hq).one_le)
  have hW_zB0 : z ^ B0_1 ≤ (W : ℝ) := by
    have h1 : z ^ B0_1 ≤ z ^ B7 := pow_le_pow_right₀ hz1 B0_1_le_B7
    have h2 : z ^ B7 ≤ (∏ p ∈ E_set, (p : ℝ)) * (∏ p ∈ V_set, (p : ℝ)) * z ^ B7 :=
      le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hE_prod_ge hV_prod_ge)
    exact h1.trans (h2.trans hW_ub)
  have hXf_card : (Xf.card : ℝ) ≤ Cs1 * (W : ℝ) / Real.log z := card_zFree_Ico_le hz2 hW_zB0
  have hmom_each : ∀ S_hi ∈ E_hi.powerset,
      ∑ x ∈ Xf, Gfun (∏ p ∈ S_lo ∪ S_hi, p) (∏ p ∈ (E_set \ (S_lo ∪ S_hi)) ∪ V_set, p)
          e P1 P2 R0 z N S E_set x ^ 32 ≤
        C6 * (W : ℝ) * K ^ 32 / Real.log z * (1 + T) ^ 33 * Real.exp (-η * 32 * S) := by
    intro S_hi hShi
    have hSa : S_lo ∪ S_hi ⊆ E_set :=
      Finset.union_subset (hSlo.trans Finset.inter_subset_left)
        ((mem_powerset.mp hShi).trans Finset.sdiff_subset)
    obtain ⟨hA1, hB1, hcop, hdvd⟩ := coprime_and_dvd_split hE hV hSa
    have hEV_disj : Disjoint (E_set \ (S_lo ∪ S_hi)) V_set :=
      (primesIoc_disjoint le_rfl).mono (Finset.sdiff_subset.trans hE) hV
    have hB_cast : ((∏ p ∈ (E_set \ (S_lo ∪ S_hi)) ∪ V_set, p : ℕ) : ℝ) =
        (∏ p ∈ E_set \ (S_lo ∪ S_hi), (p : ℝ)) * (∏ p ∈ V_set, (p : ℝ)) := by
      rw [Finset.prod_union hEV_disj]; push_cast; rfl
    have hB_le : ((∏ p ∈ (E_set \ (S_lo ∪ S_hi)) ∪ V_set, p : ℕ) : ℝ) ≤
        (∏ p ∈ E_set, (p : ℝ)) * (∏ p ∈ V_set, (p : ℝ)) := by
      rw [hB_cast]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact prod_le_prod_subset_real Finset.sdiff_subset (fun p hp => by
        exact_mod_cast (hE_pr p hp).1.one_le)
    have hB_ge : (∏ p ∈ V_set, (p : ℝ)) ≤
        ((∏ p ∈ (E_set \ (S_lo ∪ S_hi)) ∪ V_set, p : ℕ) : ℝ) := by
      rw [hB_cast]
      refine le_mul_of_one_le_left (by positivity) ?_
      exact one_le_prod_real (fun p hp => by
        exact_mod_cast (hE_pr p (mem_sdiff.mp hp).1).1.one_le)
    have hWz6 : ((∏ p ∈ (E_set \ (S_lo ∪ S_hi)) ∪ V_set, p : ℕ) : ℝ) * z ^ B6 ≤ (W : ℝ) := by
      have h1 := mul_le_mul hB_le (pow_le_pow_right₀ hz1 B6_le_B7) (by positivity) (by positivity)
      exact h1.trans hW_ub
    have hz6B : z ^ B6 ≤ ((∏ p ∈ (E_set \ (S_lo ∪ S_hi)) ∪ V_set, p : ℕ) : ℝ) :=
      (pow_le_pow_right₀ hz1 B6_le_B7).trans (hzB7.trans (hV_lb.trans hB_ge))
    exact hsec6 hA1 hB1 hcop he hw hP1 hP12 hP2N hR0 hR0z hN hS0 hT1 h2T
      hP1_big hS_mert hP12_mert hE_pr hEc hdvd hW2 hWz6 hz6B
  have hEhi_card : (E_hi.powerset.card : ℝ) ≤ Real.exp (2 * T * Real.log 2) :=
    two_pow_card_le_exp ((by exact_mod_cast Finset.card_le_card Finset.sdiff_subset :
      (E_hi.card : ℝ) ≤ (E_set.card : ℝ)).trans hEc)
  have hRHS_nn : 0 ≤ (1 + Cs1 + C6) * ((W : ℝ) * K / Real.log z) * (1 + T) ^ 2 *
      Real.exp (((2 : ℝ) / 32 * Real.log 2 - (9 / 10 : ℝ) * η) * T) := by positivity
  refine le_of_pow_le_pow_left₀ (by norm_num : 32 ≠ 0) hRHS_nn ?_
  have hpm : (∑ x ∈ Xf, maxGhi E_set V_set S_lo e P1 P2 R0 z N S w x) ^ 32 ≤
      (Xf.card : ℝ) ^ 31 * ∑ x ∈ Xf, maxGhi E_set V_set S_lo e P1 P2 R0 z N S w x ^ 32 := by
    simpa only [show 2 ^ 5 = 32 by norm_num, show 32 - 1 = 31 by norm_num] using
      sum_pow_two_pow_le Xf (fun x => maxGhi E_set V_set S_lo e P1 P2 R0 z N S w x)
        (fun x _ => maxGhi_nonneg ..) 5
  have hsum32_rhs_nn : 0 ≤ C6 * (W : ℝ) * K ^ 32 / Real.log z * (1 + T) ^ 33 * Real.exp (-η * 32 * S) :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hC6_pos.le (Nat.cast_nonneg W))
      (pow_nonneg hK_nn 32)) hlogz.le) (by positivity)) (Real.exp_pos _).le
  have hsum32 : ∑ x ∈ Xf, maxGhi E_set V_set S_lo e P1 P2 R0 z N S w x ^ 32 ≤
      Real.exp (2 * T * Real.log 2) *
        (C6 * (W : ℝ) * K ^ 32 / Real.log z * (1 + T) ^ 33 * Real.exp (-η * 32 * S)) := by
    simp_rw [maxGhi_pow_32]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum hmom_each).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hEhi_card hsum32_rhs_nn
  have hC_pow : Cs1 ^ 31 * C6 ≤ (1 + Cs1 + C6) ^ 32 := by
    have h1 : Cs1 ^ 31 ≤ (1 + Cs1 + C6) ^ 31 := pow_le_pow_left₀ hCs1_pos.le (by linarith only [hC6_pos]) 31
    have h2 : C6 ≤ 1 + Cs1 + C6 := by linarith only [hCs1_pos]
    rw [pow_succ]
    exact mul_le_mul h1 h2 hC6_pos.le (pow_nonneg (by linarith only [hCs1_pos, hC6_pos]) 31)
  have hT_pow : (1 + T) ^ 33 ≤ ((1 + T) ^ 2) ^ 32 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith only [hT1]) (by norm_num)
  have hexp_pow : Real.exp (2 * T * Real.log 2) * Real.exp (-η * 32 * S) ≤
      (Real.exp (((2 : ℝ) / 32 * Real.log 2 - (9 / 10 : ℝ) * η) * T)) ^ 32 := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have h32 : ((32 : ℕ) : ℝ) = 32 := by norm_num
    rw [h32]
    nlinarith only [hS_lo, hη]
  have h1T_nn : 0 ≤ 1 + T := by linarith only [hT1]
  have hWK_nn : 0 ≤ (W : ℝ) * K / Real.log z := div_nonneg (mul_nonneg (Nat.cast_nonneg W) hK_nn) hlogz.le
  have hcomb : (Cs1 * (W : ℝ) / Real.log z) ^ 31 *
      (Real.exp (2 * T * Real.log 2) *
        (C6 * (W : ℝ) * K ^ 32 / Real.log z * (1 + T) ^ 33 * Real.exp (-η * 32 * S))) ≤
      ((1 + Cs1 + C6) * ((W : ℝ) * K / Real.log z) * (1 + T) ^ 2 *
        Real.exp (((2 : ℝ) / 32 * Real.log 2 - (9 / 10 : ℝ) * η) * T)) ^ 32 := by
    have hlhs : (Cs1 * (W : ℝ) / Real.log z) ^ 31 *
        (Real.exp (2 * T * Real.log 2) *
          (C6 * (W : ℝ) * K ^ 32 / Real.log z * (1 + T) ^ 33 * Real.exp (-η * 32 * S))) =
        (Cs1 ^ 31 * C6) * ((W : ℝ) * K / Real.log z) ^ 32 * (1 + T) ^ 33 *
          (Real.exp (2 * T * Real.log 2) * Real.exp (-η * 32 * S)) := by
      rw [show ((W : ℝ) * K / Real.log z) ^ 32 = ((W : ℝ) / Real.log z) ^ 31 *
          ((W : ℝ) / Real.log z) * K ^ 32 by
        rw [mul_div_right_comm, mul_pow, pow_succ ((W : ℝ) / Real.log z) 31]]
      rw [show (Cs1 * (W : ℝ) / Real.log z) ^ 31 = Cs1 ^ 31 * ((W : ℝ) / Real.log z) ^ 31 by
        rw [mul_div_assoc, mul_pow]]
      rw [show C6 * (W : ℝ) * K ^ 32 / Real.log z = C6 * ((W : ℝ) / Real.log z) * K ^ 32 by rw [mul_div_right_comm, mul_div_assoc]]
      generalize Cs1 ^ 31 = a1
      generalize ((W : ℝ) / Real.log z) ^ 31 = a2
      generalize ((W : ℝ) / Real.log z) = a3
      generalize K ^ 32 = a4
      generalize (1 + T) ^ 33 = a5
      generalize Real.exp (2 * T * Real.log 2) = e1
      generalize Real.exp (-η * 32 * S) = e2
      ring
    have hrhs : ((1 + Cs1 + C6) * ((W : ℝ) * K / Real.log z) * (1 + T) ^ 2 *
        Real.exp (((2 : ℝ) / 32 * Real.log 2 - (9 / 10 : ℝ) * η) * T)) ^ 32 =
        (1 + Cs1 + C6) ^ 32 * ((W : ℝ) * K / Real.log z) ^ 32 * ((1 + T) ^ 2) ^ 32 *
          (Real.exp (((2 : ℝ) / 32 * Real.log 2 - (9 / 10 : ℝ) * η) * T)) ^ 32 := by
      simp only [mul_pow]
    rw [hlhs, hrhs]
    have hC32 : 0 ≤ (1 + Cs1 + C6) ^ 32 := pow_nonneg (by linarith only [hCs1_pos, hC6_pos]) 32
    have hW32 : 0 ≤ ((W : ℝ) * K / Real.log z) ^ 32 := pow_nonneg hWK_nn 32
    have hT33 : 0 ≤ (1 + T) ^ 33 := pow_nonneg h1T_nn 33
    have hT64 : 0 ≤ ((1 + T) ^ 2) ^ 32 := pow_nonneg (pow_nonneg h1T_nn 2) 32
    have hE_nn : 0 ≤ Real.exp (2 * T * Real.log 2) * Real.exp (-η * 32 * S) :=
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_right hC_pow hW32) hT_pow hT33 (mul_nonneg hC32 hW32))
      hexp_pow hE_nn (mul_nonneg (mul_nonneg hC32 hW32) hT64)
  exact hpm.trans ((mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hXf_card 31)
    hsum32 (Finset.sum_nonneg fun _ _ => pow_nonneg (maxGhi_nonneg ..) 32)
    (pow_nonneg (div_nonneg (mul_nonneg hCs1_pos.le (Nat.cast_nonneg W)) hlogz.le) 31)).trans hcomb)

/-! ### 4. Full Section 7 outer summation -/

/-- The Section 7 outer arithmetic sum (for a single digit `a : Bool`). -/
noncomputable def sec7Sum (w P1 P2 R0 z Z N S T H12 H34 : ℝ) (X : ℕ) (a : Bool) : ℝ :=
  ∑ E_set ∈ (primesIoc w z).powerset.filter (fun E =>
      ((E ∩ primesIoc w P2).card : ℝ) ≤ (4 / 100 : ℝ) * T ∧ (E.card : ℝ) ≤ 2 * T),
    (∏ p ∈ E_set, (p : ℝ))⁻¹ *
    ∑ V_set ∈ (primesIoc z Z).powerset.filter (fun V : Finset ℕ => H12 ≤ ∏ p ∈ V, (p : ℝ)),
      (∏ p ∈ V_set, (p : ℝ))⁻¹ *
      ∑ S_lo ∈ (E_set ∩ primesIoc w P2).powerset,
        ∑ x ∈ (Icc 1 X).filter (fun x => isZFree z x ∧ H34 * (∏ p ∈ V_set, (p : ℝ)) ≤ (x : ℝ)),
          (x : ℝ)⁻¹ * maxGhi E_set V_set S_lo (eOf a) P1 P2 R0 z N S w x

/-- Section 7 full summation bound (uniform across all parameters). -/
theorem sec7_sum_bound :
    ∃ C7 : ℝ, 0 < C7 ∧
      ∀ {X : ℕ} {w P1 P2 R0 z Z N S T H12 H34 M : ℝ},
        2 ≤ X → 2 ≤ w → w ≤ z → z ≤ Z → 4 ≤ P1 → P1 ≤ P2 →
        P2 * N < R0 → 2000 ≤ R0 → R0 ≤ z →
        0 ≤ M → 1 ≤ N → Real.log N ≤ M * Real.log w →
        (9 / 10 : ℝ) * T ≤ S → 1 ≤ T → 2 * T ≤ R0 →
        Real.log z * Real.exp (32 * S) ≤ P1 →
        S ≤ Real.log (Real.log z / Real.log R0) →
        Real.log (Real.log P2 / Real.log P1) ≤ T →
        z ^ B7 ≤ H12 → 1 ≤ H12 →
        2 * z ^ Nat.floor (2 * T) * z ^ B7 ≤ H34 → 4 ≤ H34 →
        (Real.log (X : ℝ))⁻¹ * ∑ a : Bool, sec7Sum w P1 P2 R0 z Z N S T H12 H34 X a ≤
          C7 * (1 + M) * (Real.log Z / Real.log z) * (1 + T) ^ 2 *
            Real.exp (-(6 / 100 : ℝ) * T) := by
  obtain ⟨C6, hC6_pos, hsec6⟩ := sec6_moment_bound
  have hCs1_pos : 0 < Cs1 := Cs1_B0_1_spec.1
  let C0 := 1 + Cs1 + C6
  have hC0_pos : 0 < C0 := by dsimp [C0]; linarith only [hCs1_pos, hC6_pos]
  refine ⟨144 * cMert3 ^ 2 * C0, by have := cMert3_pos; positivity, ?_⟩
  intro X w P1 P2 R0 z Z N S T H12 H34 M
    hX2 hw hwz hzZ hP1 hP12 hP2N hR0 hR0z hM hN hlogN hS_lo hT1 h2T
    hP1_big hS_mert hP12_mert hzB7 hH12_1 hH34_z hH34_4
  let K := 1 + Real.log N
  let η := (99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2
  have hX_r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlw_pos : 0 < Real.log w := Real.log_pos (by linarith)
  have hlw_ge : (1 : ℝ) / 2 ≤ Real.log w :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hw)
  have hz2 : 2 ≤ z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have hK_nn : 0 ≤ K := by dsimp [K]; linarith [Real.log_nonneg hN]
  have hK_le : K ≤ 2 * (1 + M) * Real.log w := by dsimp [K]; nlinarith only [hlogN, hlw_ge, hM]
  have hdyad_card : ((Icc 0 (Nat.log 2 X)).card : ℝ) ≤ 4 * Real.log (X : ℝ) := by
    rw [Nat.card_Icc]; push_cast
    have hpow : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hL_ge : (1 : ℝ) / 2 ≤ Real.log (X : ℝ) :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) hX_r)
    have hl2 := half_le_log_two
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
  have hinner_a : ∀ a : Bool,
      sec7Sum w P1 P2 R0 z Z N S T H12 H34 X a ≤
        4 * Real.log (X : ℝ) * (3 * cMert3 * (Real.log z / Real.log w)) *
          (3 * cMert3 * (Real.log Z / Real.log z)) *
          (C0 * (K / Real.log z) * (1 + T) ^ 2 * Real.exp (-(6 / 100 : ℝ) * T)) := by
    intro a
    unfold sec7Sum
    let D0 := 4 * Real.log (X : ℝ) * (C0 * (K / Real.log z) * (1 + T) ^ 2 *
      Real.exp (-(6 / 100 : ℝ) * T))
    have hD0_nn : 0 ≤ D0 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg hC0_pos.le (div_nonneg hK_nn hlogz.le)) (by positivity)) (Real.exp_pos _).le)
    have hEV_inner : ∀ E_set ∈ (primesIoc w z).powerset.filter (fun E =>
          ((E ∩ primesIoc w P2).card : ℝ) ≤ (4 / 100 : ℝ) * T ∧ (E.card : ℝ) ≤ 2 * T),
        ∀ V_set ∈ (primesIoc z Z).powerset.filter (fun V : Finset ℕ => H12 ≤ ∏ p ∈ V, (p : ℝ)),
          ∑ S_lo ∈ (E_set ∩ primesIoc w P2).powerset,
            ∑ x ∈ (Icc 1 X).filter (fun x => isZFree z x ∧ H34 * (∏ p ∈ V_set, (p : ℝ)) ≤ (x : ℝ)),
              (x : ℝ)⁻¹ * maxGhi E_set V_set S_lo (eOf a) P1 P2 R0 z N S w x ≤ D0 := by
      intro E_set hEm V_set hVm
      rcases mem_filter.mp hEm with ⟨hEp, hElo_c, hEc⟩
      have hE := mem_powerset.mp hEp
      rcases mem_filter.mp hVm with ⟨hVp, hV_lb⟩
      have hV := mem_powerset.mp hVp
      have hE_prod_le : ∏ p ∈ E_set, (p : ℝ) ≤ z ^ Nat.floor (2 * T) :=
        prod_E_le_z_pow (by linarith) (fun q hq => (mem_primesIoc.mp (hE hq)).2.2) hEc
      have hV_pos : 1 ≤ ∏ p ∈ V_set, (p : ℝ) := hH12_1.trans hV_lb
      have hSlo_each : ∀ S_lo ∈ (E_set ∩ primesIoc w P2).powerset,
          ∑ x ∈ (Icc 1 X).filter (fun x => isZFree z x ∧ H34 * (∏ p ∈ V_set, (p : ℝ)) ≤ (x : ℝ)),
            (x : ℝ)⁻¹ * maxGhi E_set V_set S_lo (eOf a) P1 P2 R0 z N S w x ≤
          4 * Real.log (X : ℝ) * (C0 * (K / Real.log z) * (1 + T) ^ 2 *
            Real.exp (((2 : ℝ) / 32 * Real.log 2 - (9 / 10 : ℝ) * η) * T)) := by
        intro S_lo hSlom
        let kSet := (Icc 0 (Nat.log 2 X)).filter (fun k =>
          H34 * (∏ p ∈ V_set, (p : ℝ)) < (2 * (2 ^ k : ℕ) : ℝ))
        have hcov : (Icc 1 X).filter (fun x => isZFree z x ∧ H34 * (∏ p ∈ V_set, (p : ℝ)) ≤ (x : ℝ)) ⊆
            kSet.biUnion (fun k => (Ico (2 ^ k) (2 ^ k + 2 ^ k)).filter (fun x => isZFree z x)) := by
          intro x hx
          rcases mem_filter.mp hx with ⟨hxI, hxz, hxlb⟩
          rcases mem_Icc.mp hxI with ⟨hx1, hxX⟩
          refine mem_biUnion.mpr ⟨Nat.log 2 x, ?_, ?_⟩
          · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right hxX⟩, ?_⟩
            have hlt : x < 2 * 2 ^ Nat.log 2 x := by
              rw [mul_comm, ← pow_succ]; exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
            have hlt_r : (x : ℝ) < (2 * (2 ^ Nat.log 2 x : ℕ) : ℝ) := by exact_mod_cast hlt
            linarith only [hxlb, hlt_r]
          · refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩, hxz⟩
            have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
            rw [pow_succ] at this; omega
        refine (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ =>
          mul_nonneg (by positivity) (maxGhi_nonneg ..))).trans ?_
        refine (sum_biUnion_le_of_nonneg (fun _ =>
          mul_nonneg (by positivity) (maxGhi_nonneg ..))).trans ?_
        have hk_each : ∀ k ∈ kSet,
            ∑ x ∈ (Ico (2 ^ k) (2 ^ k + 2 ^ k)).filter (fun x => isZFree z x),
              (x : ℝ)⁻¹ * maxGhi E_set V_set S_lo (eOf a) P1 P2 R0 z N S w x ≤
            C0 * (K / Real.log z) * (1 + T) ^ 2 *
              Real.exp (((2 : ℝ) / 32 * Real.log 2 - (9 / 10 : ℝ) * η) * T) := by
          intro k hk
          have hk_lb := (mem_filter.mp hk).2
          have hW_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
          have hW2 : 2 ≤ 2 ^ k := by
            have : (4 : ℝ) * 1 ≤ H34 * (∏ p ∈ V_set, (p : ℝ)) := by nlinarith only [hH34_4, hV_pos]
            have h2k : (2 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by linarith only [this, hk_lb]
            have : 2 < 2 ^ k := by exact_mod_cast h2k
            omega
          have hW_ub : (∏ p ∈ E_set, (p : ℝ)) * (∏ p ∈ V_set, (p : ℝ)) * z ^ B7 ≤ ((2 ^ k : ℕ) : ℝ) := by
            have h1 : 2 * ((∏ p ∈ E_set, (p : ℝ)) * z ^ B7) ≤ H34 := by
              have := mul_le_mul_of_nonneg_right hE_prod_le (show 0 ≤ z ^ B7 by positivity)
              linarith only [this, hH34_z]
            have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ ∏ p ∈ V_set, (p : ℝ) by positivity)
            linarith only [h2, hk_lb]
          have hdyad := sec7_dyadic_sum_bound hC6_pos hsec6 (eOf_pm_one a) hw hP1 hP12 hP2N
            hR0 hR0z hN hS_lo hT1 h2T hP1_big hS_mert hP12_mert hE hV hEc
            (mem_powerset.mp hSlom) hzB7 hV_lb hW2 hW_ub
          calc ∑ x ∈ (Ico (2 ^ k) (2 ^ k + 2 ^ k)).filter (fun x => isZFree z x),
                (x : ℝ)⁻¹ * maxGhi E_set V_set S_lo (eOf a) P1 P2 R0 z N S w x
              ≤ ∑ x ∈ (Ico (2 ^ k) (2 ^ k + 2 ^ k)).filter (fun x => isZFree z x),
                ((2 ^ k : ℕ) : ℝ)⁻¹ * maxGhi E_set V_set S_lo (eOf a) P1 P2 R0 z N S w x := by
                refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (maxGhi_nonneg ..)
                exact inv_anti₀ hW_pos (by exact_mod_cast (mem_Ico.mp (mem_filter.mp hx).1).1)
            _ = ((2 ^ k : ℕ) : ℝ)⁻¹ * ∑ x ∈ (Ico (2 ^ k) (2 ^ k + 2 ^ k)).filter (fun x => isZFree z x),
                maxGhi E_set V_set S_lo (eOf a) P1 P2 R0 z N S w x := (Finset.mul_sum _ _ _).symm
            _ ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ * (C0 * (((2 ^ k : ℕ) : ℝ) * K / Real.log z) * (1 + T) ^ 2 *
                Real.exp (((2 : ℝ) / 32 * Real.log 2 - (9 / 10 : ℝ) * η) * T)) :=
                mul_le_mul_of_nonneg_left hdyad (by positivity)
            _ = C0 * (K / Real.log z) * (1 + T) ^ 2 *
                Real.exp (((2 : ℝ) / 32 * Real.log 2 - (9 / 10 : ℝ) * η) * T) := by
                field_simp [hW_pos.ne']
        refine (Finset.sum_le_sum hk_each).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hB_nn : 0 ≤ C0 * (K / Real.log z) * (1 + T) ^ 2 *
            Real.exp (((2 : ℝ) / 32 * Real.log 2 - (9 / 10 : ℝ) * η) * T) :=
          mul_nonneg (mul_nonneg (mul_nonneg hC0_pos.le (div_nonneg hK_nn hlogz.le)) (by positivity))
            (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right
          ((by exact_mod_cast Finset.card_le_card (filter_subset _ _) :
            (kSet.card : ℝ) ≤ ((Icc 0 (Nat.log 2 X)).card : ℝ)).trans hdyad_card) hB_nn
      refine (Finset.sum_le_sum hSlo_each).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hElo_pow : ((E_set ∩ primesIoc w P2).powerset.card : ℝ) ≤
          Real.exp ((4 / 100 : ℝ) * T * Real.log 2) := two_pow_card_le_exp hElo_c
      have hexp_comb : Real.exp ((4 / 100 : ℝ) * T * Real.log 2) *
          Real.exp (((2 : ℝ) / 32 * Real.log 2 - (9 / 10 : ℝ) * η) * T) ≤
          Real.exp (-(6 / 100 : ℝ) * T) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hc := closing_exponent_lt
        dsimp only [η]
        nlinarith only [hc, hT1]
      calc ((E_set ∩ primesIoc w P2).powerset.card : ℝ) *
            (4 * Real.log (X : ℝ) * (C0 * (K / Real.log z) * (1 + T) ^ 2 *
              Real.exp (((2 : ℝ) / 32 * Real.log 2 - (9 / 10 : ℝ) * η) * T)))
          ≤ Real.exp ((4 / 100 : ℝ) * T * Real.log 2) *
            (4 * Real.log (X : ℝ) * (C0 * (K / Real.log z) * (1 + T) ^ 2 *
              Real.exp (((2 : ℝ) / 32 * Real.log 2 - (9 / 10 : ℝ) * η) * T))) :=
            mul_le_mul_of_nonneg_right hElo_pow
              (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg hC0_pos.le
                (div_nonneg hK_nn hlogz.le)) (by positivity)) (Real.exp_pos _).le))
        _ = 4 * Real.log (X : ℝ) * (C0 * (K / Real.log z) * (1 + T) ^ 2) *
            (Real.exp ((4 / 100 : ℝ) * T * Real.log 2) *
              Real.exp (((2 : ℝ) / 32 * Real.log 2 - (9 / 10 : ℝ) * η) * T)) := by ring
        _ ≤ 4 * Real.log (X : ℝ) * (C0 * (K / Real.log z) * (1 + T) ^ 2) *
            Real.exp (-(6 / 100 : ℝ) * T) :=
            mul_le_mul_of_nonneg_left hexp_comb
              (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hC0_pos.le
                (div_nonneg hK_nn hlogz.le)) (by positivity)))
        _ = D0 := by dsimp [D0]; ring
    have hV_sum := sum_inv_powerset_primesIoc_le hz2 hzZ
    have hE_sum := sum_inv_powerset_primesIoc_le hw hwz
    have hV_step : ∀ E_set ∈ (primesIoc w z).powerset.filter (fun E =>
          ((E ∩ primesIoc w P2).card : ℝ) ≤ (4 / 100 : ℝ) * T ∧ (E.card : ℝ) ≤ 2 * T),
        ∑ V_set ∈ (primesIoc z Z).powerset.filter (fun V : Finset ℕ => H12 ≤ ∏ p ∈ V, (p : ℝ)),
          (∏ p ∈ V_set, (p : ℝ))⁻¹ *
          ∑ S_lo ∈ (E_set ∩ primesIoc w P2).powerset,
            ∑ x ∈ (Icc 1 X).filter (fun x => isZFree z x ∧ H34 * (∏ p ∈ V_set, (p : ℝ)) ≤ (x : ℝ)),
              (x : ℝ)⁻¹ * maxGhi E_set V_set S_lo (eOf a) P1 P2 R0 z N S w x ≤
          (3 * cMert3 * (Real.log Z / Real.log z)) * D0 := by
      intro E_set hEm
      calc _ ≤ ∑ V_set ∈ (primesIoc z Z).powerset.filter (fun V : Finset ℕ => H12 ≤ ∏ p ∈ V, (p : ℝ)),
              (∏ p ∈ V_set, (p : ℝ))⁻¹ * D0 :=
            Finset.sum_le_sum fun V_set hVm =>
              mul_le_mul_of_nonneg_left (hEV_inner E_set hEm V_set hVm) (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
        _ = (∑ V_set ∈ (primesIoc z Z).powerset.filter (fun V : Finset ℕ => H12 ≤ ∏ p ∈ V, (p : ℝ)),
              (∏ p ∈ V_set, (p : ℝ))⁻¹) * D0 := (Finset.sum_mul ..).symm
        _ ≤ (3 * cMert3 * (Real.log Z / Real.log z)) * D0 :=
            mul_le_mul_of_nonneg_right
              ((Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                (fun _ _ _ => inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))).trans hV_sum) hD0_nn
    calc _ ≤ ∑ E_set ∈ (primesIoc w z).powerset.filter (fun E =>
            ((E ∩ primesIoc w P2).card : ℝ) ≤ (4 / 100 : ℝ) * T ∧ (E.card : ℝ) ≤ 2 * T),
            (∏ p ∈ E_set, (p : ℝ))⁻¹ * ((3 * cMert3 * (Real.log Z / Real.log z)) * D0) :=
          Finset.sum_le_sum fun E_set hEm =>
            mul_le_mul_of_nonneg_left (hV_step E_set hEm) (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
      _ = (∑ E_set ∈ (primesIoc w z).powerset.filter (fun E =>
            ((E ∩ primesIoc w P2).card : ℝ) ≤ (4 / 100 : ℝ) * T ∧ (E.card : ℝ) ≤ 2 * T),
            (∏ p ∈ E_set, (p : ℝ))⁻¹) * ((3 * cMert3 * (Real.log Z / Real.log z)) * D0) :=
          (Finset.sum_mul ..).symm
      _ ≤ (3 * cMert3 * (Real.log z / Real.log w)) *
            ((3 * cMert3 * (Real.log Z / Real.log z)) * D0) :=
          mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))).trans hE_sum) (by have := cMert3_pos; positivity)
      _ = _ := by dsimp [D0]; ring
  have htwo : ∑ a : Bool, sec7Sum w P1 P2 R0 z Z N S T H12 H34 X a ≤
      2 * (4 * Real.log (X : ℝ) * (3 * cMert3 * (Real.log z / Real.log w)) *
        (3 * cMert3 * (Real.log Z / Real.log z)) *
        (C0 * (K / Real.log z) * (1 + T) ^ 2 * Real.exp (-(6 / 100 : ℝ) * T))) := by
    rw [Fintype.sum_bool]
    linarith only [hinner_a true, hinner_a false]
  calc (Real.log (X : ℝ))⁻¹ * ∑ a : Bool, sec7Sum w P1 P2 R0 z Z N S T H12 H34 X a
      ≤ (Real.log (X : ℝ))⁻¹ * (2 * (4 * Real.log (X : ℝ) * (3 * cMert3 * (Real.log z / Real.log w)) *
          (3 * cMert3 * (Real.log Z / Real.log z)) *
          (C0 * (K / Real.log z) * (1 + T) ^ 2 * Real.exp (-(6 / 100 : ℝ) * T)))) :=
        mul_le_mul_of_nonneg_left htwo (by positivity)
    _ = 72 * cMert3 ^ 2 * C0 * (K / Real.log w) * (Real.log Z / Real.log z) * (1 + T) ^ 2 *
          Real.exp (-(6 / 100 : ℝ) * T) := by
        field_simp [hL_pos.ne', hlogz.ne', hlw_pos.ne']; ring
    _ ≤ 72 * cMert3 ^ 2 * C0 * (2 * (1 + M)) * (Real.log Z / Real.log z) * (1 + T) ^ 2 *
          Real.exp (-(6 / 100 : ℝ) * T) := by
        have hKw : K / Real.log w ≤ 2 * (1 + M) := (div_le_iff₀ hlw_pos).mpr hK_le
        have hc := cMert3_pos
        have h54 : 0 ≤ 72 * cMert3 ^ 2 * C0 := by positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKw h54) (by positivity))
            (by positivity))
          (Real.exp_pos _).le
    _ = _ := by ring

end Erdos25Agxd3y.Sec7
