/-
Copyright 2026 Formalization of Erdős Problem 25 (Section 3: Marker & Erasure Test).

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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 3: The Marker and the Erasure Test

Formalizes the absolute parameters `uConst = 2 ^ 50`, `RConst = uConst ^ 4`, `DConst = uConst ^ 3`,
the dyadic scales `yScale X τ i = exp (τ ^ 3 * log X / RConst ^ i)`, the prime blocks `blockPrimes`,
the block count `K_blocks`, the maximal active matching `maxMatch`, the marker `marker`, the
dyadic rough-quotient bound `(3)`, the `x`-domination bounds at `K = 0`, `j = 0`, `1 ≤ j < K`,
and `j = K`, and the `Z_i`-domination bound on regular blocks.
-/

@[expose] public section

open scoped BigOperators ENNReal
open Erdos25Arith Erdos25Smooth Erdos25Geo

namespace Erdos25Sec3

/-! ### 1. Explicit absolute constants and elementary log / harmonic helpers -/

def uConst : ℕ := 2 ^ 50
def RConst : ℕ := uConst ^ 4
def DConst : ℕ := uConst ^ 3

noncomputable def logR : ℝ := Real.log (RConst : ℝ)
noncomputable def kappaConst : ℝ := logR / (98304 * (RConst : ℝ))
noncomputable def gammaConst : ℝ := kappaConst / 4
noncomputable def AConst : ℝ := 24000 * (RConst : ℝ)
def C1Const : ℕ := 240

lemma uConst_pos : 0 < uConst := by unfold uConst; positivity
lemma RConst_ge_two : 2 ≤ RConst := by
  have : 2 ≤ uConst := by unfold uConst; norm_num
  have h1 : 2 ^ 4 ≤ uConst ^ 4 := Nat.pow_le_pow_left this 4
  exact le_trans (by norm_num) h1
lemma RConst_pos : 0 < RConst := by linarith [RConst_ge_two]
lemma DConst_pos : 0 < DConst := by unfold DConst; exact pow_pos uConst_pos 3
lemma DConst_mul_uConst : DConst * uConst = RConst := by
  unfold DConst RConst; ring
lemma DConst_ge_16 : 16 ≤ DConst := by
  have : 4 ≤ uConst := by unfold uConst; norm_num
  have : 4 ^ 3 ≤ uConst ^ 3 := Nat.pow_le_pow_left this 3
  exact le_trans (by norm_num) this

lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_two_lt_d9]

lemma logR_eq : logR = 200 * Real.log 2 := by
  have hR : (RConst : ℝ) = (2 : ℝ) ^ (200 : ℕ) := by
    unfold RConst uConst; norm_num
  rw [logR, hR, Real.log_pow]; norm_num

lemma logR_ge_100 : (100 : ℝ) ≤ logR := by
  rw [logR_eq]; linarith [half_le_log_two]

lemma logR_pos : 0 < logR := by linarith [logR_ge_100]

lemma kappaConst_pos : 0 < kappaConst := by
  unfold kappaConst
  have hR : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
  have := logR_pos
  positivity

lemma gammaConst_pos : 0 < gammaConst := by
  unfold gammaConst; linarith [kappaConst_pos]

lemma AConst_ge_one : (1 : ℝ) ≤ AConst := by
  unfold AConst
  have hR : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
  linarith

lemma AConst_mul_gamma_ge_six : (6 : ℝ) ≤ AConst * gammaConst := by
  unfold AConst gammaConst kappaConst
  have hR : (RConst : ℝ) ≠ 0 := by exact_mod_cast RConst_pos.ne'
  have h1 : 24000 * (RConst : ℝ) * (logR / (98304 * (RConst : ℝ)) / 4) =
      24000 * logR / (98304 * 4) := by field_simp [hR]
  rw [h1]
  linarith [logR_ge_100]

lemma half_log_le_log_floor {z : ℝ} (hz : 2 ≤ z) :
    Real.log z / 2 ≤ Real.log (⌊z⌋₊ : ℝ) := by
  have hfl2 : 2 ≤ ⌊z⌋₊ := Nat.le_floor hz
  have hfl_pos : (0 : ℝ) < ⌊z⌋₊ := by exact_mod_cast (by omega : 0 < ⌊z⌋₊)
  have hfl_r : (2 : ℝ) ≤ ⌊z⌋₊ := by exact_mod_cast hfl2
  have hz_lt : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
  have hsq : z ≤ (⌊z⌋₊ : ℝ) ^ 2 := by nlinarith
  have hlog : Real.log z ≤ Real.log ((⌊z⌋₊ : ℝ) ^ 2) := Real.log_le_log (by linarith) hsq
  rw [Real.log_pow] at hlog; push_cast at hlog; linarith

lemma log_two_pow_succ (a : ℕ) :
    Real.log ((2 ^ (a + 1) : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) * Real.log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

lemma nat_log_two_le_mul_log {x : ℝ} {a : ℕ} (ha : ((2 ^ a : ℕ) : ℝ) ≤ x) :
    (a : ℝ) * Real.log 2 ≤ Real.log x := by
  have h1 : Real.log ((2 ^ a : ℕ) : ℝ) ≤ Real.log x := Real.log_le_log (by positivity) ha
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
  exact h1

lemma nat_log_two_succ_gt_div {x : ℝ} (hx : 0 < x) {a : ℕ} (ha : x < ((2 ^ (a + 1) : ℕ) : ℝ)) :
    Real.log x / Real.log 2 < ((a + 1 : ℕ) : ℝ) := by
  have h1 : Real.log x < Real.log ((2 ^ (a + 1) : ℕ) : ℝ) := Real.log_lt_log hx ha
  rw [log_two_pow_succ] at h1
  exact (div_lt_iff₀ (by linarith [half_le_log_two])).mpr h1

lemma inv_succ_le_log_div {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast (by omega : 0 < n + 1)
  have hexp := Real.add_one_le_exp (-((n + 1 : ℕ) : ℝ)⁻¹)
  have hval : -((n + 1 : ℕ) : ℝ)⁻¹ + 1 = (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rw [hval] at hexp
  have hlog := Real.log_le_log (by positivity) hexp
  rw [Real.log_exp, Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog
  rw [Real.log_div hn1_pos.ne' hn_pos.ne']
  linarith

lemma sum_inv_Icc_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ k ∈ Finset.Icc A B, (k : ℝ)⁻¹ ≤ 1 + Real.log ((B : ℝ) / (A : ℝ)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hA_r : (1 : ℝ) ≤ A := by exact_mod_cast hA
    rw [div_self (by linarith), Real.log_one, add_zero]
    exact inv_le_one_of_one_le₀ hA_r
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm1 : 1 ≤ m := hA.trans hm
    have hstep := inv_succ_le_log_div hm1
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast (by omega : 0 < m + 1)
    have hA_pos : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
    have hmul : Real.log ((m : ℝ) / (A : ℝ)) + Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) =
        Real.log (((m + 1 : ℕ) : ℝ) / (A : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    linarith

lemma sum_inv_Icc_one_le (B : ℕ) (hB : 1 ≤ B) :
    ∑ k ∈ Finset.Icc 1 B, (k : ℝ)⁻¹ ≤ 1 + Real.log (B : ℝ) := by
  simpa using sum_inv_Icc_le le_rfl hB

lemma sum_inv_Icc_le_zero_ok (B : ℕ) (hB : 2 ≤ B) :
    ∑ k ∈ Finset.Icc 1 B, (k : ℝ)⁻¹ ≤ 3 * Real.log (B : ℝ) := by
  have h1 := sum_inv_Icc_one_le B (by omega)
  have hlog : (1 : ℝ) / 2 ≤ Real.log (B : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hB))
  linarith

lemma inv_mul_log_le_geoWeight_toReal {X m : ℕ} (hX : 2 ≤ X) (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    ((m : ℝ) * Real.log (X : ℝ))⁻¹ ≤ 12288 * (geoWeight (Nat.primesLE X) m).toReal := by
  have hsm : IsSmooth (Nat.primesLE X) m := isSmooth_of_le hm1 hmX
  rw [geoWeight_eq_inv_mul_prod (fun _ hp => (Nat.mem_primesLE.mp hp).2) hsm,
    prod_one_sub_inv_primesLE]
  have hep_pos := eulerProd_pos X
  have hep_hi : eulerProd X ≤ 12288 * Real.log (X : ℝ) := by
    have h := (eulerProd_floor_bounds (y := (X : ℝ)) (by exact_mod_cast hX)).2
    simpa [Nat.floor_natCast] using h
  have hlogX : (0 : ℝ) < Real.log (X : ℝ) :=
    lt_of_lt_of_le (by norm_num) (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hX)))
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [ENNReal.toReal_ofReal (by positivity)]
  rw [inv_le_comm₀ (by positivity) (by positivity)]
  have hinv : (12288 * ((m : ℝ)⁻¹ * (eulerProd X)⁻¹))⁻¹ = (m : ℝ) * (eulerProd X / 12288) := by
    field_simp
  rw [hinv]
  nlinarith

lemma inv_mul_log_le_geoWeight {X m : ℕ} (hX : 2 ≤ X) (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    ENNReal.ofReal ((m : ℝ) * Real.log (X : ℝ))⁻¹ ≤ 12288 * geoWeight (Nat.primesLE X) m := by
  have h := inv_mul_log_le_geoWeight_toReal hX hm1 hmX
  have hne : geoWeight (Nat.primesLE X) m ≠ ⊤ := by
    have hsm : IsSmooth (Nat.primesLE X) m := isSmooth_of_le hm1 hmX
    rw [geoWeight_eq_inv_mul_prod (fun _ hp => (Nat.mem_primesLE.mp hp).2) hsm]
    exact ENNReal.ofReal_ne_top
  calc ENNReal.ofReal ((m : ℝ) * Real.log (X : ℝ))⁻¹
      ≤ ENNReal.ofReal (12288 * (geoWeight (Nat.primesLE X) m).toReal) := ENNReal.ofReal_le_ofReal h
    _ = 12288 * ENNReal.ofReal (geoWeight (Nat.primesLE X) m).toReal := by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ = 12288 * geoWeight (Nat.primesLE X) m := by rw [ENNReal.ofReal_toReal hne]

lemma tsum_finset_le_tsum_of_sub {s : Finset ℕ} {f : ℕ → ℝ≥0∞} :
    ∑ m ∈ s, f m ≤ ∑' m : ℕ, f m :=
  sum_le_tsum s

lemma harmonic_weight_toReal_sum {S : Finset ℕ} {g : ℕ → ℝ} (hg : ∀ n ∈ S, 0 ≤ g n) :
    ENNReal.ofReal (∑ n ∈ S, g n) = ∑ n ∈ S, ENNReal.ofReal (g n) :=
  ENNReal.ofReal_sum_of_nonneg hg

/-! ### 2. Core setup: predicate `f`, harmonic measure `ν_X`, scales `yScale`, blocks, marker -/

/-- The shifted test function `f(v) = true` iff some `q ∈ Q` divides `v` and no `r ∈ Q₀` divides `v`. -/
def testF (Q Q₀ : Finset ℕ) (v : ℕ) : Bool :=
  open Classical in
  decide ((∃ q ∈ Q, q ∣ v) ∧ ∀ r ∈ Q₀, ¬ r ∣ v)

lemma testF_eq_true_iff (Q Q₀ : Finset ℕ) (v : ℕ) :
    testF Q Q₀ v = true ↔ (∃ q ∈ Q, q ∣ v) ∧ ∀ r ∈ Q₀, ¬ r ∣ v := by
  classical simp [testF]

lemma testF_eq_false_iff (Q Q₀ : Finset ℕ) (v : ℕ) :
    testF Q Q₀ v = false ↔ ¬ ((∃ q ∈ Q, q ∣ v) ∧ ∀ r ∈ Q₀, ¬ r ∣ v) := by
  classical simp [testF]

/-- Exact monotonicity with `1 ≤ v` hypothesis (clean version). -/
lemma testF_mono_above_pos {Q Q₀ : Finset ℕ} {Y u v : ℕ}
    (hQ₀_le : ∀ r ∈ Q₀, r ≤ Y) (hQ₀_pos : ∀ r ∈ Q₀, 1 ≤ r)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (huv : ∀ p : ℕ, Nat.Prime p → u.factorization p ≤ v.factorization p)
    (hlow : ∀ p : ℕ, Nat.Prime p → p ≤ Y → v.factorization p ≤ u.factorization p)
    (hfu : testF Q Q₀ u = true) :
    testF Q Q₀ v = true := by
  rw [testF_eq_true_iff] at hfu ⊢
  have hu_ne := Nat.one_le_iff_ne_zero.mp hu
  have hv_ne := Nat.one_le_iff_ne_zero.mp hv
  have hdvd : u ∣ v := by
    rw [← Nat.factorization_le_iff_dvd hu_ne hv_ne]
    intro p
    by_cases hp : Nat.Prime p
    · exact huv p hp
    · rw [Nat.factorization_eq_zero_of_not_prime u hp]; exact Nat.zero_le _
  refine ⟨?_, ?_⟩
  · rcases hfu.1 with ⟨q, hq, hqu⟩; exact ⟨q, hq, hqu.trans hdvd⟩
  · intro r hr hrv
    have hr1 := hQ₀_pos r hr
    have hr_ne := Nat.one_le_iff_ne_zero.mp hr1
    apply hfu.2 r hr
    rw [← Nat.factorization_le_iff_dvd hr_ne hu_ne]
    intro p
    by_cases hp : p ∈ r.primeFactors
    · have hpr := Nat.prime_of_mem_primeFactors hp
      have hpY : p ≤ Y := (Nat.le_of_dvd hr1 (Nat.dvd_of_mem_primeFactors hp)).trans (hQ₀_le r hr)
      exact ((Nat.factorization_le_iff_dvd hr_ne hv_ne).mpr hrv p).trans (hlow p hpr hpY)
    · rw [← Nat.support_factorization] at hp
      rw [Finsupp.notMem_support_iff.mp hp]; exact Nat.zero_le _

/-- Active delayed-congruence hit in `B \ U₀` using shifted representative `b = -c`. -/
def inTail (Q Q₀ : Finset ℕ) (c n : ℕ) : Prop :=
  1 ≤ n ∧ (∃ q ∈ Q, q ≤ n ∧ q ∣ n + c) ∧ ∀ r ∈ Q₀, ¬ r ∣ n + c

/-- Normalized logarithmic mass `ν_X` in `ℝ≥0∞` on `Icc 1 X`. -/
noncomputable def nuX (X : ℕ) (E : ℕ → Prop) : ℝ≥0∞ :=
  open Classical in
  ∑ n ∈ (Finset.Icc 1 X).filter E, ENNReal.ofReal ((n : ℝ) * Real.log (X : ℝ))⁻¹

lemma nuX_mono {X : ℕ} {E₁ E₂ : ℕ → Prop} (h : ∀ n, 1 ≤ n → n ≤ X → E₁ n → E₂ n) :
    nuX X E₁ ≤ nuX X E₂ := by
  classical
  unfold nuX
  refine Finset.sum_le_sum_of_subset ?_
  intro n hn
  rcases Finset.mem_filter.mp hn with ⟨hnI, h1⟩
  rcases Finset.mem_Icc.mp hnI with ⟨hlo, hhi⟩
  exact Finset.mem_filter.mpr ⟨hnI, h n hlo hhi h1⟩

lemma nuX_eq_sum_ite {X : ℕ} (E : ℕ → Prop) [DecidablePred E] :
    nuX X E = ∑ n ∈ (Finset.Icc 1 X).filter E, ENNReal.ofReal ((n : ℝ) * Real.log (X : ℝ))⁻¹ := by
  unfold nuX; refine Finset.sum_congr (by ext n; simp) (fun _ _ => rfl)

lemma nuX_eq_zero {X : ℕ} {E : ℕ → Prop} (h : ∀ n, 1 ≤ n → n ≤ X → ¬ E n) :
    nuX X E = 0 := by
  classical
  rw [nuX_eq_sum_ite]
  have hem : (Finset.Icc 1 X).filter E = ∅ :=
    Finset.eq_empty_of_forall_notMem fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨hnI, he⟩
      rcases Finset.mem_Icc.mp hnI with ⟨h1, h2⟩
      exact h n h1 h2 he
  rw [hem, Finset.sum_empty]

lemma nuX_le_card_mul {X : ℕ} {E : ℕ → Prop} [DecidablePred E] {w : ℝ≥0∞}
    (hw : ∀ n, 1 ≤ n → n ≤ X → E n → ENNReal.ofReal ((n : ℝ) * Real.log (X : ℝ))⁻¹ ≤ w) :
    nuX X E ≤ (((Finset.Icc 1 X).filter E).card : ℝ≥0∞) * w := by
  rw [nuX_eq_sum_ite]
  calc _ ≤ ∑ _n ∈ (Finset.Icc 1 X).filter E, w := Finset.sum_le_sum fun n hn => by
        rcases Finset.mem_filter.mp hn with ⟨hnI, he⟩
        rcases Finset.mem_Icc.mp hnI with ⟨h1, h2⟩
        exact hw n h1 h2 he
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

lemma nuX_or_le {X : ℕ} (E₁ E₂ : ℕ → Prop) :
    nuX X (fun n => E₁ n ∨ E₂ n) ≤ nuX X E₁ + nuX X E₂ := by
  classical
  rw [nuX_eq_sum_ite, nuX_eq_sum_ite, nuX_eq_sum_ite, Finset.filter_or]
  exact le_self_add.trans_eq (Finset.sum_union_inter (s₁ := (Finset.Icc 1 X).filter E₁) (s₂ := (Finset.Icc 1 X).filter E₂) (f := fun n => ENNReal.ofReal ((n : ℝ) * Real.log (X : ℝ))⁻¹))

lemma nuX_exists_le {ι : Type} (s : Finset ι) {X : ℕ} (E : ι → ℕ → Prop) :
    nuX X (fun n => ∃ i ∈ s, E i n) ≤ ∑ i ∈ s, nuX X (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, nuX_eq_zero]
    rintro _ _ _ ⟨_, h, _⟩; exact Finset.notMem_empty _ h
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    refine (nuX_mono (E₂ := fun n => E a n ∨ ∃ i ∈ t, E i n) fun n _ _ ⟨i, hi, hei⟩ => ?_).trans
      ((nuX_or_le _ _).trans (add_le_add_right ih _))
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact Or.inl hei
    · exact Or.inr ⟨i, hit, hei⟩

lemma nuX_le_three {X : ℕ} (hX : 2 ≤ X) (E : ℕ → Prop) :
    nuX X E ≤ 3 := by
  classical
  calc nuX X E ≤ nuX X (fun _ => True) := nuX_mono (fun _ _ _ _ => trivial)
    _ = ∑ n ∈ Finset.Icc 1 X, ENNReal.ofReal ((n : ℝ) * Real.log (X : ℝ))⁻¹ := by
        unfold nuX; congr 1; ext n; simp
    _ = ENNReal.ofReal (∑ n ∈ Finset.Icc 1 X, ((n : ℝ) * Real.log (X : ℝ))⁻¹) :=
        (ENNReal.ofReal_sum_of_nonneg fun n _ => by
          have hlog : (0 : ℝ) < Real.log (X : ℝ) :=
            lt_of_lt_of_le (by norm_num) (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hX)))
          positivity).symm
    _ ≤ ENNReal.ofReal 3 := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hlog : (0 : ℝ) < Real.log (X : ℝ) :=
          lt_of_lt_of_le (by norm_num) (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hX)))
        have hrew : (∑ n ∈ Finset.Icc 1 X, ((n : ℝ) * Real.log (X : ℝ))⁻¹) =
            (Real.log (X : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        rw [hrew, inv_mul_le_iff₀ hlog]
        linarith [sum_inv_Icc_le_zero_ok X hX]
    _ = 3 := by norm_num

/-- Reference tail probability `τ = ∑' m, [testF Q Q₀ m] * geoWeight (primesLE X) m` in `ℝ≥0∞`. -/
noncomputable def tauENN (X : ℕ) (Q Q₀ : Finset ℕ) : ℝ≥0∞ :=
  ∑' m : ℕ, if testF Q Q₀ m = true then geoWeight (Nat.primesLE X) m else 0

/-- Scales `y_i = exp(τ^3 * log X / R^i)`. -/
noncomputable def yScale (X : ℕ) (τ : ℝ) (i : ℕ) : ℝ :=
  Real.exp (τ ^ 3 * Real.log (X : ℝ) / (RConst : ℝ) ^ i)

lemma yScale_pos (X : ℕ) (τ : ℝ) (i : ℕ) : 0 < yScale X τ i := Real.exp_pos _

lemma log_yScale (X : ℕ) (τ : ℝ) (i : ℕ) :
    Real.log (yScale X τ i) = τ ^ 3 * Real.log (X : ℝ) / (RConst : ℝ) ^ i :=
  Real.log_exp _

lemma log_yScale_succ (X : ℕ) (τ : ℝ) (i : ℕ) :
    Real.log (yScale X τ i) = (RConst : ℝ) * Real.log (yScale X τ (i + 1)) := by
  simp only [log_yScale, pow_succ]
  have hR : (RConst : ℝ) ≠ 0 := by exact_mod_cast RConst_pos.ne'
  field_simp [hR]

lemma yScale_eq_pow_R (X : ℕ) (τ : ℝ) (i : ℕ) :
    yScale X τ i = (yScale X τ (i + 1)) ^ RConst := by
  apply Real.log_injOn_pos (yScale_pos _ _ _) (pow_pos (yScale_pos _ _ _) _)
  rw [Real.log_pow, log_yScale_succ]

lemma yScale_anti {X : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ : 0 ≤ τ) {i j : ℕ} (hij : i ≤ j) :
    yScale X τ j ≤ yScale X τ i := by
  unfold yScale
  apply Real.exp_le_exp.mpr
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hnum : 0 ≤ τ ^ 3 * Real.log (X : ℝ) := by positivity
  have hpow : (RConst : ℝ) ^ i ≤ (RConst : ℝ) ^ j :=
    pow_le_pow_right₀ (by exact_mod_cast (by linarith [RConst_ge_two] : 1 ≤ RConst)) hij
  exact div_le_div_of_nonneg_left hnum (by exact_mod_cast pow_pos RConst_pos i) hpow

lemma yScale_zero_le {X : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    yScale X τ 0 ≤ (X : ℝ) := by
  unfold yScale; simp only [pow_zero, div_one]
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hτ3 : τ ^ 3 ≤ 1 := by nlinarith [pow_nonneg hτ0 2]
  calc Real.exp (τ ^ 3 * Real.log (X : ℝ))
      ≤ Real.exp (Real.log (X : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = (X : ℝ) := Real.exp_log (by exact_mod_cast (by omega : 0 < X))

/-- Number of blocks `K`: smallest `k` with `yScale X τ (k + 1) < Y`. -/
lemma exists_yScale_succ_lt {X Y : ℕ} {τ : ℝ} (hY : 2 ≤ Y) :
    ∃ k : ℕ, yScale X τ (k + 1) < (Y : ℝ) := by
  have hY_pos : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hlogY : (1 : ℝ) / 2 ≤ Real.log (Y : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hY))
  let C : ℝ := |τ ^ 3 * Real.log (X : ℝ)|
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * C)
  refine ⟨k, ?_⟩
  rw [← Real.log_lt_log_iff (yScale_pos _ _ _) hY_pos, log_yScale]
  have hR2 : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
  have hpow : (k + 1 : ℝ) ≤ (RConst : ℝ) ^ (k + 1) := by
    calc (k + 1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          have : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt Nat.lt_two_pow_self
          exact_mod_cast this
      _ ≤ (RConst : ℝ) ^ (k + 1) := pow_le_pow_left₀ (by norm_num) hR2 _
  have hpos : (0 : ℝ) < (RConst : ℝ) ^ (k + 1) := by exact_mod_cast pow_pos RConst_pos (k + 1)
  rw [div_lt_iff₀ hpos]
  have h1 : τ ^ 3 * Real.log (X : ℝ) ≤ C := le_abs_self _
  nlinarith

noncomputable def KBlocks (X Y : ℕ) (τ : ℝ) : ℕ :=
  open Classical in
  if h : ∃ k : ℕ, yScale X τ (k + 1) < (Y : ℝ) then Nat.find h else 0

lemma yScale_KBlocks_succ_lt {X Y : ℕ} {τ : ℝ} (hY : 2 ≤ Y) :
    yScale X τ (KBlocks X Y τ + 1) < (Y : ℝ) := by
  classical
  have h := exists_yScale_succ_lt (X := X) (τ := τ) hY
  simp only [KBlocks, h, ↓reduceDIte]
  exact Nat.find_spec h

lemma Y_le_yScale_of_le_KBlocks {X Y : ℕ} {τ : ℝ} (hY : 2 ≤ Y) {i : ℕ}
    (hi1 : 1 ≤ i) (hiK : i ≤ KBlocks X Y τ) :
    (Y : ℝ) ≤ yScale X τ i := by
  classical
  have h := exists_yScale_succ_lt (X := X) (τ := τ) hY
  simp only [KBlocks, h, ↓reduceDIte] at hiK
  have hnot := Nat.find_min h (m := i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega] at hnot
  exact le_of_not_gt hnot

lemma yScale_ge_two_of_le_KBlocks {X Y : ℕ} {τ : ℝ} (hY : 2 ≤ Y) (hX : 1 ≤ X) (hτ : 0 ≤ τ)
    (hK : 1 ≤ KBlocks X Y τ) {i : ℕ} (hiK : i ≤ KBlocks X Y τ) :
    (2 : ℝ) ≤ yScale X τ i := by
  by_cases hi0 : i = 0
  · subst hi0
    have h1 : (Y : ℝ) ≤ yScale X τ 1 := Y_le_yScale_of_le_KBlocks hY le_rfl hK
    have h2 : yScale X τ 1 ≤ yScale X τ 0 := yScale_anti hX hτ (by omega)
    have hYr : (2 : ℝ) ≤ Y := by exact_mod_cast hY
    linarith
  · exact le_trans (by exact_mod_cast hY) (Y_le_yScale_of_le_KBlocks hY (by omega) hiK)

/-- Prime block `I_i = (y_i, y_{i-1}]` for `i ≥ 1`. -/
noncomputable def blockPrimes (X : ℕ) (τ : ℝ) (i : ℕ) : Finset ℕ :=
  Nat.primesLE ⌊yScale X τ (i - 1)⌋₊ \ Nat.primesLE ⌊yScale X τ i⌋₊

lemma blockPrimes_prime {X : ℕ} {τ : ℝ} {i p : ℕ} (hp : p ∈ blockPrimes X τ i) :
    Nat.Prime p :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2

lemma blockPrimes_subset_primesLE {X : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (i : ℕ) : blockPrimes X τ i ⊆ Nat.primesLE X := by
  intro p hp
  have h1 := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
  have hy : yScale X τ (i - 1) ≤ (X : ℝ) :=
    (yScale_anti hX hτ0 (Nat.zero_le _)).trans (yScale_zero_le hX hτ0 hτ1)
  have hfl : ⌊yScale X τ (i - 1)⌋₊ ≤ X := Nat.floor_le_of_le hy
  exact Nat.mem_primesLE.mpr ⟨h1.1.trans hfl, h1.2⟩

lemma blockPrimes_disjoint {X : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) :
    Disjoint (blockPrimes X τ i) (blockPrimes X τ j) := by
  wlog hlt : i < j generalizing i j
  · exact (this hj hi hij.symm (by omega)).symm
  refine Finset.disjoint_left.mpr fun p hpi hpj => ?_
  have h1 := Finset.mem_sdiff.mp hpi
  have h2 := Finset.mem_sdiff.mp hpj
  have hle : ⌊yScale X τ (j - 1)⌋₊ ≤ ⌊yScale X τ i⌋₊ :=
    Nat.floor_mono (yScale_anti hX hτ0 (by omega))
  have hp_le := (Nat.mem_primesLE.mp h2.1).1
  have hp_pr := (Nat.mem_primesLE.mp h2.1).2
  exact h1.2 (Nat.mem_primesLE.mpr ⟨hp_le.trans hle, hp_pr⟩)

lemma blockPrimes_disjoint_primesLE {X : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ)
    {i k : ℕ} (_hi : 1 ≤ i) (hik : i ≤ k) :
    Disjoint (blockPrimes X τ i) (Nat.primesLE ⌊yScale X τ k⌋₊) := by
  refine Finset.disjoint_left.mpr fun p hpi hpk => ?_
  have h1 := Finset.mem_sdiff.mp hpi
  have h2 := Nat.mem_primesLE.mp hpk
  have hle : ⌊yScale X τ k⌋₊ ≤ ⌊yScale X τ i⌋₊ := Nat.floor_mono (yScale_anti hX hτ0 hik)
  exact h1.2 (Nat.mem_primesLE.mpr ⟨h2.1.trans hle, h2.2⟩)

lemma blockPrimes_gt_Y {X Y : ℕ} {τ : ℝ} (hY : 2 ≤ Y) {i p : ℕ}
    (hi : 1 ≤ i) (hiK : i ≤ KBlocks X Y τ) (hp : p ∈ blockPrimes X τ i) : Y < p := by
  have h1 := Finset.mem_sdiff.mp hp
  have hpr := (Nat.mem_primesLE.mp h1.1).2
  have hYfl : Y ≤ ⌊yScale X τ i⌋₊ := Nat.le_floor (Y_le_yScale_of_le_KBlocks hY hi hiK)
  by_contra hle; push Not at hle
  exact h1.2 (Nat.mem_primesLE.mpr ⟨hle.trans hYfl, hpr⟩)

/-- Maximal multiple `m ≤ n` of some active `q ∈ Q` (`q ≤ n`) dividing `n + c`. -/
noncomputable def maxMatch (Q : Finset ℕ) (c n : ℕ) : ℕ :=
  open Classical in
  let S := (Finset.Icc 1 n).filter (fun m => m ∣ n + c ∧ ∃ q ∈ Q, q ≤ n ∧ q ∣ m)
  if h : S.Nonempty then S.max' h else 0

lemma maxMatch_spec {Q Q₀ : Finset ℕ} {c n : ℕ} (hn : inTail Q Q₀ c n) :
    1 ≤ maxMatch Q c n ∧ maxMatch Q c n ≤ n ∧ maxMatch Q c n ∣ n + c ∧
    testF Q Q₀ (maxMatch Q c n) = true ∧
    IsRough (n / maxMatch Q c n) (((n + c) / maxMatch Q c n : ℕ) : ℤ) := by
  classical
  set S := (Finset.Icc 1 n).filter (fun m => m ∣ n + c ∧ ∃ q ∈ Q, q ≤ n ∧ q ∣ m)
  rcases hn with ⟨hn1, ⟨q₀, hq₀Q, hq₀n, hq₀d⟩, hno⟩
  have hq₀1 : 1 ≤ q₀ := by
    by_contra h0; push Not at h0
    have : q₀ = 0 := by omega
    subst this; simp at hq₀d; omega
  have hne : S.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq₀1, hq₀n⟩, hq₀d, q₀, hq₀Q, hq₀n, dvd_rfl⟩⟩
  have hm_eq : maxMatch Q c n = S.max' hne := by simp only [maxMatch, S, hne, ↓reduceDIte]
  rw [hm_eq]
  set m := S.max' hne
  have hmS : m ∈ S := Finset.max'_mem S hne
  rcases Finset.mem_filter.mp hmS with ⟨hmI, hmd, q, hqQ, hqn, hqm⟩
  rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmn⟩
  refine ⟨hm1, hmn, hmd, ?_, ?_⟩
  · rw [testF_eq_true_iff]
    exact ⟨⟨q, hqQ, hqm⟩, fun r hr hrm => hno r hr (hrm.trans hmd)⟩
  · intro p hp hp_le hpd
    have hpd_nat : p ∣ (n + c) / m := Int.ofNat_dvd.mp hpd
    have hpm_dvd : p * m ∣ n + c := by
      rcases hpd_nat with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := Nat.mul_div_cancel' hmd
      rw [hk] at this; linarith
    have hpm_le : p * m ≤ n := by
      calc p * m ≤ (n / m) * m := Nat.mul_le_mul_right m hp_le
        _ ≤ n := Nat.div_mul_le_self n m
    have hpm1 : 1 ≤ p * m := Nat.mul_pos hp.pos hm1
    have hpmS : p * m ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpm1, hpm_le⟩, hpm_dvd, q, hqQ, hqn, hqm.trans (dvd_mul_left m p)⟩
    have hmax := Finset.le_max' S (p * m) hpmS
    have := hp.two_le
    nlinarith

/-- Marker `j`: largest `1 ≤ i ≤ K` with `n ≤ m * yScale (i - 1)`, or `0` if none. -/
noncomputable def marker (X Y : ℕ) (τ : ℝ) (m n : ℕ) : ℕ :=
  open Classical in
  let S := (Finset.Icc 1 (KBlocks X Y τ)).filter (fun i => (n : ℝ) ≤ (m : ℝ) * yScale X τ (i - 1))
  if h : S.Nonempty then S.max' h else 0

lemma marker_le_K (X Y : ℕ) (τ : ℝ) (m n : ℕ) : marker X Y τ m n ≤ KBlocks X Y τ := by
  classical
  unfold marker; dsimp only
  split_ifs with h
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1).2
  · exact Nat.zero_le _

lemma marker_eq_zero_iff {X Y : ℕ} {τ : ℝ} {m n : ℕ} (hK : 1 ≤ KBlocks X Y τ)
    (hX : 1 ≤ X) (hτ : 0 ≤ τ) :
    marker X Y τ m n = 0 ↔ (m : ℝ) * yScale X τ 0 < (n : ℝ) := by
  classical
  unfold marker; dsimp only
  constructor
  · intro h
    split_ifs at h with hne
    · have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1).1
      omega
    · by_contra hle; push Not at hle
      exact hne ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hK⟩, by simpa using hle⟩⟩
  · intro hlt
    split_ifs with hne
    · exfalso
      rcases hne with ⟨i, hi⟩
      rcases Finset.mem_filter.mp hi with ⟨_, hle⟩
      have ha : yScale X τ (i - 1) ≤ yScale X τ 0 := yScale_anti hX hτ (Nat.zero_le _)
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    · rfl

lemma marker_pos_bounds {X Y : ℕ} {τ : ℝ} {m n : ℕ} (hj : 1 ≤ marker X Y τ m n) :
    (n : ℝ) ≤ (m : ℝ) * yScale X τ (marker X Y τ m n - 1) ∧
    (marker X Y τ m n < KBlocks X Y τ → (m : ℝ) * yScale X τ (marker X Y τ m n) < (n : ℝ)) := by
  classical
  unfold marker at hj ⊢; dsimp only at hj ⊢
  split_ifs at hj with hne
  · simp only [hne, ↓reduceDIte]
    refine ⟨(Finset.mem_filter.mp (Finset.max'_mem _ hne)).2, ?_⟩
    intro hlt
    by_contra hle; push Not at hle
    have hmem : Finset.max' _ hne + 1 ∈
        (Finset.Icc 1 (KBlocks X Y τ)).filter (fun i => (n : ℝ) ≤ (m : ℝ) * yScale X τ (i - 1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simpa using hle⟩
    have := Finset.le_max' _ _ hmem
    omega
  · omega

/-! ### 3. Dyadic rough-quotient bound (3) and `x`-domination -/

/-- Exact dyadic sieve count: for fixed `m ≥ 1`, `c`, `a`, the number of `n ∈ [2^a m, 2^{a+1} m)`
with `m ∣ n + c` and `IsRough (2^a) ((n + c) / m)` is at most `30 * 2^a / log(2^{a+1})`. -/
theorem dyadic_rough_card_le (m c a : ℕ) (hm : 1 ≤ m)
    [DecidablePred (fun n => m ∣ n + c ∧ IsRough (2 ^ a) (((n + c) / m : ℕ) : ℤ))] :
    (((Finset.Ico (2 ^ a * m) (2 ^ (a + 1) * m)).filter
      (fun n => m ∣ n + c ∧ IsRough (2 ^ a) (((n + c) / m : ℕ) : ℤ))).card : ℝ) ≤
      30 * ((2 ^ a : ℕ) : ℝ) / Real.log ((2 ^ (a + 1) : ℕ) : ℝ) := by
  classical
  let T : ℕ := 2 ^ a
  have hT_pos : 0 < T := pow_pos (by norm_num) a
  have hT_r : (0 : ℝ) < T := by exact_mod_cast hT_pos
  have hlog2_lo := half_le_log_two
  have hlog2_hi := log_two_le_one
  have hlog2T : Real.log ((2 ^ (a + 1) : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) * Real.log 2 := log_two_pow_succ a
  have hlog2T_pos : 0 < Real.log ((2 ^ (a + 1) : ℕ) : ℝ) := by rw [hlog2T]; positivity
  let q₀ : ℕ := (T * m + c + m - 1) / m
  have hcard_le_rough :
      ((Finset.Ico (T * m) (2 ^ (a + 1) * m)).filter
        (fun n => m ∣ n + c ∧ IsRough T (((n + c) / m : ℕ) : ℤ))).card ≤
      ((Finset.Ico (q₀ : ℤ) ((q₀ : ℤ) + (T : ℕ))).filter (IsRough T)).card := by
    refine Finset.card_le_card_of_injOn (fun n => (((n + c) / m : ℕ) : ℤ)) ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hmd, hrough⟩
      rcases Finset.mem_Ico.mp hnI with ⟨hlo, hhi⟩
      have hmq : m * ((n + c) / m) = n + c := Nat.mul_div_cancel' hmd
      have hq₀_le : m * q₀ ≤ T * m + c + m - 1 := Nat.mul_div_le _ m
      have hq₀_gt : T * m + c + m - 1 < m * q₀ + m := by
        have hlt := Nat.lt_div_mul_add (a := T * m + c + m - 1) (by omega : 0 < m)
        change T * m + c + m - 1 < q₀ * m + m at hlt
        linarith
      have h2T : 2 ^ (a + 1) * m = T * m + T * m := by dsimp [T]; rw [pow_succ]; ring
      have hq_lo : q₀ ≤ (n + c) / m := by
        by_contra hlt; push Not at hlt
        have : m * ((n + c) / m) + m ≤ m * q₀ := by nlinarith
        omega
      have hq_hi : (n + c) / m < q₀ + T := by
        by_contra hge; push Not at hge
        have : m * q₀ + m * T ≤ m * ((n + c) / m) := by nlinarith
        have : m * T = T * m := mul_comm m T
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hrough⟩
      · exact Nat.cast_le.mpr hq_lo
      · rw [← Nat.cast_add]; exact Nat.cast_lt.mpr hq_hi
    · intro n₁ h₁ n₂ h₂ heq
      have d1 := (Finset.mem_filter.mp h₁).2.1
      have d2 := (Finset.mem_filter.mp h₂).2.1
      have hq : (n₁ + c) / m = (n₂ + c) / m := Int.ofNat.inj heq
      have e1 := Nat.mul_div_cancel' d1
      have e2 := Nat.mul_div_cancel' d2
      rw [hq] at e1; omega
  have hcard_r : (((Finset.Ico (2 ^ a * m) (2 ^ (a + 1) * m)).filter
      (fun n => m ∣ n + c ∧ IsRough (2 ^ a) (((n + c) / m : ℕ) : ℤ))).card : ℝ) ≤
      (((Finset.Ico (q₀ : ℤ) ((q₀ : ℤ) + (T : ℕ))).filter (IsRough T)).card : ℝ) := by
    exact_mod_cast hcard_le_rough
  refine hcard_r.trans ?_
  by_cases ha5 : a < 5
  · have htriv : ((Finset.Ico (q₀ : ℤ) ((q₀ : ℤ) + (T : ℕ))).filter (IsRough T)).card ≤ T := by
      calc _ ≤ (Finset.Ico (q₀ : ℤ) ((q₀ : ℤ) + (T : ℕ))).card := Finset.card_filter_le _ _
        _ = T := by simp
    have htriv_r : (((Finset.Ico (q₀ : ℤ) ((q₀ : ℤ) + (T : ℕ))).filter (IsRough T)).card : ℝ) ≤ T := by
      exact_mod_cast htriv
    rw [le_div_iff₀ hlog2T_pos]
    have ha_r : ((a + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : a + 1 ≤ 5)
    have hlog_le : Real.log ((2 ^ (a + 1) : ℕ) : ℝ) ≤ 5 := by rw [hlog2T]; nlinarith
    nlinarith
  · push Not at ha5
    let Z : ℕ := 2 ^ (a / 5)
    have hZ2 : 2 ≤ Z := by
      have : 1 ≤ a / 5 := by omega
      exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) this)
    have hZ_le_T : Z ≤ T := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hZ5_le_T : Z ^ 5 ≤ T := by
      dsimp [Z, T]; rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsub : (Finset.Ico (q₀ : ℤ) ((q₀ : ℤ) + (T : ℕ))).filter (IsRough T) ⊆
        (Finset.Ico (q₀ : ℤ) ((q₀ : ℤ) + (T : ℕ))).filter (IsRough Z) := fun x hx => by
      rcases Finset.mem_filter.mp hx with ⟨hxI, hr⟩
      exact Finset.mem_filter.mpr ⟨hxI, fun p hp hpZ => hr p hp (hpZ.trans hZ_le_T)⟩
    have hstep1 : (((Finset.Ico (q₀ : ℤ) ((q₀ : ℤ) + (T : ℕ))).filter (IsRough T)).card : ℝ) ≤
        2 * (T : ℝ) / Real.log (Z : ℝ) + (Z : ℝ) ^ 4 := by
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
        (selberg_sieve_Ico (q₀ : ℤ) T Z hZ2)
    have hlogZ_pos : 0 < Real.log (Z : ℝ) :=
      lt_of_lt_of_le (by norm_num) (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hZ2)))
    have hlogZ_le_Z : Real.log (Z : ℝ) ≤ (Z : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < Z by exact_mod_cast (by omega : 0 < Z))]
    have hZ4_le : (Z : ℝ) ^ 4 ≤ (T : ℝ) / Real.log (Z : ℝ) := by
      rw [le_div_iff₀ hlogZ_pos]
      have hZ5_r : (Z : ℝ) ^ 5 ≤ (T : ℝ) := by exact_mod_cast hZ5_le_T
      have hZ4_nn : (0 : ℝ) ≤ (Z : ℝ) ^ 4 := by positivity
      calc (Z : ℝ) ^ 4 * Real.log (Z : ℝ) ≤ (Z : ℝ) ^ 4 * (Z : ℝ) := by nlinarith
        _ = (Z : ℝ) ^ 5 := by ring
        _ ≤ (T : ℝ) := hZ5_r
    have hlog_cmp : Real.log ((2 ^ (a + 1) : ℕ) : ℝ) ≤ 10 * Real.log (Z : ℝ) := by
      have hlogZ_eq : Real.log (Z : ℝ) = ((a / 5 : ℕ) : ℝ) * Real.log 2 := by
        dsimp [Z]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      rw [hlog2T, hlogZ_eq]
      have hnat : a + 1 ≤ 10 * (a / 5) := by omega
      have hnat_r : ((a + 1 : ℕ) : ℝ) ≤ 10 * ((a / 5 : ℕ) : ℝ) := by exact_mod_cast hnat
      nlinarith
    have h3 : 2 * (T : ℝ) / Real.log (Z : ℝ) + (Z : ℝ) ^ 4 ≤ 3 * (T : ℝ) / Real.log (Z : ℝ) := by
      have : 2 * (T : ℝ) / Real.log (Z : ℝ) + (T : ℝ) / Real.log (Z : ℝ) = 3 * (T : ℝ) / Real.log (Z : ℝ) := by ring
      linarith
    refine hstep1.trans (h3.trans ?_)
    rw [div_le_div_iff₀ hlogZ_pos hlog2T_pos]
    nlinarith

/-- Normalized dyadic mass `(3)` for fixed `m ∈ [1, X]` and dyadic scale `a` (`2^a ≤ X`). -/
theorem dyadic_rough_mass_le {X m c a : ℕ} (hX : 2 ≤ X) (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    nuX X (fun n => m ∣ n + c ∧ 2 ^ a * m ≤ n ∧ n < 2 ^ (a + 1) * m ∧
        IsRough (2 ^ a) (((n + c) / m : ℕ) : ℤ)) ≤
      ENNReal.ofReal (368640 / Real.log ((2 ^ (a + 1) : ℕ) : ℝ)) *
        geoWeight (Nat.primesLE X) m := by
  classical
  have hlogX : (0 : ℝ) < Real.log (X : ℝ) :=
    lt_of_lt_of_le (by norm_num) (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hX)))
  have hT_pos : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set S₁ := (Finset.Icc 1 X).filter
    (fun n => m ∣ n + c ∧ 2 ^ a * m ≤ n ∧ n < 2 ^ (a + 1) * m ∧
      IsRough (2 ^ a) (((n + c) / m : ℕ) : ℤ))
  set S₂ := (Finset.Ico (2 ^ a * m) (2 ^ (a + 1) * m)).filter
    (fun n => m ∣ n + c ∧ IsRough (2 ^ a) (((n + c) / m : ℕ) : ℤ))
  have hsub : S₁ ⊆ S₂ := fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨_, h1, h2, h3, h4⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h2, h3⟩, h1, h4⟩
  have h1 : nuX X (fun n => m ∣ n + c ∧ 2 ^ a * m ≤ n ∧ n < 2 ^ (a + 1) * m ∧
      IsRough (2 ^ a) (((n + c) / m : ℕ) : ℤ)) ≤
      (S₂.card : ℝ≥0∞) * ENNReal.ofReal (((2 ^ a : ℕ) : ℝ) * (m : ℝ) * Real.log (X : ℝ))⁻¹ := by
    refine (nuX_le_card_mul fun n _ _ h => ENNReal.ofReal_le_ofReal ?_).trans (by gcongr : (S₁.card : ℝ≥0∞) * _ ≤ (S₂.card : ℝ≥0∞) * _)
    have hlo_r : ((2 ^ a : ℕ) : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.2.1
    exact inv_anti₀ (by positivity) (by nlinarith)
  refine h1.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have h2 : (S₂.card : ℝ) * (((2 ^ a : ℕ) : ℝ) * (m : ℝ) * Real.log (X : ℝ))⁻¹ ≤
      (30 / Real.log ((2 ^ (a + 1) : ℕ) : ℝ)) * ((m : ℝ) * Real.log (X : ℝ))⁻¹ := by
    have hcard := dyadic_rough_card_le m c a hm1
    have hlog2T_pos : 0 < Real.log ((2 ^ (a + 1) : ℕ) : ℝ) := by
      rw [log_two_pow_succ]; have := half_le_log_two; positivity
    calc (S₂.card : ℝ) * (((2 ^ a : ℕ) : ℝ) * (m : ℝ) * Real.log (X : ℝ))⁻¹
        ≤ (30 * ((2 ^ a : ℕ) : ℝ) / Real.log ((2 ^ (a + 1) : ℕ) : ℝ)) *
            (((2 ^ a : ℕ) : ℝ) * (m : ℝ) * Real.log (X : ℝ))⁻¹ := by gcongr
      _ = _ := by field_simp
  have hlog2T_pos : 0 < Real.log ((2 ^ (a + 1) : ℕ) : ℝ) := by
    rw [log_two_pow_succ]; have := half_le_log_two; positivity
  calc ENNReal.ofReal ((S₂.card : ℝ) * (((2 ^ a : ℕ) : ℝ) * (m : ℝ) * Real.log (X : ℝ))⁻¹)
      ≤ ENNReal.ofReal ((30 / Real.log ((2 ^ (a + 1) : ℕ) : ℝ)) * ((m : ℝ) * Real.log (X : ℝ))⁻¹) :=
        ENNReal.ofReal_le_ofReal h2
    _ = ENNReal.ofReal (30 / Real.log ((2 ^ (a + 1) : ℕ) : ℝ)) *
          ENNReal.ofReal ((m : ℝ) * Real.log (X : ℝ))⁻¹ :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (30 / Real.log ((2 ^ (a + 1) : ℕ) : ℝ)) *
          (12288 * geoWeight (Nat.primesLE X) m) := by
        gcongr; exact inv_mul_log_le_geoWeight hX hm1 hmX
    _ = ENNReal.ofReal (368640 / Real.log ((2 ^ (a + 1) : ℕ) : ℝ)) *
          geoWeight (Nat.primesLE X) m := by
        rw [← mul_assoc]; congr 1
        rw [show (12288 : ℝ≥0∞) = ENNReal.ofReal 12288 by norm_num,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Master pointwise `x`-domination for fixed `m` over a range of dyadic scales `a ∈ Icc A B`. -/
theorem nuX_maxMatch_dyadic_range_le {X c m A B : ℕ} {Q Q₀ : Finset ℕ}
    (hX : 2 ≤ X) (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m ∧
        A ≤ Nat.log 2 (n / m) ∧ Nat.log 2 (n / m) ≤ B) ≤
      ENNReal.ofReal (737280 * (∑ k ∈ Finset.Icc (A + 1) (B + 1), (k : ℝ)⁻¹)) *
        geoWeight (Nat.primesLE X) m := by
  have h1 : nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m ∧
      A ≤ Nat.log 2 (n / m) ∧ Nat.log 2 (n / m) ≤ B) ≤
      nuX X (fun n => ∃ a ∈ Finset.Icc A B,
        m ∣ n + c ∧ 2 ^ a * m ≤ n ∧ n < 2 ^ (a + 1) * m ∧
          IsRough (2 ^ a) (((n + c) / m : ℕ) : ℤ)) := by
    refine nuX_mono fun n _ _ ⟨ht, hmeq, hlo, hhi⟩ => ?_
    refine ⟨Nat.log 2 (n / m), Finset.mem_Icc.mpr ⟨hlo, hhi⟩, ?_⟩
    have hsp := maxMatch_spec ht
    rw [hmeq] at hsp
    have hdiv_pos : 0 < n / m := Nat.div_pos hsp.2.1 hm1
    have hpow_le : 2 ^ Nat.log 2 (n / m) ≤ n / m := Nat.pow_log_le_self 2 hdiv_pos.ne'
    have hpow_gt : n / m < 2 ^ (Nat.log 2 (n / m) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n / m)
    refine ⟨hsp.2.2.1, ?_, ?_, fun p hp hp_le => hsp.2.2.2.2 p hp (hp_le.trans hpow_le)⟩
    · calc 2 ^ Nat.log 2 (n / m) * m ≤ (n / m) * m := Nat.mul_le_mul_right m hpow_le
        _ ≤ n := Nat.div_mul_le_self n m
    · have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp hpow_gt
      exact this
  refine h1.trans ((nuX_exists_le _ _).trans ?_)
  calc ∑ a ∈ Finset.Icc A B, nuX X (fun n => m ∣ n + c ∧ 2 ^ a * m ≤ n ∧ n < 2 ^ (a + 1) * m ∧
          IsRough (2 ^ a) (((n + c) / m : ℕ) : ℤ))
      ≤ ∑ a ∈ Finset.Icc A B,
          ENNReal.ofReal (368640 / Real.log ((2 ^ (a + 1) : ℕ) : ℝ)) *
            geoWeight (Nat.primesLE X) m := Finset.sum_le_sum fun a _ => dyadic_rough_mass_le hX hm1 hmX
    _ = (∑ a ∈ Finset.Icc A B, ENNReal.ofReal (368640 / Real.log ((2 ^ (a + 1) : ℕ) : ℝ))) *
          geoWeight (Nat.primesLE X) m := (Finset.sum_mul _ _ _).symm
    _ ≤ ENNReal.ofReal (737280 * ∑ k ∈ Finset.Icc (A + 1) (B + 1), (k : ℝ)⁻¹) *
          geoWeight (Nat.primesLE X) m := by
        gcongr
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => by rw [log_two_pow_succ]; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum_eq : (∑ k ∈ Finset.Icc (A + 1) (B + 1), (k : ℝ)⁻¹) =
            ∑ a ∈ Finset.Icc A B, ((a + 1 : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro k₁ h₁ k₂ h₂ heq; have := (Finset.mem_Icc.mp h₁).1; have := (Finset.mem_Icc.mp h₂).1; omega
          · intro a ha; rcases Finset.mem_Icc.mp ha with ⟨h1, h2⟩
            exact ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; have hk1 := (Finset.mem_Icc.mp hk).1; congr 1; norm_cast; omega
        rw [hsum_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [log_two_pow_succ]
        have hlog2 := half_le_log_two
        have ha_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ (by positivity)]
        calc (368640 : ℝ) = 737280 * (1 / 2) := by norm_num
          _ ≤ 737280 * Real.log 2 := by linarith
          _ = 737280 * ((a + 1 : ℕ) : ℝ)⁻¹ * (((a + 1 : ℕ) : ℝ) * Real.log 2) := by
              field_simp

/-- General bound for summing `nuX` over `m ∈ Icc 1 X` with `testF m = true` and dyadic range. -/
lemma nuX_maxMatch_eq_mass_le {X c m : ℕ} {Q Q₀ : Finset ℕ}
    (hX : 2 ≤ X) (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m) ≤
      ENNReal.ofReal (737280 * (1 + Real.log (2 * Real.log (X : ℝ) + 1))) *
        geoWeight (Nat.primesLE X) m := by
  have hlogX : (0 : ℝ) < Real.log (X : ℝ) :=
    lt_of_lt_of_le (by norm_num) (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hX)))
  let B := Nat.log 2 X
  have h1 : nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m) ≤
      nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m ∧
        0 ≤ Nat.log 2 (n / m) ∧ Nat.log 2 (n / m) ≤ B) :=
    nuX_mono fun n _ hnX ⟨ht, hm⟩ => ⟨ht, hm, Nat.zero_le _, Nat.log_mono_right ((Nat.div_le_self n m).trans hnX)⟩
  refine h1.trans ((nuX_maxMatch_dyadic_range_le hX hm1 hmX).trans ?_)
  gcongr
  have hB : ((B + 1 : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) + 1 := by
    have h2B : ((2 ^ B : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hBl := nat_log_two_le_mul_log h2B
    have := half_le_log_two
    push_cast; nlinarith
  have hs := sum_inv_Icc_one_le (B + 1) (by omega)
  have hlog : Real.log ((B + 1 : ℕ) : ℝ) ≤ Real.log (2 * Real.log (X : ℝ) + 1) :=
    Real.log_le_log (by positivity) hB
  nlinarith

/-- Total mass when `KBlocks X Y τ = 0`. -/
theorem nuX_K_zero_le {X Y c : ℕ} {Q Q₀ : Finset ℕ} {τ : ℝ}
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 100)
    (hYX : (Real.log (Y : ℝ)) ^ 2 ≤ Real.log (X : ℝ))
    (hK0 : KBlocks X Y τ = 0) :
    nuX X (fun n => inTail Q Q₀ c n) ≤
      ENNReal.ofReal (737280 * (10 + 2 * logR)) *
        ENNReal.ofReal (Real.log (Real.exp 1 / τ)) * tauENN X Q Q₀ := by
  have hlogX_lo : (1 : ℝ) / 2 ≤ Real.log (X : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hlogY_lo : (1 : ℝ) / 2 ≤ Real.log (Y : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hY))
  have hy1_lt : yScale X τ 1 < (Y : ℝ) := by
    have := yScale_KBlocks_succ_lt (X := X) (Y := Y) (τ := τ) hY
    rwa [hK0, zero_add] at this
  have hlogy1 : τ ^ 3 * Real.log (X : ℝ) / (RConst : ℝ) < Real.log (Y : ℝ) := by
    have := Real.log_lt_log (yScale_pos _ _ _) hy1_lt
    rwa [log_yScale, pow_one] at this
  have hR_pos : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
  have hR_ge2 : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
  have hlogY_lt : Real.log (Y : ℝ) ≤ (RConst : ℝ) / τ ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : τ ^ 3 * Real.log (X : ℝ) < (RConst : ℝ) * Real.log (Y : ℝ) := by
      linarith [(div_lt_iff₀ hR_pos).mp hlogy1]
    have h2 : τ ^ 3 * (Real.log (Y : ℝ)) ^ 2 ≤ τ ^ 3 * Real.log (X : ℝ) := by
      have : 0 ≤ τ ^ 3 := by positivity
      nlinarith
    nlinarith
  have hlogX_le : Real.log (X : ℝ) ≤ (RConst : ℝ) ^ 2 / τ ^ 6 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : τ ^ 3 * Real.log (X : ℝ) ≤ (RConst : ℝ) * Real.log (Y : ℝ) := by
      linarith [(div_lt_iff₀ hR_pos).mp hlogy1]
    have h2 : Real.log (Y : ℝ) * τ ^ 3 ≤ (RConst : ℝ) := by
      rw [le_div_iff₀ (by positivity)] at hlogY_lt; linarith
    have h3 : (RConst : ℝ) * Real.log (Y : ℝ) * τ ^ 3 ≤ (RConst : ℝ) ^ 2 := by nlinarith
    have h4 : τ ^ 3 * Real.log (X : ℝ) * τ ^ 3 = Real.log (X : ℝ) * τ ^ 6 := by ring
    have hτ3_nn : 0 ≤ τ ^ 3 := by positivity
    nlinarith
  have hloget_ge : (1 : ℝ) ≤ Real.log (Real.exp 1 / τ) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hτ0.ne', Real.log_exp]
    have : Real.log τ ≤ 0 := Real.log_nonpos hτ0.le (by linarith)
    linarith
  have hloget_eq : Real.log (Real.exp 1 / τ) = 1 - Real.log τ := by
    rw [Real.log_div (Real.exp_pos 1).ne' hτ0.ne', Real.log_exp]
  have hfac : 1 + Real.log (2 * Real.log (X : ℝ) + 1) ≤
      (10 + 2 * logR) * Real.log (Real.exp 1 / τ) := by
    have h1 : 2 * Real.log (X : ℝ) + 1 ≤ 4 * Real.log (X : ℝ) := by linarith
    have h2 : 4 * Real.log (X : ℝ) ≤ 4 * (RConst : ℝ) ^ 2 / τ ^ 6 := by
      calc 4 * Real.log (X : ℝ) ≤ 4 * ((RConst : ℝ) ^ 2 / τ ^ 6) := by linarith
        _ = _ := by ring
    have h3 : Real.log (2 * Real.log (X : ℝ) + 1) ≤ Real.log (4 * (RConst : ℝ) ^ 2 / τ ^ 6) :=
      Real.log_le_log (by positivity) (h1.trans h2)
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow] at h3
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_two_le_one]
    change Real.log (2 * Real.log (X : ℝ) + 1) ≤ Real.log 4 + 2 * logR - 6 * Real.log τ at h3
    have := logR_pos
    nlinarith
  have hcov : nuX X (fun n => inTail Q Q₀ c n) ≤
      ∑ m ∈ (Finset.Icc 1 X).filter (fun m => testF Q Q₀ m = true),
        nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m) := by
    refine (nuX_mono fun n _ hnX ht => ?_).trans (nuX_exists_le _ _)
    have hsp := maxMatch_spec ht
    exact ⟨maxMatch Q c n, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hsp.1, hsp.2.1.trans hnX⟩, hsp.2.2.2.1⟩, ht, rfl⟩
  refine hcov.trans ?_
  calc _ ≤ ∑ m ∈ (Finset.Icc 1 X).filter (fun m => testF Q Q₀ m = true),
          ENNReal.ofReal (737280 * (1 + Real.log (2 * Real.log (X : ℝ) + 1))) *
            geoWeight (Nat.primesLE X) m := by
        refine Finset.sum_le_sum fun m hm => ?_
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1 with ⟨hm1, hmX⟩
        exact nuX_maxMatch_eq_mass_le hX hm1 hmX
    _ = ENNReal.ofReal (737280 * (1 + Real.log (2 * Real.log (X : ℝ) + 1))) *
          ∑ m ∈ (Finset.Icc 1 X).filter (fun m => testF Q Q₀ m = true), geoWeight (Nat.primesLE X) m :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (737280 * (10 + 2 * logR)) *
          ENNReal.ofReal (Real.log (Real.exp 1 / τ)) * tauENN X Q Q₀ := by
        have hsum_le : ∑ m ∈ (Finset.Icc 1 X).filter (fun m => testF Q Q₀ m = true),
            geoWeight (Nat.primesLE X) m ≤ tauENN X Q Q₀ := by
          unfold tauENN
          calc _ = ∑ m ∈ (Finset.Icc 1 X).filter (fun m => testF Q Q₀ m = true),
                if testF Q Q₀ m = true then geoWeight (Nat.primesLE X) m else 0 :=
                Finset.sum_congr rfl fun m hm => by simp [(Finset.mem_filter.mp hm).2]
            _ ≤ _ := sum_le_tsum _
        have hcoeff : ENNReal.ofReal (737280 * (1 + Real.log (2 * Real.log (X : ℝ) + 1))) ≤
            ENNReal.ofReal (737280 * (10 + 2 * logR)) * ENNReal.ofReal (Real.log (Real.exp 1 / τ)) := by
          rw [← ENNReal.ofReal_mul (by linarith [logR_pos])]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
        exact mul_le_mul' hcoeff hsum_le

/-- Marker `j = 0` total mass when `K ≥ 1`. -/
theorem nuX_marker_zero_le {X Y c : ℕ} {Q Q₀ : Finset ℕ} {τ : ℝ}
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 100)
    (hK1 : 1 ≤ KBlocks X Y τ) :
    nuX X (fun n => inTail Q Q₀ c n ∧ marker X Y τ (maxMatch Q c n) n = 0) ≤
      ENNReal.ofReal 2949120 * ENNReal.ofReal (Real.log (Real.exp 1 / τ)) * tauENN X Q Q₀ := by
  have hy0_ge2 : (2 : ℝ) ≤ yScale X τ 0 := yScale_ge_two_of_le_KBlocks hY (by omega) hτ0.le hK1 (Nat.zero_le _)
  have hlogy0_lo : (1 : ℝ) / 2 ≤ Real.log (yScale X τ 0) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hy0_ge2)
  have hlogy0_eq : Real.log (yScale X τ 0) = τ ^ 3 * Real.log (X : ℝ) := by
    rw [log_yScale, pow_zero, div_one]
  let A : ℕ := Nat.floor (Real.log (yScale X τ 0) / Real.log 2)
  let B : ℕ := Nat.log 2 X
  have hlog2_lo := half_le_log_two
  have hlog2_hi := log_two_le_one
  have hcov_m : ∀ m ∈ (Finset.Icc 1 X).filter (fun m => testF Q Q₀ m = true),
      nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m ∧ marker X Y τ m n = 0) ≤
        ENNReal.ofReal (737280 * (4 * Real.log (Real.exp 1 / τ))) * geoWeight (Nat.primesLE X) m := by
    intro m hm
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1 with ⟨hm1, hmX⟩
    by_cases hAB : A ≤ B
    · have h1 : nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m ∧ marker X Y τ m n = 0) ≤
          nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m ∧
            A ≤ Nat.log 2 (n / m) ∧ Nat.log 2 (n / m) ≤ B) := by
        refine nuX_mono fun n _ hnX ⟨ht, hmeq, hm0⟩ => ?_
        have hlt := (marker_eq_zero_iff hK1 (by omega) hτ0.le).mp hm0
        have hsp := maxMatch_spec ht; rw [hmeq] at hsp
        have ha_gt : n / m < 2 ^ (Nat.log 2 (n / m) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
        have hn_lt : (n : ℝ) < (m : ℝ) * ((2 ^ (Nat.log 2 (n / m) + 1) : ℕ) : ℝ) := by
          have : n < m * 2 ^ (Nat.log 2 (n / m) + 1) := by
            have := Nat.div_add_mod n m
            have := Nat.mod_lt n (by omega : 0 < m)
            nlinarith
          exact_mod_cast this
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have hy_lt : yScale X τ 0 < ((2 ^ (Nat.log 2 (n / m) + 1) : ℕ) : ℝ) := by nlinarith
        have hdiv := nat_log_two_succ_gt_div (by linarith) hy_lt
        have hA_le : (A : ℝ) < ((Nat.log 2 (n / m) + 1 : ℕ) : ℝ) :=
          lt_of_le_of_lt (Nat.floor_le (by positivity)) hdiv
        have hA_nat : A ≤ Nat.log 2 (n / m) := by
          have : A < Nat.log 2 (n / m) + 1 := by exact_mod_cast hA_le
          omega
        exact ⟨ht, hmeq, hA_nat, Nat.log_mono_right ((Nat.div_le_self n m).trans hnX)⟩
      refine h1.trans ((nuX_maxMatch_dyadic_range_le hX hm1 hmX).trans ?_)
      gcongr
      have hs := sum_inv_Icc_le (A := A + 1) (B := B + 1) (by omega) (by omega)
      have hA1_gt : Real.log (yScale X τ 0) / Real.log 2 < ((A + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have hB1_le : ((B + 1 : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) / Real.log 2 := by
        have h2B : ((2 ^ B : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hBl := nat_log_two_le_mul_log h2B
        have hlogX_ge2 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
        push_cast; rw [le_div_iff₀ (by linarith)]; linarith
      have hratio : ((B + 1 : ℕ) : ℝ) / ((A + 1 : ℕ) : ℝ) ≤ 2 / τ ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hlogX_pos : (0 : ℝ) < Real.log (X : ℝ) :=
          lt_of_lt_of_le (by norm_num) (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hX)))
        have hstep1 : ((B + 1 : ℕ) : ℝ) * τ ^ 3 ≤ 2 * (τ ^ 3 * Real.log (X : ℝ) / Real.log 2) := by
          have : 0 ≤ τ ^ 3 := by positivity
          calc ((B + 1 : ℕ) : ℝ) * τ ^ 3 ≤ (2 * Real.log (X : ℝ) / Real.log 2) * τ ^ 3 := by nlinarith
            _ = _ := by ring
        rw [hlogy0_eq] at hA1_gt
        nlinarith
      have hlogr : Real.log (((B + 1 : ℕ) : ℝ) / ((A + 1 : ℕ) : ℝ)) ≤ Real.log (2 / τ ^ 3) :=
        Real.log_le_log (by positivity) hratio
      rw [show Real.log (2 / τ ^ 3) = Real.log 2 - 3 * Real.log τ by
        rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]; push_cast; ring] at hlogr
      have hloget_eq : Real.log (Real.exp 1 / τ) = 1 - Real.log τ := by
        rw [Real.log_div (Real.exp_pos 1).ne' hτ0.ne', Real.log_exp]
      have hlogτ : Real.log τ ≤ 0 := Real.log_nonpos hτ0.le (by linarith)
      nlinarith
    · have hempty : nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m ∧ marker X Y τ m n = 0) = 0 := by
        refine nuX_eq_zero fun n _ hnX ⟨_ht, _hmeq, hm0⟩ => ?_
        have hlt := (marker_eq_zero_iff hK1 (by omega) hτ0.le).mp hm0
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have hn_lt : (n : ℝ) < (m : ℝ) * ((2 ^ (B + 1) : ℕ) : ℝ) := by
          have : n / m < 2 ^ (B + 1) :=
            lt_of_le_of_lt ((Nat.div_le_self n m).trans hnX) (Nat.lt_pow_succ_log_self (by norm_num) X)
          have := Nat.div_add_mod n m
          have := Nat.mod_lt n (by omega : 0 < m)
          exact_mod_cast (by nlinarith : n < m * 2 ^ (B + 1))
        have hy_lt : yScale X τ 0 < ((2 ^ (B + 1) : ℕ) : ℝ) := by nlinarith
        have hdiv := nat_log_two_succ_gt_div (by linarith) hy_lt
        have : (A : ℝ) < ((B + 1 : ℕ) : ℝ) := lt_of_le_of_lt (Nat.floor_le (by positivity)) hdiv
        have : A < B + 1 := by exact_mod_cast this
        omega
      rw [hempty]; exact bot_le
  have hcov : nuX X (fun n => inTail Q Q₀ c n ∧ marker X Y τ (maxMatch Q c n) n = 0) ≤
      ∑ m ∈ (Finset.Icc 1 X).filter (fun m => testF Q Q₀ m = true),
        nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m ∧ marker X Y τ m n = 0) := by
    refine (nuX_mono fun n _ hnX ⟨ht, hm0⟩ => ?_).trans (nuX_exists_le _ _)
    have hsp := maxMatch_spec ht
    exact ⟨maxMatch Q c n, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hsp.1, hsp.2.1.trans hnX⟩, hsp.2.2.2.1⟩, ht, rfl, hm0⟩
  refine hcov.trans ((Finset.sum_le_sum hcov_m).trans ?_)
  rw [← Finset.mul_sum]
  have hsum_le : ∑ m ∈ (Finset.Icc 1 X).filter (fun m => testF Q Q₀ m = true),
      geoWeight (Nat.primesLE X) m ≤ tauENN X Q Q₀ := by
    unfold tauENN
    calc _ = ∑ m ∈ (Finset.Icc 1 X).filter (fun m => testF Q Q₀ m = true),
          if testF Q Q₀ m = true then geoWeight (Nat.primesLE X) m else 0 :=
          Finset.sum_congr rfl fun m hm => by simp [(Finset.mem_filter.mp hm).2]
      _ ≤ _ := sum_le_tsum _
  have hcoeff : ENNReal.ofReal (737280 * (4 * Real.log (Real.exp 1 / τ))) =
      ENNReal.ofReal 2949120 * ENNReal.ofReal (Real.log (Real.exp 1 / τ)) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  rw [hcoeff]; exact mul_le_mul_right hsum_le _

/-- Pointwise `x`-domination at fixed marker `1 ≤ j < K`. -/
theorem nuX_marker_mid_le {X Y c j m : ℕ} {Q Q₀ : Finset ℕ} {τ : ℝ}
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hτ0 : 0 < τ)
    (hj1 : 1 ≤ j) (hjK : j < KBlocks X Y τ) (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m ∧ marker X Y τ m n = j) ≤
      ENNReal.ofReal (737280 * (2 + logR)) * geoWeight (Nat.primesLE X) m := by
  have hyj_ge2 : (2 : ℝ) ≤ yScale X τ j :=
    le_trans (by exact_mod_cast hY) (Y_le_yScale_of_le_KBlocks hY hj1 hjK.le)
  have hlogyj_ge : Real.log 2 ≤ Real.log (yScale X τ j) := Real.log_le_log (by norm_num) hyj_ge2
  have hlogyj_pos : 0 < Real.log (yScale X τ j) := by linarith [half_le_log_two]
  have hlog2_pos : 0 < Real.log 2 := by linarith [half_le_log_two]
  let A : ℕ := Nat.floor (Real.log (yScale X τ j) / Real.log 2)
  let B : ℕ := Nat.floor (Real.log (yScale X τ (j - 1)) / Real.log 2)
  have hAB : A ≤ B := Nat.floor_mono (div_le_div_of_nonneg_right
    (Real.log_le_log (by linarith) (yScale_anti (by omega) hτ0.le (by omega))) hlog2_pos.le)
  have h1 : nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m ∧ marker X Y τ m n = j) ≤
      nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m ∧
        A ≤ Nat.log 2 (n / m) ∧ Nat.log 2 (n / m) ≤ B) := by
    refine nuX_mono fun n _ _ ⟨ht, hmeq, hmj⟩ => ?_
    have hmb := marker_pos_bounds (m := m) (n := n) (X := X) (Y := Y) (τ := τ) (by omega)
    rw [hmj] at hmb
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hsp := maxMatch_spec ht; rw [hmeq] at hsp
    have hdiv_pos : 0 < n / m := Nat.div_pos hsp.2.1 hm1
    have hn_lt : (n : ℝ) < (m : ℝ) * ((2 ^ (Nat.log 2 (n / m) + 1) : ℕ) : ℝ) := by
      have : n / m < 2 ^ (Nat.log 2 (n / m) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n / m)
      have := Nat.div_add_mod n m
      have := Nat.mod_lt n (by omega : 0 < m)
      exact_mod_cast (by nlinarith : n < m * 2 ^ (Nat.log 2 (n / m) + 1))
    have hy_lt : yScale X τ j < ((2 ^ (Nat.log 2 (n / m) + 1) : ℕ) : ℝ) := by
      have := hmb.2 hjK; nlinarith
    have hA_nat : A ≤ Nat.log 2 (n / m) := by
      have := nat_log_two_succ_gt_div (by linarith) hy_lt
      have : (A : ℝ) < ((Nat.log 2 (n / m) + 1 : ℕ) : ℝ) := lt_of_le_of_lt (Nat.floor_le (by positivity)) this
      have : A < Nat.log 2 (n / m) + 1 := by exact_mod_cast this
      omega
    have h2a_le : ((2 ^ Nat.log 2 (n / m) : ℕ) : ℝ) ≤ yScale X τ (j - 1) := by
      have h1 : (2 ^ Nat.log 2 (n / m) * m : ℕ) ≤ n :=
        (Nat.mul_le_mul_right m (Nat.pow_log_le_self 2 hdiv_pos.ne')).trans (Nat.div_mul_le_self n m)
      have h1r : ((2 ^ Nat.log 2 (n / m) : ℕ) : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      nlinarith [hmb.1]
    have hyjm_ge2 : (2 : ℝ) ≤ yScale X τ (j - 1) :=
      hyj_ge2.trans (yScale_anti (by omega) hτ0.le (by omega))
    have hB_nat : Nat.log 2 (n / m) ≤ B := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hlog2_pos]
      exact nat_log_two_le_mul_log h2a_le
    exact ⟨ht, hmeq, hA_nat, hB_nat⟩
  refine h1.trans ((nuX_maxMatch_dyadic_range_le hX hm1 hmX).trans ?_)
  gcongr
  have hs := sum_inv_Icc_le (A := A + 1) (B := B + 1) (by omega) (by omega)
  have hA1_gt : Real.log (yScale X τ j) / Real.log 2 < ((A + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hlog_step : Real.log (yScale X τ (j - 1)) = (RConst : ℝ) * Real.log (yScale X τ j) := by
    have := log_yScale_succ X τ (j - 1); rwa [show j - 1 + 1 = j by omega] at this
  have hB1_le : ((B + 1 : ℕ) : ℝ) ≤ 2 * (RConst : ℝ) * (Real.log (yScale X τ j) / Real.log 2) := by
    have hB_le : (B : ℝ) ≤ Real.log (yScale X τ (j - 1)) / Real.log 2 := Nat.floor_le (by
      rw [hlog_step]; positivity)
    rw [hlog_step] at hB_le
    have h1le : (1 : ℝ) ≤ Real.log (yScale X τ j) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogyj_ge
    have hR2 : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
    push_cast
    have hdiv_eq : (RConst : ℝ) * Real.log (yScale X τ j) / Real.log 2 =
        (RConst : ℝ) * (Real.log (yScale X τ j) / Real.log 2) := by ring
    nlinarith
  have hratio : ((B + 1 : ℕ) : ℝ) / ((A + 1 : ℕ) : ℝ) ≤ 2 * (RConst : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hR_nn : (0 : ℝ) ≤ RConst := Nat.cast_nonneg _
    nlinarith
  have hlogr : Real.log (((B + 1 : ℕ) : ℝ) / ((A + 1 : ℕ) : ℝ)) ≤ Real.log (2 * (RConst : ℝ)) :=
    Real.log_le_log (by positivity) hratio
  rw [Real.log_mul (by norm_num) (by exact_mod_cast RConst_pos.ne')] at hlogr
  have hlog2_hi := log_two_le_one
  change Real.log (((B + 1 : ℕ) : ℝ) / ((A + 1 : ℕ) : ℝ)) ≤ Real.log 2 + logR at hlogr
  nlinarith

/-- Pointwise `x`-domination at the final marker `j = K` (`K ≥ 1`). -/
theorem nuX_marker_last_le {X Y c m : ℕ} {Q Q₀ : Finset ℕ} {τ : ℝ}
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 100)
    (hYX : (Real.log (Y : ℝ)) ^ 2 ≤ Real.log (X : ℝ))
    (hK1 : 1 ≤ KBlocks X Y τ) (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m ∧ marker X Y τ m n = KBlocks X Y τ) ≤
      ENNReal.ofReal (737280 * (4 + 4 * logR) *
        ((KBlocks X Y τ : ℝ) + (AConst + Real.log (Real.exp 1 / τ)))) *
        geoWeight (Nat.primesLE X) m := by
  set K := KBlocks X Y τ
  have hlog2_lo := half_le_log_two
  have hlog2_hi := log_two_le_one
  have hlogY_lo : (1 : ℝ) / 2 ≤ Real.log (Y : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hY))
  have hyKm1_ge2 : (2 : ℝ) ≤ yScale X τ (K - 1) :=
    yScale_ge_two_of_le_KBlocks hY (by omega) hτ0.le hK1 (by omega)
  let B : ℕ := Nat.floor (Real.log (yScale X τ (K - 1)) / Real.log 2)
  have h1 : nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m ∧ marker X Y τ m n = K) ≤
      nuX X (fun n => inTail Q Q₀ c n ∧ maxMatch Q c n = m ∧
        0 ≤ Nat.log 2 (n / m) ∧ Nat.log 2 (n / m) ≤ B) := by
    refine nuX_mono fun n _ _ ⟨ht, hmeq, hmK⟩ => ?_
    have hmb := marker_pos_bounds (m := m) (n := n) (X := X) (Y := Y) (τ := τ) (by omega)
    rw [hmK] at hmb
    have hsp := maxMatch_spec ht; rw [hmeq] at hsp
    have hdiv_pos : 0 < n / m := Nat.div_pos hsp.2.1 hm1
    have h1 : (2 ^ Nat.log 2 (n / m) * m : ℕ) ≤ n :=
      (Nat.mul_le_mul_right m (Nat.pow_log_le_self 2 hdiv_pos.ne')).trans (Nat.div_mul_le_self n m)
    have h1r : ((2 ^ Nat.log 2 (n / m) : ℕ) : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h2a_le : ((2 ^ Nat.log 2 (n / m) : ℕ) : ℝ) ≤ yScale X τ (K - 1) := by nlinarith [hmb.1]
    refine ⟨ht, hmeq, Nat.zero_le _, Nat.le_floor ?_⟩
    rw [le_div_iff₀ (by linarith)]
    exact nat_log_two_le_mul_log h2a_le
  refine h1.trans ((nuX_maxMatch_dyadic_range_le hX hm1 hmX).trans ?_)
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hs := sum_inv_Icc_one_le (B + 1) (by omega)
  push_cast at hs
  have hyKp1_lt : yScale X τ (K + 1) < (Y : ℝ) := yScale_KBlocks_succ_lt hY
  have hlogKp1 : τ ^ 3 * Real.log (X : ℝ) / (RConst : ℝ) ^ (K + 1) < Real.log (Y : ℝ) := by
    have := Real.log_lt_log (yScale_pos _ _ _) hyKp1_lt
    rwa [log_yScale] at this
  have hR_pos : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
  have hlogY_le : Real.log (Y : ℝ) ≤ (RConst : ℝ) ^ (K + 1) / τ ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have ha : τ ^ 3 * Real.log (X : ℝ) < (RConst : ℝ) ^ (K + 1) * Real.log (Y : ℝ) := by
      linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < (RConst : ℝ) ^ (K + 1))).mp hlogKp1]
    have hb : τ ^ 3 * (Real.log (Y : ℝ)) ^ 2 ≤ τ ^ 3 * Real.log (X : ℝ) := by
      have : 0 ≤ τ ^ 3 := by positivity
      nlinarith
    nlinarith
  have hlogKm1_eq : Real.log (yScale X τ (K - 1)) = (RConst : ℝ) ^ 2 * Real.log (yScale X τ (K + 1)) := by
    have e1 := log_yScale_succ X τ (K - 1)
    rw [show K - 1 + 1 = K by omega] at e1
    rw [e1, log_yScale_succ X τ K]; ring
  have hlogKp1_lt : Real.log (yScale X τ (K + 1)) ≤ Real.log (Y : ℝ) :=
    le_of_lt (Real.log_lt_log (yScale_pos _ _ _) hyKp1_lt)
  have hlogKm1_le : Real.log (yScale X τ (K - 1)) ≤ (RConst : ℝ) ^ (K + 3) / τ ^ 3 := by
    rw [hlogKm1_eq]
    calc (RConst : ℝ) ^ 2 * Real.log (yScale X τ (K + 1))
        ≤ (RConst : ℝ) ^ 2 * Real.log (Y : ℝ) := by nlinarith [sq_nonneg (RConst : ℝ)]
      _ ≤ (RConst : ℝ) ^ 2 * ((RConst : ℝ) ^ (K + 1) / τ ^ 3) := by nlinarith [sq_nonneg (RConst : ℝ)]
      _ = (RConst : ℝ) ^ (K + 3) / τ ^ 3 := by rw [← mul_div_assoc, ← pow_add, show 2 + (K + 1) = K + 3 by omega]
  have hlogKm1_lo : (1 : ℝ) / 2 ≤ Real.log (yScale X τ (K - 1)) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hyKm1_ge2)
  have hB1_le : ((B + 1 : ℕ) : ℝ) ≤ 4 * (RConst : ℝ) ^ (K + 3) / τ ^ 3 := by
    have hB_le : (B : ℝ) ≤ Real.log (yScale X τ (K - 1)) / Real.log 2 := Nat.floor_le (by positivity)
    have hB_le2 : (B : ℝ) ≤ 2 * Real.log (yScale X τ (K - 1)) := by
      have : Real.log (yScale X τ (K - 1)) / Real.log 2 ≤ 2 * Real.log (yScale X τ (K - 1)) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    push_cast
    calc (B : ℝ) + 1 ≤ 4 * Real.log (yScale X τ (K - 1)) := by linarith
      _ ≤ 4 * ((RConst : ℝ) ^ (K + 3) / τ ^ 3) := by linarith
      _ = _ := by ring
  have hlogB : Real.log ((B + 1 : ℕ) : ℝ) ≤ Real.log (4 * (RConst : ℝ) ^ (K + 3) / τ ^ 3) :=
    Real.log_le_log (by positivity) hB1_le
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow] at hlogB
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  change Real.log ((B + 1 : ℕ) : ℝ) ≤ Real.log 4 + ↑(K + 3) * logR - ↑3 * Real.log τ at hlogB
  push_cast at hlogB
  have hP_ge : (1 : ℝ) + Real.log (Real.exp 1 / τ) ≤ AConst + Real.log (Real.exp 1 / τ) := by
    linarith [AConst_ge_one]
  have hloget_eq : Real.log (Real.exp 1 / τ) = 1 - Real.log τ := by
    rw [Real.log_div (Real.exp_pos 1).ne' hτ0.ne', Real.log_exp]
  have hlogτ : Real.log τ ≤ 0 := Real.log_nonpos hτ0.le (by linarith)
  have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have := logR_pos
  simp only [zero_add]
  have hsum : ∑ x ∈ Finset.Icc 1 (B + 1), (x : ℝ)⁻¹ ≤ (4 + 4 * logR) * ((K : ℝ) + (AConst + Real.log (Real.exp 1 / τ))) := by nlinarith
  nlinarith

/-! ### 4. Regularity and `Z_i`-domination (Section 3, lines 73–86) -/

/-- Prime set `P_{> y_i} = primesLE X \ primesLE ⌊y_i⌋₊`. -/
noncomputable def highPrimes (X : ℕ) (τ : ℝ) (i : ℕ) : Finset ℕ :=
  Nat.primesLE X \ Nat.primesLE ⌊yScale X τ i⌋₊

/-- Prime set `P_{≤ y_i} = primesLE ⌊y_i⌋₊`. -/
noncomputable def lowPrimes (X : ℕ) (τ : ℝ) (i : ℕ) : Finset ℕ :=
  Nat.primesLE ⌊yScale X τ i⌋₊

/-- Prime set for `Z_i`: primes in `highPrimes (i - 1) ∪ lowPrimes i` (block `I_i` erased). -/
noncomputable def erasePrimes (X : ℕ) (τ : ℝ) (i : ℕ) : Finset ℕ :=
  highPrimes X τ (i - 1) ∪ lowPrimes X τ i

lemma highPrimes_prime {X i p : ℕ} {τ : ℝ} (hp : p ∈ highPrimes X τ i) : Nat.Prime p :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2

lemma lowPrimes_prime {X i p : ℕ} {τ : ℝ} (hp : p ∈ lowPrimes X τ i) : Nat.Prime p :=
  (Nat.mem_primesLE.mp hp).2

lemma disjoint_high_low {X : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ) {i : ℕ} (hi : 1 ≤ i) :
    Disjoint (highPrimes X τ (i - 1)) (lowPrimes X τ i) := by
  refine Finset.disjoint_left.mpr fun p hph hpl => ?_
  have h1 := Finset.mem_sdiff.mp hph
  have h2 := Nat.mem_primesLE.mp hpl
  have hle : ⌊yScale X τ i⌋₊ ≤ ⌊yScale X τ (i - 1)⌋₊ := Nat.floor_mono (yScale_anti hX hτ0 (by omega))
  exact h1.2 (Nat.mem_primesLE.mpr ⟨h2.1.trans hle, h2.2⟩)

lemma erasePrimes_prime {X i p : ℕ} {τ : ℝ} (hp : p ∈ erasePrimes X τ i) : Nat.Prime p :=
  (Finset.mem_union.mp hp).elim highPrimes_prime lowPrimes_prime

lemma erasePrimes_subset_primesLE {X : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (i : ℕ) : erasePrimes X τ i ⊆ Nat.primesLE X := by
  intro p hp
  rcases Finset.mem_union.mp hp with h | h
  · exact (Finset.mem_sdiff.mp h).1
  · have h1 := Nat.mem_primesLE.mp h
    have hy : yScale X τ i ≤ (X : ℝ) :=
      (yScale_anti hX hτ0 (Nat.zero_le _)).trans (yScale_zero_le hX hτ0 hτ1)
    exact Nat.mem_primesLE.mpr ⟨h1.1.trans (Nat.floor_le_of_le hy), h1.2⟩

/-- Erased vector `Z_i(m, n + c) = x_{> y_{i-1}} * B*_{≤ y_i}` as a natural number. -/
noncomputable def zVec (X : ℕ) (τ : ℝ) (i m nc : ℕ) : ℕ :=
  restrictSmooth (highPrimes X τ (i - 1)) m * smoothPart ⌊yScale X τ i⌋₊ nc

/-- Index `i` (`1 ≤ i ≤ K`) is regular for `(m, n, c)` when `z^12 ≤ h ≤ y^R` and `e^2 ≤ h`. -/
def isRegular (X : ℕ) (τ : ℝ) (i m n c : ℕ) : Prop :=
  let d := restrictSmooth (highPrimes X τ (i - 1)) m
  let h := n / d
  let e := smoothPart ⌊yScale X τ i⌋₊ (n + c)
  (yScale X τ i) ^ 12 ≤ (h : ℝ) ∧ (h : ℝ) ≤ (yScale X τ (i - 1)) ^ RConst ∧ e ^ 2 ≤ h

lemma smoothPart_mul_high {d L k : ℕ} (hd1 : 1 ≤ d) (hd_gt : ∀ p ∈ d.primeFactors, L < p) :
    smoothPart L (d * k) = smoothPart L k := by
  by_cases hk0 : k = 0
  · simp [hk0]
  unfold smoothPart
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_le := (Nat.mem_primesLE.mp hp).1
  rw [Nat.factorization_mul (by omega) hk0, add_apply]
  have hdp0 : d.factorization p = 0 := by
    by_contra hne
    have hmem : p ∈ d.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
    exact absurd (hd_gt p hmem) (by omega)
  rw [hdp0, zero_add]

set_option maxHeartbeats 800000 in
/-- Pointwise `Z_i`-domination for fixed `d ∈ IsSmooth (highPrimes (i-1))` and
`e ∈ IsSmooth (lowPrimes i)` on regular index `1 ≤ i ≤ K`. -/
theorem nuX_zVec_pair_le {X Y c i d e : ℕ} {Q Q₀ : Finset ℕ} {τ : ℝ}
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 100)
    (hi1 : 1 ≤ i) (hiK : i ≤ KBlocks X Y τ)
    (hd : IsSmooth (highPrimes X τ (i - 1)) d) (he : IsSmooth (lowPrimes X τ i) e) :
    nuX X (fun n => inTail Q Q₀ c n ∧ isRegular X τ i (maxMatch Q c n) n c ∧
        restrictSmooth (highPrimes X τ (i - 1)) (maxMatch Q c n) = d ∧
        smoothPart ⌊yScale X τ i⌋₊ (n + c) = e) ≤
      ENNReal.ofReal (48 * (RConst : ℝ) * 12288 ^ 2) *
        (geoWeight (highPrimes X τ (i - 1)) d * geoWeight (lowPrimes X τ i) e) := by
  classical
  set y := yScale X τ (i - 1)
  set z := yScale X τ i
  have hK1 : 1 ≤ KBlocks X Y τ := hi1.trans hiK
  have hz_ge2 : (2 : ℝ) ≤ z := yScale_ge_two_of_le_KBlocks hY (by omega) hτ0.le hK1 hiK
  have hy_ge_z : z ≤ y := yScale_anti (by omega) hτ0.le (by omega)
  have hy_ge2 : (2 : ℝ) ≤ y := hz_ge2.trans hy_ge_z
  have hy_le_X : y ≤ (X : ℝ) := (yScale_anti (by omega) hτ0.le (Nat.zero_le _)).trans (yScale_zero_le (by omega) hτ0.le (by linarith))
  have hflz2 : 2 ≤ ⌊z⌋₊ := Nat.le_floor hz_ge2
  have hfly_le_X : ⌊y⌋₊ ≤ X := Nat.floor_le_of_le hy_le_X
  have hflz_le_fly : ⌊z⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hy_ge_z
  have hlogz_lo : (1 : ℝ) / 2 ≤ Real.log z := half_le_log_two.trans (Real.log_le_log (by norm_num) hz_ge2)
  have hlogy_lo : (1 : ℝ) / 2 ≤ Real.log y := half_le_log_two.trans (Real.log_le_log (by norm_num) hy_ge2)
  have hlogX_pos : (0 : ℝ) < Real.log (X : ℝ) :=
    lt_of_lt_of_le (by norm_num) (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hX)))
  have hlogflz : Real.log z / 2 ≤ Real.log (⌊z⌋₊ : ℝ) := half_log_le_log_floor hz_ge2
  have hd_gt : ∀ p ∈ d.primeFactors, ⌊y⌋₊ < p := fun p hp => by
    have h1 := Finset.mem_sdiff.mp (hd.2 p hp)
    have hpr := (Nat.mem_primesLE.mp h1.1).2
    by_contra hle; push Not at hle
    exact h1.2 (Nat.mem_primesLE.mpr ⟨hle, hpr⟩)
  let r := (d - c % d) % d
  let c' := (r + c) / d
  let B : ℕ := Nat.floor ((RConst : ℝ) * Real.log y / Real.log 2)
  -- Cover `h = n / d` by dyadic scales `a ∈ Icc 0 B` with `z^12 ≤ 2^{a+1}`
  let scales := (Finset.range (B + 1)).filter (fun a => z ^ 12 < ((2 ^ (a + 1) : ℕ) : ℝ))
  have hcov : nuX X (fun n => inTail Q Q₀ c n ∧ isRegular X τ i (maxMatch Q c n) n c ∧
      restrictSmooth (highPrimes X τ (i - 1)) (maxMatch Q c n) = d ∧
      smoothPart ⌊z⌋₊ (n + c) = e) ≤
      ∑ a ∈ scales, ENNReal.ofReal (12 / ((d : ℝ) * (e : ℝ) * Real.log z * Real.log (X : ℝ))) := by
    have h1 : nuX X (fun n => inTail Q Q₀ c n ∧ isRegular X τ i (maxMatch Q c n) n c ∧
        restrictSmooth (highPrimes X τ (i - 1)) (maxMatch Q c n) = d ∧
        smoothPart ⌊z⌋₊ (n + c) = e) ≤
        nuX X (fun n => ∃ a ∈ scales,
          n % d = r ∧ 2 ^ a ≤ n / d ∧ n / d < 2 ^ (a + 1) ∧
          e ^ 2 ≤ n / d ∧ smoothPart ⌊z⌋₊ (n / d + c') = e) := by
      refine nuX_mono fun n _ _ ⟨ht, hreg, hdeq, heeq⟩ => ?_
      dsimp only [isRegular] at hreg
      rw [hdeq, heeq] at hreg
      rcases hreg with ⟨hh_lo, hh_hi, he2⟩
      have hsp := maxMatch_spec ht
      have hd_dvd : d ∣ n + c := hdeq ▸ (restrictSmooth_dvd (fun _ hp => highPrimes_prime hp) _).trans hsp.2.2.1
      have hmod : n % d = r := by
        have hnr : n % d < d := Nat.mod_lt n hd.1
        have hcr : c % d < d := Nat.mod_lt c hd.1
        have hm0 : (n % d + c % d) % d = 0 := by
          rw [Nat.add_mod_mod, Nat.mod_add_mod]; exact Nat.mod_eq_zero_of_dvd hd_dvd
        dsimp only [r]
        by_cases hc0 : c % d = 0
        · rw [hc0, add_zero, Nat.mod_eq_of_lt hnr] at hm0; rw [hc0, Nat.sub_zero, Nat.mod_self, hm0]
        · rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨k, hk⟩
          have hk0 : k ≠ 0 := by intro h0; subst h0; omega
          have hk2 : k < 2 := by by_contra hge; push Not at hge; nlinarith
          have hk1 : k = 1 := by omega
          subst hk1; rw [mul_one] at hk
          rw [Nat.mod_eq_of_lt (by omega : d - c % d < d)]; omega
      have hrd_dvd : d ∣ r + c := by
        rw [show n + c = d * (n / d) + (r + c) by have := Nat.div_add_mod n d; omega] at hd_dvd
        exact (Nat.dvd_add_right (dvd_mul_right d _)).mp hd_dvd
      have hnc_eq : n + c = d * (n / d + c') := by
        have := Nat.div_add_mod n d
        have : d * c' = r + c := Nat.mul_div_cancel' hrd_dvd
        linarith
      have hsm_eq : smoothPart ⌊z⌋₊ (n / d + c') = e := by
        rw [← heeq, hnc_eq]
        exact (smoothPart_mul_high hd.1 (fun p hp => lt_of_le_of_lt hflz_le_fly (hd_gt p hp))).symm
      have hh_pos : 0 < n / d := by
        have : (1 : ℝ) ≤ (n / d : ℕ) := le_trans (by
          have : (2 : ℝ) ^ 12 ≤ z ^ 12 := pow_le_pow_left₀ (by norm_num) hz_ge2 12
          linarith) hh_lo
        exact_mod_cast (by linarith : (0 : ℝ) < (n / d : ℕ))
      let a := Nat.log 2 (n / d)
      have ha_lo : 2 ^ a ≤ n / d := Nat.pow_log_le_self 2 hh_pos.ne'
      have ha_hi : n / d < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have ha_B : a ≤ B := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ (by linarith [half_le_log_two])]
        have h2a_le : ((2 ^ a : ℕ) : ℝ) ≤ y ^ RConst :=
          le_trans (by exact_mod_cast ha_lo) hh_hi
        -- `nat_log_two_le_mul_log` does not need `hyR_ge2`
        have hl := nat_log_two_le_mul_log h2a_le
        rwa [Real.log_pow] at hl
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        lt_of_le_of_lt hh_lo (by exact_mod_cast ha_hi)⟩, hmod, ha_lo, ha_hi, he2, hsm_eq⟩
    refine h1.trans ((nuX_exists_le _ _).trans (Finset.sum_le_sum fun a ha => ?_))
    have ha_gt : z ^ 12 < ((2 ^ (a + 1) : ℕ) : ℝ) := (Finset.mem_filter.mp ha).2
    let H := 2 ^ a
    have hH_pos : 0 < H := pow_pos (by norm_num) a
    have hH_r : (0 : ℝ) < H := by exact_mod_cast hH_pos
    have h2H : ⌊z⌋₊ ^ 10 ≤ 2 * H := by
      have h1 : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith)
      have h2 : (⌊z⌋₊ : ℝ) ^ 10 ≤ z ^ 10 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 10
      have h3 : z ^ 10 ≤ z ^ 12 := pow_le_pow_right₀ (by linarith) (by omega)
      have h4 : (2 ^ (a + 1) : ℕ) = 2 * H := by dsimp [H]; rw [pow_succ]; ring
      rw [h4] at ha_gt
      have h5 : (⌊z⌋₊ : ℝ) ^ 10 < ((2 * H : ℕ) : ℝ) := lt_of_le_of_lt (h2.trans h3) ha_gt
      have h6 : ⌊z⌋₊ ^ 10 < 2 * H := by exact_mod_cast h5
      omega
    set S₁ := (Finset.Icc 1 X).filter (fun n => n % d = r ∧ H ≤ n / d ∧ n / d < 2 * H ∧
        e ^ 2 ≤ n / d ∧ smoothPart ⌊z⌋₊ (n / d + c') = e)
    by_cases he2_le : e ^ 2 ≤ 2 * H
    · set S₂ := (Finset.Ico H (2 * H)).filter (fun h => smoothPart ⌊z⌋₊ (h + c') = e)
      have hcard_le : S₁.card ≤ S₂.card := by
        refine Finset.card_le_card_of_injOn (fun n => n / d) ?_ ?_
        · intro n hn
          rcases Finset.mem_filter.mp hn with ⟨_, _, hlo, hhi, _, hsm⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, hsm⟩
        · intro n₁ h₁ n₂ h₂ heq
          have r1 := (Finset.mem_filter.mp h₁).2.1
          have r2 := (Finset.mem_filter.mp h₂).2.1
          have d1 := Nat.div_add_mod n₁ d
          have d2 := Nat.div_add_mod n₂ d
          dsimp at heq; rw [heq] at d1; omega
      have h2H_eq : 2 ^ (a + 1) = 2 * H := by dsimp [H]; rw [pow_succ]; ring
      have hnu_le : nuX X (fun n => n % d = r ∧ 2 ^ a ≤ n / d ∧ n / d < 2 ^ (a + 1) ∧
          e ^ 2 ≤ n / d ∧ smoothPart ⌊z⌋₊ (n / d + c') = e) ≤
          (S₂.card : ℝ≥0∞) * ENNReal.ofReal ((d : ℝ) * (H : ℝ) * Real.log (X : ℝ))⁻¹ := by
        have hstep := nuX_le_card_mul (X := X) (E := fun n => n % d = r ∧ H ≤ n / d ∧ n / d < 2 * H ∧
            e ^ 2 ≤ n / d ∧ smoothPart ⌊z⌋₊ (n / d + c') = e)
          (w := ENNReal.ofReal ((d : ℝ) * (H : ℝ) * Real.log (X : ℝ))⁻¹) fun n _ _ h => by
            refine ENNReal.ofReal_le_ofReal ?_
            have hdn : d * H ≤ n := by have := Nat.div_add_mod n d; nlinarith [h.2.1]
            have hdn_r : (d : ℝ) * (H : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
            have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd.1
            exact inv_anti₀ (by positivity) (by nlinarith)
        refine (nuX_mono fun n _ _ h => ?_).trans (hstep.trans (mul_le_mul_left (Nat.cast_le.mpr hcard_le) _))
        exact ⟨h.1, h.2.1, h2H_eq ▸ h.2.2.1, h.2.2.2⟩
      refine hnu_le.trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpt := smooth_part_pointwise H ⌊z⌋₊ c' e hflz2 h2H he.1 he2_le
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd.1
      have he_pos : (0 : ℝ) < e := by exact_mod_cast he.1
      have hlogflz_pos : (0 : ℝ) < Real.log (⌊z⌋₊ : ℝ) := by linarith
      calc (S₂.card : ℝ) * ((d : ℝ) * (H : ℝ) * Real.log (X : ℝ))⁻¹
          ≤ (6 * (H : ℝ) / ((e : ℝ) * Real.log (⌊z⌋₊ : ℝ))) *
              ((d : ℝ) * (H : ℝ) * Real.log (X : ℝ))⁻¹ := by gcongr
        _ = 6 / ((d : ℝ) * (e : ℝ) * Real.log (⌊z⌋₊ : ℝ) * Real.log (X : ℝ)) := by field_simp
        _ ≤ 12 / ((d : ℝ) * (e : ℝ) * Real.log z * Real.log (X : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hfac : (0 : ℝ) ≤ (d : ℝ) * (e : ℝ) * Real.log (X : ℝ) := by positivity
            nlinarith
    · have hempty : nuX X (fun n => n % d = r ∧ 2 ^ a ≤ n / d ∧ n / d < 2 ^ (a + 1) ∧
          e ^ 2 ≤ n / d ∧ smoothPart ⌊z⌋₊ (n / d + c') = e) = 0 := by
        have h2H_eq : 2 ^ (a + 1) = 2 * H := by dsimp [H]; rw [pow_succ]; ring
        exact nuX_eq_zero fun n _ _ h => by have := h.2.2.1; have := h.2.2.2.1; omega
      rw [hempty]; exact bot_le
  refine hcov.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hsc_le : (scales.card : ℝ) ≤ 4 * (RConst : ℝ) * Real.log y := by
    have h1 : scales.card ≤ B + 1 := (Finset.card_filter_le _ _).trans (by simp)
    have hB_le : (B : ℝ) ≤ (RConst : ℝ) * Real.log y / Real.log 2 := Nat.floor_le (by positivity)
    have hB_le2 : (B : ℝ) ≤ 2 * (RConst : ℝ) * Real.log y := by
      have hlog2 := half_le_log_two
      have hR_nn : (0 : ℝ) ≤ RConst := Nat.cast_nonneg _
      have h1' : (RConst : ℝ) * Real.log y / Real.log 2 ≤ 2 * (RConst : ℝ) * Real.log y := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ (RConst : ℝ) * Real.log y := by nlinarith
        nlinarith
      linarith
    have hR2 : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
    have h1r : (scales.card : ℝ) ≤ (B : ℝ) + 1 := by exact_mod_cast h1
    nlinarith
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd.1
  have he_pos : (0 : ℝ) < e := by exact_mod_cast he.1
  have hgw_d := geoWeight_eq_inv_mul_prod (fun _ hp => highPrimes_prime hp) hd
  have hgw_e := geoWeight_eq_inv_mul_prod (fun _ hp => lowPrimes_prime hp) he
  rw [hgw_d, hgw_e, highPrimes, lowPrimes, prod_one_sub_inv_sdiff hfly_le_X, prod_one_sub_inv_primesLE]
  have hepy := eulerProd_floor_bounds hy_ge2
  have hepz := eulerProd_floor_bounds hz_ge2
  have hepX := eulerProd_floor_bounds (y := (X : ℝ)) (by exact_mod_cast hX)
  rw [Nat.floor_natCast] at hepX
  have hepy_pos := eulerProd_pos ⌊y⌋₊
  have hepz_pos := eulerProd_pos ⌊z⌋₊
  have hepX_pos := eulerProd_pos X
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hstep1 : (scales.card : ℝ) * (12 / ((d : ℝ) * (e : ℝ) * Real.log z * Real.log (X : ℝ))) ≤
      48 * (RConst : ℝ) * Real.log y / ((d : ℝ) * (e : ℝ) * Real.log z * Real.log (X : ℝ)) := by
    have : 0 ≤ 12 / ((d : ℝ) * (e : ℝ) * Real.log z * Real.log (X : ℝ)) := by positivity
    calc _ ≤ (4 * (RConst : ℝ) * Real.log y) * (12 / ((d : ℝ) * (e : ℝ) * Real.log z * Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_right hsc_le this
      _ = _ := by ring
  refine hstep1.trans ?_
  have hlb_prod : 48 * (RConst : ℝ) * 12288 ^ 2 *
      ((d : ℝ)⁻¹ * (eulerProd ⌊y⌋₊ / eulerProd X) * ((e : ℝ)⁻¹ * (eulerProd ⌊z⌋₊)⁻¹)) =
      48 * (RConst : ℝ) * (12288 ^ 2 * eulerProd ⌊y⌋₊) /
        ((d : ℝ) * (e : ℝ) * eulerProd ⌊z⌋₊ * eulerProd X) := by field_simp
  rw [hlb_prod, div_le_div_iff₀ (by positivity) (by positivity)]
  have hmid : Real.log y * (eulerProd ⌊z⌋₊ * eulerProd X) ≤
      12288 ^ 2 * eulerProd ⌊y⌋₊ * (Real.log z * Real.log (X : ℝ)) := by
    have hzx : eulerProd ⌊z⌋₊ * eulerProd X ≤ 12288 ^ 2 * (Real.log z * Real.log (X : ℝ)) := by nlinarith
    calc Real.log y * (eulerProd ⌊z⌋₊ * eulerProd X)
        ≤ Real.log y * (12288 ^ 2 * (Real.log z * Real.log (X : ℝ))) := by nlinarith
      _ = 12288 ^ 2 * Real.log y * (Real.log z * Real.log (X : ℝ)) := by ring
      _ ≤ 12288 ^ 2 * eulerProd ⌊y⌋₊ * (Real.log z * Real.log (X : ℝ)) := by
          have : 0 ≤ Real.log z * Real.log (X : ℝ) := by nlinarith
          nlinarith [hepy.1]
  have hfac : 0 ≤ 48 * (RConst : ℝ) * (d : ℝ) * (e : ℝ) := by positivity
  nlinarith

/-- Pointwise `Z_i`-domination summed as a single product `v = d * e` in `erasePrimes X τ i`. -/
theorem nuX_zVec_le {X Y c i v : ℕ} {Q Q₀ : Finset ℕ} {τ : ℝ}
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 100)
    (hi1 : 1 ≤ i) (hiK : i ≤ KBlocks X Y τ) :
    nuX X (fun n => inTail Q Q₀ c n ∧ isRegular X τ i (maxMatch Q c n) n c ∧
        zVec X τ i (maxMatch Q c n) (n + c) = v) ≤
      ENNReal.ofReal (48 * (RConst : ℝ) * 12288 ^ 2) *
        geoWeight (erasePrimes X τ i) v := by
  by_cases hv : IsSmooth (erasePrimes X τ i) v
  · let d := restrictSmooth (highPrimes X τ (i - 1)) v
    let e := restrictSmooth (lowPrimes X τ i) v
    have hd : IsSmooth (highPrimes X τ (i - 1)) d :=
      restrictSmooth_isSmooth (fun _ hp => highPrimes_prime hp) v
    have he : IsSmooth (lowPrimes X τ i) e :=
      restrictSmooth_isSmooth (fun _ hp => lowPrimes_prime hp) v
    have hdisj := disjoint_high_low (X := X) (τ := τ) (by omega) hτ0.le hi1
    have hde : d * e = v := by
      dsimp only [d, e]
      rw [← restrictSmooth_union hdisj, ← erasePrimes, restrictSmooth_eq_self (fun _ hp => erasePrimes_prime hp) hv]
    have hgw : geoWeight (erasePrimes X τ i) v =
        geoWeight (highPrimes X τ (i - 1)) d * geoWeight (lowPrimes X τ i) e := by
      rw [← hde, erasePrimes, geoWeight_disjoint_mul hdisj hd he]
    rw [hgw]
    refine (nuX_mono fun n _ _ ⟨ht, hreg, hzv⟩ => ⟨ht, hreg, ?_, ?_⟩).trans
      (nuX_zVec_pair_le hX hY hτ0 hτ1 hi1 hiK hd he)
    · have h1 : IsSmooth (highPrimes X τ (i - 1)) (restrictSmooth (highPrimes X τ (i - 1)) (maxMatch Q c n)) :=
        restrictSmooth_isSmooth (fun _ hp => highPrimes_prime hp) _
      have h2 : IsSmooth (lowPrimes X τ i) (smoothPart ⌊yScale X τ i⌋₊ (n + c)) :=
        smoothPart_isSmooth _ _
      have hsdiff : erasePrimes X τ i \ highPrimes X τ (i - 1) = lowPrimes X τ i :=
        Finset.union_sdiff_cancel_left hdisj
      have := (isSmooth_sdiff_of_eq_mul Finset.subset_union_left h1 (hsdiff.symm ▸ h2)).1
      dsimp only [zVec] at hzv
      rw [hzv] at this; exact this.symm
    · have h1 : IsSmooth (highPrimes X τ (i - 1)) (restrictSmooth (highPrimes X τ (i - 1)) (maxMatch Q c n)) :=
        restrictSmooth_isSmooth (fun _ hp => highPrimes_prime hp) _
      have h2 : IsSmooth (lowPrimes X τ i) (smoothPart ⌊yScale X τ i⌋₊ (n + c)) :=
        smoothPart_isSmooth _ _
      have hsdiff : (highPrimes X τ (i - 1) ∪ lowPrimes X τ i) \ highPrimes X τ (i - 1) = lowPrimes X τ i :=
        Finset.union_sdiff_cancel_left hdisj
      have := (isSmooth_sdiff_of_eq_mul Finset.subset_union_left h1 (hsdiff.symm ▸ h2)).2
      rw [hsdiff] at this
      dsimp only [zVec] at hzv
      rw [hzv] at this; exact this.symm
  · rw [nuX_eq_zero]; exact bot_le
    intro n _ _ ⟨_, _, hzv⟩
    apply hv; rw [← hzv]; unfold zVec erasePrimes
    exact isSmooth_mul (restrictSmooth_isSmooth (fun _ hp => highPrimes_prime hp) _)
      (smoothPart_isSmooth _ _)

end Erdos25Sec3
