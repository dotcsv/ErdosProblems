/-
Copyright 2026 Formalization of Erdős Problem 25 Submission 9sdnbe (Density & Profinite Helpers).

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
public import Erdos25Sdnbe.Geo
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Density, Abel Summation, `nuX`, and Profinite Centers (`25/9sdnbe`)

Shared elementary infrastructure (adapted directly from `erdos25-4g4rzh-lean`):
- Harmonic bounds (`sum_inv_Icc_le`, `sum_inv_Icc_one_le`, `half_log_le_log_floor`).
- Normalized logarithmic mass `nuX` in `ℝ≥0∞` and basic monotonicity/subadditivity lemmas.
- Public definitions (`ProfiniteInt`, `exceptionalPrimes`, `HasAtMostKExceptions`,
  `IsCompatible`, `delayedHit`, `fullCong`, `periodicDensityOf`, `truncQ`, `prefixHaar`,
  `tailHaar`, `haarMeasure`, `unionDelayedHit`, `unionFullCong`, `unionPrefixHaar`,
  `unionHaarMeasure`, `logMass`, `natMass`, `IsPeriodic`).
- Periodic natural/logarithmic density and Abel summation lemmas.
- `compatible_exists_profiniteCenter`: `IsCompatible Q a → ∃ h : ProfiniteInt, HasAtMostKExceptions Q a h 0`.
- Generic assembly from single-system vanishing tails to finite-union logarithmic density,
  survivor density, and lower natural density.
-/

@[expose] public section

open scoped BigOperators ENNReal Classical
open Filter Topology
open Erdos25Arith Erdos25Geo

namespace Erdos25SdnbeDensity

lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_two_lt_d9]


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

/-- Pairwise CRT compatibility: `a q ≡ a r (mod gcd(q, r))` for all `q, r ∈ Q`. -/
def IsCompatible (Q : Set ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ q ∈ Q, ∀ r ∈ Q, a q ≡ a r [ZMOD (Nat.gcd q r : ℤ)]

/-- Delayed congruence set `B = {n ≥ 1 : ∃ q ∈ Q, q ≤ n ∧ n ≡ a q (mod q)}`. -/
def delayedHit (Q : Set ℕ) (a : ℕ → ℤ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)]}

/-- Full (undelayed) congruence union `U₀ = {n : ∃ q ∈ Q₀, n ≡ a q (mod q)}`. -/
def fullCong (Q₀ : Finset ℕ) (a : ℕ → ℤ) : Set ℕ :=
  {n : ℕ | ∃ q ∈ Q₀, (n : ℤ) ≡ a q [ZMOD (q : ℤ)]}

/-- Ordinary periodic density modulo `M` (for `M ≥ 1`; `0` if `M = 0`). -/
noncomputable def periodicDensityOf (M : ℕ) (E : Set ℕ) : ℝ :=
  (((Finset.range M).filter (fun n => n ∈ E)).card : ℝ) / (M : ℝ)

/-- Finite prefix `Q ∩ [1, N]`. -/
noncomputable def truncQ (Q : Set ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun q => q ∈ Q)

/-- Periodic density (Haar probability) of a finite congruence union `Q`. -/
noncomputable def prefixHaar (Q : Finset ℕ) (a : ℕ → ℤ) : ℝ :=
  periodicDensityOf (Q.lcm id) (fullCong Q a)

/-- Periodic density (Haar probability) of a finite difference `U \ U₀`. -/
noncomputable def tailHaar (Q Q₀ : Finset ℕ) (a : ℕ → ℤ) : ℝ :=
  periodicDensityOf ((Q ∪ Q₀).lcm id) (fullCong Q a \ fullCong Q₀ a)

/-- Profinite Haar probability `μ(U) = sup_N μ(U_{≤ N}) = lim_{N → ∞} μ(U_{≤ N})`. -/
noncomputable def haarMeasure (Q : Set ℕ) (a : ℕ → ℤ) : ℝ :=
  ⨆ N : ℕ, prefixHaar (truncQ Q N) a

/-- Finite union of delayed congruence sets. -/
def unionDelayedHit {k : ℕ} (Qs : Fin k → Set ℕ) (as : Fin k → ℕ → ℤ) : Set ℕ :=
  {n : ℕ | ∃ i : Fin k, n ∈ delayedHit (Qs i) (as i)}

/-- Finite union of full congruence unions for finite modulus families. -/
def unionFullCong {k : ℕ} (Qs : Fin k → Finset ℕ) (as : Fin k → ℕ → ℤ) : Set ℕ :=
  {n : ℕ | ∃ i : Fin k, n ∈ fullCong (Qs i) (as i)}

/-- Periodic density of a finite union of finite congruence unions. -/
noncomputable def unionPrefixHaar {k : ℕ} (Qs : Fin k → Finset ℕ) (as : Fin k → ℕ → ℤ) : ℝ :=
  periodicDensityOf (((Finset.univ : Finset (Fin k)).biUnion Qs).lcm id) (unionFullCong Qs as)

/-- Profinite Haar probability of a finite union of congruence systems. -/
noncomputable def unionHaarMeasure {k : ℕ} (Qs : Fin k → Set ℕ) (as : Fin k → ℕ → ℤ) : ℝ :=
  ⨆ N : ℕ, unionPrefixHaar (fun i => truncQ (Qs i) N) as

/-- Normalized logarithmic mass `ν_X(E) = (1 / log X) * ∑_{1 ≤ n ≤ X, n ∈ E} 1 / n`. -/
noncomputable def logMass (X : ℕ) (E : Set ℕ) : ℝ :=
  (Real.log (X : ℝ))⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ∈ E), (n : ℝ)⁻¹

/-- Natural counting ratio `d_X(E) = #{1 ≤ n ≤ X : n ∈ E} / X`. -/
noncomputable def natMass (X : ℕ) (E : Set ℕ) : ℝ :=
  (((Finset.Icc 1 X).filter (fun n => n ∈ E)).card : ℝ) / (X : ℝ)

/-! ### 2. Periodicity and exact Haar-measure properties -/

def IsPeriodic (M : ℕ) (E : Set ℕ) : Prop :=
  ∀ x y : ℕ, x % M = y % M → (x ∈ E ↔ y ∈ E)

lemma lcm_id_pos {Q : Finset ℕ} (hQ : ∀ q ∈ Q, 1 ≤ q) : 1 ≤ Q.lcm id :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun q hq => Nat.one_le_iff_ne_zero.mp (hQ q hq))

lemma isPeriodic_fullCong {Q : Finset ℕ} {a : ℕ → ℤ} {M : ℕ} (hM : ∀ q ∈ Q, q ∣ M) :
    IsPeriodic M (fullCong Q a) := by
  intro x y hxy
  have hmod : ∀ q ∈ Q, ((x : ℤ) ≡ a q [ZMOD q]) ↔ ((y : ℤ) ≡ a q [ZMOD q]) := by
    intro q hq
    have hqxy : (x : ℤ) ≡ (y : ℤ) [ZMOD q] := by
      have h1 : x ≡ y [MOD M] := hxy
      exact_mod_cast h1.of_dvd (hM q hq)
    exact ⟨fun hx => hqxy.symm.trans hx, fun hy => hqxy.trans hy⟩
  constructor
  · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (hmod q hq).1 h⟩
  · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (hmod q hq).2 h⟩

lemma isPeriodic_sdiff {M : ℕ} {E F : Set ℕ} (hE : IsPeriodic M E) (hF : IsPeriodic M F) :
    IsPeriodic M (E \ F) := fun x y hxy =>
  ⟨fun ⟨he, hf⟩ => ⟨(hE x y hxy).mp he, fun h => hf ((hF x y hxy).mpr h)⟩,
   fun ⟨he, hf⟩ => ⟨(hE x y hxy).mpr he, fun h => hf ((hF x y hxy).mp h)⟩⟩

lemma isPeriodic_unionFullCong {k : ℕ} {Qs : Fin k → Finset ℕ} {as : Fin k → ℕ → ℤ} {M : ℕ}
    (hM : ∀ i, ∀ q ∈ Qs i, q ∣ M) : IsPeriodic M (unionFullCong Qs as) := by
  intro x y hxy
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, (isPeriodic_fullCong (hM i) x y hxy).1 hi⟩
  · rintro ⟨i, hi⟩; exact ⟨i, (isPeriodic_fullCong (hM i) x y hxy).2 hi⟩

lemma card_filter_shift_block {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) (a : ℕ) :
    ((Finset.Icc (a + 1) (a + M)).filter (· ∈ E)).card =
      ((Finset.range M).filter (· ∈ E)).card := by
  refine Finset.card_bij (fun n _ => n % M)
    (fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨_, hne⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hM), ?_⟩
      exact (hE n (n % M) (Nat.mod_mod n M).symm).mp hne)
    (fun x hx y hy hmod => by
      have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
      have hxm := Nat.div_add_mod x M
      have hym := Nat.div_add_mod y M
      have hq : x / M = y / M := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have := Nat.mul_le_mul_left M h
          rw [Nat.mul_succ] at this; omega
        · have := Nat.mul_le_mul_left M h
          rw [Nat.mul_succ] at this; omega
      rw [← hxm, ← hym, hq, hmod])
    (fun r hr => by
      rcases Finset.mem_filter.mp hr with ⟨hrM, hre⟩
      have hrlt := Finset.mem_range.mp hrM
      let t := if (a + 1) % M ≤ r then (a + 1) + (r - (a + 1) % M)
        else (a + 1) + (M + r - (a + 1) % M)
      have hdiv := Nat.div_add_mod (a + 1) M
      have hmlt := Nat.mod_lt (a + 1) hM
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · dsimp [t]; split_ifs <;> omega
      · dsimp [t]; split_ifs <;> omega
      · refine (hE r t ?_).mp hre
        have htm : t % M = r := by
          dsimp [t]; split_ifs with h
          · rw [show a + 1 + (r - (a + 1) % M) = r + M * ((a + 1) / M) by omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
          · rw [show a + 1 + (M + r - (a + 1) % M) = r + M * ((a + 1) / M + 1) by rw [Nat.mul_add, mul_one]; omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
        rw [htm, Nat.mod_eq_of_lt hrlt]
      · dsimp [t]; split_ifs with h
        · rw [show a + 1 + (r - (a + 1) % M) = r + M * ((a + 1) / M) by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
        · rw [show a + 1 + (M + r - (a + 1) % M) = r + M * ((a + 1) / M + 1) by rw [Nat.mul_add, mul_one]; omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt])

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
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, card_filter_shift_block hM hE (m * M), Nat.succ_mul]

lemma card_filter_range_eq_Icc {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) :
    ((Finset.Icc 1 M).filter (· ∈ E)).card = ((Finset.range M).filter (· ∈ E)).card := by
  simpa using card_filter_shift_block hM hE 0

theorem periodicDensityOf_mul_eq {M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) {E : Set ℕ}
    (hE : IsPeriodic M E) :
    periodicDensityOf (d * M) E = periodicDensityOf M E := by
  unfold periodicDensityOf
  have hMd : IsPeriodic (d * M) E := fun x y hxy => hE x y (by
    exact Nat.ModEq.of_dvd (dvd_mul_left M d) hxy)
  rw [← card_filter_range_eq_Icc (Nat.mul_pos hd hM) hMd, card_filter_Icc_mul hM hE d]
  push_cast
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  field_simp [hMr, hdr]

lemma periodicDensityOf_mono {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {E₁ E₂ : Set ℕ} (hE₁ : IsPeriodic M₁ E₁) (hE₂ : IsPeriodic M₂ E₂) (hsub : E₁ ⊆ E₂) :
    periodicDensityOf M₁ E₁ ≤ periodicDensityOf M₂ E₂ := by
  rw [← periodicDensityOf_mul_eq hM₁ hM₂ hE₁, show M₂ * M₁ = M₁ * M₂ by ring,
    ← periodicDensityOf_mul_eq hM₂ hM₁ hE₂]
  unfold periodicDensityOf
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_le_card fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨h1, hsub h2⟩)

lemma periodicDensityOf_nonneg (M : ℕ) (E : Set ℕ) : 0 ≤ periodicDensityOf M E := by
  unfold periodicDensityOf; positivity

lemma periodicDensityOf_le_one (M : ℕ) (E : Set ℕ) : periodicDensityOf M E ≤ 1 := by
  unfold periodicDensityOf
  by_cases hM : M = 0
  · simp [hM]
  · refine (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hM)).mpr ?_
    exact_mod_cast (Finset.card_filter_le (Finset.range M) _).trans (by simp)

lemma prefixHaar_le_one (Q : Finset ℕ) (a : ℕ → ℤ) : prefixHaar Q a ≤ 1 :=
  periodicDensityOf_le_one _ _

lemma unionPrefixHaar_le_one {k : ℕ} (Qs : Fin k → Finset ℕ) (as : Fin k → ℕ → ℤ) :
    unionPrefixHaar Qs as ≤ 1 := periodicDensityOf_le_one _ _

lemma unionPrefixHaar_mono_N {k : ℕ} {Qs : Fin k → Set ℕ} {as : Fin k → ℕ → ℤ} :
    Monotone (fun N => unionPrefixHaar (fun i => truncQ (Qs i) N) as) := by
  intro N₁ N₂ hN
  refine periodicDensityOf_mono
    (lcm_id_pos fun q hq => by
      rcases Finset.mem_biUnion.mp hq with ⟨i, _, hqi⟩
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hqi).1).1)
    (lcm_id_pos fun q hq => by
      rcases Finset.mem_biUnion.mp hq with ⟨i, _, hqi⟩
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hqi).1).1)
    (isPeriodic_unionFullCong fun i q hq => Finset.dvd_lcm (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩))
    (isPeriodic_unionFullCong fun i q hq => Finset.dvd_lcm (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩))
    fun n ⟨i, q, hq, hmod⟩ => by
      rcases Finset.mem_filter.mp hq with ⟨hqI, hqQ⟩
      rcases Finset.mem_Icc.mp hqI with ⟨hq1, hqN⟩
      exact ⟨i, q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqN.trans hN⟩, hqQ⟩, hmod⟩

lemma prefixHaar_mono_N {Q : Set ℕ} {a : ℕ → ℤ} :
    Monotone (fun N => prefixHaar (truncQ Q N) a) := by
  intro N₁ N₂ hN
  refine periodicDensityOf_mono
    (lcm_id_pos fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1)
    (lcm_id_pos fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1)
    (isPeriodic_fullCong fun q hq => Finset.dvd_lcm hq)
    (isPeriodic_fullCong fun q hq => Finset.dvd_lcm hq)
    fun n ⟨q, hq, hmod⟩ => by
      rcases Finset.mem_filter.mp hq with ⟨hqI, hqQ⟩
      rcases Finset.mem_Icc.mp hqI with ⟨hq1, hqN⟩
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqN.trans hN⟩, hqQ⟩, hmod⟩

theorem tendsto_unionPrefixHaar (k : ℕ) (Qs : Fin k → Set ℕ) (as : Fin k → ℕ → ℤ) :
    Tendsto (fun N => unionPrefixHaar (fun i => truncQ (Qs i) N) as) atTop
      (nhds (unionHaarMeasure Qs as)) :=
  tendsto_atTop_ciSup unionPrefixHaar_mono_N ⟨1, by rintro _ ⟨N, rfl⟩; exact unionPrefixHaar_le_one _ _⟩

theorem tendsto_prefixHaar (Q : Set ℕ) (a : ℕ → ℤ) :
    Tendsto (fun N => prefixHaar (truncQ Q N) a) atTop (nhds (haarMeasure Q a)) :=
  tendsto_atTop_ciSup prefixHaar_mono_N ⟨1, by rintro _ ⟨N, rfl⟩; exact prefixHaar_le_one _ _⟩

lemma tailHaar_eq_sub {Q Q₀ : Finset ℕ} {a : ℕ → ℤ}
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hsub : Q₀ ⊆ Q) :
    tailHaar Q Q₀ a = prefixHaar Q a - prefixHaar Q₀ a := by
  have hun : Q ∪ Q₀ = Q := Finset.union_eq_left.mpr hsub
  have hMQ : 1 ≤ Q.lcm id := lcm_id_pos hQ
  have hMQ₀ : 1 ≤ Q₀.lcm id := lcm_id_pos fun q hq => hQ q (hsub hq)
  have hdvd : Q₀.lcm id ∣ Q.lcm id := Finset.lcm_dvd fun q hq => Finset.dvd_lcm (hsub hq)
  rcases hdvd with ⟨d, hd⟩
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hd
    omega
  have hp₀ : prefixHaar Q₀ a = periodicDensityOf (Q.lcm id) (fullCong Q₀ a) := by
    unfold prefixHaar
    rw [hd, mul_comm, periodicDensityOf_mul_eq hMQ₀ hd1 (isPeriodic_fullCong fun q hq => Finset.dvd_lcm hq)]
  rw [show tailHaar Q Q₀ a = periodicDensityOf (Q.lcm id) (fullCong Q a \ fullCong Q₀ a) by unfold tailHaar; rw [hun], hp₀]
  unfold prefixHaar periodicDensityOf
  rw [← sub_div]
  congr 1
  have hfilt : (Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a \ fullCong Q₀ a) =
      (Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a) \
      (Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q₀ a) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_sdiff, Set.mem_sdiff]; tauto
  have hsf : (Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q₀ a) ⊆
      (Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a) := fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨h1, ⟨q, hq, hm⟩⟩
    exact Finset.mem_filter.mpr ⟨h1, ⟨q, hsub hq, hm⟩⟩
  have hc_eq : ((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a \ fullCong Q₀ a)).card =
      ((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a)).card -
      ((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q₀ a)).card := by
    rw [hfilt, Finset.card_sdiff_of_subset hsf]
  have hcr : (((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a \ fullCong Q₀ a)).card : ℝ) =
      (((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a)).card : ℝ) -
      (((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q₀ a)).card : ℝ) := by
    rw [hc_eq, Nat.cast_sub (Finset.card_le_card hsf)]
  convert hcr

/-! ### 3. Bridging `tailHaar` to `tauENN` and proving Equation `(1)` -/

lemma logMass_eq_nuX_toReal {X : ℕ} (hX : 2 ≤ X) (E : Set ℕ) :
    logMass X E = (nuX X (fun n => n ∈ E)).toReal := by
  unfold logMass nuX
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ENNReal.toReal_ofReal (by positivity), mul_inv, mul_comm]

/-- Finite quantitative estimate `(1)` of `25/4g4rzh` with an explicit absolute constant. -/

lemma natMass_nonneg (X : ℕ) (E : Set ℕ) : 0 ≤ natMass X E := by
  unfold natMass; positivity

lemma natMass_le_one (X : ℕ) (E : Set ℕ) : natMass X E ≤ 1 := by
  unfold natMass
  by_cases hX : X = 0
  · simp [hX]
  · refine (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hX)).mpr ?_
    exact_mod_cast (Finset.card_filter_le (Finset.Icc 1 X) _).trans (by simp)

theorem tendsto_natMass_periodic {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) :
    Tendsto (fun X => natMass X E) atTop (nhds (periodicDensityOf M E)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (2 * (M : ℝ) / ε) + 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX1
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set q := X / M
  set c := ((Finset.range M).filter (· ∈ E)).card
  have hqM_eq : q * M = M * (X / M) := mul_comm _ _
  have hqM_le : q * M ≤ X := Nat.div_mul_le_self X M
  have hX_le : X ≤ q * M + M := by
    have h1 := Nat.div_add_mod X M
    have h2 := Nat.mod_lt X hM
    omega
  have hlo : q * c ≤ ((Finset.Icc 1 X).filter (· ∈ E)).card := by
    rw [show q * c = ((Finset.Icc 1 (q * M)).filter (· ∈ E)).card from (card_filter_Icc_mul hM hE q).symm]
    exact Finset.card_le_card fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨hnI, hne⟩
      have := Finset.mem_Icc.mp hnI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨this.1, this.2.trans hqM_le⟩, hne⟩
  have hhi : ((Finset.Icc 1 X).filter (· ∈ E)).card ≤ q * c + M := by
    have hsub : (Finset.Icc 1 X).filter (· ∈ E) ⊆
        (Finset.Icc 1 (q * M)).filter (· ∈ E) ∪ Finset.Icc (q * M + 1) (q * M + M) := by
      intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnI, hne⟩
      have := Finset.mem_Icc.mp hnI
      by_cases h : n ≤ q * M
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨this.1, h⟩, hne⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, this.2.trans hX_le⟩)
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    have hcard_blk : ((Finset.Icc 1 (q * M)).filter (· ∈ E)).card = q * c := card_filter_Icc_mul hM hE q
    rw [hcard_blk, Nat.card_Icc]; omega
  have hc_le : (c : ℝ) ≤ M := by
    exact_mod_cast (Finset.card_filter_le (Finset.range M) _).trans (by simp)
  have hlo' : (q : ℝ) * c ≤ (((Finset.Icc 1 X).filter (· ∈ E)).card : ℝ) := by exact_mod_cast hlo
  have hhi' : (((Finset.Icc 1 X).filter (· ∈ E)).card : ℝ) ≤ (q : ℝ) * c + M := by exact_mod_cast hhi
  have hqMr_le : (q : ℝ) * M ≤ X := by exact_mod_cast hqM_le
  have hXr_le : (X : ℝ) ≤ (q : ℝ) * M + M := by exact_mod_cast hX_le
  rw [Real.dist_eq, abs_lt, natMass, periodicDensityOf]
  have hbig : 2 * (M : ℝ) / ε < X := by
    have h1 := Nat.le_ceil (2 * (M : ℝ) / ε)
    have h2 : (Nat.ceil (2 * (M : ℝ) / ε) : ℝ) + 1 ≤ X := by exact_mod_cast hX
    linarith
  have h2M : 2 * (M : ℝ) < ε * X := by
    have := (div_lt_iff₀ hε).mp hbig; linarith [mul_comm (X : ℝ) ε]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  constructor
  · have : (q : ℝ) * c / X - c / M = ((q : ℝ) * M - X) * c / (X * M) := by field_simp [hXr.ne', hMr.ne']
    have hbd : -M / X ≤ ((q : ℝ) * M - X) * c / (X * M) := by
      rw [div_le_div_iff₀ hXr (mul_pos hXr hMr)]
      have hnum : -(M : ℝ) * M ≤ ((q : ℝ) * M - X) * c := by nlinarith
      nlinarith
    have h1 : (q : ℝ) * c / X ≤ (((Finset.Icc 1 X).filter (· ∈ E)).card : ℝ) / X :=
      div_le_div_of_nonneg_right hlo' hXr.le
    have h2 : -(M : ℝ) / X > -ε := by rw [gt_iff_lt, neg_div, neg_lt_neg_iff, div_lt_iff₀ hXr]; linarith
    linarith
  · have : ((q : ℝ) * c + M) / X - c / M = (((q : ℝ) * M - X) * c + (M : ℝ) ^ 2) / (X * M) := by
      field_simp [hXr.ne', hMr.ne']; ring
    have hbd : (((q : ℝ) * M - X) * c + (M : ℝ) ^ 2) / (X * M) ≤ M / X := by
      rw [div_le_div_iff₀ (mul_pos hXr hMr) hXr]
      have hnum : ((q : ℝ) * M - X) * c ≤ 0 := by nlinarith
      nlinarith
    have h1 : (((Finset.Icc 1 X).filter (· ∈ E)).card : ℝ) / X ≤ ((q : ℝ) * c + M) / X :=
      div_le_div_of_nonneg_right hhi' hXr.le
    have h2 : (M : ℝ) / X < ε := by rw [div_lt_iff₀ hXr]; linarith
    linarith

lemma abel_sum_Icc (E : Set ℕ) (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ (Finset.Icc 1 X).filter (· ∈ E), (n : ℝ)⁻¹ =
      natMass X E + ∑ n ∈ Finset.Icc 1 (X - 1), natMass n E / ((n : ℝ) + 1) := by
  let S : ℕ → ℝ := fun n => (((Finset.Icc 1 n).filter (· ∈ E)).card : ℝ)
  have hS_step : ∀ n : ℕ, 1 ≤ n → S n - S (n - 1) = if n ∈ E then 1 else 0 := by
    intro n hn
    have hun : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
    dsimp [S]; rw [hun, Finset.filter_insert]
    by_cases hne : n ∈ E
    · simp [hne, Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1)]
    · simp [hne]
  have hind : ∀ m : ℕ, 1 ≤ m →
      ∑ n ∈ Finset.Icc 1 m, (S n - S (n - 1)) * (n : ℝ)⁻¹ =
        S m / (m : ℝ) + ∑ n ∈ Finset.Icc 1 (m - 1), (S n / (n : ℝ)) / ((n : ℝ) + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [S]
    | succ k hk ih =>
      have hu1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by ext x; simp; omega
      have hu2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by ext x; simp; omega
      have hn1 : k + 1 ∉ Finset.Icc 1 k := by simp
      have hn2 : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
      rw [Nat.add_sub_cancel, hu1, Finset.sum_insert hn1, ih, Nat.add_sub_cancel,
        hu2, Finset.sum_insert hn2]
      have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hkr, hk1]; ring
  rw [Finset.sum_filter, show (∑ n ∈ Finset.Icc 1 X, if n ∈ E then (n : ℝ)⁻¹ else 0) =
      ∑ n ∈ Finset.Icc 1 X, (S n - S (n - 1)) * (n : ℝ)⁻¹ from
    Finset.sum_congr rfl fun n hn => by rw [hS_step n (Finset.mem_Icc.mp hn).1]; split_ifs <;> ring]
  exact hind X hX

lemma harmonic_lower_bound (X : ℕ) (hX : 1 ≤ X) :
    Real.log (X : ℝ) ≤ ∑ n ∈ Finset.Icc 1 (X - 1), ((n : ℝ) + 1)⁻¹ + 1 := by
  have hlog : Real.log (X : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (X - 1), (k : ℝ)⁻¹ := by
    induction X, hX using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hu : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by ext x; simp; omega
      rw [Nat.add_sub_cancel, hu, Finset.sum_insert (by simp; omega)]
      have hkr : (0 : ℝ) < k := by exact_mod_cast hk
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hstep : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ (k : ℝ)⁻¹ := by
        rw [← Real.log_div hk1.ne' hkr.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk1 hkr)
        have h2 : ((k : ℝ) + 1) / (k : ℝ) - 1 = (k : ℝ)⁻¹ := by field_simp [hkr.ne']; ring
        linarith
      push_cast; linarith
  have hle : ∑ k ∈ Finset.Icc 1 (X - 1), (k : ℝ)⁻¹ ≤ ∑ k ∈ Finset.Icc 1 X, (k : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
      fun _ _ _ => by positivity
  refine (hlog.trans hle).trans (le_of_eq ?_)
  have hu : Finset.Icc 1 X = insert 1 (Finset.Icc 2 X) := by ext x; simp; omega
  rw [hu, Finset.sum_insert (by simp), Nat.cast_one, inv_one, add_comm]
  congr 1
  refine Finset.sum_bij (fun k _ => k - 1)
    (fun k hk => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun a ha b hb h => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
    (fun n hn => ⟨n + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hn; omega), Nat.add_sub_cancel n 1⟩)
    (fun k hk => by have := (Finset.mem_Icc.mp hk).1; congr 1; exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm)

lemma harmonic_upper_bound (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 (X - 1), ((n : ℝ) + 1)⁻¹ ≤ Real.log (X : ℝ) := by
  induction X, hX using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hu : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by ext x; simp; omega
    rw [Nat.add_sub_cancel, hu, Finset.sum_insert (by simp; omega)]
    have h1 := inv_succ_le_log_div hk
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    push_cast at h1; rw [Real.log_div hk1.ne' hkr.ne'] at h1
    push_cast; linarith

lemma logMass_lower_of_ev_natMass {E : Set ℕ} {α : ℝ} (hα0 : 0 ≤ α)
    (hev : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n, N₀ ≤ n → α ≤ natMass n E) :
    ∀ δ > 0, ∃ X₀ : ℕ, ∀ X, X₀ ≤ X → α - δ ≤ logMass X E := by
  rcases hev with ⟨N₀, hN₀, hα⟩
  intro δ hδ
  let B : ℝ := α * ((N₀ : ℝ) + 1)
  refine ⟨max (N₀ + 2) (Nat.ceil (Real.exp (B / δ)) + 2), fun X hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hB_lt : B / δ < Real.log (X : ℝ) := by
    rw [← Real.log_exp (B / δ)]
    refine Real.log_lt_log (Real.exp_pos _) ?_
    have h1 := Nat.le_ceil (Real.exp (B / δ))
    have h2 : (Nat.ceil (Real.exp (B / δ)) : ℝ) + 2 ≤ X := by exact_mod_cast (le_trans (le_max_right _ _) hX)
    linarith
  have hB_le : B ≤ δ * Real.log (X : ℝ) := by
    linarith [mul_comm (Real.log (X : ℝ)) δ, (div_lt_iff₀ hδ).mp hB_lt]
  unfold logMass
  rw [abel_sum_Icc E X (by omega), le_inv_mul_iff₀ hlogX_pos]
  have hsub : Finset.Icc N₀ (X - 1) ⊆ Finset.Icc 1 (X - 1) := fun n hn =>
    Finset.mem_Icc.mpr ⟨hN₀.trans (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩
  have hsplit : ∑ n ∈ Finset.Icc 1 (X - 1), ((n : ℝ) + 1)⁻¹ =
      ∑ n ∈ Finset.Icc 1 (N₀ - 1), ((n : ℝ) + 1)⁻¹ + ∑ n ∈ Finset.Icc N₀ (X - 1), ((n : ℝ) + 1)⁻¹ := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 => by
      have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)]
    congr 1; ext n; simp; omega
  have hhead : ∑ n ∈ Finset.Icc 1 (N₀ - 1), ((n : ℝ) + 1)⁻¹ ≤ (N₀ : ℝ) := by
    calc _ ≤ ∑ _n ∈ Finset.Icc 1 (N₀ - 1), (1 : ℝ) := Finset.sum_le_sum fun n _ => inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      _ = ((Finset.Icc 1 (N₀ - 1)).card : ℝ) := by simp
      _ ≤ (N₀ : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (show N₀ - 1 + 1 - 1 ≤ N₀ by omega)
  have htail_lb : Real.log (X : ℝ) - ((N₀ : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc N₀ (X - 1), ((n : ℝ) + 1)⁻¹ := by
    linarith [harmonic_lower_bound X (by omega)]
  have hsum_ge : α * ∑ n ∈ Finset.Icc N₀ (X - 1), ((n : ℝ) + 1)⁻¹ ≤
      ∑ n ∈ Finset.Icc 1 (X - 1), natMass n E / ((n : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun n hn => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => div_nonneg (natMass_nonneg n E) (by positivity))
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hα n (Finset.mem_Icc.mp hn).1) (by positivity)
  have hnm := natMass_nonneg X E
  have hmul : α * (Real.log (X : ℝ) - ((N₀ : ℝ) + 1)) ≤ α * ∑ n ∈ Finset.Icc N₀ (X - 1), ((n : ℝ) + 1)⁻¹ :=
    mul_le_mul_of_nonneg_left htail_lb hα0
  have hBdef : α * (Real.log (X : ℝ) - ((N₀ : ℝ) + 1)) = α * Real.log (X : ℝ) - B := by dsimp [B]; ring
  nlinarith

lemma logMass_upper_of_ev_natMass {E : Set ℕ} {β : ℝ} (hβ0 : 0 ≤ β)
    (hev : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n, N₀ ≤ n → natMass n E ≤ β) :
    ∀ δ > 0, ∃ X₀ : ℕ, ∀ X, X₀ ≤ X → logMass X E ≤ β + δ := by
  rcases hev with ⟨N₀, hN₀, hβ⟩
  intro δ hδ
  let B : ℝ := 1 + (N₀ : ℝ)
  refine ⟨max (N₀ + 2) (Nat.ceil (Real.exp (B / δ)) + 2), fun X hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hB_le : B ≤ δ * Real.log (X : ℝ) := by
    have hlt : B / δ < Real.log (X : ℝ) := by
      rw [← Real.log_exp (B / δ)]
      refine Real.log_lt_log (Real.exp_pos _) ?_
      have h1 := Nat.le_ceil (Real.exp (B / δ))
      have h2 : (Nat.ceil (Real.exp (B / δ)) : ℝ) + 2 ≤ X := by exact_mod_cast (le_trans (le_max_right _ _) hX)
      linarith
    linarith [mul_comm (Real.log (X : ℝ)) δ, (div_lt_iff₀ hδ).mp hlt]
  unfold logMass
  rw [abel_sum_Icc E X (by omega), inv_mul_le_iff₀ hlogX_pos]
  have hsplit : ∑ n ∈ Finset.Icc 1 (X - 1), natMass n E / ((n : ℝ) + 1) =
      ∑ n ∈ Finset.Icc 1 (N₀ - 1), natMass n E / ((n : ℝ) + 1) +
      ∑ n ∈ Finset.Icc N₀ (X - 1), natMass n E / ((n : ℝ) + 1) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 => by
      have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)]
    congr 1; ext n; simp; omega
  have hhead : ∑ n ∈ Finset.Icc 1 (N₀ - 1), natMass n E / ((n : ℝ) + 1) ≤ (N₀ : ℝ) := by
    calc _ ≤ ∑ _n ∈ Finset.Icc 1 (N₀ - 1), (1 : ℝ) := Finset.sum_le_sum fun n _ =>
          (div_le_one (by positivity)).mpr (by linarith [natMass_le_one n E])
      _ ≤ (N₀ : ℝ) := by simp [Nat.card_Icc]
  have htail : ∑ n ∈ Finset.Icc N₀ (X - 1), natMass n E / ((n : ℝ) + 1) ≤ β * Real.log (X : ℝ) := by
    calc _ ≤ ∑ n ∈ Finset.Icc N₀ (X - 1), β * ((n : ℝ) + 1)⁻¹ := Finset.sum_le_sum fun n hn => by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (hβ n (Finset.mem_Icc.mp hn).1) (by positivity)
      _ = β * ∑ n ∈ Finset.Icc N₀ (X - 1), ((n : ℝ) + 1)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ β * ∑ n ∈ Finset.Icc 1 (X - 1), ((n : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_Icc.mpr
            ⟨hN₀.trans (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩) fun _ _ _ => by positivity) hβ0
      _ ≤ β * Real.log (X : ℝ) := mul_le_mul_of_nonneg_left (harmonic_upper_bound X (by omega)) hβ0
  have hnm := natMass_le_one X E
  dsimp [B] at hB_le
  nlinarith

theorem tendsto_logMass_of_tendsto_natMass {E : Set ℕ} {L : ℝ} (hL0 : 0 ≤ L)
    (ht : Tendsto (fun X => natMass X E) atTop (nhds L)) :
    Tendsto (fun X => logMass X E) atTop (nhds L) := by
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  rcases ht (ε / 3) (by linarith) with ⟨N, hN⟩
  have hlo := logMass_lower_of_ev_natMass (E := E) (α := max 0 (L - ε / 3)) (le_max_left _ _)
    ⟨max N 1, le_max_right _ _, fun n hn => max_le (natMass_nonneg n E) (by
      have := Real.dist_eq (natMass n E) L ▸ hN n (le_trans (le_max_left _ _) hn)
      linarith [(abs_lt.mp this).1])⟩ (ε / 3) (by linarith)
  have hhi := logMass_upper_of_ev_natMass (E := E) (β := L + ε / 3) (by linarith)
    ⟨max N 1, le_max_right _ _, fun n hn => by
      have := Real.dist_eq (natMass n E) L ▸ hN n (le_trans (le_max_left _ _) hn)
      linarith [(abs_lt.mp this).2]⟩ (ε / 3) (by linarith)
  rcases hlo with ⟨X₁, hX₁⟩
  rcases hhi with ⟨X₂, hX₂⟩
  refine ⟨max X₁ X₂, fun X hX => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := hX₁ X (le_trans (le_max_left _ _) hX)
  have h2 := hX₂ X (le_trans (le_max_right _ _) hX)
  have hmax : L - ε / 3 ≤ max 0 (L - ε / 3) := le_max_right _ _
  constructor <;> linarith

theorem tendsto_logMass_periodic {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) :
    Tendsto (fun X => logMass X E) atTop (nhds (periodicDensityOf M E)) :=
  tendsto_logMass_of_tendsto_natMass (periodicDensityOf_nonneg M E) (tendsto_natMass_periodic hM hE)

theorem tendsto_logMass_univ : Tendsto (fun X => logMass X Set.univ) atTop (nhds 1) := by
  have h := tendsto_logMass_periodic (M := 1) le_rfl (E := Set.univ) (fun _ _ _ => Iff.rfl)
  simpa [periodicDensityOf] using h

theorem liminf_natMass_le_of_tendsto_logMass {E : Set ℕ} {L : ℝ} (hL0 : 0 ≤ L)
    (ht : Tendsto (fun X => logMass X E) atTop (nhds L)) :
    liminf (fun X => natMass X E) atTop ≤ L := by
  by_contra hlt; push Not at hlt
  rcases exists_between hlt with ⟨α, hLα, hαli⟩
  have hcb : IsBoundedUnder (· ≥ ·) atTop (fun X => natMass X E) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun X => natMass_nonneg X E)⟩
  have hev : ∀ᶠ n in atTop, α < natMass n E := eventually_lt_of_lt_liminf hαli hcb
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  let δ : ℝ := (α - L) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  rcases logMass_lower_of_ev_natMass (E := E) (α := α) (by linarith)
    ⟨max N 1, le_max_right _ _, fun n hn => (hN n (le_trans (le_max_left _ _) hn)).le⟩ δ hδ with ⟨X₁, hX₁⟩
  rcases (Metric.tendsto_atTop.mp ht) δ hδ with ⟨X₂, hX₂⟩
  have h1 := hX₁ (max X₁ X₂) (le_max_left _ _)
  have h2 := (abs_lt.mp (Real.dist_eq _ _ ▸ hX₂ (max X₁ X₂) (le_max_right _ _))).2
  dsimp [δ] at h1 h2; linarith

/-! ### 5. Main Theorem for finite unions and single centers -/

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι} {t : ι → Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (sum_union_le_of_nonneg hf).trans (by linarith)


/-- When `tailHaar Q Q₀ a = 0` (`Q₀ ⊆ Q`), the delayed tail mass vanishes unconditionally. -/
theorem tail_logMass_zero {X : ℕ} {Q Q₀ : Finset ℕ} {a : ℕ → ℤ}
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hsub : Q₀ ⊆ Q) (hzero : tailHaar Q Q₀ a = 0) :
    logMass X (delayedHit (Q : Set ℕ) a \ fullCong Q₀ a) = 0 := by
  have hun : Q ∪ Q₀ = Q := Finset.union_eq_left.mpr hsub
  have hM : 1 ≤ Q.lcm id := lcm_id_pos hQ
  unfold tailHaar periodicDensityOf at hzero
  rw [hun, div_eq_zero_iff] at hzero
  have hcard0 : ((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a \ fullCong Q₀ a)).card = 0 := by
    rcases hzero with h | h
    · convert Nat.cast_eq_zero.mp h
    · exact absurd (Nat.cast_eq_zero.mp h) (by omega)
  have hper := isPeriodic_sdiff (isPeriodic_fullCong (a := a) fun q hq => Finset.dvd_lcm hq)
    (isPeriodic_fullCong (a := a) fun q hq => Finset.dvd_lcm (hsub hq))
  unfold logMass
  rw [mul_eq_zero]; right
  refine Finset.sum_eq_zero fun n hn => ?_
  have hn2 : n ∈ delayedHit (Q : Set ℕ) a \ fullCong Q₀ a :=
    (Finset.mem_filter.mp (by convert hn)).2
  rcases hn2 with ⟨⟨_, q, hq, _, hm⟩, hno⟩
  have hmem : n % Q.lcm id ∈ (Finset.range (Q.lcm id)).filter (fun m => m ∈ fullCong Q a \ fullCong Q₀ a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hM),
      (hper n (n % Q.lcm id) (Nat.mod_mod n _).symm).mp ⟨⟨q, hq, hm⟩, hno⟩⟩
  rw [Finset.card_eq_zero.mp hcard0] at hmem
  exact absurd hmem (Finset.notMem_empty _)

/-- A profinite integer `h ∈ Ẑ`, given by a coherent family of integer representatives
modulo every positive modulus `m ≥ 1`. -/
structure ProfiniteInt where
  rep : ℕ → ℤ
  compat : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ∣ n → rep n ≡ rep m [ZMOD (m : ℤ)]

/-- Exceptional primes of a modulus `q` with residue `a` relative to `h ∈ Ẑ`:
`{p prime : p ∣ q ∧ a ≢ h (mod p^{v_p(q)})}`. -/
def exceptionalPrimes (h : ProfiniteInt) (q : ℕ) (a : ℤ) : Finset ℕ :=
  q.primeFactors.filter fun p =>
    ¬ (a ≡ h.rep (p ^ q.factorization p) [ZMOD ((p ^ q.factorization p : ℕ) : ℤ)])

/-- Hypothesis of `25/9sdnbe`: every `q ∈ Q` disagrees with `h ∈ Ẑ` on at most `k` primes. -/
def HasAtMostKExceptions (Q : Set ℕ) (a : ℕ → ℤ) (h : ProfiniteInt) (k : ℕ) : Prop :=
  ∀ q ∈ Q, (exceptionalPrimes h q (a q)).card ≤ k

/-- Local `p`-adic lift of a pairwise-compatible system `(Q, a)`. -/
private noncomputable def compatPrimeRep (Q : Set ℕ) (a : ℕ → ℤ) (p : ℕ) : ℕ → ℤ
  | 0 => 0
  | e + 1 =>
    if h : ∃ q ∈ Q, p ^ (e + 1) ∣ q then a (Classical.choose h)
    else compatPrimeRep Q a p e

private lemma compatPrimeRep_eq {Q : Set ℕ} {a : ℕ → ℤ}
    (hcompat : IsCompatible Q a) {p e q : ℕ} (hq : q ∈ Q) (hdvd : p ^ e ∣ q) :
    compatPrimeRep Q a p e ≡ a q [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  cases e with
  | zero => simp [Int.modEq_one]
  | succ e =>
    have hex : ∃ q' ∈ Q, p ^ (e + 1) ∣ q' := ⟨q, hq, hdvd⟩
    simp only [compatPrimeRep, dite_eq_left_of_eq_true (eq_true hex)]
    have hspec := Classical.choose_spec hex
    exact (hcompat _ hspec.1 _ hq).of_dvd (Int.ofNat_dvd.mpr (Nat.dvd_gcd hspec.2 hdvd))

private lemma compatPrimeRep_step {Q : Set ℕ} {a : ℕ → ℤ}
    (hcompat : IsCompatible Q a) (p e : ℕ) :
    compatPrimeRep Q a p (e + 1) ≡ compatPrimeRep Q a p e [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  by_cases hex : ∃ q ∈ Q, p ^ (e + 1) ∣ q
  · rcases hex with ⟨q, hq, hdvd⟩
    have h1 := compatPrimeRep_eq hcompat hq hdvd
    have h2 := compatPrimeRep_eq hcompat hq ((pow_dvd_pow p (Nat.le_succ e)).trans hdvd)
    exact (h1.of_dvd (Int.ofNat_dvd.mpr (pow_dvd_pow p (Nat.le_succ e)))).trans h2.symm
  · simp [compatPrimeRep, dite_eq_right_of_eq_false (eq_false hex)]

private lemma compatPrimeRep_le {Q : Set ℕ} {a : ℕ → ℤ}
    (hcompat : IsCompatible Q a) (p : ℕ) {e₁ e₂ : ℕ} (hle : e₁ ≤ e₂) :
    compatPrimeRep Q a p e₂ ≡ compatPrimeRep Q a p e₁ [ZMOD ((p ^ e₁ : ℕ) : ℤ)] := by
  induction e₂, hle using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    exact ((compatPrimeRep_step hcompat p m).of_dvd
      (Int.ofNat_dvd.mpr (pow_dvd_pow p hm))).trans ih

/-- Equivalence of `k = 0` with `25/4g4rzh`'s pairwise compatibility: every pairwise-compatible
system of positive moduli admits a common profinite center `h ∈ Ẑ` with zero exceptions. -/
theorem compatible_exists_profiniteCenter {Q : Set ℕ} {a : ℕ → ℤ}
    (hcompat : IsCompatible Q a) :
    ∃ h : ProfiniteInt, HasAtMostKExceptions Q a h 0 := by
  have hcrt : ∀ m : ℕ, 1 ≤ m → ∃ r : ℤ,
      ∀ p ∈ m.primeFactors, r ≡ compatPrimeRep Q a p (m.factorization p)
        [ZMOD ((p ^ m.factorization p : ℕ) : ℤ)] := by
    intro m _
    let S := m.primeFactors.image (fun p => p ^ m.factorization p)
    let f : ℕ → ℤ := fun q => compatPrimeRep Q a q.minFac (q.factorization q.minFac)
    have hS1 : ∀ q ∈ S, 1 ≤ q := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    have hf : ∀ p ∈ m.primeFactors,
        f (p ^ m.factorization p) = compatPrimeRep Q a p (m.factorization p) := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have he : m.factorization p ≠ 0 := by
        rw [Nat.mem_primeFactors] at hp; exact (hpr.factorization_pos_of_dvd hp.2.2 hp.2.1).ne'
      have hmf : (p ^ m.factorization p).minFac = p := by
        have h1 : p ∣ p ^ m.factorization p := dvd_pow_self p he
        have h2 : (p ^ m.factorization p).minFac ∣ p ^ m.factorization p := Nat.minFac_dvd _
        have h3 := Nat.Prime.dvd_of_dvd_pow (Nat.minFac_prime (Nat.one_lt_pow he hpr.one_lt).ne') h2
        exact (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime (Nat.one_lt_pow he hpr.one_lt).ne') hpr).mp h3
      simp only [f, hmf, Nat.factorization_pow, smul_apply,
        smul_eq_mul, hpr.factorization_self, mul_one]
    have hcompS : ∀ q₁ ∈ S, ∀ q₂ ∈ S, f q₁ ≡ f q₂ [ZMOD (Nat.gcd q₁ q₂ : ℤ)] := by
      intro q₁ h₁ q₂ h₂
      rcases Finset.mem_image.mp h₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨p₂, hp₂, rfl⟩
      by_cases hp : p₁ = p₂
      · subst hp; rfl
      · have hcop : Nat.Coprime (p₁ ^ m.factorization p₁) (p₂ ^ m.factorization p₂) :=
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp₁)
            (Nat.prime_of_mem_primeFactors hp₂)).mpr hp).pow _ _
        rw [hcop]; simp [Int.modEq_one]
    obtain ⟨c, _, hc⟩ := exists_neg_crt S hS1 f hcompS
    refine ⟨-(c : ℤ), fun p hp => ?_⟩
    rw [← hf p hp]
    exact hc _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  let rep : ℕ → ℤ := fun m => if hm : 1 ≤ m then Classical.choose (hcrt m hm) else 0
  have hrep : ∀ {m p : ℕ}, 1 ≤ m → p ∈ m.primeFactors →
      rep m ≡ compatPrimeRep Q a p (m.factorization p) [ZMOD ((p ^ m.factorization p : ℕ) : ℤ)] := by
    intro m p hm hp
    simp only [rep, dite_eq_left_of_eq_true (eq_true hm)]
    exact Classical.choose_spec (hcrt m hm) p hp
  have hcompat_int : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ∣ n → rep n ≡ rep m [ZMOD (m : ℤ)] := by
    intro m n hm hn hmn
    have hn0 : n ≠ 0 := by omega
    rw [Int.modEq_iff_dvd]
    by_cases hne : (rep m - rep n).natAbs = 0
    · rw [Int.natAbs_eq_zero.mp hne]; exact dvd_zero _
    have hnat : m ∣ (rep m - rep n).natAbs := by
      rw [← Nat.factorization_le_iff_dvd (by omega) hne]
      intro p
      by_cases hp : p ∈ m.primeFactors
      · have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hmn, hn0⟩
        have hle : m.factorization p ≤ n.factorization p :=
          (Nat.factorization_le_iff_dvd (by omega) hn0).mpr hmn p
        have h1 := (hrep hn hpn).of_dvd (Int.ofNat_dvd.mpr (pow_dvd_pow p hle))
        have h2 := compatPrimeRep_le hcompat p hle
        have h3 := hrep hm hp
        have hd : ((p ^ m.factorization p : ℕ) : ℤ) ∣ rep m - rep n :=
          Int.modEq_iff_dvd.mp ((h1.trans h2).trans h3.symm)
        have hd_nat : p ^ m.factorization p ∣ (rep m - rep n).natAbs := Int.ofNat_dvd_left.mp hd
        exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hne).mp hd_nat
      · rw [Nat.mem_primeFactors] at hp
        by_cases hpr : Nat.Prime p
        · have : ¬ p ∣ m := fun hd => hp ⟨hpr, hd, by omega⟩
          rw [Nat.factorization_eq_zero_of_not_dvd this]; exact Nat.zero_le _
        · rw [Nat.factorization_eq_zero_of_not_prime m hpr]; exact Nat.zero_le _
    exact Int.ofNat_dvd_left.mpr hnat
  refine ⟨⟨rep, hcompat_int⟩, fun q hq => ?_⟩
  have hem : exceptionalPrimes ⟨rep, hcompat_int⟩ q (a q) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpf, hne⟩
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hq_ne := (Nat.mem_primeFactors.mp hpf).2.2
    have hq1 : 1 ≤ q := by omega
    have hdvd : p ^ q.factorization p ∣ q := Nat.ordProj_dvd q p
    have hpe1 : 1 ≤ p ^ q.factorization p := Nat.one_le_pow _ _ hpr.pos
    have h1 := compatPrimeRep_eq hcompat hq hdvd
    have h2 : rep (p ^ q.factorization p) ≡ compatPrimeRep Q a p (q.factorization p)
        [ZMOD ((p ^ q.factorization p : ℕ) : ℤ)] := by
      have he_pos : 0 < q.factorization p := hpr.factorization_pos_of_dvd hq_ne (Nat.dvd_of_mem_primeFactors hpf)
      have hp_mem : p ∈ (p ^ q.factorization p).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpr, dvd_pow_self p he_pos.ne', by omega⟩
      have hfac := hrep hpe1 hp_mem
      rwa [Nat.factorization_pow, smul_apply, smul_eq_mul, hpr.factorization_self, mul_one] at hfac
    exact hne (h1.symm.trans h2.symm)
  simp [hem]

/-- Conversely, `HasAtMostKExceptions Q a h 0` implies pairwise compatibility `IsCompatible Q a`. -/
theorem isCompatible_of_zero_exceptions {Q : Set ℕ} {a : ℕ → ℤ} {h : ProfiniteInt}
    (hQ : ∀ q ∈ Q, 1 ≤ q) (h0 : HasAtMostKExceptions Q a h 0) :
    IsCompatible Q a := by
  intro q hq r hr
  have hg1 : 1 ≤ Nat.gcd q r := Nat.gcd_pos_of_pos_left r (hQ q hq)
  rw [Int.modEq_iff_dvd]
  by_cases hz : (a r - a q).natAbs = 0
  · rw [Int.natAbs_eq_zero.mp hz]; exact dvd_zero _
  refine Int.ofNat_dvd_left.mpr ((Nat.factorization_le_iff_dvd (by omega) hz).mp fun p => ?_)
  by_cases hp : p ∈ (Nat.gcd q r).primeFactors
  · have hpr := Nat.prime_of_mem_primeFactors hp
    have hpg := Nat.dvd_of_mem_primeFactors hp
    have hpq : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hpg.trans (Nat.gcd_dvd_left q r), by have := hQ q hq; omega⟩
    have hpr_m : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hpg.trans (Nat.gcd_dvd_right q r), by have := hQ r hr; omega⟩
    have hnoq : a q ≡ h.rep (p ^ q.factorization p) [ZMOD ((p ^ q.factorization p : ℕ) : ℤ)] := by
      by_contra hn
      have := h0 q hq
      have hmem : p ∈ exceptionalPrimes h q (a q) := Finset.mem_filter.mpr ⟨hpq, hn⟩
      exact absurd (Finset.card_pos.mpr ⟨p, hmem⟩) (by omega)
    have hnor : a r ≡ h.rep (p ^ r.factorization p) [ZMOD ((p ^ r.factorization p : ℕ) : ℤ)] := by
      by_contra hn
      have := h0 r hr
      have hmem : p ∈ exceptionalPrimes h r (a r) := Finset.mem_filter.mpr ⟨hpr_m, hn⟩
      exact absurd (Finset.card_pos.mpr ⟨p, hmem⟩) (by omega)
    set e := (Nat.gcd q r).factorization p
    have he1 : 1 ≤ p ^ e := Nat.one_le_pow _ _ hpr.pos
    have heq : p ^ e ∣ p ^ q.factorization p := pow_dvd_pow p ((Nat.factorization_le_iff_dvd (by omega) (by have := hQ q hq; omega)).mpr (Nat.gcd_dvd_left q r) p)
    have her : p ^ e ∣ p ^ r.factorization p := pow_dvd_pow p ((Nat.factorization_le_iff_dvd (by omega) (by have := hQ r hr; omega)).mpr (Nat.gcd_dvd_right q r) p)
    have h1 := (hnoq.of_dvd (Int.ofNat_dvd.mpr heq)).trans (h.compat _ _ he1 (Nat.one_le_pow _ _ hpr.pos) heq)
    have h2 := (hnor.of_dvd (Int.ofNat_dvd.mpr her)).trans (h.compat _ _ he1 (Nat.one_le_pow _ _ hpr.pos) her)
    exact (hpr.pow_dvd_iff_le_factorization hz).mp (Int.ofNat_dvd_left.mp (Int.modEq_iff_dvd.mp (h1.trans h2.symm)))
  · by_cases hpr : Nat.Prime p
    · rw [Nat.mem_primeFactors] at hp
      rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hp ⟨hpr, hd, by omega⟩)]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hpr]; exact Nat.zero_le _

/-- Generic assembly: if every system `(Qs i, as i)` satisfies the vanishing-tail property
`∀ δ > 0, ∃ Y₀, ∀ Y ≥ Y₀, ∃ X₀, ∀ X ≥ X₀, logMass X (delayedHit (truncQ X) \ fullCong (truncQ Y)) ≤ δ`,
then the finite union `⋃_i B_i` has logarithmic density `μ(⋃_i U_i)`. -/
theorem union_log_density_of_vanishing_tails {M : ℕ} (Qs : Fin M → Set ℕ) (as : Fin M → ℕ → ℤ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q)
    (htail : ∀ i : Fin M, ∀ δ : ℝ, 0 < δ → ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      logMass X (delayedHit ((truncQ (Qs i) X : Finset ℕ) : Set ℕ) (as i) \ fullCong (truncQ (Qs i) Y) (as i)) ≤ δ) :
    Tendsto (fun X => logMass X (unionDelayedHit Qs as)) atTop (nhds (unionHaarMeasure Qs as)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (3 * ((M : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  rcases (Metric.tendsto_atTop.mp (tendsto_unionPrefixHaar M Qs as)) (ε / 3) (by linarith) with ⟨Nu, hNu⟩
  choose Yi hYi using fun i => htail i δ hδ
  set Y : ℕ := max (max 2 Nu) (Finset.univ.sup Yi)
  have hY2 : 2 ≤ Y := le_trans (le_max_left _ _) (le_max_left _ _)
  choose Xi hXi using fun i => hYi i Y (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _))
  let Q₀s : Fin M → Finset ℕ := fun i => truncQ (Qs i) Y
  have hM0 : 1 ≤ ((Finset.univ : Finset (Fin M)).biUnion Q₀s).lcm id :=
    lcm_id_pos fun q hq => by
      rcases Finset.mem_biUnion.mp hq with ⟨i, _, hqi⟩
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hqi).1).1
  have hper0 := isPeriodic_unionFullCong (Qs := Q₀s) (as := as) fun i q hq =>
    Finset.dvd_lcm (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩)
  rcases (Metric.tendsto_atTop.mp (tendsto_logMass_periodic hM0 hper0)) (ε / 3) (by linarith) with ⟨Xp, hXp⟩
  let X₁ : ℕ := max (max Y Xp) (max (Finset.univ.sup Xi) (Nat.ceil (Real.exp (3 * (Y : ℝ) / ε)) + 2))
  refine ⟨X₁, fun X hX => ?_⟩
  have hYX : Y ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hX2 : 2 ≤ X := hY2.trans hYX
  have hXp_le : Xp ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hY_err : (Y : ℝ) / Real.log (X : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hlogX_pos]
    have h1 : 3 * (Y : ℝ) / ε < Real.log (X : ℝ) := by
      rw [← Real.log_exp (3 * (Y : ℝ) / ε)]
      refine Real.log_lt_log (Real.exp_pos _) ?_
      have hc1 := Nat.le_ceil (Real.exp (3 * (Y : ℝ) / ε))
      have hc2 : (Nat.ceil (Real.exp (3 * (Y : ℝ) / ε)) : ℝ) + 2 ≤ X := by
        exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
      linarith
    have := (div_lt_iff₀ hε).mp h1; linarith
  have hpref_close := abs_lt.mp (Real.dist_eq _ _ ▸ hXp X hXp_le)
  have hu_le : unionPrefixHaar Q₀s as ≤ unionHaarMeasure Qs as :=
    le_ciSup (f := fun N => unionPrefixHaar (fun i => truncQ (Qs i) N) as)
      ⟨1, by rintro _ ⟨N, rfl⟩; exact unionPrefixHaar_le_one _ _⟩ Y
  have hu_ge : unionHaarMeasure Qs as - ε / 3 < unionPrefixHaar Q₀s as := by
    have := abs_lt.mp (Real.dist_eq _ _ ▸ hNu Y (le_trans (le_max_right _ _) (le_max_left _ _)))
    linarith
  have hlb : logMass X (unionFullCong Q₀s as) - (Y : ℝ) / Real.log (X : ℝ) ≤
      logMass X (unionDelayedHit Qs as) := by
    unfold logMass
    rw [div_eq_mul_inv, mul_comm (Y : ℝ), ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlogX_pos.le)
    have hsub : (Finset.Icc 1 X).filter (fun n => n ∈ unionFullCong Q₀s as) ⊆
        (Finset.Icc 1 X).filter (fun n => n ∈ unionDelayedHit Qs as) ∪ Finset.Icc 1 Y := by
      intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnI, ⟨i, q, hq, hm⟩⟩
      by_cases hle : n ≤ Y
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1, hle⟩)
      · rcases Finset.mem_filter.mp hq with ⟨hqI, hqQ⟩
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, ⟨i, (Finset.mem_Icc.mp hnI).1,
          q, hqQ, by have := (Finset.mem_Icc.mp hqI).2; omega, hm⟩⟩)
    have hYsum : ∑ n ∈ Finset.Icc 1 Y, (n : ℝ)⁻¹ ≤ (Y : ℝ) := by
      calc _ ≤ ∑ _n ∈ Finset.Icc 1 Y, (1 : ℝ) := Finset.sum_le_sum fun n hn =>
            inv_le_one_of_one_le₀ (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
        _ = (Y : ℝ) := by simp
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun n : ℕ => (n : ℝ)⁻¹) fun _ _ _ => by positivity).trans
      (sum_union_le_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) fun _ => by positivity)
    linarith
  have hub : logMass X (unionDelayedHit Qs as) ≤ logMass X (unionFullCong Q₀s as) + ε / 3 := by
    have hcov : logMass X (unionDelayedHit Qs as) ≤
        logMass X (unionFullCong Q₀s as) +
          ∑ i : Fin M, logMass X (delayedHit ((truncQ (Qs i) X : Finset ℕ) : Set ℕ) (as i) \ fullCong (Q₀s i) (as i)) := by
      unfold logMass
      rw [← Finset.mul_sum, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlogX_pos.le)
      have hsub : (Finset.Icc 1 X).filter (fun n => n ∈ unionDelayedHit Qs as) ⊆
          (Finset.Icc 1 X).filter (fun n => n ∈ unionFullCong Q₀s as) ∪
          Finset.univ.biUnion (fun i : Fin M => (Finset.Icc 1 X).filter (fun n =>
            n ∈ delayedHit ((truncQ (Qs i) X : Finset ℕ) : Set ℕ) (as i) \ fullCong (Q₀s i) (as i))) := by
        intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnI, ⟨i, hn1, q, hqQ, hqn, hm⟩⟩
        by_cases h0 : n ∈ unionFullCong Q₀s as
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, h0⟩)
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨hnI, ⟨hn1, q, ?_, hqn, hm⟩, fun hi0 => h0 ⟨i, hi0⟩⟩⟩)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hQ i q hqQ, hqn.trans (Finset.mem_Icc.mp hnI).2⟩, hqQ⟩)
      have hst : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ∈ unionDelayedHit Qs as), (n : ℝ)⁻¹ ≤
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ∈ unionFullCong Q₀s as), (n : ℝ)⁻¹ +
          ∑ i : Fin M, ∑ n ∈ (Finset.Icc 1 X).filter (fun n =>
            n ∈ delayedHit ((truncQ (Qs i) X : Finset ℕ) : Set ℕ) (as i) \ fullCong (Q₀s i) (as i)), (n : ℝ)⁻¹ :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun n : ℕ => (n : ℝ)⁻¹) fun _ _ _ => by positivity).trans
          ((sum_union_le_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) fun _ => by positivity).trans
            (add_le_add_right (sum_biUnion_le_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) fun _ => by positivity) _))
      convert hst
    refine hcov.trans (add_le_add_right ?_ _)
    calc ∑ i : Fin M, logMass X (delayedHit ((truncQ (Qs i) X : Finset ℕ) : Set ℕ) (as i) \ fullCong (Q₀s i) (as i))
        ≤ ∑ _i : Fin M, δ := Finset.sum_le_sum fun i _ =>
          hXi i X (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)))
      _ = (M : ℝ) * (ε / (3 * ((M : ℝ) + 1))) := by simp [δ]
      _ ≤ ε / 3 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [Nat.cast_nonneg (α := ℝ) M]
  rw [Real.dist_eq, abs_lt]
  have hup : periodicDensityOf (((Finset.univ : Finset (Fin M)).biUnion Q₀s).lcm id) (unionFullCong Q₀s as) = unionPrefixHaar Q₀s as := rfl
  rw [hup] at hpref_close
  constructor <;> linarith

theorem union_survivor_of_log_density {M : ℕ} (Qs : Fin M → Set ℕ) (as : Fin M → ℕ → ℤ)
    (ht : Tendsto (fun X => logMass X (unionDelayedHit Qs as)) atTop (nhds (unionHaarMeasure Qs as))) :
    Tendsto (fun X => logMass X (unionDelayedHit Qs as)ᶜ) atTop (nhds (1 - unionHaarMeasure Qs as)) := by
  have heq : ∀ X : ℕ, logMass X (unionDelayedHit Qs as)ᶜ =
      logMass X Set.univ - logMass X (unionDelayedHit Qs as) := fun X => by
    unfold logMass; rw [← mul_sub]; congr 1
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
      (fun n => n ∈ unionDelayedHit Qs as) (fun n => (n : ℝ)⁻¹)
    simp only [Set.mem_univ, Finset.filter_true, Set.mem_compl_iff] at *
    linarith
  simp_rw [heq]; exact tendsto_logMass_univ.sub ht

theorem union_lower_nat_of_log_density {M : ℕ} (Qs : Fin M → Set ℕ) (as : Fin M → ℕ → ℤ)
    (ht : Tendsto (fun X => logMass X (unionDelayedHit Qs as)) atTop (nhds (unionHaarMeasure Qs as))) :
    liminf (fun X => natMass X (unionDelayedHit Qs as)) atTop = unionHaarMeasure Qs as := by
  have hμ0 : 0 ≤ unionHaarMeasure Qs as :=
    (periodicDensityOf_nonneg _ _).trans (le_ciSup (f := fun N => unionPrefixHaar (fun i => truncQ (Qs i) N) as)
      ⟨1, by rintro _ ⟨N, rfl⟩; exact unionPrefixHaar_le_one _ _⟩ 0)
  refine le_antisymm (liminf_natMass_le_of_tendsto_logMass hμ0 ht) (ciSup_le fun Y => ?_)
  let Q₀s : Fin M → Finset ℕ := fun i => truncQ (Qs i) Y
  have hM0 : 1 ≤ ((Finset.univ : Finset (Fin M)).biUnion Q₀s).lcm id :=
    lcm_id_pos fun q hq => by
      rcases Finset.mem_biUnion.mp hq with ⟨i, _, hqi⟩
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hqi).1).1
  have hper0 := isPeriodic_unionFullCong (Qs := Q₀s) (as := as) fun i q hq =>
    Finset.dvd_lcm (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩)
  have hbound : ∀ X : ℕ, natMass X (unionFullCong Q₀s as) - (Y : ℝ) / (X : ℝ) ≤
      natMass X (unionDelayedHit Qs as) := fun X => by
    by_cases hX : X = 0
    · simp [hX, natMass]
    have hXr : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX
    unfold natMass; rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ hXr.le
    have hsub : (Finset.Icc 1 X).filter (fun n => n ∈ unionFullCong Q₀s as) ⊆
        (Finset.Icc 1 X).filter (fun n => n ∈ unionDelayedHit Qs as) ∪ Finset.Icc 1 Y := by
      intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnI, ⟨i, q, hq, hm⟩⟩
      by_cases hle : n ≤ Y
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1, hle⟩)
      · rcases Finset.mem_filter.mp hq with ⟨hqI, hqQ⟩
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, ⟨i, (Finset.mem_Icc.mp hnI).1,
          q, hqQ, by have := (Finset.mem_Icc.mp hqI).2; omega, hm⟩⟩)
    have h1 : ((Finset.Icc 1 X).filter (fun n => n ∈ unionFullCong Q₀s as)).card ≤
        ((Finset.Icc 1 X).filter (fun n => n ∈ unionDelayedHit Qs as)).card + Y :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp))
    have h1r : (((Finset.Icc 1 X).filter (fun n => n ∈ unionFullCong Q₀s as)).card : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => n ∈ unionDelayedHit Qs as)).card : ℝ) + Y := by exact_mod_cast h1
    linarith
  have ht_sub : Tendsto (fun X : ℕ => natMass X (unionFullCong Q₀s as) - (Y : ℝ) / (X : ℝ))
      atTop (nhds (unionPrefixHaar Q₀s as)) := by
    simpa [unionPrefixHaar] using (tendsto_natMass_periodic hM0 hper0).sub
      (tendsto_const_div_atTop_nhds_zero_nat (Y : ℝ))
  rw [← ht_sub.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall hbound)
    (⟨-(Y : ℝ), eventually_map.mpr (Eventually.of_forall fun X => by
      have : (Y : ℝ) / (X : ℝ) ≤ Y := by
        by_cases hX : X = 0
        · simp [hX]
        · exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ X))
      linarith [natMass_nonneg X (unionFullCong Q₀s as)])⟩)
    (isCoboundedUnder_ge_of_le atTop (x := (1 : ℝ)) fun X => natMass_le_one X _)

lemma single_eq_union_delayed (Q : Set ℕ) (a : ℕ → ℤ) :
    delayedHit Q a = unionDelayedHit (fun _ : Fin 1 => Q) (fun _ : Fin 1 => a) := by
  ext n; simp [unionDelayedHit]

lemma single_eq_union_haar (Q : Set ℕ) (a : ℕ → ℤ) :
    haarMeasure Q a = unionHaarMeasure (fun _ : Fin 1 => Q) (fun _ : Fin 1 => a) := by
  unfold haarMeasure unionHaarMeasure; congr 1; funext N
  unfold prefixHaar unionPrefixHaar
  have hb : (Finset.univ : Finset (Fin 1)).biUnion (fun _ => truncQ Q N) = truncQ Q N := by ext q; simp
  have hu : unionFullCong (fun _ : Fin 1 => truncQ Q N) (fun _ : Fin 1 => a) = fullCong (truncQ Q N) a := by
    ext n; simp [unionFullCong]
  rw [hb, hu]

end Erdos25SdnbeDensity
