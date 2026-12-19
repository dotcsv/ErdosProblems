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

public import Erdos25Kdyj4.Assembly

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 1 Main Theorems, Higher-Power Truncation, and Corollaries (`25/9kdyj4`)

Assembles the unconditional main theorems of DotCSV's partial-result note `25/9kdyj4`
(*Logarithmic density for congruences with memory of previous prime factors*,
18 December 2026) on Erdős problem #25:

1. Periodic density and profinite Haar measure prefix convergence, plus Abel summation
   from natural density to logarithmic density and `liminf natMass ≤ logMass`.
2. Section 2 higher-power truncation with a common summable majorant `M`, reducing a
   general system `(Q, a)` with truncation-varying rules `ρ_X` to a `(Y, F)`-reduced
   system controlled by `uniform_reduced_tail_bound`.
3. Truncation-varying main theorems (`varying_rule_log_density`,
   `varying_rule_survivor_log_density`, `varying_rule_lower_nat_density`), fixed-rule
   main theorems (`main_log_density`, `main_survivor_log_density`,
   `main_lower_nat_density`), and strict-delay (`q < n`) counterparts
   (`strictDelayed_log_density`, `strictDelayed_survivor_log_density`,
   `strictDelayed_lower_nat_density`).
4. Section 1 corollaries for finite-control + last-`k` prime-power machines
   (`finite_control_hasBoundedContinuations`) and uniformly bounded palettes
   (`uniform_palette_bound_implies_cond1`).
-/

@[expose] public section

open scoped BigOperators Classical
open Filter Topology

namespace Erdos25Kdyj4

/-! ### 1. Periodic density and prefix Haar-measure helpers -/

lemma periodicDensityOf_nonneg (M : ℕ) (E : Set ℕ) : 0 ≤ periodicDensityOf M E := by
  unfold periodicDensityOf; positivity

lemma periodicDensityOf_le_one (M : ℕ) (E : Set ℕ) : periodicDensityOf M E ≤ 1 := by
  unfold periodicDensityOf
  by_cases hM : M = 0
  · simp [hM]
  · refine (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hM)).mpr ?_
    exact_mod_cast (Finset.card_filter_le (Finset.range M) _).trans (by simp)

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

lemma periodicDensityOf_subset_biUnion {ι : Type*} {M : ℕ} (hM : 1 ≤ M) (s : Finset ι)
    {E : Set ℕ} {F : ι → Set ℕ} (hsub : ∀ n, n ∈ E → ∃ i ∈ s, n ∈ F i) :
    periodicDensityOf M E ≤ ∑ i ∈ s, periodicDensityOf M (F i) := by
  unfold periodicDensityOf
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have _ := hM
  have hfsub : (Finset.range M).filter (fun n => n ∈ E) ⊆
      s.biUnion (fun i => (Finset.range M).filter (fun n => n ∈ F i)) := fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨hnr, hnE⟩
    rcases hsub n hnE with ⟨i, hi, hnF⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hnr, hnF⟩⟩
  have hcard : ((Finset.range M).filter (fun n => n ∈ E)).card ≤
      ∑ i ∈ s, ((Finset.range M).filter (fun n => n ∈ F i)).card :=
    (Finset.card_le_card hfsub).trans Finset.card_biUnion_le
  exact_mod_cast hcard

lemma isPeriodic_modEq (m : ℕ) (r : ℤ) : IsPeriodic m {n : ℕ | (n : ℤ) ≡ r [ZMOD (m : ℤ)]} := by
  intro x y hxy
  have hz : (x : ℤ) ≡ (y : ℤ) [ZMOD (m : ℤ)] := by exact_mod_cast (hxy : x ≡ y [MOD m])
  exact ⟨fun hx => hz.symm.trans hx, fun hy => hz.trans hy⟩

lemma periodicDensityOf_modEq_of_dvd {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) (hdvd : m ∣ M) (r : ℤ) :
    periodicDensityOf M {n : ℕ | (n : ℤ) ≡ r [ZMOD (m : ℤ)]} = (m : ℝ)⁻¹ := by
  rcases hdvd with ⟨d, rfl⟩
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hM; omega
  rw [mul_comm, periodicDensityOf_mul_eq hm hd1 (isPeriodic_modEq m r)]
  unfold periodicDensityOf
  set r₀ : ℕ := (r % (m : ℤ)).toNat
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hr₀_lt : r₀ < m := by
    have := Int.emod_lt_of_pos r hmz
    omega
  have hr₀_nn : 0 ≤ r % (m : ℤ) := Int.emod_nonneg r hmz.ne'
  have hfilt : (Finset.range m).filter (fun n => n ∈ {n : ℕ | (n : ℤ) ≡ r [ZMOD (m : ℤ)]}) = {r₀} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.mem_singleton]
    constructor
    · rintro ⟨hnm, hmod⟩
      rw [Int.ModEq, Int.emod_eq_of_lt (Nat.cast_nonneg n) (by exact_mod_cast hnm)] at hmod
      dsimp [r₀]; rw [← hmod]; omega
    · rintro rfl
      refine ⟨hr₀_lt, ?_⟩
      rw [Int.ModEq, show (r₀ : ℤ) = r % (m : ℤ) by dsimp [r₀]; omega, Int.emod_emod]
  have hc : ((Finset.range m).filter (fun n => n ∈ {n : ℕ | (n : ℤ) ≡ r [ZMOD (m : ℤ)]})).card = 1 := by
    rw [hfilt, Finset.card_singleton]
  rw [← one_div]; congr 1
  have hcr : (((Finset.range m).filter (fun n => n ∈ {n : ℕ | (n : ℤ) ≡ r [ZMOD (m : ℤ)]})).card : ℝ) = 1 := by
    exact_mod_cast hc
  convert hcr

lemma prefixHaar_nonneg (Q : Finset ℕ) (a : ℕ → ℤ) : 0 ≤ prefixHaar Q a :=
  periodicDensityOf_nonneg _ _

lemma prefixHaar_le_one (Q : Finset ℕ) (a : ℕ → ℤ) : prefixHaar Q a ≤ 1 :=
  periodicDensityOf_le_one _ _

lemma prefixHaar_mono {Q₁ Q₂ : Finset ℕ} {a : ℕ → ℤ}
    (hQ₂ : ∀ q ∈ Q₂, 1 ≤ q) (hsub : Q₁ ⊆ Q₂) :
    prefixHaar Q₁ a ≤ prefixHaar Q₂ a :=
  periodicDensityOf_mono
    (lcm_id_pos fun q hq => hQ₂ q (hsub hq))
    (lcm_id_pos hQ₂)
    (isPeriodic_fullCong fun _ hq => Finset.dvd_lcm hq)
    (isPeriodic_fullCong fun _ hq => Finset.dvd_lcm hq)
    fun _ ⟨q, hq, hm⟩ => ⟨q, hsub hq, hm⟩

lemma prefixHaar_mono_N {Q : Set ℕ} {a : ℕ → ℤ} :
    Monotone (fun N => prefixHaar (truncQ Q N) a) := fun _ _ hN =>
  prefixHaar_mono
    (fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1)
    fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqI, hqQ⟩
      rcases Finset.mem_Icc.mp hqI with ⟨hq1, hqN⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqN.trans hN⟩, hqQ⟩

/-- The finite-prefix periodic densities `prefixHaar (truncQ Q N) a` converge to `haarMeasure Q a`. -/
theorem tendsto_prefixHaar (Q : Set ℕ) (a : ℕ → ℤ) :
    Tendsto (fun N => prefixHaar (truncQ Q N) a) atTop (nhds (haarMeasure Q a)) :=
  tendsto_atTop_ciSup prefixHaar_mono_N ⟨1, by rintro _ ⟨N, rfl⟩; exact prefixHaar_le_one _ _⟩

lemma prefixHaar_le_haarMeasure (Q : Set ℕ) (a : ℕ → ℤ) (N : ℕ) :
    prefixHaar (truncQ Q N) a ≤ haarMeasure Q a :=
  le_ciSup (f := fun M => prefixHaar (truncQ Q M) a)
    ⟨1, by rintro _ ⟨M, rfl⟩; exact prefixHaar_le_one _ _⟩ N

lemma haarMeasure_nonneg (Q : Set ℕ) (a : ℕ → ℤ) : 0 ≤ haarMeasure Q a :=
  (prefixHaar_nonneg _ _).trans (prefixHaar_le_haarMeasure Q a 0)

lemma tailHaar_eq_sub {Q Q₀ : Finset ℕ} {a : ℕ → ℤ}
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hsub : Q₀ ⊆ Q) :
    tailHaar Q Q₀ a = prefixHaar Q a - prefixHaar Q₀ a := by
  have hun : Q ∪ Q₀ = Q := Finset.union_eq_left.mpr hsub
  have hMQ : 1 ≤ Q.lcm id := lcm_id_pos hQ
  have hMQ₀ : 1 ≤ Q₀.lcm id := lcm_id_pos fun q hq => hQ q (hsub hq)
  rcases Finset.lcm_dvd (f := id) (fun q hq => Finset.dvd_lcm (hsub hq)) with ⟨d, hd⟩
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hd; omega
  have hp₀ : prefixHaar Q₀ a = periodicDensityOf (Q.lcm id) (fullCong Q₀ a) := by
    unfold prefixHaar
    rw [hd, mul_comm, periodicDensityOf_mul_eq hMQ₀ hd1
      (isPeriodic_fullCong fun q hq => Finset.dvd_lcm hq)]
  rw [show tailHaar Q Q₀ a = periodicDensityOf (Q.lcm id) (fullCong Q a \ fullCong Q₀ a) by
    unfold tailHaar; rw [hun], hp₀]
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
  have hc : ((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a \ fullCong Q₀ a)).card =
      ((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a)).card -
      ((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q₀ a)).card := by
    rw [hfilt, Finset.card_sdiff_of_subset hsf]
  have hcr : (((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a \ fullCong Q₀ a)).card : ℝ) =
      (((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a)).card : ℝ) -
      (((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q₀ a)).card : ℝ) := by
    rw [hc, Nat.cast_sub (Finset.card_le_card hsf)]
  convert hcr

/-! ### 2. Periodic natural density and Abel summation to logarithmic density -/

lemma natMass_nonneg (X : ℕ) (E : Set ℕ) : 0 ≤ natMass X E := by
  unfold natMass; positivity

lemma natMass_le_one (X : ℕ) (E : Set ℕ) : natMass X E ≤ 1 := by
  unfold natMass
  by_cases hX : X = 0
  · simp [hX]
  · refine (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hX)).mpr ?_
    exact_mod_cast (Finset.card_filter_le (Finset.Icc 1 X) _).trans (by simp)

/-- Every `M`-periodic set (`M ≥ 1`) has natural density equal to its periodic density modulo `M`. -/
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
  have hqM_le : q * M ≤ X := Nat.div_mul_le_self X M
  have hX_le : X ≤ q * M + M := by
    have hqM_eq : q * M = M * (X / M) := mul_comm _ _
    have h1 := Nat.div_add_mod X M
    have h2 := Nat.mod_lt X hM
    omega
  have hlo : q * c ≤ ((Finset.Icc 1 X).filter (· ∈ E)).card := by
    rw [show q * c = ((Finset.Icc 1 (q * M)).filter (· ∈ E)).card from
      (card_filter_Icc_mul hM hE q).symm]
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
    have hcard_blk : ((Finset.Icc 1 (q * M)).filter (· ∈ E)).card = q * c :=
      card_filter_Icc_mul hM hE q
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
  · have : (q : ℝ) * c / X - c / M = ((q : ℝ) * M - X) * c / (X * M) := by
      field_simp [hXr.ne', hMr.ne']
    have hbd : -M / X ≤ ((q : ℝ) * M - X) * c / (X * M) := by
      rw [div_le_div_iff₀ hXr (mul_pos hXr hMr)]
      have hnum : -(M : ℝ) * M ≤ ((q : ℝ) * M - X) * c := by nlinarith
      nlinarith
    have h1 : (q : ℝ) * c / X ≤ (((Finset.Icc 1 X).filter (· ∈ E)).card : ℝ) / X :=
      div_le_div_of_nonneg_right hlo' hXr.le
    have h2 : -(M : ℝ) / X > -ε := by
      rw [gt_iff_lt, neg_div, neg_lt_neg_iff, div_lt_iff₀ hXr]; linarith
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

private lemma inv_succ_le_log_step {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1)⁻¹ ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hkr hk1)
  rw [Real.log_div hkr.ne' hk1.ne'] at h
  have heq : (k : ℝ) / ((k : ℝ) + 1) - 1 = -((k : ℝ) + 1)⁻¹ := by field_simp [hk1.ne']; ring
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
    (fun n hn => ⟨n + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hn; omega),
      Nat.add_sub_cancel n 1⟩)
    (fun k hk => by
      have := (Finset.mem_Icc.mp hk).1
      congr 1
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm)

lemma harmonic_upper_bound (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 (X - 1), ((n : ℝ) + 1)⁻¹ ≤ Real.log (X : ℝ) := by
  induction X, hX using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hu : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by ext x; simp; omega
    rw [Nat.add_sub_cancel, hu, Finset.sum_insert (by simp; omega)]
    have h1 := inv_succ_le_log_step hk
    push_cast; linarith

lemma harmonic_Icc_upper_bound (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹ ≤ 1 + Real.log (X : ℝ) := by
  have hu : Finset.Icc 1 X = insert 1 (Finset.Icc 2 X) := by ext x; simp; omega
  rw [hu, Finset.sum_insert (by simp), Nat.cast_one, inv_one]
  have hshift : ∑ n ∈ Finset.Icc 2 X, (n : ℝ)⁻¹ =
      ∑ n ∈ Finset.Icc 1 (X - 1), ((n : ℝ) + 1)⁻¹ :=
    Finset.sum_bij (fun k _ => k - 1)
      (fun k hk => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun a ha b hb h => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun n hn => ⟨n + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hn; omega),
        Nat.add_sub_cancel n 1⟩)
      (fun k hk => by
        have := (Finset.mem_Icc.mp hk).1
        congr 1
        exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm)
  rw [hshift]
  linarith [harmonic_upper_bound X hX]

lemma logMass_lower_of_ev_natMass {E : Set ℕ} {α : ℝ} (hα0 : 0 ≤ α)
    (hev : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n, N₀ ≤ n → α ≤ natMass n E) :
    ∀ δ > 0, ∃ X₀ : ℕ, ∀ X, X₀ ≤ X → α - δ ≤ logMass X E := by
  rcases hev with ⟨N₀, hN₀, hα⟩
  intro δ hδ
  let B : ℝ := α * ((N₀ : ℝ) + 1)
  refine ⟨max (N₀ + 2) (Nat.ceil (Real.exp (B / δ)) + 2), fun X hX => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hB_lt : B / δ < Real.log (X : ℝ) := by
    rw [← Real.log_exp (B / δ)]
    refine Real.log_lt_log (Real.exp_pos _) ?_
    have h1 := Nat.le_ceil (Real.exp (B / δ))
    have h2 : (Nat.ceil (Real.exp (B / δ)) : ℝ) + 2 ≤ X := by
      exact_mod_cast (le_trans (le_max_right _ _) hX)
    linarith
  have hB_le : B ≤ δ * Real.log (X : ℝ) := by
    linarith [mul_comm (Real.log (X : ℝ)) δ, (div_lt_iff₀ hδ).mp hB_lt]
  unfold logMass
  rw [abel_sum_Icc E X (by omega), le_inv_mul_iff₀ hlogX_pos]
  have hsub : Finset.Icc N₀ (X - 1) ⊆ Finset.Icc 1 (X - 1) := fun n hn =>
    Finset.mem_Icc.mpr ⟨hN₀.trans (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩
  have hsplit : ∑ n ∈ Finset.Icc 1 (X - 1), ((n : ℝ) + 1)⁻¹ =
      ∑ n ∈ Finset.Icc 1 (N₀ - 1), ((n : ℝ) + 1)⁻¹ +
      ∑ n ∈ Finset.Icc N₀ (X - 1), ((n : ℝ) + 1)⁻¹ := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 => by
      have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)]
    congr 1; ext n; simp; omega
  have hhead : ∑ n ∈ Finset.Icc 1 (N₀ - 1), ((n : ℝ) + 1)⁻¹ ≤ (N₀ : ℝ) := by
    calc _ ≤ ∑ _n ∈ Finset.Icc 1 (N₀ - 1), (1 : ℝ) := Finset.sum_le_sum fun n _ =>
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      _ = ((Finset.Icc 1 (N₀ - 1)).card : ℝ) := by simp
      _ ≤ (N₀ : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (show N₀ - 1 + 1 - 1 ≤ N₀ by omega)
  have htail_lb : Real.log (X : ℝ) - ((N₀ : ℝ) + 1) ≤
      ∑ n ∈ Finset.Icc N₀ (X - 1), ((n : ℝ) + 1)⁻¹ := by
    linarith [harmonic_lower_bound X (by omega)]
  have hsum_ge : α * ∑ n ∈ Finset.Icc N₀ (X - 1), ((n : ℝ) + 1)⁻¹ ≤
      ∑ n ∈ Finset.Icc 1 (X - 1), natMass n E / ((n : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun n hn => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
        div_nonneg (natMass_nonneg n E) (by positivity))
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hα n (Finset.mem_Icc.mp hn).1) (by positivity)
  have hnm := natMass_nonneg X E
  have hmul : α * (Real.log (X : ℝ) - ((N₀ : ℝ) + 1)) ≤
      α * ∑ n ∈ Finset.Icc N₀ (X - 1), ((n : ℝ) + 1)⁻¹ :=
    mul_le_mul_of_nonneg_left htail_lb hα0
  have hBdef : α * (Real.log (X : ℝ) - ((N₀ : ℝ) + 1)) = α * Real.log (X : ℝ) - B := by
    dsimp [B]; ring
  nlinarith

lemma logMass_upper_of_ev_natMass {E : Set ℕ} {β : ℝ} (hβ0 : 0 ≤ β)
    (hev : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n, N₀ ≤ n → natMass n E ≤ β) :
    ∀ δ > 0, ∃ X₀ : ℕ, ∀ X, X₀ ≤ X → logMass X E ≤ β + δ := by
  rcases hev with ⟨N₀, hN₀, hβ⟩
  intro δ hδ
  let B : ℝ := 1 + (N₀ : ℝ)
  refine ⟨max (N₀ + 2) (Nat.ceil (Real.exp (B / δ)) + 2), fun X hX => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hB_le : B ≤ δ * Real.log (X : ℝ) := by
    have hlt : B / δ < Real.log (X : ℝ) := by
      rw [← Real.log_exp (B / δ)]
      refine Real.log_lt_log (Real.exp_pos _) ?_
      have h1 := Nat.le_ceil (Real.exp (B / δ))
      have h2 : (Nat.ceil (Real.exp (B / δ)) : ℝ) + 2 ≤ X := by
        exact_mod_cast (le_trans (le_max_right _ _) hX)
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
  have htail : ∑ n ∈ Finset.Icc N₀ (X - 1), natMass n E / ((n : ℝ) + 1) ≤
      β * Real.log (X : ℝ) := by
    calc _ ≤ ∑ n ∈ Finset.Icc N₀ (X - 1), β * ((n : ℝ) + 1)⁻¹ := Finset.sum_le_sum fun n hn => by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (hβ n (Finset.mem_Icc.mp hn).1) (by positivity)
      _ = β * ∑ n ∈ Finset.Icc N₀ (X - 1), ((n : ℝ) + 1)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ β * ∑ n ∈ Finset.Icc 1 (X - 1), ((n : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_Icc.mpr
              ⟨hN₀.trans (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩)
              fun _ _ _ => by positivity) hβ0
      _ ≤ β * Real.log (X : ℝ) := mul_le_mul_of_nonneg_left (harmonic_upper_bound X (by omega)) hβ0
  have hnm := natMass_le_one X E
  dsimp [B] at hB_le
  nlinarith

/-- Existence of natural density `L ≥ 0` implies existence of logarithmic density `L`. -/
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

/-- Every `M`-periodic set (`M ≥ 1`) has logarithmic density equal to its periodic density modulo `M`. -/
theorem tendsto_logMass_periodic {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) :
    Tendsto (fun X => logMass X E) atTop (nhds (periodicDensityOf M E)) :=
  tendsto_logMass_of_tendsto_natMass (periodicDensityOf_nonneg M E) (tendsto_natMass_periodic hM hE)

/-- Normalized harmonic mass of all positive integers converges to `1`. -/
theorem tendsto_logMass_univ : Tendsto (fun X => logMass X Set.univ) atTop (nhds 1) := by
  have h := tendsto_logMass_periodic (M := 1) le_rfl (E := Set.univ) (fun _ _ _ => Iff.rfl)
  simpa [periodicDensityOf] using h

/-- The lower natural density cannot exceed the logarithmic density (when the latter exists). -/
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
    ⟨max N 1, le_max_right _ _, fun n hn => (hN n (le_trans (le_max_left _ _) hn)).le⟩ δ hδ with
    ⟨X₁, hX₁⟩
  rcases (Metric.tendsto_atTop.mp ht) δ hδ with ⟨X₂, hX₂⟩
  have h1 := hX₁ (max X₁ X₂) (le_max_left _ _)
  have h2 := (abs_lt.mp (Real.dist_eq _ _ ▸ hX₂ (max X₁ X₂) (le_max_right _ _))).2
  dsimp [δ] at h1 h2; linarith

/-! ### 3. Higher-power truncation (Section 2) -/

private lemma realizes_primePow_mem_palette {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Set ℕ} {a : ℕ → ℤ}
    (hreal : Realizes ρ Q a) {q p : ℕ} (hqQ : q ∈ Q) (hp : p ∈ q.primeFactors) :
    ∃ r ∈ palette ρ p (q.factorization p),
      a q ≡ (r : ℤ) [ZMOD ((p ^ q.factorization p : ℕ) : ℤ)] := by
  have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hq0 : q ≠ 0 := by rintro rfl; simp at hp
  have hsort_mem : p ∈ q.primeFactors.sort (fun x y => y ≤ x) := (Finset.mem_sort _).mpr hp
  rcases List.getElem_of_mem hsort_mem with ⟨j, hj, hgj⟩
  have hj_pp : j < (ppWord q).length := by simpa [ppWord, Finset.length_sort] using hj
  have hrel := hreal q hqQ j hj_pp
  have hpe_eq : (ppWord q)[j] = (p, q.factorization p) := by simp [ppWord, hgj]
  dsimp only at hrel
  rw [hpe_eq] at hrel
  have hpw := primeWord_pairwise_gt q.primeFactors
  have hdec : IsDecPPWord ((ppWord q).take j) := by
    constructor
    · intro pe hpe
      have hmem := List.mem_of_mem_take hpe
      rcases List.mem_map.mp hmem with ⟨s, hs, rfl⟩
      have hsq : s ∈ q.primeFactors := (Finset.mem_sort _).mp hs
      have hspr : Nat.Prime s := Nat.prime_of_mem_primeFactors hsq
      exact ⟨hspr, hspr.factorization_pos_of_dvd hq0 (Nat.dvd_of_mem_primeFactors hsq)⟩
    · refine List.Pairwise.sublist (List.take_sublist j _) ?_
      unfold ppWord
      rw [List.pairwise_map]
      exact hpw
  have hgt : ∀ pe ∈ (ppWord q).take j, p < pe.1 := by
    intro pe hpe
    rcases List.mem_iff_getElem.mp hpe with ⟨i, hi, rfl⟩
    rw [List.length_take] at hi
    rw [List.getElem_take]
    have hil : i < (q.primeFactors.sort (fun x y => y ≤ x)).length := by omega
    simp only [ppWord, List.getElem_map]
    rw [← hgj]
    exact (List.pairwise_iff_getElem.mp hpw) i j hil hj (by omega)
  exact ⟨emittedDigit ρ ((ppWord q).take j) p (q.factorization p),
    emittedDigit_mem_palette hpr.one_le hdec hgt,
    hrel.trans (emittedDigit_modEq hpr.one_le)⟩

private lemma summable_tail_finset {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hsum : Summable f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Finset α, ∀ T : Finset α, Disjoint T K → ∑ x ∈ T, f x ≤ δ := by
  rcases hsum with ⟨L, hL⟩
  rcases (Metric.tendsto_atTop.mp hL) (δ / 2) (by linarith) with ⟨K, hK⟩
  refine ⟨K, fun T hdisj => ?_⟩
  have h1 := abs_lt.mp (Real.dist_eq _ _ ▸ hK K Finset.Subset.rfl)
  have h2 := abs_lt.mp (Real.dist_eq _ _ ▸ hK (T ∪ K) Finset.subset_union_right)
  rw [Finset.sum_union hdisj] at h2
  linarith

private lemma sum_inv_ap_from_mod {m r X : ℕ} (hm : 1 ≤ m) (hX : 1 ≤ X) :
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => m ≤ n ∧ (n : ℤ) ≡ (r : ℤ) [ZMOD (m : ℤ)]),
      (n : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ * (1 + Real.log (X : ℝ)) := by
  set S := (Finset.Icc 1 X).filter (fun n => m ≤ n ∧ (n : ℤ) ≡ (r : ℤ) [ZMOD (m : ℤ)])
  have hstep : ∑ n ∈ S, (n : ℝ)⁻¹ ≤ ∑ n ∈ S, (m : ℝ)⁻¹ * ((n / m : ℕ) : ℝ)⁻¹ := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hmn : m ≤ n := (Finset.mem_filter.mp hn).2.1
    have hq1 : 1 ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
    have hprod_le : m * (n / m) ≤ n := Nat.mul_div_le n m
    have hpos : (0 : ℝ) < ((m * (n / m) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm hq1
    calc (n : ℝ)⁻¹ ≤ ((m * (n / m) : ℕ) : ℝ)⁻¹ := inv_anti₀ hpos (by exact_mod_cast hprod_le)
      _ = (m : ℝ)⁻¹ * ((n / m : ℕ) : ℝ)⁻¹ := by push_cast; rw [mul_inv]
  have himg : ∑ n ∈ S, ((n / m : ℕ) : ℝ)⁻¹ ≤ ∑ t ∈ Finset.Icc 1 X, (t : ℝ)⁻¹ := by
    have hinj : Set.InjOn (fun n => n / m) (S : Set ℕ) := by
      intro x hx y hy hdiv
      have hmx : (x : ℤ) ≡ (r : ℤ) [ZMOD (m : ℤ)] := (Finset.mem_filter.mp hx).2.2
      have hmy : (y : ℤ) ≡ (r : ℤ) [ZMOD (m : ℤ)] := (Finset.mem_filter.mp hy).2.2
      have hxy : x % m = y % m := by
        have h := hmx.trans hmy.symm
        rw [Int.ModEq, ← Int.natCast_emod, ← Int.natCast_emod] at h
        exact_mod_cast h
      have dx := Nat.div_add_mod x m
      have dy := Nat.div_add_mod y m
      dsimp only at hdiv
      rw [hdiv, hxy] at dx
      linarith
    rw [show ∑ n ∈ S, ((n / m : ℕ) : ℝ)⁻¹ = ∑ t ∈ S.image (fun n => n / m), (t : ℝ)⁻¹ from
      (Finset.sum_image (f := fun t : ℕ => (t : ℝ)⁻¹) hinj).symm]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => by positivity
    rcases Finset.mem_image.mp ht with ⟨n, hn, rfl⟩
    have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hmn := (Finset.mem_filter.mp hn).2.1
    exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hm).mpr (by omega),
      (Nat.div_le_self n m).trans hnI.2⟩
  calc ∑ n ∈ S, (n : ℝ)⁻¹ ≤ ∑ n ∈ S, (m : ℝ)⁻¹ * ((n / m : ℕ) : ℝ)⁻¹ := hstep
    _ = (m : ℝ)⁻¹ * ∑ n ∈ S, ((n / m : ℕ) : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (m : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, (t : ℝ)⁻¹ := mul_le_mul_of_nonneg_left himg (by positivity)
    _ ≤ (m : ℝ)⁻¹ * (1 + Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_Icc_upper_bound X hX) (by positivity)

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : Nat.Prime p)
    {s : Finset ι} {f : ι → ℕ} (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at h; exact absurd h hp.ne_one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self _ _, h1⟩
    · rcases ih h2 with ⟨i, hi, hid⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

private lemma exists_smooth_cutoff (K : Finset (ℕ × ℕ)) {Y : ℕ}
    (hp0_le : K.sup Prod.fst ≤ Y) :
    let p₀ := K.sup Prod.fst
    let B := max 1 (K.sup Prod.snd)
    let F := (∏ p ∈ (Finset.Icc 1 p₀).filter Nat.Prime, p ^ B) *
      (∏ p ∈ (Finset.Ioc p₀ Y).filter Nat.Prime, p)
    1 ≤ F ∧ (∀ p ∈ F.primeFactors, p ≤ Y) ∧
      ∀ q : ℕ, 1 ≤ q → ¬ IsReducedModulus Y F q →
        ∃ p ∈ q.primeFactors, 2 ≤ q.factorization p ∧ (p, q.factorization p) ∉ K := by
  intro p₀ B F
  have hF0_pos : 0 < ∏ p ∈ (Finset.Icc 1 p₀).filter Nat.Prime, p ^ B :=
    Finset.prod_pos fun p hp => Nat.pow_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hF1_pos : 0 < ∏ p ∈ (Finset.Ioc p₀ Y).filter Nat.Prime, p :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hF_pos : 1 ≤ F := Nat.mul_pos hF0_pos hF1_pos
  have hF_pr : ∀ p ∈ F.primeFactors, p ≤ Y := by
    intro p hp
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with hd | hd
    · rcases prime_dvd_finset_prod hpr hd with ⟨r, hr, hpr_dvd⟩
      have hrr := Finset.mem_filter.mp hr
      have heq := (Nat.prime_dvd_prime_iff_eq hpr hrr.2).mp (hpr.dvd_of_dvd_pow hpr_dvd)
      subst heq
      exact (Finset.mem_Icc.mp hrr.1).2.trans hp0_le
    · rcases prime_dvd_finset_prod hpr hd with ⟨r, hr, hpr_dvd⟩
      have hrr := Finset.mem_filter.mp hr
      have heq := (Nat.prime_dvd_prime_iff_eq hpr hrr.2).mp hpr_dvd
      subst heq
      exact (Finset.mem_Ioc.mp hrr.1).2
  refine ⟨hF_pos, hF_pr, fun q hq hnr => ?_⟩
  have hq0 : q ≠ 0 := by omega
  by_contra hall
  push Not at hall
  refine hnr ⟨hq, fun p hp hpY => ?_, fun p hp hYp => ?_⟩
  · have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have he1 : 1 ≤ q.factorization p :=
      hpr.factorization_pos_of_dvd hq0 (Nat.dvd_of_mem_primeFactors hp)
    by_cases hpp0 : p ≤ p₀
    · have hp_mem : p ∈ (Finset.Icc 1 p₀).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hpp0⟩, hpr⟩
      have heB : q.factorization p ≤ B := by
        by_cases he2 : 2 ≤ q.factorization p
        · exact (Finset.le_sup (f := Prod.snd) (hall p hp he2)).trans (le_max_right _ _)
        · exact (by omega : q.factorization p ≤ 1).trans (le_max_left _ _)
      exact (Nat.pow_dvd_pow p heB).trans
        ((Finset.dvd_prod_of_mem (fun r => r ^ B) hp_mem).trans (dvd_mul_right _ _))
    · have hp_notK : (p, q.factorization p) ∉ K := fun hmem =>
        hpp0 (Finset.le_sup (f := Prod.fst) hmem)
      have he1_eq : q.factorization p = 1 := by
        by_contra hne
        exact hp_notK (hall p hp (by omega))
      rw [he1_eq, pow_one]
      have hp_mem : p ∈ (Finset.Ioc p₀ Y).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpY⟩, hpr⟩
      exact (Finset.dvd_prod_of_mem id hp_mem).trans (dvd_mul_left _ _)
  · have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have he1 : 1 ≤ q.factorization p :=
      hpr.factorization_pos_of_dvd hq0 (Nat.dvd_of_mem_primeFactors hp)
    have hp_notK : (p, q.factorization p) ∉ K := fun hmem =>
      not_le.mpr (hp0_le.trans_lt hYp) (Finset.le_sup (f := Prod.fst) hmem)
    by_contra hne
    exact hp_notK (hall p hp (by omega))

private lemma badPP_finset_spec {K : Finset (ℕ × ℕ)} {Y F : ℕ}
    (hbad : ∀ q : ℕ, 1 ≤ q → ¬ IsReducedModulus Y F q →
      ∃ p ∈ q.primeFactors, 2 ≤ q.factorization p ∧ (p, q.factorization p) ∉ K)
    {S : Finset ℕ} (hS : ∀ q ∈ S, 1 ≤ q) :
    let T := (S \ S.filter (IsReducedModulus Y F)).biUnion fun q =>
      (q.primeFactors.filter fun p => 2 ≤ q.factorization p ∧ (p, q.factorization p) ∉ K).image
        fun p => (p, q.factorization p)
    Disjoint T K ∧
      (∀ pe ∈ T, Nat.Prime pe.1 ∧ 2 ≤ pe.2) ∧
      (∀ q ∈ S \ S.filter (IsReducedModulus Y F),
        ∃ p ∈ q.primeFactors, (p, q.factorization p) ∈ T ∧ p ^ q.factorization p ∣ q) := by
  intro T
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun pe hpe hK => ?_
    rcases Finset.mem_biUnion.mp hpe with ⟨q, _, hq⟩
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact (Finset.mem_filter.mp hp).2.2 hK
  · intro pe hpe
    rcases Finset.mem_biUnion.mp hpe with ⟨q, _, hq⟩
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hpf := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hpf.1, hpf.2.1⟩
  · intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqS, hqnr⟩
    have hnr : ¬ IsReducedModulus Y F q := fun hr => hqnr (Finset.mem_filter.mpr ⟨hqS, hr⟩)
    rcases hbad q (hS q hqS) hnr with ⟨p, hp, he2, hpK⟩
    refine ⟨p, hp, Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image.mpr
      ⟨p, Finset.mem_filter.mpr ⟨hp, he2, hpK⟩, rfl⟩⟩, Nat.ordProj_dvd q p⟩

private lemma prefixHaar_sdiff_red_le {K : Finset (ℕ × ℕ)} {M : ℕ × ℕ → ℝ} {δ : ℝ} {Y F : ℕ}
    (hK : ∀ T : Finset (ℕ × ℕ), Disjoint T K → ∑ x ∈ T, M x ≤ δ)
    (hbad : ∀ q : ℕ, 1 ≤ q → ¬ IsReducedModulus Y F q →
      ∃ p ∈ q.primeFactors, 2 ≤ q.factorization p ∧ (p, q.factorization p) ∉ K)
    {S : Finset ℕ} {a : ℕ → ℤ} {ρ₀ : List (ℕ × ℕ) → ℕ → ℕ → ℤ}
    (hS : ∀ q ∈ S, 1 ≤ q)
    (hM_le : ∀ p e, Nat.Prime p → 2 ≤ e → (paletteCard ρ₀ p e : ℝ) / ((p ^ e : ℕ) : ℝ) ≤ M (p, e))
    (hreal : Realizes ρ₀ (S : Set ℕ) a) :
    prefixHaar S a - prefixHaar (S.filter (IsReducedModulus Y F)) a ≤ δ := by
  set S_red := S.filter (IsReducedModulus Y F)
  have hsub : S_red ⊆ S := Finset.filter_subset _ _
  rw [← tailHaar_eq_sub hS hsub]
  unfold tailHaar
  rw [Finset.union_eq_left.mpr hsub]
  have hMS : 1 ≤ S.lcm id := lcm_id_pos hS
  obtain ⟨hdisj, hT_pr, hT_wit⟩ := badPP_finset_spec hbad hS
  set T := (S \ S_red).biUnion fun q =>
    (q.primeFactors.filter fun p => 2 ≤ q.factorization p ∧ (p, q.factorization p) ∉ K).image
      fun p => (p, q.factorization p)
  have hcov : ∀ n ∈ fullCong S a \ fullCong S_red a,
      ∃ pe ∈ T, n ∈ {n : ℕ | ∃ r ∈ palette ρ₀ pe.1 pe.2,
        (n : ℤ) ≡ (r : ℤ) [ZMOD ((pe.1 ^ pe.2 : ℕ) : ℤ)]} := by
    rintro n ⟨⟨q, hqS, hnq⟩, hno⟩
    have hq_diff : q ∈ S \ S_red := Finset.mem_sdiff.mpr ⟨hqS, fun hr => hno ⟨q, hr, hnq⟩⟩
    rcases hT_wit q hq_diff with ⟨p, hp, hpeT, hdvd⟩
    rcases realizes_primePow_mem_palette hreal (Finset.mem_coe.mpr hqS) hp with ⟨r, hr, haq⟩
    have hnp : (n : ℤ) ≡ a q [ZMOD ((p ^ q.factorization p : ℕ) : ℤ)] :=
      hnq.of_dvd (by exact_mod_cast hdvd)
    exact ⟨(p, q.factorization p), hpeT, r, hr, hnp.trans haq⟩
  calc periodicDensityOf (S.lcm id) (fullCong S a \ fullCong S_red a)
      ≤ ∑ pe ∈ T, periodicDensityOf (S.lcm id) {n : ℕ | ∃ r ∈ palette ρ₀ pe.1 pe.2,
          (n : ℤ) ≡ (r : ℤ) [ZMOD ((pe.1 ^ pe.2 : ℕ) : ℤ)]} :=
        periodicDensityOf_subset_biUnion hMS T hcov
    _ ≤ ∑ pe ∈ T, (paletteCard ρ₀ pe.1 pe.2 : ℝ) / ((pe.1 ^ pe.2 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun pe hpe => ?_
        have hpe_dvd : pe.1 ^ pe.2 ∣ S.lcm id := by
          rcases Finset.mem_biUnion.mp hpe with ⟨q, hq, hq'⟩
          rcases Finset.mem_image.mp hq' with ⟨p, _, rfl⟩
          exact (Nat.ordProj_dvd q p).trans (Finset.dvd_lcm (Finset.mem_sdiff.mp hq).1)
        have hm1 : 1 ≤ pe.1 ^ pe.2 := Nat.pow_pos (hT_pr pe hpe).1.one_le
        calc _ ≤ ∑ r ∈ palette ρ₀ pe.1 pe.2, periodicDensityOf (S.lcm id)
                  {n : ℕ | (n : ℤ) ≡ (r : ℤ) [ZMOD ((pe.1 ^ pe.2 : ℕ) : ℤ)]} :=
                periodicDensityOf_subset_biUnion hMS _ fun _ h => h
          _ = ∑ _r ∈ palette ρ₀ pe.1 pe.2, ((pe.1 ^ pe.2 : ℕ) : ℝ)⁻¹ :=
                Finset.sum_congr rfl fun r _ => periodicDensityOf_modEq_of_dvd hm1 hMS hpe_dvd _
          _ = (paletteCard ρ₀ pe.1 pe.2 : ℝ) / ((pe.1 ^ pe.2 : ℕ) : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; rfl
    _ ≤ ∑ pe ∈ T, M pe := Finset.sum_le_sum fun pe hpe => hM_le pe.1 pe.2 (hT_pr pe hpe).1 (hT_pr pe hpe).2
    _ ≤ δ := hK T hdisj

private lemma logMass_delayedHit_sdiff_red_le {K : Finset (ℕ × ℕ)} {M : ℕ × ℕ → ℝ} {δ : ℝ} {Y F X : ℕ}
    (hX : 2 ≤ X)
    (hK : ∀ T : Finset (ℕ × ℕ), Disjoint T K → ∑ x ∈ T, M x ≤ δ)
    (hbad : ∀ q : ℕ, 1 ≤ q → ¬ IsReducedModulus Y F q →
      ∃ p ∈ q.primeFactors, 2 ≤ q.factorization p ∧ (p, q.factorization p) ∉ K)
    {S : Finset ℕ} {a : ℕ → ℤ} {ρ₀ : List (ℕ × ℕ) → ℕ → ℕ → ℤ}
    (hS : ∀ q ∈ S, 1 ≤ q)
    (hM_le : ∀ p e, Nat.Prime p → 2 ≤ e → (paletteCard ρ₀ p e : ℝ) / ((p ^ e : ℕ) : ℝ) ≤ M (p, e))
    (hreal : Realizes ρ₀ (S : Set ℕ) a) :
    logMass X (delayedHit (S : Set ℕ) a \ delayedHit ((S.filter (IsReducedModulus Y F) : Finset ℕ) : Set ℕ) a) ≤
      3 * δ := by
  set S_red := S.filter (IsReducedModulus Y F)
  obtain ⟨hdisj, hT_pr, hT_wit⟩ := badPP_finset_spec hbad hS
  set T := (S \ S_red).biUnion fun q =>
    (q.primeFactors.filter fun p => 2 ≤ q.factorization p ∧ (p, q.factorization p) ∉ K).image
      fun p => (p, q.factorization p)
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    log_two_gt_half.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hX)) |>.trans' (by norm_num)
  have hlogX_gt : (1 / 2 : ℝ) < Real.log (X : ℝ) :=
    log_two_gt_half.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hfac : (Real.log (X : ℝ))⁻¹ * (1 + Real.log (X : ℝ)) ≤ 3 := by
    rw [inv_mul_le_iff₀ hlogX_pos]; linarith
  have hT_nn : 0 ≤ ∑ pe ∈ T, M pe := Finset.sum_nonneg fun pe hpe =>
    (by positivity : 0 ≤ (paletteCard ρ₀ pe.1 pe.2 : ℝ) / ((pe.1 ^ pe.2 : ℕ) : ℝ)).trans
      (hM_le pe.1 pe.2 (hT_pr pe hpe).1 (hT_pr pe hpe).2)
  have hcov : ∀ n ∈ Finset.Icc 1 X,
      n ∈ delayedHit (S : Set ℕ) a \ delayedHit (S_red : Set ℕ) a →
      ∃ pe ∈ T, n ∈ {n : ℕ | ∃ r ∈ palette ρ₀ pe.1 pe.2,
        pe.1 ^ pe.2 ≤ n ∧ (n : ℤ) ≡ (r : ℤ) [ZMOD ((pe.1 ^ pe.2 : ℕ) : ℤ)]} := by
    rintro n _ ⟨⟨hn1, q, hqSc, hqn, hnq⟩, hno⟩
    have hqS : q ∈ S := Finset.mem_coe.mp hqSc
    have hq_diff : q ∈ S \ S_red :=
      Finset.mem_sdiff.mpr ⟨hqS, fun hr => hno ⟨hn1, q, Finset.mem_coe.mpr hr, hqn, hnq⟩⟩
    rcases hT_wit q hq_diff with ⟨p, hp, hpeT, hdvd⟩
    rcases realizes_primePow_mem_palette hreal hqSc hp with ⟨r, hr, haq⟩
    have hnp : (n : ℤ) ≡ a q [ZMOD ((p ^ q.factorization p : ℕ) : ℤ)] :=
      hnq.of_dvd (by exact_mod_cast hdvd)
    exact ⟨(p, q.factorization p), hpeT, r, hr, (Nat.le_of_dvd (hS q hqS) hdvd).trans hqn,
      hnp.trans haq⟩
  calc logMass X (delayedHit (S : Set ℕ) a \ delayedHit (S_red : Set ℕ) a)
      ≤ ∑ pe ∈ T, logMass X {n : ℕ | ∃ r ∈ palette ρ₀ pe.1 pe.2,
          pe.1 ^ pe.2 ≤ n ∧ (n : ℤ) ≡ (r : ℤ) [ZMOD ((pe.1 ^ pe.2 : ℕ) : ℤ)]} :=
        logMass_subset_biUnion X T _ _ hcov
    _ ≤ ∑ pe ∈ T, ((Real.log (X : ℝ))⁻¹ * (1 + Real.log (X : ℝ))) * M pe := by
        refine Finset.sum_le_sum fun pe hpe => ?_
        have hm1 : 1 ≤ pe.1 ^ pe.2 := Nat.pow_pos (hT_pr pe hpe).1.one_le
        calc _ ≤ ∑ r ∈ palette ρ₀ pe.1 pe.2, logMass X {n : ℕ |
                  pe.1 ^ pe.2 ≤ n ∧ (n : ℤ) ≡ (r : ℤ) [ZMOD ((pe.1 ^ pe.2 : ℕ) : ℤ)]} :=
                logMass_subset_biUnion X _ _ _ fun _ _ h => h
          _ ≤ ∑ _r ∈ palette ρ₀ pe.1 pe.2,
                (Real.log (X : ℝ))⁻¹ * (((pe.1 ^ pe.2 : ℕ) : ℝ)⁻¹ * (1 + Real.log (X : ℝ))) := by
                refine Finset.sum_le_sum fun r _ => ?_
                unfold logMass
                exact mul_le_mul_of_nonneg_left
                  (by convert sum_inv_ap_from_mod (m := pe.1 ^ pe.2) (r := r) (X := X) hm1 (show 1 ≤ X by omega))
                  (inv_nonneg.mpr hlogX_pos.le)
          _ = ((Real.log (X : ℝ))⁻¹ * (1 + Real.log (X : ℝ))) *
                ((paletteCard ρ₀ pe.1 pe.2 : ℝ) / ((pe.1 ^ pe.2 : ℕ) : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; unfold paletteCard; ring
          _ ≤ ((Real.log (X : ℝ))⁻¹ * (1 + Real.log (X : ℝ))) * M pe :=
                mul_le_mul_of_nonneg_left (hM_le pe.1 pe.2 (hT_pr pe hpe).1 (hT_pr pe hpe).2)
                  (by positivity)
    _ = ((Real.log (X : ℝ))⁻¹ * (1 + Real.log (X : ℝ))) * ∑ pe ∈ T, M pe :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * ∑ pe ∈ T, M pe := mul_le_mul_of_nonneg_right hfac hT_nn
    _ ≤ 3 * δ := mul_le_mul_of_nonneg_left (hK T hdisj) (by norm_num)

private lemma logMass_fullCong_prefix_le_strict {Q : Set ℕ} {a : ℕ → ℤ} {Y X : ℕ} (hX : 2 ≤ X) :
    logMass X (fullCong (truncQ Q Y) a) - (Y : ℝ) / Real.log (X : ℝ) ≤
      logMass X (strictDelayedHit Q a) := by
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  unfold logMass
  rw [div_eq_mul_inv, mul_comm (Y : ℝ), ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlogX_pos.le)
  have hsub : (Finset.Icc 1 X).filter (fun n => n ∈ fullCong (truncQ Q Y) a) ⊆
      (Finset.Icc 1 X).filter (fun n => n ∈ strictDelayedHit Q a) ∪ Finset.Icc 1 Y := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, ⟨q, hq, hm⟩⟩
    by_cases hle : n ≤ Y
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1, hle⟩)
    · rcases Finset.mem_filter.mp hq with ⟨hqI, hqQ⟩
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, (Finset.mem_Icc.mp hnI).1,
        q, hqQ, by have := (Finset.mem_Icc.mp hqI).2; omega, hm⟩)
  have hYsum : ∑ n ∈ Finset.Icc 1 Y, (n : ℝ)⁻¹ ≤ (Y : ℝ) := by
    calc _ ≤ ∑ _n ∈ Finset.Icc 1 Y, (1 : ℝ) := Finset.sum_le_sum fun n hn =>
            inv_le_one_of_one_le₀ (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
      _ = (Y : ℝ) := by simp
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun n : ℕ => (n : ℝ)⁻¹)
    fun _ _ _ => by positivity).trans
    (sum_union_le_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) fun _ => by positivity)
  linarith

private lemma logMass_compl_eq (X : ℕ) (E : Set ℕ) :
    logMass X Eᶜ = logMass X Set.univ - logMass X E := by
  unfold logMass
  rw [← mul_sub]; congr 1
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
    (fun n => n ∈ E) (fun n => (n : ℝ)⁻¹)
  simp only [Set.mem_univ, Finset.filter_true, Set.mem_compl_iff] at *
  linarith

private lemma tendsto_const_div_nat_zero (c : ℝ) :
    Tendsto (fun X : ℕ => c / (X : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (|c| / ε) + 1, fun X hX => ?_⟩
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hXr, div_lt_iff₀ hXr]
  have h1 : |c| / ε < X := by
    have := Nat.le_ceil (|c| / ε)
    have h2 : (Nat.ceil (|c| / ε) : ℝ) + 1 ≤ X := by exact_mod_cast hX
    linarith
  linarith [(div_lt_iff₀ hε).mp h1, mul_comm (X : ℝ) ε]

private lemma tendsto_strict_of_delayed {Q : Set ℕ} {a : ℕ → ℤ}
    (ht : Tendsto (fun X => logMass X (delayedHit Q a)) atTop (nhds (haarMeasure Q a))) :
    Tendsto (fun X => logMass X (strictDelayedHit Q a)) atTop (nhds (haarMeasure Q a)) := by
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  rcases (Metric.tendsto_atTop.mp (tendsto_prefixHaar Q a)) (ε / 3) (by linarith) with ⟨Y, hY⟩
  have hMY : 1 ≤ (truncQ Q Y).lcm id :=
    lcm_id_pos fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hperY : IsPeriodic ((truncQ Q Y).lcm id) (fullCong (truncQ Q Y) a) :=
    isPeriodic_fullCong fun q hq => Finset.dvd_lcm hq
  rcases (Metric.tendsto_atTop.mp (tendsto_logMass_periodic hMY hperY)) (ε / 3) (by linarith) with
    ⟨Xp, hXp⟩
  rcases ht ε hε with ⟨Xd, hXd⟩
  refine ⟨max (max 2 (max Xp Xd)) (Nat.ceil (Real.exp (3 * (Y : ℝ) / ε)) + 2), fun X hX => ?_⟩
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hY_err : (Y : ℝ) / Real.log (X : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hlogX_pos]
    have h1 : 3 * (Y : ℝ) / ε < Real.log (X : ℝ) := by
      rw [← Real.log_exp (3 * (Y : ℝ) / ε)]
      refine Real.log_lt_log (Real.exp_pos _) ?_
      have hc1 := Nat.le_ceil (Real.exp (3 * (Y : ℝ) / ε))
      have hc2 : (Nat.ceil (Real.exp (3 * (Y : ℝ) / ε)) : ℝ) + 2 ≤ X := by
        exact_mod_cast le_trans (le_max_right _ _) hX
      linarith
    linarith [(div_lt_iff₀ hε).mp h1]
  have hle_d : logMass X (strictDelayedHit Q a) ≤ logMass X (delayedHit Q a) :=
    logMass_mono X fun _ _ ⟨hn1, q, hq, hlt, hm⟩ => ⟨hn1, q, hq, hlt.le, hm⟩
  have hlb := logMass_fullCong_prefix_le_strict (Q := Q) (a := a) (Y := Y) hX2
  have hp := abs_lt.mp (Real.dist_eq _ _ ▸ hXp X
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))))
  have hpr : periodicDensityOf ((truncQ Q Y).lcm id) (fullCong (truncQ Q Y) a) =
      prefixHaar (truncQ Q Y) a := rfl
  rw [hpr] at hp
  have hμ := abs_lt.mp (Real.dist_eq _ _ ▸ hY Y le_rfl)
  have hd := abs_lt.mp (Real.dist_eq _ _ ▸ hXd X
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma lower_nat_eq_of_strict_subset {Q : Set ℕ} {a : ℕ → ℤ} {E : Set ℕ}
    (hsub : strictDelayedHit Q a ⊆ E)
    (ht : Tendsto (fun X => logMass X E) atTop (nhds (haarMeasure Q a))) :
    liminf (fun X => natMass X E) atTop = haarMeasure Q a := by
  refine le_antisymm (liminf_natMass_le_of_tendsto_logMass (haarMeasure_nonneg Q a) ht) ?_
  refine ciSup_le fun Y => ?_
  have hMY : 1 ≤ (truncQ Q Y).lcm id :=
    lcm_id_pos fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hperY : IsPeriodic ((truncQ Q Y).lcm id) (fullCong (truncQ Q Y) a) :=
    isPeriodic_fullCong fun q hq => Finset.dvd_lcm hq
  have hbound : ∀ X : ℕ, natMass X (fullCong (truncQ Q Y) a) - (Y : ℝ) / (X : ℝ) ≤
      natMass X E := fun X => by
    by_cases hX : X = 0
    · simp [hX, natMass]
    have hXr : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX
    unfold natMass; rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hXr.le
    have hfsub : (Finset.Icc 1 X).filter (fun n => n ∈ fullCong (truncQ Q Y) a) ⊆
        (Finset.Icc 1 X).filter (fun n => n ∈ E) ∪ Finset.Icc 1 Y := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, ⟨q, hq, hm⟩⟩
      by_cases hle : n ≤ Y
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1, hle⟩)
      · rcases Finset.mem_filter.mp hq with ⟨hqI, hqQ⟩
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI,
          hsub ⟨(Finset.mem_Icc.mp hnI).1, q, hqQ, by have := (Finset.mem_Icc.mp hqI).2; omega, hm⟩⟩)
    have h1 : ((Finset.Icc 1 X).filter (fun n => n ∈ fullCong (truncQ Q Y) a)).card ≤
        ((Finset.Icc 1 X).filter (fun n => n ∈ E)).card + Y :=
      (Finset.card_le_card hfsub).trans ((Finset.card_union_le _ _).trans (by simp))
    have h1r : (((Finset.Icc 1 X).filter (fun n => n ∈ fullCong (truncQ Q Y) a)).card : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => n ∈ E)).card : ℝ) + Y := by exact_mod_cast h1
    linarith
  have ht_sub : Tendsto (fun X : ℕ => natMass X (fullCong (truncQ Q Y) a) - (Y : ℝ) / (X : ℝ))
      atTop (nhds (prefixHaar (truncQ Q Y) a)) := by
    simpa [prefixHaar] using (tendsto_natMass_periodic hMY hperY).sub (tendsto_const_div_nat_zero (Y : ℝ))
  rw [← ht_sub.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall hbound)
    ⟨-(Y : ℝ), eventually_map.mpr (Eventually.of_forall fun X => by
      have : (Y : ℝ) / (X : ℝ) ≤ Y := by
        by_cases hX : X = 0
        · simp [hX]
        · exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ X))
      linarith [natMass_nonneg X (fullCong (truncQ Q Y) a)])⟩
    (isCoboundedUnder_ge_of_le atTop (x := (1 : ℝ)) fun X => natMass_le_one X _)

/-! ### 4. Main theorems (truncation-varying, fixed-rule, and strict-delay) -/

/-- Main theorem (truncation-varying remark): for a fixed system `(Q, a)` with `Q ⊆ ℕ_{≥ 1}`,
if each truncation `Q ∩ [1, X]` is realized by a rule `ρ X` with uniform parameters `A, k, C`
(`C ≥ 1`) and a common summable majorant `M` for `r_{p,e}(ρ X) / p^e` at `e ≥ 2`, then the
logarithmic density of `delayedHit Q a` equals `haarMeasure Q a`. -/
theorem varying_rule_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (ρ : ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ) (M : ℕ × ℕ → ℝ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hC : 1 ≤ C)
    (hpal : ∀ X, HasBoundedPrimePalette (ρ X) A)
    (hcont : ∀ X, HasBoundedContinuations (ρ X) k C)
    (hM_sum : Summable M)
    (hM_le : ∀ X p e, Nat.Prime p → 2 ≤ e →
      (paletteCard (ρ X) p e : ℝ) / ((p ^ e : ℕ) : ℝ) ≤ M (p, e))
    (hreal : ∀ X, Realizes (ρ X) (truncQ Q X : Set ℕ) a) :
    Tendsto (fun X => logMass X (delayedHit Q a)) atTop (nhds (haarMeasure Q a)) := by
  have hA : 0 ≤ A :=
    (Finset.sum_nonneg fun _ _ => by positivity).trans (hpal 0 2 le_rfl)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨τ₀, hτ₀, hred_bound⟩ := uniform_reduced_tail_bound A k C hA hC (ε / 4) (by linarith)
  let δ : ℝ := min (ε / 12) (τ₀ / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_ε : 3 * δ ≤ ε / 4 := by
    have : δ ≤ ε / 12 := min_le_left _ _; linarith
  have hδ_τ : δ ≤ τ₀ / 2 := min_le_right _ _
  obtain ⟨K, hK⟩ := summable_tail_finset hM_sum hδ
  have hη : 0 < min (ε / 4) (τ₀ / 2) := lt_min (by linarith) (by linarith)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (tendsto_prefixHaar Q a)) _ hη
  set Y : ℕ := max (max 2 (K.sup Prod.fst)) N₀
  have hY2 : 2 ≤ Y := le_trans (le_max_left _ _) (le_max_left _ _)
  have hp0_le : K.sup Prod.fst ≤ Y := le_trans (le_max_right _ _) (le_max_left _ _)
  have hYN₀ : N₀ ≤ Y := le_max_right _ _
  obtain ⟨hF1, hF_pr, hbad⟩ := exists_smooth_cutoff K hp0_le
  set p₀ := K.sup Prod.fst
  set B := max 1 (K.sup Prod.snd)
  set F := (∏ p ∈ (Finset.Icc 1 p₀).filter Nat.Prime, p ^ B) *
    (∏ p ∈ (Finset.Ioc p₀ Y).filter Nat.Prime, p)
  obtain ⟨X₀, hX₀⟩ := hred_bound Y F hY2 hF1 hF_pr
  set Q_Y := truncQ Q Y
  have hMY : 1 ≤ Q_Y.lcm id :=
    lcm_id_pos fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hperY : IsPeriodic (Q_Y.lcm id) (fullCong Q_Y a) :=
    isPeriodic_fullCong fun q hq => Finset.dvd_lcm hq
  obtain ⟨Xp, hXp⟩ := (Metric.tendsto_atTop.mp (tendsto_logMass_periodic hMY hperY))
    (ε / 4) (by linarith)
  refine ⟨max (max (max 2 Y) (max X₀ Xp)) (Nat.ceil (Real.exp (4 * (Y : ℝ) / ε)) + 2),
    fun X hX => ?_⟩
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hYX : Y ≤ X := le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hXX₀ : X₀ ≤ X := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  have hXXp : Xp ≤ X := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hY_err : (Y : ℝ) / Real.log (X : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hlogX_pos]
    have h1 : 4 * (Y : ℝ) / ε < Real.log (X : ℝ) := by
      rw [← Real.log_exp (4 * (Y : ℝ) / ε)]
      refine Real.log_lt_log (Real.exp_pos _) ?_
      have hc1 := Nat.le_ceil (Real.exp (4 * (Y : ℝ) / ε))
      have hc2 : (Nat.ceil (Real.exp (4 * (Y : ℝ) / ε)) : ℝ) + 2 ≤ X := by
        exact_mod_cast le_trans (le_max_right _ _) hX
      linarith
    linarith [(div_lt_iff₀ hε).mp h1]
  have hμY := abs_lt.mp (Real.dist_eq _ _ ▸ hN₀ Y hYN₀)
  have hμ_gap_ε : haarMeasure Q a - prefixHaar Q_Y a < ε / 4 := by
    have : haarMeasure Q a - prefixHaar Q_Y a < min (ε / 4) (τ₀ / 2) := by linarith
    exact this.trans_le (min_le_left _ _)
  have hμ_gap_τ : haarMeasure Q a - prefixHaar Q_Y a < τ₀ / 2 := by
    have : haarMeasure Q a - prefixHaar Q_Y a < min (ε / 4) (τ₀ / 2) := by linarith
    exact this.trans_le (min_le_right _ _)
  have hμY_le : prefixHaar Q_Y a ≤ haarMeasure Q a := prefixHaar_le_haarMeasure Q a Y
  have hpX := abs_lt.mp (Real.dist_eq _ _ ▸ hXp X hXXp)
  have hpr_eq : periodicDensityOf (Q_Y.lcm id) (fullCong Q_Y a) = prefixHaar Q_Y a := rfl
  rw [hpr_eq] at hpX
  -- Lower bound via periodic prefix `Q_Y`
  have hlb : logMass X (fullCong Q_Y a) - (Y : ℝ) / Real.log (X : ℝ) ≤
      logMass X (delayedHit Q a) :=
    (logMass_fullCong_prefix_le_strict hX2).trans
      (logMass_mono X fun _ _ ⟨hn1, q, hq, hlt, hm⟩ => ⟨hn1, q, hq, hlt.le, hm⟩)
  -- Upper bound via higher-power truncation + `uniform_reduced_tail_bound`
  set Q_X := truncQ Q X
  set Q_red := Q_X.filter (IsReducedModulus Y F)
  have hQX_pos : ∀ q ∈ Q_X, 1 ≤ q := fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hQY_pos : ∀ q ∈ Q_Y, 1 ≤ q := fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hred_prop : ∀ q ∈ Q_red, q ≤ X ∧ IsReducedModulus Y F q := fun q hq => by
    rcases Finset.mem_filter.mp hq with ⟨hqX, hqr⟩
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hqX).1).2, hqr⟩
  have hreal_red : Realizes (ρ X) (Q_red : Set ℕ) a := fun q hq =>
    hreal X q (Finset.mem_coe.mpr (Finset.filter_subset _ _ (Finset.mem_coe.mp hq)))
  have hQY_sub_QX : Q_Y ⊆ Q_X := fun q hq => by
    rcases Finset.mem_filter.mp hq with ⟨hqI, hqQ⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hqI).1, (Finset.mem_Icc.mp hqI).2.trans hYX⟩, hqQ⟩
  have hreal_QY : Realizes (ρ X) (Q_Y : Set ℕ) a := fun q hq =>
    hreal X q (Finset.mem_coe.mpr (hQY_sub_QX (Finset.mem_coe.mp hq)))
  have hredY_eq : Q_red.filter (fun q => q ≤ Y) = Q_Y.filter (IsReducedModulus Y F) := by
    ext q
    simp only [Q_red, Q_X, Q_Y, truncQ, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨h1, _⟩, hqQ⟩, hr⟩, hqY⟩; exact ⟨⟨⟨h1, hqY⟩, hqQ⟩, hr⟩
    · rintro ⟨⟨⟨h1, hqY⟩, hqQ⟩, hr⟩; exact ⟨⟨⟨⟨h1, hqY.trans hYX⟩, hqQ⟩, hr⟩, hqY⟩
  have htail_le : tailHaar Q_red (Q_red.filter (fun q => q ≤ Y)) a ≤ τ₀ := by
    rw [tailHaar_eq_sub (fun q hq => hQX_pos q (Finset.filter_subset _ _ hq))
      (Finset.filter_subset _ _), hredY_eq]
    have h1 : prefixHaar Q_red a ≤ prefixHaar Q_X a :=
      prefixHaar_mono hQX_pos (Finset.filter_subset _ _)
    have h2 : prefixHaar Q_X a ≤ haarMeasure Q a := prefixHaar_le_haarMeasure Q a X
    have h3 : prefixHaar Q_Y a - prefixHaar (Q_Y.filter (IsReducedModulus Y F)) a ≤ δ :=
      prefixHaar_sdiff_red_le hK hbad hQY_pos (hM_le X) hreal_QY
    linarith
  have hub_red : logMass X (delayedHit (Q_red : Set ℕ) a \
      fullCong (Q_red.filter (fun q => q ≤ Y)) a) ≤ ε / 4 :=
    hX₀ X Q_red a (ρ X) hXX₀ (hpal X) (hcont X) hred_prop hreal_red htail_le
  have hub_pow : logMass X (delayedHit (Q_X : Set ℕ) a \ delayedHit (Q_red : Set ℕ) a) ≤ 3 * δ :=
    logMass_delayedHit_sdiff_red_le hX2 hK hbad hQX_pos (hM_le X) (hreal X)
  have hcov_X : logMass X (delayedHit Q a) ≤
      logMass X (fullCong Q_Y a) +
        (logMass X (delayedHit (Q_red : Set ℕ) a \ fullCong (Q_red.filter (fun q => q ≤ Y)) a) +
         logMass X (delayedHit (Q_X : Set ℕ) a \ delayedHit (Q_red : Set ℕ) a)) := by
    refine (logMass_subset_union X (F₁ := fullCong Q_Y a)
      (F₂ := (delayedHit (Q_red : Set ℕ) a \ fullCong (Q_red.filter (fun q => q ≤ Y)) a) ∪
        (delayedHit (Q_X : Set ℕ) a \ delayedHit (Q_red : Set ℕ) a)) ?_).trans
      (add_le_add_right (logMass_subset_union X fun _ _ h => h) _)
    rintro n hnI ⟨hn1, q, hqQ, hqn, hnq⟩
    have hqQX : q ∈ Q_X := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hQ q hqQ, hqn.trans (Finset.mem_Icc.mp hnI).2⟩, hqQ⟩
    by_cases h0 : n ∈ fullCong Q_Y a
    · exact Or.inl h0
    · right
      by_cases hr : n ∈ delayedHit (Q_red : Set ℕ) a
      · refine Or.inl ⟨hr, fun ⟨r, hr_mem, hnr⟩ => h0 ?_⟩
        rw [hredY_eq] at hr_mem
        exact ⟨r, Finset.filter_subset _ _ hr_mem, hnr⟩
      · exact Or.inr ⟨⟨hn1, q, Finset.mem_coe.mpr hqQX, hqn, hnq⟩, hr⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Main theorem (truncation-varying remark, survivor set): logarithmic density of
`(delayedHit Q a)ᶜ` equals `1 - haarMeasure Q a`. -/
theorem varying_rule_survivor_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (ρ : ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ) (M : ℕ × ℕ → ℝ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hC : 1 ≤ C)
    (hpal : ∀ X, HasBoundedPrimePalette (ρ X) A)
    (hcont : ∀ X, HasBoundedContinuations (ρ X) k C)
    (hM_sum : Summable M)
    (hM_le : ∀ X p e, Nat.Prime p → 2 ≤ e →
      (paletteCard (ρ X) p e : ℝ) / ((p ^ e : ℕ) : ℝ) ≤ M (p, e))
    (hreal : ∀ X, Realizes (ρ X) (truncQ Q X : Set ℕ) a) :
    Tendsto (fun X => logMass X (delayedHit Q a)ᶜ) atTop (nhds (1 - haarMeasure Q a)) := by
  simp_rw [logMass_compl_eq]
  exact tendsto_logMass_univ.sub
    (varying_rule_log_density Q a ρ A k C M hQ hC hpal hcont hM_sum hM_le hreal)

/-- Main theorem (truncation-varying remark): lower natural density of `delayedHit Q a` equals
`haarMeasure Q a`. -/
theorem varying_rule_lower_nat_density (Q : Set ℕ) (a : ℕ → ℤ)
    (ρ : ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ) (M : ℕ × ℕ → ℝ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hC : 1 ≤ C)
    (hpal : ∀ X, HasBoundedPrimePalette (ρ X) A)
    (hcont : ∀ X, HasBoundedContinuations (ρ X) k C)
    (hM_sum : Summable M)
    (hM_le : ∀ X p e, Nat.Prime p → 2 ≤ e →
      (paletteCard (ρ X) p e : ℝ) / ((p ^ e : ℕ) : ℝ) ≤ M (p, e))
    (hreal : ∀ X, Realizes (ρ X) (truncQ Q X : Set ℕ) a) :
    liminf (fun X => natMass X (delayedHit Q a)) atTop = haarMeasure Q a :=
  lower_nat_eq_of_strict_subset
    (fun _ ⟨hn1, q, hq, hlt, hm⟩ => ⟨hn1, q, hq, hlt.le, hm⟩)
    (varying_rule_log_density Q a ρ A k C M hQ hC hpal hcont hM_sum hM_le hreal)

/-- Main theorem of `25/9kdyj4`: logarithmic density of `delayedHit Q a` equals `haarMeasure Q a`. -/
theorem main_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hC : 1 ≤ C)
    (hpal : HasBoundedPrimePalette ρ A)
    (hpow : HasSummablePowerPalette ρ)
    (hcont : HasBoundedContinuations ρ k C)
    (hreal : Realizes ρ Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)) atTop (nhds (haarMeasure Q a)) :=
  varying_rule_log_density Q a (fun _ => ρ) A k C
    (fun pe => if Nat.Prime pe.1 ∧ 2 ≤ pe.2 then
      (paletteCard ρ pe.1 pe.2 : ℝ) / ((pe.1 ^ pe.2 : ℕ) : ℝ) else 0)
    hQ hC (fun _ => hpal) (fun _ => hcont) hpow
    (fun _ p e hp he => by simp [hp, he])
    (fun _ q hq => hreal q (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2)

/-- Main theorem of `25/9kdyj4` (survivor set): logarithmic density of `(delayedHit Q a)ᶜ` equals
`1 - haarMeasure Q a`. -/
theorem main_survivor_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hC : 1 ≤ C)
    (hpal : HasBoundedPrimePalette ρ A)
    (hpow : HasSummablePowerPalette ρ)
    (hcont : HasBoundedContinuations ρ k C)
    (hreal : Realizes ρ Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)ᶜ) atTop (nhds (1 - haarMeasure Q a)) := by
  simp_rw [logMass_compl_eq]
  exact tendsto_logMass_univ.sub (main_log_density Q a ρ A k C hQ hC hpal hpow hcont hreal)

/-- Main theorem of `25/9kdyj4`: lower natural density of `delayedHit Q a` equals
`haarMeasure Q a`. -/
theorem main_lower_nat_density (Q : Set ℕ) (a : ℕ → ℤ)
    (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hC : 1 ≤ C)
    (hpal : HasBoundedPrimePalette ρ A)
    (hpow : HasSummablePowerPalette ρ)
    (hcont : HasBoundedContinuations ρ k C)
    (hreal : Realizes ρ Q a) :
    liminf (fun X => natMass X (delayedHit Q a)) atTop = haarMeasure Q a :=
  lower_nat_eq_of_strict_subset
    (fun _ ⟨hn1, q, hq, hlt, hm⟩ => ⟨hn1, q, hq, hlt.le, hm⟩)
    (main_log_density Q a ρ A k C hQ hC hpal hpow hcont hreal)

/-- Strict-delay (`q < n`) counterpart of `main_log_density`. -/
theorem strictDelayed_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hC : 1 ≤ C)
    (hpal : HasBoundedPrimePalette ρ A)
    (hpow : HasSummablePowerPalette ρ)
    (hcont : HasBoundedContinuations ρ k C)
    (hreal : Realizes ρ Q a) :
    Tendsto (fun X => logMass X (strictDelayedHit Q a)) atTop (nhds (haarMeasure Q a)) :=
  tendsto_strict_of_delayed (main_log_density Q a ρ A k C hQ hC hpal hpow hcont hreal)

/-- Strict-delay (`q < n`) counterpart of `main_survivor_log_density`. -/
theorem strictDelayed_survivor_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hC : 1 ≤ C)
    (hpal : HasBoundedPrimePalette ρ A)
    (hpow : HasSummablePowerPalette ρ)
    (hcont : HasBoundedContinuations ρ k C)
    (hreal : Realizes ρ Q a) :
    Tendsto (fun X => logMass X (strictDelayedHit Q a)ᶜ) atTop (nhds (1 - haarMeasure Q a)) := by
  simp_rw [logMass_compl_eq]
  exact tendsto_logMass_univ.sub
    (strictDelayed_log_density Q a ρ A k C hQ hC hpal hpow hcont hreal)

/-- Strict-delay (`q < n`) counterpart of `main_lower_nat_density`. -/
theorem strictDelayed_lower_nat_density (Q : Set ℕ) (a : ℕ → ℤ)
    (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hC : 1 ≤ C)
    (hpal : HasBoundedPrimePalette ρ A)
    (hpow : HasSummablePowerPalette ρ)
    (hcont : HasBoundedContinuations ρ k C)
    (hreal : Realizes ρ Q a) :
    liminf (fun X => natMass X (strictDelayedHit Q a)) atTop = haarMeasure Q a :=
  lower_nat_eq_of_strict_subset Set.Subset.rfl
    (strictDelayed_log_density Q a ρ A k C hQ hC hpal hpow hcont hreal)

/-! ### 5. Section 1 corollaries (finite-control machines and uniformly bounded palettes) -/

private lemma drop_lastK_append {α : Type*} (k : ℕ) (l₁ l₂ : List α) (h₂ : l₂.length ≤ k) :
    (l₁.drop (l₁.length - k) ++ l₂).drop ((l₁.drop (l₁.length - k) ++ l₂).length - k) =
      (l₁ ++ l₂).drop ((l₁ ++ l₂).length - k) := by
  by_cases h1 : l₁.length ≤ k
  · have hd : l₁.length - k = 0 := by omega
    rw [hd, List.drop_zero]
  · have hlen1 : (l₁.drop (l₁.length - k)).length = k := by rw [List.length_drop]; omega
    rw [List.length_append, hlen1, Nat.add_sub_cancel_left,
      List.length_append,
      List.drop_append_of_le_length (by rw [hlen1]; exact h₂), List.drop_drop,
      List.drop_append_of_le_length (by omega)]
    congr 2; omega

/-- A deterministic rule maintaining a finite control state `S` and the last `k` prime powers
read satisfies `HasBoundedContinuations ρ k (Fintype.card S)`. -/
theorem finite_control_hasBoundedContinuations {S : Type} [Fintype S] (s₀ : S) (k : ℕ)
    (step : S → List (ℕ × ℕ) → ℕ → ℕ → S)
    (out : S → List (ℕ × ℕ) → ℕ → ℕ → ℤ) :
    HasBoundedContinuations
      (fun h p e =>
        let st := h.foldl
          (fun acc pe =>
            let nxt := acc.2 ++ [pe]
            (step acc.1 acc.2 pe.1 pe.2, nxt.drop (nxt.length - k)))
          (s₀, [])
        out st.1 st.2 p e)
      k (Fintype.card S) := by
  let δ : S × List (ℕ × ℕ) → ℕ × ℕ → S × List (ℕ × ℕ) := fun acc pe =>
    let nxt := acc.2 ++ [pe]
    (step acc.1 acc.2 pe.1 pe.2, nxt.drop (nxt.length - k))
  have hbuf : ∀ h : List (ℕ × ℕ), (h.foldl δ (s₀, [])).2 = h.drop (h.length - k) := by
    intro h
    induction h using List.reverseRecOn with
    | nil => simp
    | append_singleton l x ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [δ]
      rw [ih]
      by_cases hk : k = 0
      · subst hk; simp
      · exact drop_lastK_append k l [x] (by simp; omega)
  intro z G _ hGk _
  let Gpp : List (ℕ × ℕ) := G.map (fun q => (q, 1))
  let contOf : S → List ℕ → List ℕ := fun s u =>
    if IsDecPrimeWord u ∧ ∀ p ∈ u, p ≤ z then
      (List.range u.length).map fun j =>
        let p := u.getD j 0
        let st := ((u.take j).map (fun q => (q, 1))).foldl δ (s, Gpp)
        ((out st.1 st.2 p 1) % ((p ^ 1 : ℕ) : ℤ)).toNat
    else []
  refine ⟨Finset.univ.image contOf, Finset.card_image_le, fun h' _ _ => ?_⟩
  let s : S := ((h'.map (fun q => (q, 1)) ++ Gpp).foldl δ (s₀, [])).1
  refine Finset.mem_image.mpr ⟨s, Finset.mem_univ s, ?_⟩
  have hst_eq : ((h' ++ G).map (fun q => (q, 1))).foldl δ (s₀, []) = (s, Gpp) := by
    apply Prod.ext
    · simp [s, Gpp, List.map_append]
    · rw [hbuf]
      have hlen : ((h' ++ G).map (fun q => (q, 1))).length = h'.length + k := by
        simp [hGk]
      rw [hlen, Nat.add_sub_cancel, List.map_append,
        List.drop_append_of_le_length (by simp)]
      simp [Gpp]
  funext u
  simp only [contOf, continuation, emittedDigit]
  split_ifs
  · refine List.map_congr_left fun j _ => ?_
    have hfold : ((h' ++ G ++ u.take j).map (fun q => (q, 1))).foldl δ (s₀, []) =
        ((u.take j).map (fun q => (q, 1))).foldl δ (s, Gpp) := by
      rw [List.map_append, List.foldl_append, hst_eq]
    have hfold' := congrArg (fun st => ((out st.1 st.2 (u.getD j 0) 1) % (((u.getD j 0) ^ 1 : ℕ) : ℤ)).toNat) hfold
    exact hfold'.symm
  · rfl

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, r ^ j ≤ (1 - r)⁻¹ := by
  have hpos : 0 < 1 - r := by linarith
  rw [inv_eq_one_div, le_div_iff₀ hpos]
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul]
    have hmul : ∑ j ∈ Finset.range n, r ^ j * (1 - r) = 1 - r ^ n := by
      clear ih
      induction n with
      | zero => simp
      | succ k ihk => rw [Finset.sum_range_succ, ihk, pow_succ]; ring
    rw [Finset.sum_mul] at ih ⊢
    rw [hmul]
    nlinarith [pow_nonneg hr0 n]

private lemma sum_Icc_telescope (N : ℕ) :
    ∑ p ∈ Finset.Icc 2 N, (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹) ≤ 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : n + 1 < 2
    · have : Finset.Icc 2 (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp [this]
    · by_cases hn1 : n = 1
      · subst hn1; norm_num
      · have h2 : 2 ≤ n := by omega
        have hind : ∀ m : ℕ, 2 ≤ m →
            ∑ p ∈ Finset.Icc 2 m, (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹) = 1 - (m : ℝ)⁻¹ := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ k hk ihk =>
            have hu : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
              ext x; simp; omega
            rw [hu, Finset.sum_insert (by simp), ihk]
            push_cast; ring
        rw [hind (n + 1) (by omega)]
        have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith

/-- If a rule has uniformly bounded palettes (`r_{p,e} ≤ K` for all prime powers `p^e`),
then it automatically satisfies both halves of condition `(1)`. -/
theorem uniform_palette_bound_implies_cond1 (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (K : ℕ)
    (hK : ∀ p e, Nat.Prime p → 1 ≤ e → paletteCard ρ p e ≤ K) :
    (∃ A : ℝ, 0 ≤ A ∧ HasBoundedPrimePalette ρ A) ∧ HasSummablePowerPalette ρ := by
  constructor
  · have h2c : (1 : ℝ) ≤ 2 * cMert := by norm_num [cMert]
    have hlog2c : 0 ≤ Real.log (2 * cMert) := Real.log_nonneg h2c
    refine ⟨(K : ℝ) * Real.log (2 * cMert), mul_nonneg (Nat.cast_nonneg K) hlog2c, fun v hv => ?_⟩
    have hv0 : (0 : ℝ) < v := by linarith
    have hv2 : v ≤ v ^ 2 := by nlinarith
    have hlogv : 0 < Real.log v := Real.log_pos (by linarith)
    have hprod_ge := prod_one_sub_inv_primesIoc_ge hv hv2
    have hprod_le : ∏ p ∈ primesIoc v (v ^ 2), (1 - (p : ℝ)⁻¹) ≤
        Real.exp (- ∑ p ∈ primesIoc v (v ^ 2), (p : ℝ)⁻¹) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => by
        linarith [Real.add_one_le_exp (-(p : ℝ)⁻¹)])
      have h2 := (prime_of_mem_primesIoc hp).two_le
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ p))
      linarith
    have hlhs : (2 * cMert)⁻¹ = Real.log v / (cMert * Real.log (v ^ 2)) := by
      rw [Real.log_pow, Nat.cast_ofNat]
      have hcm := cMert_pos
      field_simp [hlogv.ne', hcm.ne']
    have hsum_le : ∑ p ∈ primesIoc v (v ^ 2), (p : ℝ)⁻¹ ≤ Real.log (2 * cMert) := by
      have h1 : (2 * cMert)⁻¹ ≤ Real.exp (- ∑ p ∈ primesIoc v (v ^ 2), (p : ℝ)⁻¹) := by
        linarith [hlhs]
      have h2 := Real.log_le_log (inv_pos.mpr (by linarith)) h1
      rw [Real.log_inv, Real.log_exp] at h2
      linarith
    calc ∑ p ∈ (Finset.Ioc ⌊v⌋₊ ⌊v ^ 2⌋₊).filter Nat.Prime, (paletteCard ρ p 1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ primesIoc v (v ^ 2), (K : ℝ) * (p : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast hK p 1 (Finset.mem_filter.mp hp).2 le_rfl) (by positivity)
      _ = (K : ℝ) * ∑ p ∈ primesIoc v (v ^ 2), (p : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (K : ℝ) * Real.log (2 * cMert) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg K)
  · let f : ℕ × ℕ → ℝ := fun pe =>
      if Nat.Prime pe.1 ∧ 2 ≤ pe.2 then
        (paletteCard ρ pe.1 pe.2 : ℝ) / ((pe.1 ^ pe.2 : ℕ) : ℝ)
      else 0
    have hf_nn : ∀ pe, 0 ≤ f pe := fun pe => by dsimp [f]; split_ifs <;> positivity
    have hf_bdd : ∀ s : Finset (ℕ × ℕ), ∑ pe ∈ s, f pe ≤ (K : ℝ) := by
      intro s
      set N := max 2 (s.sup Prod.fst)
      set E := max 2 (s.sup Prod.snd)
      let g : ℕ × ℕ → ℝ := fun pe =>
        if 2 ≤ pe.1 ∧ 2 ≤ pe.2 then (K : ℝ) * ((pe.1 : ℝ)⁻¹ ^ pe.2) else 0
      have hfg : ∀ pe, f pe ≤ g pe := fun pe => by
        dsimp [f, g]
        split_ifs with h1 h2 h2
        · rw [div_eq_mul_inv, Nat.cast_pow, inv_pow]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast hK pe.1 pe.2 h1.1 (by omega)) (by positivity)
        · exact absurd ⟨h1.1.two_le, h1.2⟩ h2
        · positivity
        · exact le_rfl
      have hs_sub : s.filter (fun pe => 2 ≤ pe.1 ∧ 2 ≤ pe.2) ⊆
          Finset.Icc 2 N ×ˢ Finset.Icc 2 E := fun pe hpe => by
        rcases Finset.mem_filter.mp hpe with ⟨hps, h1, h2⟩
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨h1, (Finset.le_sup (f := Prod.fst) hps).trans (le_max_right _ _)⟩,
           Finset.mem_Icc.mpr ⟨h2, (Finset.le_sup (f := Prod.snd) hps).trans (le_max_right _ _)⟩⟩
      have hgeom : ∀ p ∈ Finset.Icc 2 N,
          ∑ e ∈ Finset.Icc 2 E, (p : ℝ)⁻¹ ^ e ≤ ((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹ := by
        intro p hp
        have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
        have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp2
        have hbij : ∑ e ∈ Finset.Icc 2 E, (p : ℝ)⁻¹ ^ e =
            (p : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range (E - 1), (p : ℝ)⁻¹ ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun e _ => e - 2)
            (fun e he => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp he; omega))
            (fun a ha b hb h => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
            (fun j hj => ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega,
              by have := Finset.mem_range.mp hj; have : 2 ≤ E := le_max_left _ _; omega⟩,
              Nat.add_sub_cancel j 2⟩)
            (fun e he => by
              rw [← pow_add]
              congr 1
              have := (Finset.mem_Icc.mp he).1; omega)
        rw [hbij]
        have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        have h1 := mul_le_mul_of_nonneg_left (geom_sum_le_inv (by positivity) hr1 (E - 1))
          (by positivity : 0 ≤ (p : ℝ)⁻¹ ^ 2)
        have hid : (p : ℝ)⁻¹ ^ 2 * (1 - (p : ℝ)⁻¹)⁻¹ = ((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹ := by
          have hp0 : (p : ℝ) ≠ 0 := by linarith
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have h1p : 1 - (p : ℝ)⁻¹ ≠ 0 := by linarith
          field_simp [hp0, hp1, h1p]; ring
        linarith
      calc ∑ pe ∈ s, f pe
          ≤ ∑ pe ∈ s, g pe := Finset.sum_le_sum fun pe _ => hfg pe
        _ = ∑ pe ∈ s.filter (fun pe => 2 ≤ pe.1 ∧ 2 ≤ pe.2), (K : ℝ) * ((pe.1 : ℝ)⁻¹ ^ pe.2) := by
            rw [Finset.sum_filter]
        _ ≤ ∑ pe ∈ Finset.Icc 2 N ×ˢ Finset.Icc 2 E, (K : ℝ) * ((pe.1 : ℝ)⁻¹ ^ pe.2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => by positivity
        _ = (K : ℝ) * ∑ p ∈ Finset.Icc 2 N, ∑ e ∈ Finset.Icc 2 E, (p : ℝ)⁻¹ ^ e := by
            rw [Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
        _ ≤ (K : ℝ) * ∑ p ∈ Finset.Icc 2 N, (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hgeom) (Nat.cast_nonneg K)
        _ ≤ (K : ℝ) * 1 := mul_le_mul_of_nonneg_left (sum_Icc_telescope N) (Nat.cast_nonneg K)
        _ = (K : ℝ) := mul_one _
    exact ⟨⨆ s : Finset (ℕ × ℕ), ∑ pe ∈ s, f pe,
      tendsto_atTop_ciSup
        (fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h fun pe _ _ => hf_nn pe)
        ⟨(K : ℝ), by rintro _ ⟨s, rfl⟩; exact hf_bdd s⟩⟩

end Erdos25Kdyj4
