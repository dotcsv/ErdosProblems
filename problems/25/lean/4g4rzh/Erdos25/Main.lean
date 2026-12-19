/-
Copyright 2026 Formalization of Erdős Problem 25 (Main Theorem and Density Deductions).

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
public import Erdos25.Prob
public import Erdos25.Geo
public import Erdos25.Sec3
public import Erdos25.Sec4
public import Erdos25.Sec5
public import Erdos25.Sec6
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 1: Main Theorems of `25/4g4rzh`

Deduces all statements in Section 1 of DotCSV's note
*Logarithmic density for delayed congruences with a common profinite center* (`25/4g4rzh`)
unconditionally from `Erdos25Sec6.main_finite_estimate_c`:

1. The finite quantitative estimate `(1)` (`finite_tail_estimate`) and its zero-tail case
   (`finite_tail_estimate_zero`).
2. Existence of logarithmic density `μ(U)` for every compatible delayed-congruence system
   (`single_center_log_density`), `1 - μ(U)` for its survivor set
   (`single_center_survivor_log_density`), and lower natural density `μ(U)`
   (`single_center_lower_nat_density`).
3. The same three conclusions for any fixed finite union of compatible systems
   (`finite_union_log_density`, `finite_union_survivor_log_density`,
   `finite_union_lower_nat_density`).
-/

@[expose] public section

open scoped BigOperators ENNReal Classical
open Filter Topology
open Erdos25Arith Erdos25Smooth Erdos25Geo Erdos25Sec3 Erdos25Sec6

namespace Erdos25Main

/-! ### 1. Public mathematical definitions (duplicated verbatim in `Challenge.lean`) -/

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

lemma card_filter_range_shift {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) (c : ℕ) :
    ((Finset.range M).filter (fun n => n + c ∈ E)).card =
      ((Finset.range M).filter (fun n => n ∈ E)).card := by
  refine Finset.card_bij (fun n _ => (n + c) % M)
    (fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨_, hne⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM),
        (hE (n + c) ((n + c) % M) (Nat.mod_mod _ _).symm).mp hne⟩)
    (fun x hx y hy hmod => by
      have hxM := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hyM := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have h1 : x + c ≡ y + c [MOD M] := hmod
      have h2 : x ≡ y [MOD M] := Nat.ModEq.add_right_cancel' c h1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hxM, Nat.mod_eq_of_lt hyM] at h2)
    (fun r hr => by
      rcases Finset.mem_filter.mp hr with ⟨hrM, hre⟩
      have hrlt := Finset.mem_range.mp hrM
      let t := (M + r - c % M) % M
      have hclt := Nat.mod_lt c hM
      have hcd := Nat.div_add_mod c M
      have hmod : (t + c) % M = r := by
        calc (t + c) % M = ((M + r - c % M) + c) % M := Nat.ModEq.add_right c (Nat.mod_modEq _ M)
          _ = (r + M * (c / M + 1)) % M := by congr 1; rw [Nat.mul_add, mul_one]; omega
          _ = r := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM),
        (hE r (t + c) (by rw [hmod, Nat.mod_eq_of_lt hrlt])).mp hre⟩, hmod⟩)

private lemma prod_dvd_of_nat_coprime {s : Finset ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hcop : (s : Set ℕ).Pairwise fun a b => (f a).Coprime (f b))
    (hdvd : ∀ a ∈ s, f a ∣ m) : (∏ a ∈ s, f a) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hc : (f a).Coprime (∏ b ∈ t, f b) := by
      have hpw : ∀ b ∈ t, (f a).Coprime (f b) := fun b hb =>
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
      clear ih hcop hdvd ha
      induction t using Finset.induction_on with
      | empty => simp
      | insert b u hbu ihu =>
        rw [Finset.prod_insert hbu]
        exact (hpw b (Finset.mem_insert_self b u)).mul_right
          (ihu fun c hc' => hpw c (Finset.mem_insert_of_mem hc'))
    exact hc.mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a t))
      (ih (hcop.mono (Finset.subset_insert a t)) fun b hb =>
        hdvd b (Finset.mem_insert_of_mem hb))

lemma tailHaar_eq_tauENN_toReal {X c : ℕ} {Q Q₀ : Finset ℕ} {a : ℕ → ℤ}
    (hQ : ∀ q ∈ Q, 1 ≤ q ∧ q ≤ X) (hsub : Q₀ ⊆ Q)
    (hc : ∀ q ∈ Q, (-(c : ℤ)) ≡ a q [ZMOD q]) :
    tailHaar Q Q₀ a = (tauENN X Q Q₀).toReal := by
  have hun : Q ∪ Q₀ = Q := Finset.union_eq_left.mpr hsub
  set S := Nat.primesLE X
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ hp => (Nat.mem_primesLE.mp hp).2
  set M := ∏ p ∈ S, p ^ X
  have hM1 : 1 ≤ M := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos X
  have hq_dvd_M : ∀ q ∈ Q, q ∣ M := by
    intro q hq
    rcases hQ q hq with ⟨hq1, hqX⟩
    rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
    intro p
    by_cases hpr : Nat.Prime p
    · rw [factorization_prod_primes S hS (fun _ => X) p]
      by_cases hpS : p ∈ S
      · simp only [hpS, ↓reduceIte]
        have hpow : 2 ^ q.factorization p ≤ p ^ q.factorization p := Nat.pow_le_pow_left hpr.two_le _
        have hd : p ^ q.factorization p ≤ q := Nat.le_of_dvd hq1 (Nat.ordProj_dvd q p)
        exact (Nat.lt_two_pow_self (n := q.factorization p)).le.trans (hpow.trans (hd.trans hqX))
      · simp only [hpS, ↓reduceIte]
        exact le_of_eq (factorization_eq_zero_of_not_mem (isSmooth_of_le hq1 hqX) hpS)
    · rw [Nat.factorization_eq_zero_of_not_prime q hpr]; exact Nat.zero_le _
  have hL1 : 1 ≤ Q.lcm id := lcm_id_pos fun q hq => (hQ q hq).1
  rcases Finset.lcm_dvd hq_dvd_M with ⟨d, hd⟩
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hd
    omega
  have hth : tailHaar Q Q₀ a = periodicDensityOf M (fullCong Q a \ fullCong Q₀ a) := by
    unfold tailHaar; rw [hun, hd, mul_comm]
    exact (periodicDensityOf_mul_eq hL1 hd1
      (isPeriodic_sdiff (isPeriodic_fullCong fun q hq => Finset.dvd_lcm hq)
        (isPeriodic_fullCong fun q hq => Finset.dvd_lcm (hsub hq)))).symm
  have hmem_iff : ∀ q ∈ Q, ∀ n : ℕ, ((n : ℤ) ≡ a q [ZMOD q]) ↔ q ∣ n + c := by
    intro q hq n
    constructor
    · intro h
      have h1 : (n : ℤ) ≡ -(c : ℤ) [ZMOD q] := h.trans (hc q hq).symm
      rw [Int.modEq_iff_dvd] at h1
      have h2 : (q : ℤ) ∣ ((n + c : ℕ) : ℤ) := by
        rcases h1 with ⟨t, ht⟩; exact ⟨-t, by push_cast; linarith⟩
      exact_mod_cast h2
    · intro h
      have h1 : (n : ℤ) ≡ -(c : ℤ) [ZMOD q] := by
        rw [Int.modEq_iff_dvd]
        rcases h with ⟨t, ht⟩
        have ht' : (n : ℤ) + c = q * t := by exact_mod_cast ht
        exact ⟨-(t : ℤ), by linarith⟩
      exact h1.trans (hc q hq)
  have hper_tf : IsPeriodic M {m : ℕ | testF Q Q₀ m = true} := by
    intro x y hxy
    simp only [Set.mem_ofPred_eq, testF_eq_true_iff]
    have hd_iff : ∀ q ∈ Q, q ∣ x ↔ q ∣ y := fun q hq =>
      (Nat.ModEq.of_dvd (hq_dvd_M q hq) hxy).dvd_iff dvd_rfl
    constructor
    · rintro ⟨⟨q, hq, hqx⟩, hno⟩; exact ⟨⟨q, hq, (hd_iff q hq).mp hqx⟩, fun r hr hry => hno r hr ((hd_iff r (hsub hr)).mpr hry)⟩
    · rintro ⟨⟨q, hq, hqy⟩, hno⟩; exact ⟨⟨q, hq, (hd_iff q hq).mpr hqy⟩, fun r hr hrx => hno r hr ((hd_iff r (hsub hr)).mp hrx)⟩
  have hcard_eq : ((Finset.range M).filter (fun n => n ∈ fullCong Q a \ fullCong Q₀ a)).card =
      ((Finset.range M).filter (fun m => testF Q Q₀ m = true)).card := by
    have hsh := card_filter_range_shift hM1 hper_tf c
    simp only [Set.mem_ofPred_eq] at hsh
    rw [← hsh]
    congr 1; ext n; simp only [Finset.mem_filter, Set.mem_sdiff, fullCong, Set.mem_ofPred_eq,
      testF_eq_true_iff, not_exists, not_and]
    refine and_congr_right fun _ => and_congr ?_ ?_
    · exact exists_congr fun q => and_congr_right fun hq => hmem_iff q hq n
    · exact forall_congr' fun r => imp_congr_right fun hr => not_congr (hmem_iff r (hsub hr) n)
  have hpg := periodicDensity_eq_geoWeight hS X (fun m => testF Q Q₀ m = true) (fun x y hxy => by
    simp only [testF_eq_true_iff]
    have hd_iff : ∀ q ∈ Q, q ∣ x ↔ q ∣ y := by
      intro q hq
      rcases hQ q hq with ⟨hq1, hqX⟩
      have hq_sm : IsSmooth S q := isSmooth_of_le hq1 hqX
      have hprod : q = ∏ p ∈ S, p ^ q.factorization p := (restrictSmooth_eq_self hS hq_sm).symm
      constructor <;> intro hdiv
      · rw [hprod]
        refine prod_dvd_of_nat_coprime (fun p hp p' hp' hne =>
          ((Nat.coprime_primes (hS p hp) (hS p' hp')).mpr hne).pow _ _) fun p hp => ?_
        have hpa : q.factorization p ≤ X := by
          have hpow : 2 ^ q.factorization p ≤ p ^ q.factorization p := Nat.pow_le_pow_left (hS p hp).two_le _
          exact (Nat.lt_two_pow_self (n := q.factorization p)).le.trans
            (hpow.trans ((Nat.le_of_dvd hq1 (Nat.ordProj_dvd q p)).trans hqX))
        exact (hxy p hp _ hpa).mp ((Nat.ordProj_dvd q p).trans hdiv)
      · rw [hprod]
        refine prod_dvd_of_nat_coprime (fun p hp p' hp' hne =>
          ((Nat.coprime_primes (hS p hp) (hS p' hp')).mpr hne).pow _ _) fun p hp => ?_
        have hpa : q.factorization p ≤ X := by
          have hpow : 2 ^ q.factorization p ≤ p ^ q.factorization p := Nat.pow_le_pow_left (hS p hp).two_le _
          exact (Nat.lt_two_pow_self (n := q.factorization p)).le.trans
            (hpow.trans ((Nat.le_of_dvd hq1 (Nat.ordProj_dvd q p)).trans hqX))
        exact (hxy p hp _ hpa).mpr ((Nat.ordProj_dvd q p).trans hdiv)
    constructor
    · rintro ⟨⟨q, hq, hqx⟩, hno⟩; exact ⟨⟨q, hq, (hd_iff q hq).mp hqx⟩, fun r hr hry => hno r hr ((hd_iff r (hsub hr)).mpr hry)⟩
    · rintro ⟨⟨q, hq, hqy⟩, hno⟩; exact ⟨⟨q, hq, (hd_iff q hq).mpr hqy⟩, fun r hr hrx => hno r hr ((hd_iff r (hsub hr)).mp hrx)⟩)
  rw [hth]
  have htau : tauENN X Q Q₀ = (((Finset.range (∏ p ∈ S, p ^ X)).filter (fun m => testF Q Q₀ m = true)).card : ℝ≥0∞) /
      ((∏ p ∈ S, p ^ X : ℕ) : ℝ≥0∞) := by
    unfold tauENN; convert hpg.symm
  rw [htau, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  unfold periodicDensityOf
  have hcard_c : (((Finset.range M).filter (fun n => n ∈ fullCong Q a \ fullCong Q₀ a)).card : ℝ) / (M : ℝ) =
      (((Finset.range M).filter (fun m => testF Q Q₀ m = true)).card : ℝ) / (M : ℝ) :=
    congrArg (fun k : ℕ => (k : ℝ) / (M : ℝ)) hcard_eq
  convert hcard_c

lemma logMass_eq_nuX_toReal {X : ℕ} (hX : 2 ≤ X) (E : Set ℕ) :
    logMass X E = (nuX X (fun n => n ∈ E)).toReal := by
  unfold logMass nuX
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ENNReal.toReal_ofReal (by positivity), mul_inv, mul_comm]

/-- Finite quantitative estimate `(1)` of `25/4g4rzh` with an explicit absolute constant. -/
theorem finite_tail_estimate :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X Y : ℕ) (Q Q₀ : Finset ℕ) (a : ℕ → ℤ),
        2 ≤ X → 2 ≤ Y → Y ≤ X → (Real.log (Y : ℝ)) ^ 2 ≤ Real.log (X : ℝ) →
        (∀ q ∈ Q, 1 ≤ q ∧ q ≤ X) → Q₀ ⊆ Q → (∀ r ∈ Q₀, r ≤ Y) →
        IsCompatible (Q : Set ℕ) a →
        logMass X (delayedHit (Q : Set ℕ) a \ fullCong Q₀ a) ≤
          C * tailHaar Q Q₀ a * Real.log (Real.exp 1 / tailHaar Q Q₀ a) := by
  refine ⟨cMainConst, cMainConst_pos, fun X Y Q Q₀ a hX hY _ hYX hQ hsub hQ₀_le hcompat => ?_⟩
  rcases exists_neg_crt Q (fun q hq => (hQ q hq).1) a (fun q hq r hr => hcompat q hq r hr) with ⟨c, _, hc⟩
  have hτ_eq := tailHaar_eq_tauENN_toReal hQ hsub hc
  have hmem_iff : ∀ q ∈ Q, ∀ n : ℕ, ((n : ℤ) ≡ a q [ZMOD q]) ↔ q ∣ n + c := by
    intro q hq n
    constructor
    · intro h
      have h1 : (n : ℤ) ≡ -(c : ℤ) [ZMOD q] := h.trans (hc q hq).symm
      rw [Int.modEq_iff_dvd] at h1
      rcases h1 with ⟨t, ht⟩
      exact_mod_cast (show (q : ℤ) ∣ ((n + c : ℕ) : ℤ) from ⟨-t, by push_cast; linarith⟩)
    · intro h
      have h1 : (n : ℤ) ≡ -(c : ℤ) [ZMOD q] := by
        rw [Int.modEq_iff_dvd]; rcases h with ⟨t, ht⟩
        have ht' : (n : ℤ) + c = q * t := by exact_mod_cast ht
        exact ⟨-(t : ℤ), by linarith⟩
      exact h1.trans (hc q hq)
  have hest := main_finite_estimate_c (c := c) (Q := Q) hX hY hYX hQ₀_le (fun r hr => (hQ r (hsub hr)).1)
  have hnu_eq : nuX X (fun n => n ∈ delayedHit (Q : Set ℕ) a \ fullCong Q₀ a) = nuX X (inTail Q Q₀ c) := by
    refine le_antisymm (nuX_mono fun n _ _ ⟨⟨hn1, q, hq, hqn, hm⟩, hno⟩ =>
      ⟨hn1, ⟨q, hq, hqn, (hmem_iff q hq n).mp hm⟩, fun r hr hrd => hno ⟨r, hr, (hmem_iff r (hsub hr) n).mpr hrd⟩⟩)
      (nuX_mono fun n _ _ ⟨hn1, ⟨q, hq, hqn, hqd⟩, hno⟩ =>
      ⟨⟨hn1, q, hq, hqn, (hmem_iff q hq n).mpr hqd⟩, fun ⟨r, hr, hrm⟩ => hno r hr ((hmem_iff r (hsub hr) n).mp hrm)⟩)
  rw [logMass_eq_nuX_toReal hX, hnu_eq, hτ_eq]
  have hτ_nn : 0 ≤ (tauENN X Q Q₀).toReal := ENNReal.toReal_nonneg
  have hτ_le1 : (tauENN X Q Q₀).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one]; unfold tauENN
    convert tsum_geoWeight_le_one (S := Nat.primesLE X) (fun _ hp => (Nat.mem_primesLE.mp hp).2)
      (fun m => testF Q Q₀ m = true))
  have hrhs_nn : 0 ≤ cMainConst * (tauENN X Q Q₀).toReal * Real.log (Real.exp 1 / (tauENN X Q Q₀).toReal) := by
    by_cases h0 : (tauENN X Q Q₀).toReal = 0
    · simp [h0]
    · have hpos : 0 < (tauENN X Q Q₀).toReal := lt_of_le_of_ne hτ_nn (Ne.symm h0)
      have hL := log_exp_div_ge_one hpos hτ_le1
      have hC := cMainConst_pos
      positivity
  exact ENNReal.toReal_le_of_le_ofReal hrhs_nn hest

/-- Explicit zero-tail statement for `(1)`: when `tailHaar Q Q₀ a = 0`, the mass vanishes. -/
theorem finite_tail_estimate_zero {X : ℕ} {Q Q₀ : Finset ℕ} {a : ℕ → ℤ}
    (hX : 2 ≤ X) (hQ : ∀ q ∈ Q, 1 ≤ q ∧ q ≤ X) (hsub : Q₀ ⊆ Q)
    (hcompat : IsCompatible (Q : Set ℕ) a) (hzero : tailHaar Q Q₀ a = 0) :
    logMass X (delayedHit (Q : Set ℕ) a \ fullCong Q₀ a) = 0 := by
  have hun : Q ∪ Q₀ = Q := Finset.union_eq_left.mpr hsub
  have hM : 1 ≤ Q.lcm id := lcm_id_pos fun q hq => (hQ q hq).1
  unfold tailHaar periodicDensityOf at hzero
  rw [hun, div_eq_zero_iff] at hzero
  have hcard0 : ((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a \ fullCong Q₀ a)).card = 0 := by
    rcases hzero with h | h
    · convert Nat.cast_eq_zero.mp h
    · exact absurd (Nat.cast_eq_zero.mp h) (by omega)
  have hper := isPeriodic_sdiff (isPeriodic_fullCong (a := a) fun q hq => Finset.dvd_lcm hq)
    (isPeriodic_fullCong (a := a) fun q hq => Finset.dvd_lcm (hsub hq))
  have _ := hX; have _ := hcompat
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

/-! ### 4. Periodic natural density and Abel summation to logarithmic density -/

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

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι} {t : ι → Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (sum_union_le_of_nonneg hf).trans (by linarith)

private lemma mul_log_exp_div_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * Real.log (Real.exp 1 / t) ≤ 4 * Real.sqrt t := by
  by_cases h0 : t = 0
  · simp [h0]
  have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr hpos
  have hu : 0 < Real.sqrt (Real.exp 1 / t) := Real.sqrt_pos.mpr (div_pos (Real.exp_pos 1) hpos)
  have hlog := Real.log_le_sub_one_of_pos hu
  rw [Real.log_sqrt (div_nonneg (Real.exp_pos 1).le ht0)] at hlog
  have hlog2 : Real.log (Real.exp 1 / t) ≤ 2 * Real.sqrt (Real.exp 1 / t) := by linarith
  have he4 : Real.exp 1 ≤ 4 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      have hsq : (1 / 2 : ℝ) * (1 / 2) ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
        mul_self_le_mul_self (by norm_num) h1
      rw [← Real.exp_add] at hsq; norm_num at hsq ⊢; linarith
    have h3 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos 1]
  have hsqe : Real.sqrt (Real.exp 1) ≤ 2 := by
    calc Real.sqrt (Real.exp 1) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt he4
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have _ := ht1
  calc t * Real.log (Real.exp 1 / t)
      ≤ t * (2 * Real.sqrt (Real.exp 1 / t)) := mul_le_mul_of_nonneg_left hlog2 ht0
    _ = 2 * Real.sqrt (Real.exp 1) * (t / Real.sqrt t) := by
        rw [Real.sqrt_div (Real.exp_pos 1).le]; ring
    _ = 2 * Real.sqrt (Real.exp 1) * Real.sqrt t := by
        rw [Real.div_sqrt]
    _ ≤ 4 * Real.sqrt t := by nlinarith

/-- Main theorem (finite union): logarithmic density of `⋃_i B_i` equals `μ(⋃_i U_i)`. -/
theorem finite_union_log_density (k : ℕ) (Qs : Fin k → Set ℕ) (as : Fin k → ℕ → ℤ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q) (hcompat : ∀ i, IsCompatible (Qs i) (as i)) :
    Tendsto (fun X => logMass X (unionDelayedHit Qs as)) atTop (nhds (unionHaarMeasure Qs as)) := by
  rcases finite_tail_estimate with ⟨C, hC, hest⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min 1 ((ε / (12 * C * ((k : ℝ) + 1))) ^ 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (sq_pos_of_pos (by positivity))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have htu := (Metric.tendsto_atTop.mp (tendsto_unionPrefixHaar k Qs as)) (ε / 3) (by linarith)
  rcases htu with ⟨Nu, hNu⟩
  have hti : ∀ i : Fin k, ∃ Ni : ℕ, ∀ N, Ni ≤ N →
      haarMeasure (Qs i) (as i) - prefixHaar (truncQ (Qs i) N) (as i) < δ := fun i => by
    rcases (Metric.tendsto_atTop.mp (tendsto_prefixHaar (Qs i) (as i))) δ hδ_pos with ⟨Ni, hNi⟩
    exact ⟨Ni, fun N hN => by linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hNi N hN)).1]⟩
  choose Ni hNi using hti
  set Y : ℕ := max (max 2 Nu) (Finset.univ.sup Ni)
  have hY2 : 2 ≤ Y := le_trans (le_max_left _ _) (le_max_left _ _)
  let Q₀s : Fin k → Finset ℕ := fun i => truncQ (Qs i) Y
  have hQ₀_pos : ∀ i, ∀ q ∈ Q₀s i, 1 ≤ q := fun i q hq =>
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hM0 : 1 ≤ ((Finset.univ : Finset (Fin k)).biUnion Q₀s).lcm id :=
    lcm_id_pos fun q hq => by rcases Finset.mem_biUnion.mp hq with ⟨i, _, hqi⟩; exact hQ₀_pos i q hqi
  have hper0 := isPeriodic_unionFullCong (Qs := Q₀s) (as := as) fun i q hq =>
    Finset.dvd_lcm (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩)
  rcases (Metric.tendsto_atTop.mp (tendsto_logMass_periodic hM0 hper0)) (ε / 3) (by linarith) with ⟨Xp, hXp⟩
  let X₁ : ℕ := max (max Y Xp) (max (Nat.ceil (Real.exp ((Real.log (Y : ℝ)) ^ 2)) + 1)
    (Nat.ceil (Real.exp (3 * (Y : ℝ) / ε)) + 2))
  refine ⟨X₁, fun X hX => ?_⟩
  have hYX_le : Y ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hX2 : 2 ≤ X := hY2.trans hYX_le
  have hXp_le : Xp ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hlogYX : (Real.log (Y : ℝ)) ^ 2 ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp ((Real.log (Y : ℝ)) ^ 2)]
    refine Real.log_le_log (Real.exp_pos _) ?_
    have h1 := Nat.le_ceil (Real.exp ((Real.log (Y : ℝ)) ^ 2))
    have h2 : (Nat.ceil (Real.exp ((Real.log (Y : ℝ)) ^ 2)) : ℝ) + 1 ≤ X := by
      exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
    linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hY_err : (Y : ℝ) / Real.log (X : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hlogX_pos]
    have h1 : 3 * (Y : ℝ) / ε < Real.log (X : ℝ) := by
      rw [← Real.log_exp (3 * (Y : ℝ) / ε)]
      refine Real.log_lt_log (Real.exp_pos _) ?_
      have hc1 := Nat.le_ceil (Real.exp (3 * (Y : ℝ) / ε))
      have hc2 : (Nat.ceil (Real.exp (3 * (Y : ℝ) / ε)) : ℝ) + 2 ≤ X := by
        exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
      linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  have hpref_close := abs_lt.mp (Real.dist_eq _ _ ▸ hXp X hXp_le)
  have hu_le : unionPrefixHaar Q₀s as ≤ unionHaarMeasure Qs as :=
    le_ciSup (f := fun N => unionPrefixHaar (fun i => truncQ (Qs i) N) as)
      ⟨1, by rintro _ ⟨N, rfl⟩; exact unionPrefixHaar_le_one _ _⟩ Y
  have hu_ge : unionHaarMeasure Qs as - ε / 3 < unionPrefixHaar Q₀s as := by
    have := abs_lt.mp (Real.dist_eq _ _ ▸ hNu Y (le_trans (le_max_right _ _) (le_max_left _ _)))
    linarith
  -- Lower bound: `unionFullCong Q₀s as \ [1, Y] ⊆ unionDelayedHit Qs as`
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
  -- Upper bound: `unionDelayedHit Qs as ∩ [1, X] ⊆ unionFullCong Q₀s as ∪ ⋃_i (delayedHit (truncQ X) \ fullCong (truncQ Y))`
  have hub : logMass X (unionDelayedHit Qs as) ≤ logMass X (unionFullCong Q₀s as) + ε / 3 := by
    have hcov : logMass X (unionDelayedHit Qs as) ≤
        logMass X (unionFullCong Q₀s as) +
          ∑ i : Fin k, logMass X (delayedHit ((truncQ (Qs i) X : Finset ℕ) : Set ℕ) (as i) \ fullCong (Q₀s i) (as i)) := by
      unfold logMass
      rw [← Finset.mul_sum, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlogX_pos.le)
      have hsub : (Finset.Icc 1 X).filter (fun n => n ∈ unionDelayedHit Qs as) ⊆
          (Finset.Icc 1 X).filter (fun n => n ∈ unionFullCong Q₀s as) ∪
          Finset.univ.biUnion (fun i : Fin k => (Finset.Icc 1 X).filter (fun n =>
            n ∈ delayedHit ((truncQ (Qs i) X : Finset ℕ) : Set ℕ) (as i) \ fullCong (Q₀s i) (as i))) := by
        intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnI, ⟨i, hn1, q, hqQ, hqn, hm⟩⟩
        by_cases h0 : n ∈ unionFullCong Q₀s as
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, h0⟩)
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨hnI, ⟨hn1, q, ?_, hqn, hm⟩, fun hi0 => h0 ⟨i, hi0⟩⟩⟩)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hQ i q hqQ, hqn.trans (Finset.mem_Icc.mp hnI).2⟩, hqQ⟩)
      have hst : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ∈ unionDelayedHit Qs as), (n : ℝ)⁻¹ ≤
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ∈ unionFullCong Q₀s as), (n : ℝ)⁻¹ +
          ∑ i : Fin k, ∑ n ∈ (Finset.Icc 1 X).filter (fun n =>
            n ∈ delayedHit ((truncQ (Qs i) X : Finset ℕ) : Set ℕ) (as i) \ fullCong (Q₀s i) (as i)), (n : ℝ)⁻¹ :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun n : ℕ => (n : ℝ)⁻¹) fun _ _ _ => by positivity).trans
          ((sum_union_le_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) fun _ => by positivity).trans
            (add_le_add_right (sum_biUnion_le_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) fun _ => by positivity) _))
      convert hst
    refine hcov.trans (add_le_add_right ?_ _)
    have hterm : ∀ i : Fin k,
        logMass X (delayedHit ((truncQ (Qs i) X : Finset ℕ) : Set ℕ) (as i) \ fullCong (Q₀s i) (as i)) ≤
          ε / (3 * ((k : ℝ) + 1)) := by
      intro i
      have hsub_i : Q₀s i ⊆ truncQ (Qs i) X := fun q hq => by
        rcases Finset.mem_filter.mp hq with ⟨hqI, hqQ⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqI).1, (Finset.mem_Icc.mp hqI).2.trans hYX_le⟩, hqQ⟩
      have hQi : ∀ q ∈ truncQ (Qs i) X, 1 ≤ q ∧ q ≤ X := fun q hq => Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      have he := hest X Y (truncQ (Qs i) X) (Q₀s i) (as i) hX2 hY2 hYX_le hlogYX hQi hsub_i
        (fun r hr => (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2)
        (fun q hq r hr => hcompat i q (Finset.mem_filter.mp hq).2 r (Finset.mem_filter.mp hr).2)
      set t := tailHaar (truncQ (Qs i) X) (Q₀s i) (as i)
      have ht0 : 0 ≤ t := periodicDensityOf_nonneg _ _
      have ht_le_δ : t ≤ δ := by
        rw [show t = prefixHaar (truncQ (Qs i) X) (as i) - prefixHaar (Q₀s i) (as i) from
          tailHaar_eq_sub (fun q hq => (hQi q hq).1) hsub_i]
        have hsup : prefixHaar (truncQ (Qs i) X) (as i) ≤ haarMeasure (Qs i) (as i) :=
          le_ciSup (f := fun N => prefixHaar (truncQ (Qs i) N) (as i))
            ⟨1, by rintro _ ⟨N, rfl⟩; exact prefixHaar_le_one _ _⟩ X
        have hY_ge : Ni i ≤ Y := le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)
        linarith [hNi i Y hY_ge]
      have hsq : Real.sqrt t ≤ ε / (12 * C * ((k : ℝ) + 1)) := by
        calc Real.sqrt t ≤ Real.sqrt δ := Real.sqrt_le_sqrt ht_le_δ
          _ ≤ Real.sqrt ((ε / (12 * C * ((k : ℝ) + 1))) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
          _ = ε / (12 * C * ((k : ℝ) + 1)) := Real.sqrt_sq (by positivity)
      calc _ ≤ C * (t * Real.log (Real.exp 1 / t)) := by linarith
        _ ≤ C * (4 * Real.sqrt t) := mul_le_mul_of_nonneg_left (mul_log_exp_div_le ht0 (ht_le_δ.trans hδ_le1)) hC.le
        _ ≤ C * (4 * (ε / (12 * C * ((k : ℝ) + 1)))) := by nlinarith
        _ = ε / (3 * ((k : ℝ) + 1)) := by field_simp [hC.ne', show (k : ℝ) + 1 ≠ 0 by positivity]; ring
    calc ∑ i : Fin k, logMass X (delayedHit ((truncQ (Qs i) X : Finset ℕ) : Set ℕ) (as i) \ fullCong (Q₀s i) (as i))
        ≤ ∑ _i : Fin k, ε / (3 * ((k : ℝ) + 1)) := Finset.sum_le_sum fun i _ => hterm i
      _ = (k : ℝ) * (ε / (3 * ((k : ℝ) + 1))) := by simp
      _ ≤ ε / 3 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          nlinarith
  rw [Real.dist_eq, abs_lt]
  have hup : periodicDensityOf (((Finset.univ : Finset (Fin k)).biUnion Q₀s).lcm id) (unionFullCong Q₀s as) = unionPrefixHaar Q₀s as := rfl
  rw [hup] at hpref_close
  constructor <;> linarith

/-- Main theorem (finite union, survivor set): logarithmic density of `(⋃_i B_i)ᶜ` equals `1 - μ(⋃_i U_i)`. -/
theorem finite_union_survivor_log_density (k : ℕ) (Qs : Fin k → Set ℕ) (as : Fin k → ℕ → ℤ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q) (hcompat : ∀ i, IsCompatible (Qs i) (as i)) :
    Tendsto (fun X => logMass X (unionDelayedHit Qs as)ᶜ) atTop
      (nhds (1 - unionHaarMeasure Qs as)) := by
  have heq : ∀ X : ℕ, logMass X (unionDelayedHit Qs as)ᶜ =
      logMass X Set.univ - logMass X (unionDelayedHit Qs as) := fun X => by
    unfold logMass
    rw [← mul_sub]; congr 1
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
      (fun n => n ∈ unionDelayedHit Qs as) (fun n => (n : ℝ)⁻¹)
    simp only [Set.mem_univ, Finset.filter_true, Set.mem_compl_iff] at *
    linarith
  simp_rw [heq]
  exact tendsto_logMass_univ.sub (finite_union_log_density k Qs as hQ hcompat)

/-- Main theorem (finite union): lower natural density of `⋃_i B_i` equals `μ(⋃_i U_i)`. -/
theorem finite_union_lower_nat_density (k : ℕ) (Qs : Fin k → Set ℕ) (as : Fin k → ℕ → ℤ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q) (hcompat : ∀ i, IsCompatible (Qs i) (as i)) :
    liminf (fun X => natMass X (unionDelayedHit Qs as)) atTop = unionHaarMeasure Qs as := by
  have hμ0 : 0 ≤ unionHaarMeasure Qs as :=
    (periodicDensityOf_nonneg _ _).trans (le_ciSup (f := fun N => unionPrefixHaar (fun i => truncQ (Qs i) N) as) ⟨1, by rintro _ ⟨N, rfl⟩; exact unionPrefixHaar_le_one _ _⟩ 0)
  refine le_antisymm
    (liminf_natMass_le_of_tendsto_logMass hμ0 (finite_union_log_density k Qs as hQ hcompat)) ?_
  refine ciSup_le fun Y => ?_
  let Q₀s : Fin k → Finset ℕ := fun i => truncQ (Qs i) Y
  have hM0 : 1 ≤ ((Finset.univ : Finset (Fin k)).biUnion Q₀s).lcm id :=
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
    unfold natMass; rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hXr.le
    have hsub : (Finset.Icc 1 X).filter (fun n => n ∈ unionFullCong Q₀s as) ⊆
        (Finset.Icc 1 X).filter (fun n => n ∈ unionDelayedHit Qs as) ∪ Finset.Icc 1 Y := by
      intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnI, ⟨i, q, hq, hm⟩⟩
      by_cases hle : n ≤ Y
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1, hle⟩)
      · rcases Finset.mem_filter.mp hq with ⟨hqI, hqQ⟩
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, ⟨i, (Finset.mem_Icc.mp hnI).1,
          q, hqQ, by have := (Finset.mem_Icc.mp hqI).2; omega, hm⟩⟩)
    have h1 : ((Finset.Icc 1 X).filter (fun n => n ∈ unionFullCong Q₀s as)).card ≤
        ((Finset.Icc 1 X).filter (fun n => n ∈ unionDelayedHit Qs as)).card + Y := by
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      simp
    have h1r : (((Finset.Icc 1 X).filter (fun n => n ∈ unionFullCong Q₀s as)).card : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => n ∈ unionDelayedHit Qs as)).card : ℝ) + Y := by exact_mod_cast h1
    linarith
  have ht_sub : Tendsto (fun X : ℕ => natMass X (unionFullCong Q₀s as) - (Y : ℝ) / (X : ℝ))
      atTop (nhds (unionPrefixHaar Q₀s as)) := by
    have h0 : Tendsto (fun X : ℕ => (Y : ℝ) / (X : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (Y : ℝ)
    simpa [unionPrefixHaar] using (tendsto_natMass_periodic hM0 hper0).sub h0
  rw [← ht_sub.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall hbound)
    (⟨-(Y : ℝ), eventually_map.mpr (Eventually.of_forall fun X => by
      have : (Y : ℝ) / (X : ℝ) ≤ Y := by
        by_cases hX : X = 0
        · simp [hX]
        · exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ X))
      linarith [natMass_nonneg X (unionFullCong Q₀s as)])⟩)
    (isCoboundedUnder_ge_of_le atTop (x := (1 : ℝ)) fun X => natMass_le_one X _)

private lemma single_eq_union_delayed (Q : Set ℕ) (a : ℕ → ℤ) :
    delayedHit Q a = unionDelayedHit (fun _ : Fin 1 => Q) (fun _ : Fin 1 => a) := by
  ext n; simp [unionDelayedHit]

private lemma single_eq_union_haar (Q : Set ℕ) (a : ℕ → ℤ) :
    haarMeasure Q a = unionHaarMeasure (fun _ : Fin 1 => Q) (fun _ : Fin 1 => a) := by
  unfold haarMeasure unionHaarMeasure
  congr 1; funext N
  unfold prefixHaar unionPrefixHaar
  have hb : (Finset.univ : Finset (Fin 1)).biUnion (fun _ => truncQ Q N) = truncQ Q N := by
    ext q; simp
  have hu : unionFullCong (fun _ : Fin 1 => truncQ Q N) (fun _ => a) = fullCong (truncQ Q N) a := by
    ext n; simp [unionFullCong]
  rw [hb, hu]

/-- Main theorem (single center): logarithmic density of `B` equals `μ(U)`. -/
theorem single_center_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hcompat : IsCompatible Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)) atTop (nhds (haarMeasure Q a)) := by
  rw [single_eq_union_delayed, single_eq_union_haar]
  exact finite_union_log_density 1 _ _ (fun _ => hQ) (fun _ => hcompat)

/-- Main theorem (single center, survivor set): logarithmic density of `Bᶜ` equals `1 - μ(U)`. -/
theorem single_center_survivor_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hcompat : IsCompatible Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)ᶜ) atTop (nhds (1 - haarMeasure Q a)) := by
  rw [single_eq_union_delayed, single_eq_union_haar]
  exact finite_union_survivor_log_density 1 _ _ (fun _ => hQ) (fun _ => hcompat)

/-- Main theorem (single center): lower natural density of `B` equals `μ(U)`. -/
theorem single_center_lower_nat_density (Q : Set ℕ) (a : ℕ → ℤ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hcompat : IsCompatible Q a) :
    liminf (fun X => natMass X (delayedHit Q a)) atTop = haarMeasure Q a := by
  rw [single_eq_union_delayed, single_eq_union_haar]
  exact finite_union_lower_nat_density 1 _ _ (fun _ => hQ) (fun _ => hcompat)

end Erdos25Main
