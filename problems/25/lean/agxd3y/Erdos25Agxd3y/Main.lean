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

public import Erdos25Agxd3y.Arith
public import Erdos25Agxd3y.Mertens
public import Erdos25Agxd3y.Sieve
public import Erdos25Agxd3y.Sec2
public import Erdos25Agxd3y.Sec3
public import Erdos25Agxd3y.Sec4
public import Erdos25Agxd3y.Sec5
public import Erdos25Agxd3y.Sec6
public import Erdos25Agxd3y.Sec7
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
# Section 1 & Final Assembly: Main Theorems of `25/agxd3y`

Assembles Sections 2–7 of DotCSV's partial-result note
*Binary congruences with arbitrary dependence on larger prime factors*
(`25/agxd3y`, 18 December 2026) into a complete, unconditional proof of:

1. Periodicity, prefix Haar probability convergence, and Abel summation
   between natural density and logarithmic density.
2. The uniform finite quantitative tail estimate (`uniform_finite_tail_estimate`)
   and its explicit zero-tail case (`bounded_high_tail_zero`), combining
   Section 3 (`discard_not_goodN`, `discard_collisions`,
   `sec3_bounded_comparison_bound`), Section 4 (`sec4_comparison_bound`), and
   Sections 5–7 (`sec567_comparison_bound`).
3. The general bounded-high-tuples main theorem (logarithmic density `μ(U)`,
   survivor logarithmic density `1 - μ(U)`, lower natural density `μ(U)`, and
   the strict `q < n` variants) for every `C : ℕ`.
4. The displayed `C = 1` larger-prime binary rule theorem (and its survivor,
   lower natural density, and strict `q < n` variants).
5. Re-export of the Section 7 closing exponent inequality (`b = 32`,
   exponent `≈ -0.07135 < -0.06`).
-/

@[expose] public section

open scoped BigOperators Classical
open Filter Topology Finset
open Erdos25Arith Erdos25Agxd3y.Mertens Erdos25Agxd3y.Sieve
open Erdos25Agxd3y.Sec2 Erdos25Agxd3y.Sec3 Erdos25Agxd3y.Sec4
open Erdos25Agxd3y.Sec5 Erdos25Agxd3y.Sec7

namespace Erdos25Agxd3y.Main

/-! ### 1. Periodic density and profinite Haar probability -/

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
          · rw [show a + 1 + (M + r - (a + 1) % M) = r + M * ((a + 1) / M + 1) by
                rw [Nat.mul_add, mul_one]; omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
        rw [htm, Nat.mod_eq_of_lt hrlt]
      · dsimp [t]; split_ifs with h
        · rw [show a + 1 + (r - (a + 1) % M) = r + M * ((a + 1) / M) by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
        · rw [show a + 1 + (M + r - (a + 1) % M) = r + M * ((a + 1) / M + 1) by
              rw [Nat.mul_add, mul_one]; omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt])

lemma card_filter_Icc_mul {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) (q : ℕ) :
    ((Finset.Icc 1 (q * M)).filter (· ∈ E)).card =
      q * ((Finset.range M).filter (· ∈ E)).card := by
  induction q with
  | zero => simp
  | succ m ih =>
    have hunion : Finset.Icc 1 ((m + 1) * M) =
        Finset.Icc 1 (m * M) ∪ Finset.Icc (m * M + 1) (m * M + M) := by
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

/-- Periodic density is invariant under multiplying a valid period by `d ≥ 1`. -/
theorem periodicDensityOf_mul_eq {M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) {E : Set ℕ}
    (hE : IsPeriodic M E) :
    periodicDensityOf (d * M) E = periodicDensityOf M E := by
  unfold periodicDensityOf
  have hMd : IsPeriodic (d * M) E := fun x y hxy =>
    hE x y (Nat.ModEq.of_dvd (dvd_mul_left M d) hxy)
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

/-- The finite-prefix periodic densities converge to `haarMeasure`. -/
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
    rw [hd0, mul_zero] at hd; omega
  have hp₀ : prefixHaar Q₀ a = periodicDensityOf (Q.lcm id) (fullCong Q₀ a) := by
    unfold prefixHaar
    rw [hd, mul_comm,
      periodicDensityOf_mul_eq hMQ₀ hd1 (isPeriodic_fullCong fun q hq => Finset.dvd_lcm hq)]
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
  have hc_eq :
      ((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a \ fullCong Q₀ a)).card =
      ((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a)).card -
      ((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q₀ a)).card := by
    rw [hfilt, Finset.card_sdiff_of_subset hsf]
  have hcr :
      (((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a \ fullCong Q₀ a)).card : ℝ) =
      (((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q a)).card : ℝ) -
      (((Finset.range (Q.lcm id)).filter (fun n => n ∈ fullCong Q₀ a)).card : ℝ) := by
    rw [hc_eq, Nat.cast_sub (Finset.card_le_card hsf)]
  convert hcr

lemma periodicDensityOf_primesLE_eq_tailHaar {X : ℕ} {Q_X Q₀ : Finset ℕ} {a : ℕ → ℤ}
    (hQ : ∀ q ∈ Q_X, 1 ≤ q ∧ Squarefree q ∧ q ≤ X)
    (hQ0 : ∀ q₀ ∈ Q₀, 1 ≤ q₀ ∧ Squarefree q₀ ∧ q₀ ≤ X) :
    periodicDensityOf (∏ p ∈ Nat.primesLE X, p) (fullCong Q_X a \ fullCong Q₀ a) =
      tailHaar Q_X Q₀ a := by
  let M := (Q_X ∪ Q₀).lcm id
  let P := ∏ p ∈ Nat.primesLE X, p
  have hM_pos : 1 ≤ M := lcm_id_pos fun q hq => by
    rcases Finset.mem_union.mp hq with h1 | h2
    · exact (hQ q h1).1
    · exact (hQ0 q h2).1
  have hP_pos : 1 ≤ P :=
    prod_primes_pos _ fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hdvd : M ∣ P := by
    refine Finset.lcm_dvd fun q hq => ?_
    have hq_info : 1 ≤ q ∧ Squarefree q ∧ q ≤ X := by
      rcases Finset.mem_union.mp hq with h1 | h2
      · exact hQ q h1
      · exact hQ0 q h2
    rw [id_eq, ← prod_primeFactors_eq_of_squarefree hq_info.2.1]
    refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ X :=
      (Nat.le_of_dvd hq_info.1 (Nat.dvd_of_mem_primeFactors hp)).trans hq_info.2.2
    exact Nat.mem_primesLE.mpr ⟨hp_le, hp_prime⟩
  rcases hdvd with ⟨d, hd⟩
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hd; omega
  have hper : IsPeriodic M (fullCong Q_X a \ fullCong Q₀ a) :=
    isPeriodic_sdiff
      (isPeriodic_fullCong fun q hq => Finset.dvd_lcm (Finset.mem_union_left Q₀ hq))
      (isPeriodic_fullCong fun q hq => Finset.dvd_lcm (Finset.mem_union_right Q_X hq))
  change periodicDensityOf P _ = periodicDensityOf M _
  rw [hd, mul_comm, periodicDensityOf_mul_eq hM_pos hd1 hper]

/-! ### 2. Periodic natural density and Abel summation to logarithmic density -/

lemma natMass_nonneg (X : ℕ) (E : Set ℕ) : 0 ≤ natMass X E := by
  unfold natMass; positivity

lemma natMass_le_one (X : ℕ) (E : Set ℕ) : natMass X E ≤ 1 := by
  unfold natMass
  by_cases hX : X = 0
  · simp [hX]
  · refine (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hX)).mpr ?_
    exact_mod_cast (Finset.card_filter_le (Finset.Icc 1 X) _).trans (by simp)

/-- Every `M`-periodic set has natural density equal to its periodic density modulo `M`. -/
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
    have hcard_blk : ((Finset.Icc 1 (q * M)).filter (· ∈ E)).card = q * c := card_filter_Icc_mul hM hE q
    rw [hcard_blk, Nat.card_Icc]; omega
  have hc_le : (c : ℝ) ≤ M := by
    exact_mod_cast (Finset.card_filter_le (Finset.range M) _).trans (by simp)
  have hlo' : (q : ℝ) * c ≤ (((Finset.Icc 1 X).filter (· ∈ E)).card : ℝ) := by exact_mod_cast hlo
  have hhi' : (((Finset.Icc 1 X).filter (· ∈ E)).card : ℝ) ≤ (q : ℝ) * c + M := by
    exact_mod_cast hhi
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
      have := (Finset.mem_Icc.mp hk).1; congr 1
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm)

lemma harmonic_upper_bound (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 (X - 1), ((n : ℝ) + 1)⁻¹ ≤ Real.log (X : ℝ) := by
  induction X, hX using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hu : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by ext x; simp; omega
    rw [Nat.add_sub_cancel, hu, Finset.sum_insert (by simp; omega)]
    have h1 := Erdos25Agxd3y.Mertens.inv_succ_le_log_div hk
    push_cast at h1 ⊢
    linarith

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
    calc _ ≤ ∑ _n ∈ Finset.Icc 1 (N₀ - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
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
  have hmul := mul_le_mul_of_nonneg_left htail_lb hα0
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
      _ ≤ β * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_left (harmonic_upper_bound X (by omega)) hβ0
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

/-- Every `M`-periodic set has logarithmic density equal to its periodic density modulo `M`. -/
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
    ⟨max N 1, le_max_right _ _, fun n hn => (hN n (le_trans (le_max_left _ _) hn)).le⟩
    δ hδ with ⟨X₁, hX₁⟩
  rcases (Metric.tendsto_atTop.mp ht) δ hδ with ⟨X₂, hX₂⟩
  have h1 := hX₁ (max X₁ X₂) (le_max_left _ _)
  have h2 := (abs_lt.mp (Real.dist_eq _ _ ▸ hX₂ (max X₁ X₂) (le_max_right _ _))).2
  dsimp [δ] at h1 h2; linarith

private lemma sum_union_le_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι} {t : ι → Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (sum_union_le_nonneg hf).trans (by linarith)

/-! ### 3. Trivial `C = 0` case and uniform finite quantitative tail estimate -/

/-- When `C = 0`, `HasBoundedHighTuples 0 Q a` forces `Q = ∅`. -/
theorem bounded_high_tuples_zero_empty {Q : Set ℕ} {a : ℕ → ℤ}
    (h : HasBoundedHighTuples 0 Q a) : Q = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hq
  rcases h 2 le_rfl (highPart 2 q) with ⟨T, hT, hqT⟩
  rcases hqT q hq rfl with ⟨r, hr, _⟩
  have : 0 < T.card := Finset.card_pos.mpr ⟨r, hr⟩
  omega

/-- Explicit zero-tail case: when `tailHaar Q Q₀ a = 0`, the delayed tail mass vanishes. -/
theorem bounded_high_tail_zero {X : ℕ} {Q Q₀ : Finset ℕ} {a : ℕ → ℤ}
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hsub : Q₀ ⊆ Q) (hzero : tailHaar Q Q₀ a = 0) :
    logMass X (delayedHit (Q : Set ℕ) a \ fullCong Q₀ a) = 0 := by
  have hun : Q ∪ Q₀ = Q := Finset.union_eq_left.mpr hsub
  have hM : 1 ≤ Q.lcm id := lcm_id_pos hQ
  have hMr : (0 : ℝ) < ((Q.lcm id : ℕ) : ℝ) := by exact_mod_cast hM
  unfold tailHaar periodicDensityOf at hzero
  rw [hun, div_eq_zero_iff] at hzero
  have hcard0 : ((Finset.range (Q.lcm id)).filter
      (fun n => n ∈ fullCong Q a \ fullCong Q₀ a)).card = 0 := by
    rcases hzero with h1 | h2
    · convert Nat.cast_eq_zero.mp h1
    · linarith
  have hper : IsPeriodic (Q.lcm id) (fullCong Q a \ fullCong Q₀ a) :=
    isPeriodic_sdiff (isPeriodic_fullCong fun q hq => Finset.dvd_lcm hq)
      (isPeriodic_fullCong fun q hq => Finset.dvd_lcm (hsub hq))
  unfold logMass
  rw [mul_eq_zero]; right
  refine Finset.sum_eq_zero fun n hn => ?_
  have hn2 : n ∈ delayedHit (Q : Set ℕ) a \ fullCong Q₀ a :=
    (Finset.mem_filter.mp (by convert hn)).2
  rcases hn2 with ⟨⟨_, q, hq, _, hm⟩, hno⟩
  have hmem : n % Q.lcm id ∈ (Finset.range (Q.lcm id)).filter
      (fun m => m ∈ fullCong Q a \ fullCong Q₀ a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hM),
      (hper n (n % Q.lcm id) (Nat.mod_mod n _).symm).mp ⟨⟨q, hq, hm⟩, hno⟩⟩
  rw [Finset.card_eq_zero.mp hcard0] at hmem
  exact absurd hmem (Finset.notMem_empty _)

set_option maxHeartbeats 800000 in
/-- Uniform finite quantitative tail estimate assembling Sections 2–7 of `25/agxd3y`:
for every `C : ℕ` and `ε > 0`, there is `δ > 0` such that for every cutoff `Y ≥ 3`,
there is `X₀` (independent of `Q_X, Q₀, a`) such that for all `X ≥ X₀` and every squarefree
binary system `(Q_X, a)` with at most `C` high tuples and every squarefree `Q₀ ⊆ [1, Y]`,
`tailHaar Q_X Q₀ a ≤ δ` implies `logMass X (delayedHit Q_X a \ fullCong Q₀ a) ≤ ε`. -/
theorem uniform_finite_tail_estimate (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y : ℕ, 3 ≤ Y → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ (Q_X Q₀ : Finset ℕ) (a : ℕ → ℤ),
        (∀ q ∈ Q_X, 1 ≤ q ∧ Squarefree q ∧ q ≤ X) →
        (∀ q₀ ∈ Q₀, 1 ≤ q₀ ∧ Squarefree q₀ ∧ q₀ ≤ Y) →
        IsBinaryResidues (Q_X : Set ℕ) a →
        HasBoundedHighTuples C (Q_X : Set ℕ) a →
        tailHaar Q_X Q₀ a ≤ δ →
        logMass X (delayedHit (Q_X : Set ℕ) a \ fullCong Q₀ a) ≤ ε := by
  by_cases hC0 : C = 0
  · refine ⟨1, zero_lt_one, fun _ _ => ⟨3, fun X _ Q_X Q₀ a _ _ _ hbdd _ => ?_⟩⟩
    have hQe : (Q_X : Set ℕ) = ∅ := bounded_high_tuples_zero_empty (hC0 ▸ hbdd)
    have hE : delayedHit (Q_X : Set ℕ) a \ fullCong Q₀ a = ∅ := by
      ext n; simp [hQe, delayedHit]
    rw [hE]; unfold logMass; simp [hε.le]
  have hC : 1 ≤ C := by omega
  have hCr_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  -- Step 1: Choose α, θ, D0 depending only on ε.
  let α : ℝ := min 1 (ε / 10)
  have hα : 0 < α := lt_min zero_lt_one (by linarith)
  have hα1 : α ≤ 1 := min_le_left _ _
  have hα_le : α ≤ ε / 10 := min_le_right _ _
  let denomB : ℝ := 4 * (B1 : ℝ) + 16
  have hdenomB : 0 < denomB := by dsimp [denomB]; positivity
  let θ : ℝ := min (α / denomB) (α * ε / 120)
  have hθ : 0 < θ := lt_min (div_pos hα hdenomB) (by positivity)
  have hθ_ub : θ ≤ α / (4 * (B1 : ℝ) + 16) := min_le_left _ _
  have hθ_half : θ ≤ α / 2 := by
    refine hθ_ub.trans (div_le_div_of_nonneg_left hα.le (by norm_num) ?_)
    have : (0 : ℝ) ≤ (B1 : ℝ) := Nat.cast_nonneg _
    linarith
  have hθ_eps : (12 / α) * θ ≤ ε / 10 := by
    have h1 : θ ≤ α * ε / 120 := min_le_right _ _
    have h2 : (12 / α) * θ ≤ (12 / α) * (α * ε / 120) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (12 / α) * (α * ε / 120) = ε / 10 := by field_simp [hα.ne']; ring
    linarith
  have hcDsum_pos : 0 < cDsum := by unfold cDsum; positivity
  let K_D : ℝ := 40 * cDom2 * cDsum / ε + 1
  have hKD_pos : 0 < K_D := by have := cDom2_pos; dsimp [K_D]; positivity
  let D0 : ℝ := max (max (4 * (B1 : ℝ) + 16) 100) (208 + 4 * Real.log K_D)
  have hD0 : max (4 * (B1 : ℝ) + 16) 100 ≤ D0 := le_max_left _ _
  have hD0_1 : 1 ≤ D0 := by
    have : (100 : ℝ) ≤ D0 := (le_max_right _ _).trans hD0
    linarith
  have hD0_eps : 4 * cDom2 * cDsum * Real.exp (52 - D0 / 4) ≤ ε / 10 := by
    have h1 : 208 + 4 * Real.log K_D ≤ D0 := le_max_right _ _
    have hexp : Real.exp (52 - D0 / 4) ≤ K_D⁻¹ := by
      calc Real.exp (52 - D0 / 4) ≤ Real.exp (-Real.log K_D) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = K_D⁻¹ := by rw [Real.exp_neg, Real.exp_log hKD_pos]
    have hinv : K_D⁻¹ ≤ ε / (40 * cDom2 * cDsum) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hKD_pos (by have := cDom2_pos; positivity)]
      dsimp [K_D]
      have hmul : (40 * cDom2 * cDsum / ε) * ε = 40 * cDom2 * cDsum := by field_simp [hε.ne']
      nlinarith
    have h2 : 4 * cDom2 * cDsum * Real.exp (52 - D0 / 4) ≤
        4 * cDom2 * cDsum * (ε / (40 * cDom2 * cDsum)) :=
      mul_le_mul_of_nonneg_left (hexp.trans hinv) (by have := cDom2_pos; positivity)
    have h3 : 4 * cDom2 * cDsum * (ε / (40 * cDom2 * cDsum)) = ε / 10 := by
      field_simp [cDom2_pos.ne', hcDsum_pos.ne']; ring
    linarith
  -- Step 2: Obtain Section 4 and Section 5–7 constants, and pick step cutoff s0.
  obtain ⟨C4, S4, hC4, hS4, hsec4⟩ := sec4_comparison_bound hθ hD0_1
  obtain ⟨C5, J5, hC5, hJ5, hsec5⟩ := sec567_comparison_bound hα hα1 hθ hθ_half
  let s0 : ℕ := max (max S4 (Nat.ceil J5))
    (max (Nat.ceil ((C0scale θ D0 + 1) ^ 2 + 4))
      (Nat.ceil (60 * (C4 + C5) * (C : ℝ) / ε) + 1))
  have hs0_S4 : S4 ≤ s0 := (le_max_left _ _).trans (le_max_left _ _)
  have hs0_2 : 2 ≤ s0 := by omega
  have hs0_pos : (0 : ℝ) < (s0 : ℝ) := by exact_mod_cast (show 0 < s0 by omega)
  have hs0_J5 : J5 ≤ (s0 : ℝ) :=
    (Nat.le_ceil J5).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)))
  have hs0_C0 : (C0scale θ D0 + 1) ^ 2 + 4 ≤ (s0 : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)))
  have hs0_eps : 6 * (C4 + C5) * (C : ℝ) / (s0 : ℝ) ≤ ε / 10 := by
    have h1 : 60 * (C4 + C5) * (C : ℝ) / ε ≤ (s0 : ℝ) := by
      have hc := Nat.le_ceil (60 * (C4 + C5) * (C : ℝ) / ε)
      have hm : (Nat.ceil (60 * (C4 + C5) * (C : ℝ) / ε) : ℝ) + 1 ≤ (s0 : ℝ) := by
        exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _))
      linarith
    have h2 := (div_le_iff₀ hε).mp h1
    rw [div_le_div_iff₀ hs0_pos (by norm_num)]
    linarith
  -- Step 3: Choose δ > 0 for the bounded comparisons s < s0.
  let S_bd : ℝ := ∑ s ∈ Icc 0 s0, 3 * (C : ℝ) * cDom2 * (1 + Mscale θ D0 s) * Real.exp 5
  have hSbd_pos : 0 < S_bd := by
    refine Finset.sum_pos (fun s _ => ?_) ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
    have := cDom2_pos
    have := Mscale_nonneg (θ := θ) hD0_1 s
    positivity
  let δ : ℝ := (ε / (10 * S_bd)) ^ 2
  refine ⟨δ, sq_pos_of_pos (by positivity), fun Y hY => ?_⟩
  -- Step 4: Choose Ystar, J_req, and X₀ depending only on C, ε, Y.
  let F : ℕ := ∏ p ∈ Nat.primesLE Y, p
  have hF_pos : 1 ≤ F := prod_primes_pos _ fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hFr_pos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF_pos
  let Ystar : ℕ := max (max Y F)
    (max (Nat.ceil (Real.exp 24)) (Nat.ceil ((40 + 160 * cDom2) / ε) + 1))
  have hYY : Y ≤ Ystar := (le_max_left _ _).trans (le_max_left _ _)
  have hF_Ys : F ≤ Ystar := (le_max_right _ _).trans (le_max_left _ _)
  have hYs24 : Real.exp 24 ≤ (Ystar : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)))
  have hYs_pos : (0 : ℝ) < (Ystar : ℝ) := by exact_mod_cast (show 0 < Ystar by omega)
  have hYs_big : (40 + 160 * cDom2) / ε ≤ (Ystar : ℝ) := by
    have hc := Nat.le_ceil ((40 + 160 * cDom2) / ε)
    have hm : (Nat.ceil ((40 + 160 * cDom2) / ε) : ℝ) + 1 ≤ (Ystar : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  have hYs_eps1 : 4 / (Ystar : ℝ) ≤ ε / 10 := by
    have h1 := (div_le_iff₀ hε).mp hYs_big
    rw [div_le_div_iff₀ hYs_pos (by norm_num)]
    nlinarith [cDom2_pos]
  have hYs_eps2 : 16 * cDom2 / (Ystar : ℝ) ≤ ε / 10 := by
    have h1 := (div_le_iff₀ hε).mp hYs_big
    rw [div_le_div_iff₀ hYs_pos (by norm_num)]
    linarith
  let Fstar : ℕ := ∏ p ∈ Nat.primesLE Ystar, p
  let J_req : ℕ := max (s0 + 1) (Nat.ceil (10 * C4 * (C : ℝ) * (Fstar : ℝ) / ε) + 1)
  have hJreq_s0 : s0 + 1 ≤ J_req := le_max_left _ _
  have hJreq_pos : (0 : ℝ) < (J_req : ℝ) := by exact_mod_cast (show 0 < J_req by omega)
  have hJreq_1 : (1 : ℝ) ≤ (J_req : ℝ) := by exact_mod_cast (show 1 ≤ J_req by omega)
  have hJreq_eps : C4 * (C : ℝ) * (Fstar : ℝ) / (J_req : ℝ) ^ 2 ≤ ε / 10 := by
    have h1 : 10 * C4 * (C : ℝ) * (Fstar : ℝ) / ε ≤ (J_req : ℝ) := by
      have hc := Nat.le_ceil (10 * C4 * (C : ℝ) * (Fstar : ℝ) / ε)
      have hm : (Nat.ceil (10 * C4 * (C : ℝ) * (Fstar : ℝ) / ε) : ℝ) + 1 ≤ (J_req : ℝ) := by
        exact_mod_cast le_max_right _ _
      linarith
    have h2 := (div_le_iff₀ hε).mp h1
    rw [div_le_div_iff₀ (sq_pos_of_pos hJreq_pos) (by norm_num)]
    have hsq : (J_req : ℝ) ≤ (J_req : ℝ) ^ 2 := by nlinarith
    nlinarith
  let L0 : ℝ := max (max 2 (10 / ε))
    (max (max (Real.log 2 / α) (6 * Real.log (F : ℝ) / α))
      (max (1440 / (α * ε))
        (Real.log (Ystar : ℝ) * (∏ t ∈ Icc 1 J_req, (4 * Dscale D0 t)) / θ)))
  refine ⟨max 3 (Nat.ceil (Real.exp L0) + 1), fun X hX Q_X Q₀ a hQsf hQ0 hQbin hQbdd htau => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hL_ge : L0 ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp L0]
    refine Real.log_le_log (Real.exp_pos _) ?_
    have hc := Nat.le_ceil (Real.exp L0)
    have hm : (Nat.ceil (Real.exp L0) : ℝ) + 1 ≤ (X : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hX
    linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have : (2 : ℝ) ≤ L0 := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hXa2 : 2 ≤ (X : ℝ) ^ α := by
    have h1 : Real.log 2 / α ≤ Real.log (X : ℝ) :=
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL_ge
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hX_pos]
    exact Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ hα).mp h1, mul_comm (Real.log (X : ℝ)) α])
  have hF6 : (F : ℝ) ^ 6 ≤ (X : ℝ) ^ α := by
    have h1 : 6 * Real.log (F : ℝ) / α ≤ Real.log (X : ℝ) :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL_ge
    rw [← Real.exp_log (pow_pos hFr_pos 6), Real.log_pow, Nat.cast_ofNat,
      Real.rpow_def_of_pos hX_pos]
    exact Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ hα).mp h1, mul_comm (Real.log (X : ℝ)) α])
  have hprod_ge1 : (1 : ℝ) ≤ ∏ t ∈ Icc 1 J_req, (4 * Dscale D0 t) := by
    have aux : ∀ S : Finset ℕ, (1 : ℝ) ≤ ∏ t ∈ S, (4 * Dscale D0 t) := fun S => by
      induction S using Finset.induction_on with
      | empty => simp
      | insert t u ht ih =>
        rw [Finset.prod_insert ht]
        have htf : (1 : ℝ) ≤ 4 * Dscale D0 t := by linarith [hD0_1, Dscale_ge D0 t]
        nlinarith
    exact aux _
  have hJ_cond : Real.log (Ystar : ℝ) * ∏ t ∈ Icc 1 J_req, (4 * Dscale D0 t) ≤
      θ * Real.log (X : ℝ) := by
    have h1 := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
    linarith [(div_le_iff₀ hθ).mp h1, mul_comm (Real.log (X : ℝ)) θ]
  have hlogYs_nn : 0 ≤ Real.log (Ystar : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Ystar by omega))
  have hYs_y0 : (Ystar : ℝ) ≤ yScale θ (X : ℝ) D0 0 := by
    rw [yScale_zero hX_pos, ← Real.exp_log hYs_pos, Real.rpow_def_of_pos hX_pos]
    refine Real.exp_le_exp.mpr ?_
    have h1 : Real.log (Ystar : ℝ) ≤
        Real.log (Ystar : ℝ) * ∏ t ∈ Icc 1 J_req, (4 * Dscale D0 t) :=
      le_mul_of_one_le_right hlogYs_nn hprod_ge1
    linarith [mul_comm (Real.log (X : ℝ)) θ]
  have h : ScaleHyp α θ D0 Y Ystar X :=
    ⟨hα, hα1, hθ, hθ_ub, hD0, hY, hYY, hF_Ys, hYs24, hX3, hXa2, hF6, hYs_y0⟩
  let J : ℕ := Jmax θ (X : ℝ) D0 Ystar
  let Tfn : ℕ → Finset ℕ := Ttop θ (X : ℝ) D0
  have hJs := Jmax_spec hθ h.hX1 hD0_1 h.hYs2 hYs_y0
  have hJ_ge : J_req ≤ J := le_Jmax_of_log_ge hθ h.hX1 hD0_1 h.hYs2 hJ_cond
  have hinvL_eps : (Real.log (X : ℝ))⁻¹ ≤ ε / 10 := by
    have h1 : 10 / ε ≤ Real.log (X : ℝ) :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge
    rw [inv_eq_one_div, div_le_div_iff₀ hlogX_pos (by norm_num)]
    linarith [(div_le_iff₀ hε).mp h1]
  have hL2_eps : (12 / α) * (12 / Real.log (X : ℝ)) ≤ ε / 10 := by
    have h1 : 1440 / (α * ε) ≤ Real.log (X : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
    have h2 := (div_le_iff₀ (mul_pos hα hε)).mp h1
    have h3 : (12 / α) * (12 / Real.log (X : ℝ)) = 144 / (α * Real.log (X : ℝ)) := by
      field_simp [hα.ne', hlogX_pos.ne']; ring
    rw [h3, div_le_div_iff₀ (mul_pos hα hlogX_pos) (by norm_num)]
    nlinarith
  have hgood_discard :
      (Real.log (X : ℝ))⁻¹ *
          ∑ n ∈ (Icc 1 X).filter (fun n => ¬ isGoodN α θ D0 Y Ystar X n), (n : ℝ)⁻¹ ≤
        6 * (ε / 10) := by
    have hd := discard_not_goodN h
    have hexp : (12 / α) * (θ + 12 / Real.log (X : ℝ)) =
        (12 / α) * θ + (12 / α) * (12 / Real.log (X : ℝ)) := by ring
    linarith
  -- Step 5: Probability properties of ω on omegaDom J Tfn.
  have hT_prime : ∀ i : Fin J, ∀ p ∈ Tfn (i.1 + 1), 2 ≤ p := fun i p hp =>
    (mem_primesIoc.mp hp).1.two_le
  have hT_Vpos : ∀ i : Fin J, 0 < ∑ p ∈ Tfn (i.1 + 1), ((p : ℝ) - 1)⁻¹ := fun i => by
    have hvb := Vgap_bounds hθ h.hX1 hD0_1 (i := i.1 + 1) (by omega)
      (hYs24.trans (hJs.1 (i.1 + 1) (by omega)))
    unfold Vgap at hvb
    linarith [hvb.1]
  have hω_nn : ∀ ω, 0 ≤ omegaW J Tfn ω := omegaW_nonneg hT_prime
  have hω_sum : ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω = 1 := sum_omegaW hT_Vpos
  -- Step 6: Split delayedHit \ fullCong Q₀ into ¬isGoodN and good part.
  let E_all := (Icc 1 X).filter (fun n => n ∈ delayedHit (Q_X : Set ℕ) a \ fullCong Q₀ a)
  let E_bad := (Icc 1 X).filter (fun n => ¬ isGoodN α θ D0 Y Ystar X n)
  let E_good := (Icc 1 X).filter (fun n =>
    isGoodN α θ D0 Y Ystar X n ∧ n ∈ delayedHit (Q_X : Set ℕ) a \ fullCong Q₀ a)
  have hsub_all : E_all ⊆ E_bad ∪ E_good := by
    intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnI, hnE⟩
    by_cases hg : isGoodN α θ D0 Y Ystar X n
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, hg, hnE⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, hg⟩)
  have hsplit_all :
      (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E_all, (n : ℝ)⁻¹ ≤
        (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E_bad, (n : ℝ)⁻¹ +
        (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E_good, (n : ℝ)⁻¹ := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlogX_pos.le)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_all (f := fun n : ℕ => (n : ℝ)⁻¹)
      fun _ _ _ => by positivity).trans
      (sum_union_le_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) fun _ => by positivity)
  -- Step 7: For each ω, cover E_good by collisions and selected comparison events.
  let y0 : ℝ := (X : ℝ) ^ θ
  let E_col : (Fin J → PropState) → Finset ℕ := fun ω =>
    (Icc 1 X).filter (fun n : ℕ => y0 ^ B1 ≤ (n : ℝ) ∧
      (F : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ) *
        ((F : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ)) ≤ (n : ℝ) ∧
      hasCollision ω (natPat (primesIoc (Y : ℝ) y0) n))
  have hEgood_cov : ∀ ω : Fin J → PropState,
      ∑ n ∈ E_good, (n : ℝ)⁻¹ ≤
        ∑ n ∈ E_col ω, (n : ℝ)⁻¹ +
        ∑ s ∈ Icc 0 J, ∑ c ∈ cmpsAtStep J s,
          ∑ n ∈ (Icc 1 X).filter (cmpHitEvent α θ D0 Y Ystar X Q_X Q₀ a c ω), (n : ℝ)⁻¹ := by
    intro ω
    have hsub : E_good ⊆ E_col ω ∪ (Icc 0 J).biUnion (fun s =>
        (cmpsAtStep J s).biUnion (fun c =>
          (Icc 1 X).filter (cmpHitEvent α θ D0 Y Ystar X Q_X Q₀ a c ω))) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hgood, ⟨hn1, q, hqQ, hqn, hmod⟩, hnQ0⟩
      by_cases hcol : hasCollision ω (natPat (primesIoc (Y : ℝ) y0) n)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hnI, h.goodN_y0_B1 hgood, h.goodN_FS_sq hgood, hcol⟩)
      · have hqQ' : q ∈ Q_X := Finset.mem_coe.mp hqQ
        set c := selectedCmp Y J θ (X : ℝ) D0 Ystar Q_X Q₀ a n q ω with hc_def
        have hspec := selectedCmp_spec h hqQ' hqn (Finset.mem_Icc.mp hnI).2
          hn1 hnQ0 (fun q₀ hq₀ => ⟨(hQ0 q₀ hq₀).2.2, (hQ0 q₀ hq₀).2.1⟩) hmod ω
        have hc_hit : cmpHitEvent α θ D0 Y Ystar X Q_X Q₀ a c ω n :=
          ⟨hgood, hnQ0, hcol, q, hqQ', hqn, hmod, hc_def.symm⟩
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c.stepOf J,
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, hspec.2.1⟩, ?_⟩)
        refine Finset.mem_biUnion.mpr ⟨c, mem_cmpsAtStep_of_valid hspec.1, ?_⟩
        exact Finset.mem_filter.mpr ⟨hnI, hc_hit⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun n : ℕ => (n : ℝ)⁻¹)
      fun _ _ _ => by positivity).trans
      ((sum_union_le_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) fun _ => by positivity).trans
        (add_le_add_right ?_ _))
    refine (sum_biUnion_le_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) fun _ => by positivity).trans ?_
    exact Finset.sum_le_sum fun s _ =>
      sum_biUnion_le_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) fun _ => by positivity
  -- Average over ω ∈ omegaDom J Tfn using hω_sum = 1.
  let expCmp : Cmp → ℝ := fun c =>
    ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
      ((Real.log (X : ℝ))⁻¹ *
        ∑ n ∈ (Icc 1 X).filter (cmpHitEvent α θ D0 Y Ystar X Q_X Q₀ a c ω), (n : ℝ)⁻¹)
  have hEgood_avg :
      (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E_good, (n : ℝ)⁻¹ ≤
        16 * cDom2 / (Ystar : ℝ) + ∑ s ∈ Icc 0 J, ∑ c ∈ cmpsAtStep J s, expCmp c := by
    have h1 : (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E_good, (n : ℝ)⁻¹ =
        (Real.log (X : ℝ))⁻¹ * ∑ ω ∈ omegaDom J Tfn,
          omegaW J Tfn ω * ∑ n ∈ E_good, (n : ℝ)⁻¹ := by
      rw [← Finset.sum_mul, hω_sum, one_mul]
    rw [h1]
    have h2 : ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω * ∑ n ∈ E_good, (n : ℝ)⁻¹ ≤
        ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω * ∑ n ∈ E_col ω, (n : ℝ)⁻¹ +
        ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
          ∑ s ∈ Icc 0 J, ∑ c ∈ cmpsAtStep J s,
            ∑ n ∈ (Icc 1 X).filter (cmpHitEvent α θ D0 Y Ystar X Q_X Q₀ a c ω), (n : ℝ)⁻¹ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hEgood_cov ω) (hω_nn ω)
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hlogX_pos.le)
    rw [mul_add] at h3
    have hcol_bd := discard_collisions h
    have hswap : (Real.log (X : ℝ))⁻¹ * ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
        ∑ s ∈ Icc 0 J, ∑ c ∈ cmpsAtStep J s,
          ∑ n ∈ (Icc 1 X).filter (cmpHitEvent α θ D0 Y Ystar X Q_X Q₀ a c ω), (n : ℝ)⁻¹ =
        ∑ s ∈ Icc 0 J, ∑ c ∈ cmpsAtStep J s, expCmp c := by
      simp_rw [expCmp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun ω _ => by ring
    linarith only [h3, hcol_bd, hswap]
  -- Step 8: Split s ∈ Icc 0 J into Icc 0 (s0 - 1) and Icc s0 J.
  have hIcc_split : Icc 0 J = Icc 0 (s0 - 1) ∪ Icc s0 J := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hIcc_disj : Disjoint (Icc 0 (s0 - 1)) (Icc s0 J) :=
    Finset.disjoint_left.mpr fun s h1 h2 => by
      have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
  -- Step 8a: Bounded steps s < s0 via Section 3.
  have hYX : Y ≤ X := by
    have h1 : (Y : ℝ) ≤ (X : ℝ) :=
      (by exact_mod_cast hYY : (Y : ℝ) ≤ (Ystar : ℝ)).trans (hYs_y0.trans h.y0_le_X)
    exact_mod_cast h1
  have hper_eq := periodicDensityOf_primesLE_eq_tailHaar (a := a) hQsf
    (fun q₀ hq₀ => ⟨(hQ0 q₀ hq₀).1, (hQ0 q₀ hq₀).2.1, (hQ0 q₀ hq₀).2.2.trans hYX⟩)
  have hsq_tau : Real.sqrt (periodicDensityOf (∏ p ∈ Nat.primesLE X, p)
      (fullCong Q_X a \ fullCong Q₀ a)) ≤ ε / (10 * S_bd) := by
    rw [hper_eq]
    calc Real.sqrt (tailHaar Q_X Q₀ a) ≤ Real.sqrt δ := Real.sqrt_le_sqrt htau
      _ = ε / (10 * S_bd) := Real.sqrt_sq (by positivity)
  have hsum_low : ∑ s ∈ Icc 0 (s0 - 1), ∑ c ∈ cmpsAtStep J s, expCmp c ≤ ε / 10 := by
    have hterm : ∀ s ∈ Icc 0 (s0 - 1),
        ∑ c ∈ cmpsAtStep J s, expCmp c ≤
          3 * (C : ℝ) * cDom2 * (1 + Mscale θ D0 s) * Real.exp 5 * (ε / (10 * S_bd)) := by
      intro s hs
      have hsI := Finset.mem_Icc.mp hs
      have hbd_c : ∀ c ∈ cmpsAtStep J s,
          expCmp c ≤ (C : ℝ) * cDom2 * (1 + Mscale θ D0 s) * Real.exp 5 * (ε / (10 * S_bd)) := by
        intro c hc
        have ⟨hc_val, hc_st⟩ := cmpsAtStep_valid (by omega) hc
        have hc_nt : c ≠ .term := by
          rintro rfl; simp [Cmp.stepOf] at hc_st; omega
        have hs3 := sec3_bounded_comparison_bound h hC hQsf
          (fun q hq p hp => hQbin q (Finset.mem_coe.mpr hq) p hp) hQbdd hQ0 c hc_val hc_nt
        dsimp only at hs3
        rw [show c.stepOf (Jmax θ (X : ℝ) D0 Ystar) = s from hc_st] at hs3
        have hcoeff_nn : 0 ≤ (C : ℝ) * cDom2 * (1 + Mscale θ D0 s) * Real.exp 5 := by
          have := cDom2_pos; have := Mscale_nonneg (θ := θ) hD0_1 s; positivity
        exact hs3.trans (mul_le_mul_of_nonneg_left hsq_tau hcoeff_nn)
      have hcard : ((cmpsAtStep J s).card : ℝ) ≤ 3 := by exact_mod_cast card_cmpsAtStep_le J s
      have hrhs_nn : 0 ≤ (C : ℝ) * cDom2 * (1 + Mscale θ D0 s) * Real.exp 5 *
          (ε / (10 * S_bd)) := by
        have := cDom2_pos; have := Mscale_nonneg (θ := θ) hD0_1 s; positivity
      calc ∑ c ∈ cmpsAtStep J s, expCmp c
          ≤ ∑ _c ∈ cmpsAtStep J s,
              (C : ℝ) * cDom2 * (1 + Mscale θ D0 s) * Real.exp 5 * (ε / (10 * S_bd)) :=
            Finset.sum_le_sum hbd_c
        _ = ((cmpsAtStep J s).card : ℝ) *
              ((C : ℝ) * cDom2 * (1 + Mscale θ D0 s) * Real.exp 5 * (ε / (10 * S_bd))) := by simp
        _ ≤ 3 * ((C : ℝ) * cDom2 * (1 + Mscale θ D0 s) * Real.exp 5 * (ε / (10 * S_bd))) :=
            mul_le_mul_of_nonneg_right hcard hrhs_nn
        _ = _ := by ring
    calc ∑ s ∈ Icc 0 (s0 - 1), ∑ c ∈ cmpsAtStep J s, expCmp c
        ≤ ∑ s ∈ Icc 0 (s0 - 1),
            3 * (C : ℝ) * cDom2 * (1 + Mscale θ D0 s) * Real.exp 5 * (ε / (10 * S_bd)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ s ∈ Icc 0 s0,
            3 * (C : ℝ) * cDom2 * (1 + Mscale θ D0 s) * Real.exp 5 * (ε / (10 * S_bd)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun s hs => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, by
              have := (Finset.mem_Icc.mp hs).2; omega⟩)
            fun s _ _ => by have := cDom2_pos; have := Mscale_nonneg (θ := θ) hD0_1 s; positivity
      _ = S_bd * (ε / (10 * S_bd)) := (Finset.sum_mul ..).symm
      _ = ε / 10 := by field_simp [hSbd_pos.ne']
  -- Step 8b: Large steps s ∈ Icc s0 J via Sections 4 and 5–7.
  have hexpCmp_hi : ∀ s ∈ Icc s0 J, ∀ c ∈ cmpsAtStep J s,
      expCmp c ≤ (C4 + C5) * (C : ℝ) * ((s : ℝ) ^ 2)⁻¹ +
        if c = .term then C4 * (C : ℝ) * (Fstar : ℝ) / (J : ℝ) ^ 2 else 0 := by
    intro s hs c hc
    have hsI := Finset.mem_Icc.mp hs
    have ⟨hc_val, hc_st⟩ := cmpsAtStep_valid hsI.2 hc
    let w : ℝ := c.wOf θ (X : ℝ) D0 Ystar
    let j : ℝ := jParam (X : ℝ) w
    let M : ℝ := Mscale θ D0 s
    let E_hi : Finset ℕ := (Icc 1 X).filter (fun n : ℕ =>
      (X : ℝ) ^ α ≤ (n : ℝ) ∧ y0 ^ B1 ≤ (n : ℝ) ∧
      ((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ) *
        (((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (Sprod (primesIoc (Y : ℝ) y0) n : ℝ)) ≤ (n : ℝ) ∧
      (∀ p : ℕ, Nat.Prime p → Ystar < p → ¬ p ^ 2 ∣ n * (n - 1)) ∧
      ∃ q ∈ (Q_X : Set ℕ), q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
        (n : ℝ) ≤ (highPart (Nat.floor w) q : ℝ) * w ^ M ∧
        let S_d := q.primeFactors.filter (fun p => Nat.floor w < p)
        j ^ ((1 : ℝ) / 10) ≤ (highPivotIndex w
          (S_d.filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)]))
          (S_d.filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])) : ℝ))
    have hsplit_c : ∀ ω : Fin J → PropState,
        ∑ n ∈ (Icc 1 X).filter (cmpHitEvent α θ D0 Y Ystar X Q_X Q₀ a c ω), (n : ℝ)⁻¹ ≤
          ∑ n ∈ (Icc 1 X).filter (cmpHitLowPivot α θ D0 Y Ystar X Q_X Q₀ a c ω), (n : ℝ)⁻¹ +
          ∑ n ∈ E_hi, (n : ℝ)⁻¹ := by
      intro ω
      have hsub : (Icc 1 X).filter (cmpHitEvent α θ D0 Y Ystar X Q_X Q₀ a c ω) ⊆
          (Icc 1 X).filter (cmpHitLowPivot α θ D0 Y Ystar X Q_X Q₀ a c ω) ∪ E_hi := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnI, hgood, hnQ0, hcol, q, hqQ, hqn, hmod, hsel⟩
        by_cases hlp : (highPivotIndex w
            ((highSupp w q).filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)]))
            ((highSupp w q).filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])) : ℝ) <
            j ^ ((1 : ℝ) / 10)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨hnI, hgood, hnQ0, hcol, q, hqQ, hqn, hmod, hsel, hlp⟩)
        · have hspec := selectedCmp_spec h hqQ hqn (Finset.mem_Icc.mp hnI).2
            (Finset.mem_Icc.mp hnI).1 hnQ0
            (fun q₀ hq₀ => ⟨(hQ0 q₀ hq₀).2.2, (hQ0 q₀ hq₀).2.1⟩) hmod ω
          have hact := hspec.2.2.1
          rw [hsel] at hact
          have hcb := comparison_bounds h hnI hgood (hQsf q hqQ).1 (hQsf q hqQ).2.1 hqn hmod
            (fun p hp => hQbin q (Finset.mem_coe.mpr hqQ) p hp) c hact
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hnI, hgood.1, h.goodN_y0_B1 hgood, h.goodN_FS_sq hgood, hgood.2.2.2.2,
              q, Finset.mem_coe.mpr hqQ, hqn, hmod, ?_, le_of_not_gt hlp⟩)
          simpa only [M, ← hc_st] using hcb.1
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun n : ℕ => (n : ℝ)⁻¹)
        fun _ _ _ => by positivity).trans
        (sum_union_le_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) fun _ => by positivity)
    have hlow_bd := hsec4 h hC hQsf
      (fun q hq p hp => hQbin q (Finset.mem_coe.mpr hq) p hp) hQbdd hQ0 c hc_val
      (by rw [show c.stepOf (Jmax θ (X : ℝ) D0 Ystar) = s from hc_st]; exact hs0_S4.trans hsI.1)
    rw [show c.stepOf (Jmax θ (X : ℝ) D0 Ystar) = s from hc_st] at hlow_bd
    have hzw := cmp_zw_bounds h hc_val
    have hYsw : (Ystar : ℝ) ≤ w := hzw.1.trans hzw.2.1
    have hwy0 : w ≤ y0 := by simpa only [y0, yScale_zero hX_pos] using hzw.2.2.1
    have hw_ys : w ≤ yScale θ (X : ℝ) D0 s := hc_st ▸ hzw.2.2.2
    have hw1 : (1 : ℝ) < w := lt_of_lt_of_le (by exact_mod_cast (show 1 < Ystar by omega)) hYsw
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have hs_le_j : (s : ℝ) ≤ j := jParam_ge_step hθ h.hθ1 h.hX1 hD0_1 s hw1 hw_ys
    have hJ5_j : J5 ≤ j := (hs0_J5.trans (by exact_mod_cast hsI.1)).trans hs_le_j
    have hM0 : 0 ≤ M := Mscale_nonneg hD0_1 s
    have hM_le_j : M ≤ j :=
      (Mscale_le_step hD0_1 (hs0_C0.trans (by exact_mod_cast hsI.1))).trans hs_le_j
    have hhi_bd : (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E_hi, (n : ℝ)⁻¹ ≤ C5 * (C : ℝ) / j ^ 2 := by
      have h0 := hsec5 (w := w) (M := M) hC hY hYY hYs24 hYsw hwy0
        (fun q hq => ⟨(hQsf q (Finset.mem_coe.mp hq)).1, (hQsf q (Finset.mem_coe.mp hq)).2.1⟩)
        hQbin hQbdd hJ5_j hM0 hM_le_j
      dsimp only at h0
      refine (le_of_eq ?_).trans h0
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext n
      simp only [E_hi, Finset.mem_filter, y0, j, jParam]
    have hhi_bd' : (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E_hi, (n : ℝ)⁻¹ ≤ C5 * (C : ℝ) / (s : ℝ) ^ 2 := by
      refine hhi_bd.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hs_pos) ?_)
      exact pow_le_pow_left₀ hs_pos.le hs_le_j 2
    have hcomb : expCmp c ≤
        ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
          ((Real.log (X : ℝ))⁻¹ *
            ∑ n ∈ (Icc 1 X).filter (cmpHitLowPivot α θ D0 Y Ystar X Q_X Q₀ a c ω), (n : ℝ)⁻¹) +
        (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E_hi, (n : ℝ)⁻¹ := by
      have hr : ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
          ((Real.log (X : ℝ))⁻¹ * ∑ n ∈ E_hi, (n : ℝ)⁻¹) =
          (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E_hi, (n : ℝ)⁻¹ := by
        rw [← Finset.sum_mul, hω_sum, one_mul]
      rw [← hr, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hsplit_c ω) (inv_nonneg.mpr hlogX_pos.le)) (hω_nn ω)
    by_cases hct : c = .term
    · have hl : ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
          ((Real.log (X : ℝ))⁻¹ *
            ∑ n ∈ (Icc 1 X).filter (cmpHitLowPivot α θ D0 Y Ystar X Q_X Q₀ a c ω), (n : ℝ)⁻¹) ≤
          C4 * (C : ℝ) * (Fstar : ℝ) / (J : ℝ) ^ 2 := by
        simpa only [J, Tfn, Fstar, hct] using hlow_bd.2 hct
      simp only [hct, ↓reduceIte, div_eq_mul_inv] at hl hhi_bd' hcomb ⊢
      have hC4_nn : 0 ≤ C4 * (C : ℝ) * ((s : ℝ) ^ 2)⁻¹ := by positivity
      linarith only [hcomb, hl, hhi_bd', hC4_nn]
    · have hl : ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
          ((Real.log (X : ℝ))⁻¹ *
            ∑ n ∈ (Icc 1 X).filter (cmpHitLowPivot α θ D0 Y Ystar X Q_X Q₀ a c ω), (n : ℝ)⁻¹) ≤
          C4 * (C : ℝ) / (s : ℝ) ^ 2 := by
        simpa only [J, Tfn] using hlow_bd.1 hct
      simp only [hct, ↓reduceIte, add_zero, div_eq_mul_inv] at hl hhi_bd' ⊢
      linarith only [hcomb, hl, hhi_bd']
  have hsum_hi : ∑ s ∈ Icc s0 J, ∑ c ∈ cmpsAtStep J s, expCmp c ≤ 2 * (ε / 10) := by
    have h1 : ∑ s ∈ Icc s0 J, ∑ c ∈ cmpsAtStep J s, expCmp c ≤
        ∑ s ∈ Icc s0 J, ∑ _c ∈ cmpsAtStep J s, (C4 + C5) * (C : ℝ) * ((s : ℝ) ^ 2)⁻¹ +
        ∑ s ∈ Icc s0 J, ∑ c ∈ cmpsAtStep J s,
          if c = .term then C4 * (C : ℝ) * (Fstar : ℝ) / (J : ℝ) ^ 2 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s hs => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun c hc => hexpCmp_hi s hs c hc
    have hmain : ∑ s ∈ Icc s0 J, ∑ _c ∈ cmpsAtStep J s,
        (C4 + C5) * (C : ℝ) * ((s : ℝ) ^ 2)⁻¹ ≤ ε / 10 := by
      calc _ ≤ ∑ s ∈ Icc s0 J, 3 * (C4 + C5) * (C : ℝ) * ((s : ℝ) ^ 2)⁻¹ := by
            refine Finset.sum_le_sum fun s _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((cmpsAtStep J s).card : ℝ) ≤ 3 := by
              exact_mod_cast card_cmpsAtStep_le J s
            have hnn : 0 ≤ (C4 + C5) * (C : ℝ) * ((s : ℝ) ^ 2)⁻¹ := by positivity
            linarith [mul_le_mul_of_nonneg_right hcard hnn]
        _ = 3 * (C4 + C5) * (C : ℝ) * ∑ s ∈ Icc s0 J, ((s : ℝ) ^ 2)⁻¹ := (Finset.mul_sum ..).symm
        _ ≤ 3 * (C4 + C5) * (C : ℝ) * (2 / (s0 : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two_div hs0_2) (by positivity)
        _ = 6 * (C4 + C5) * (C : ℝ) / (s0 : ℝ) := by ring
        _ ≤ ε / 10 := hs0_eps
    have hterm_val : ∑ s ∈ Icc s0 J, ∑ c ∈ cmpsAtStep J s,
        (if c = .term then C4 * (C : ℝ) * (Fstar : ℝ) / (J : ℝ) ^ 2 else 0) ≤
        C4 * (C : ℝ) * (Fstar : ℝ) / (J : ℝ) ^ 2 := by
      have hnn : 0 ≤ C4 * (C : ℝ) * (Fstar : ℝ) / (J : ℝ) ^ 2 := by positivity
      have hsingle : ∀ s ∈ Icc s0 J, s ≠ J →
          ∑ c ∈ cmpsAtStep J s,
            (if c = .term then C4 * (C : ℝ) * (Fstar : ℝ) / (J : ℝ) ^ 2 else 0) = 0 := by
        intro s hs hne
        refine Finset.sum_eq_zero fun c hc => ?_
        have hst := (cmpsAtStep_valid (Finset.mem_Icc.mp hs).2 hc).2
        have hct : c ≠ .term := by rintro rfl; simp [Cmp.stepOf] at hst; exact hne hst.symm
        simp [hct]
      rw [Finset.sum_eq_single J hsingle
        (fun hnot => absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot)]
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact hnn
    have hterm_eps : C4 * (C : ℝ) * (Fstar : ℝ) / (J : ℝ) ^ 2 ≤ ε / 10 := by
      refine (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hJreq_pos) ?_).trans
        hJreq_eps
      exact pow_le_pow_left₀ hJreq_pos.le (by exact_mod_cast hJ_ge) 2
    linarith only [h1, hmain, hterm_val, hterm_eps]
  have hlog_eq : logMass X (delayedHit (Q_X : Set ℕ) a \ fullCong Q₀ a) =
      (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E_all, (n : ℝ)⁻¹ := by
    unfold logMass
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n; simp [E_all]
  rw [hlog_eq]
  rw [hIcc_split, Finset.sum_union hIcc_disj] at hEgood_avg
  linarith only [hsplit_all, hgood_discard, hEgood_avg, hYs_eps2, hsum_low, hsum_hi]

/-! ### 4. Main Theorems: Bounded High Tuples and Larger-Prime Binary Rule -/

private lemma haarMeasure_nonneg (Q : Set ℕ) (a : ℕ → ℤ) : 0 ≤ haarMeasure Q a :=
  (periodicDensityOf_nonneg _ _).trans
    (le_ciSup (f := fun N => prefixHaar (truncQ Q N) a)
      ⟨1, by rintro _ ⟨N, rfl⟩; exact prefixHaar_le_one _ _⟩ 0)

private lemma logMass_strict_lower {Q : Set ℕ} {a : ℕ → ℤ} (Y X : ℕ) (hX : 2 ≤ X) :
    logMass X (fullCong (truncQ Q Y) a) - (Y : ℝ) / Real.log (X : ℝ) ≤
      logMass X (strictDelayedHit Q a) := by
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  unfold logMass
  rw [div_eq_mul_inv, mul_comm (Y : ℝ), ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlogX_pos.le)
  have hsub : (Finset.Icc 1 X).filter (fun n => n ∈ fullCong (truncQ Q Y) a) ⊆
      (Finset.Icc 1 X).filter (fun n => n ∈ strictDelayedHit Q a) ∪ Finset.Icc 1 Y := by
    intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnI, ⟨q, hq, hm⟩⟩
    by_cases hle : n ≤ Y
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1, hle⟩)
    · rcases Finset.mem_filter.mp hq with ⟨hqI, hqQ⟩
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hnI, (Finset.mem_Icc.mp hnI).1, q, hqQ,
          by have := (Finset.mem_Icc.mp hqI).2; omega, hm⟩)
  have hYsum : ∑ n ∈ Finset.Icc 1 Y, (n : ℝ)⁻¹ ≤ (Y : ℝ) := by
    calc _ ≤ ∑ _n ∈ Finset.Icc 1 Y, (1 : ℝ) := Finset.sum_le_sum fun n hn =>
          inv_le_one_of_one_le₀ (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
      _ = (Y : ℝ) := by simp
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun n : ℕ => (n : ℝ)⁻¹)
    fun _ _ _ => by positivity).trans
    (sum_union_le_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) fun _ => by positivity)
  linarith

private lemma natMass_strict_lower {Q : Set ℕ} {a : ℕ → ℤ} (Y X : ℕ) :
    natMass X (fullCong (truncQ Q Y) a) - (Y : ℝ) / (X : ℝ) ≤
      natMass X (strictDelayedHit Q a) := by
  by_cases hX : X = 0
  · simp [hX, natMass]
  have hXr : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX
  unfold natMass; rw [← sub_div]
  refine div_le_div_of_nonneg_right ?_ hXr.le
  have hsub : (Finset.Icc 1 X).filter (fun n => n ∈ fullCong (truncQ Q Y) a) ⊆
      (Finset.Icc 1 X).filter (fun n => n ∈ strictDelayedHit Q a) ∪ Finset.Icc 1 Y := by
    intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnI, ⟨q, hq, hm⟩⟩
    by_cases hle : n ≤ Y
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1, hle⟩)
    · rcases Finset.mem_filter.mp hq with ⟨hqI, hqQ⟩
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hnI, (Finset.mem_Icc.mp hnI).1, q, hqQ,
          by have := (Finset.mem_Icc.mp hqI).2; omega, hm⟩)
  have h1 : ((Finset.Icc 1 X).filter (fun n => n ∈ fullCong (truncQ Q Y) a)).card ≤
      ((Finset.Icc 1 X).filter (fun n => n ∈ strictDelayedHit Q a)).card + Y := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    simp
  have h1r : (((Finset.Icc 1 X).filter (fun n => n ∈ fullCong (truncQ Q Y) a)).card : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n => n ∈ strictDelayedHit Q a)).card : ℝ) + Y := by
    exact_mod_cast h1
  linarith

private lemma strict_subset_delayed (Q : Set ℕ) (a : ℕ → ℤ) :
    strictDelayedHit Q a ⊆ delayedHit Q a :=
  fun _ ⟨hn1, q, hqQ, hqn, hm⟩ => ⟨hn1, q, hqQ, hqn.le, hm⟩

private lemma logMass_mono_set {E F : Set ℕ} (hEF : E ⊆ F) {X : ℕ} (hX : 2 ≤ X) :
    logMass X E ≤ logMass X F := by
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  unfold logMass
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlogX_pos.le)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun n hn => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, hEF (Finset.mem_filter.mp hn).2⟩)
    fun _ _ _ => by positivity

private lemma logMass_eventually_close_both (C : ℕ) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hQbin : IsBinaryResidues Q a)
    (hQbdd : HasBoundedHighTuples C Q a) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₁ : ℕ, ∀ X, X₁ ≤ X →
      haarMeasure Q a - ε < logMass X (strictDelayedHit Q a) ∧
      logMass X (delayedHit Q a) < haarMeasure Q a + ε := by
  obtain ⟨δ, hδ, htail⟩ := uniform_finite_tail_estimate C (ε := ε / 3) (by linarith)
  have hη : 0 < min (ε / 3) δ := lt_min (by linarith) hδ
  rcases (Metric.tendsto_atTop.mp (tendsto_prefixHaar Q a)) (min (ε / 3) δ) hη with ⟨N₀, hN₀⟩
  let Y : ℕ := max 3 N₀
  have hY3 : 3 ≤ Y := le_max_left _ _
  let Q₀ : Finset ℕ := truncQ Q Y
  have hQ₀_info : ∀ q₀ ∈ Q₀, 1 ≤ q₀ ∧ Squarefree q₀ ∧ q₀ ≤ Y := fun q₀ hq₀ => by
    rcases Finset.mem_filter.mp hq₀ with ⟨hqI, hqQ⟩
    exact ⟨(hQsf q₀ hqQ).1, (hQsf q₀ hqQ).2, (Finset.mem_Icc.mp hqI).2⟩
  have hM0 : 1 ≤ Q₀.lcm id := lcm_id_pos fun q₀ hq₀ => (hQ₀_info q₀ hq₀).1
  have hper0 : IsPeriodic (Q₀.lcm id) (fullCong Q₀ a) := isPeriodic_fullCong fun q₀ hq₀ => Finset.dvd_lcm hq₀
  rcases (Metric.tendsto_atTop.mp (tendsto_logMass_periodic hM0 hper0)) (ε / 3) (by linarith) with
    ⟨Xp, hXp⟩
  obtain ⟨Xt, hXt⟩ := htail Y hY3
  refine ⟨max (max Y Xp) (max Xt (Nat.ceil (Real.exp (3 * (Y : ℝ) / ε)) + 2)), fun X hX => ?_⟩
  have hYX : Y ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hX2 : 2 ≤ X := by omega
  have hXp_le : Xp ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hXt_le : Xt ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hY_err : (Y : ℝ) / Real.log (X : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hlogX_pos]
    have h1 : 3 * (Y : ℝ) / ε < Real.log (X : ℝ) := by
      rw [← Real.log_exp (3 * (Y : ℝ) / ε)]
      refine Real.log_lt_log (Real.exp_pos _) ?_
      have hc := Nat.le_ceil (Real.exp (3 * (Y : ℝ) / ε))
      have hm : (Nat.ceil (Real.exp (3 * (Y : ℝ) / ε)) : ℝ) + 2 ≤ (X : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
      linarith
    linarith [(div_lt_iff₀ hε).mp h1]
  have hpref_close := abs_lt.mp (Real.dist_eq _ _ ▸ hXp X hXp_le)
  have hup : periodicDensityOf (Q₀.lcm id) (fullCong Q₀ a) = prefixHaar Q₀ a := rfl
  rw [hup] at hpref_close
  have hu_le : prefixHaar Q₀ a ≤ haarMeasure Q a :=
    le_ciSup (f := fun N => prefixHaar (truncQ Q N) a)
      ⟨1, by rintro _ ⟨N, rfl⟩; exact prefixHaar_le_one _ _⟩ Y
  have hN0_Y := abs_lt.mp (Real.dist_eq _ _ ▸ hN₀ Y (le_max_right _ _))
  have hu_ge : haarMeasure Q a - ε / 3 < prefixHaar Q₀ a := by
    have hml := min_le_left (ε / 3) δ
    dsimp only [Q₀]
    linarith only [hN0_Y.1, hml]
  have hu_δ : haarMeasure Q a - prefixHaar Q₀ a < δ := by
    have hmr := min_le_right (ε / 3) δ
    dsimp only [Q₀]
    linarith only [hN0_Y.1, hmr]
  let Q_X : Finset ℕ := truncQ Q X
  have hQ_sub : Q₀ ⊆ Q_X := fun q hq => by
    rcases Finset.mem_filter.mp hq with ⟨hqI, hqQ⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqI).1, (Finset.mem_Icc.mp hqI).2.trans hYX⟩, hqQ⟩
  have hQX_info : ∀ q ∈ Q_X, 1 ≤ q ∧ Squarefree q ∧ q ≤ X := fun q hq => by
    rcases Finset.mem_filter.mp hq with ⟨hqI, hqQ⟩
    exact ⟨(hQsf q hqQ).1, (hQsf q hqQ).2, (Finset.mem_Icc.mp hqI).2⟩
  have htau_le : tailHaar Q_X Q₀ a ≤ δ := by
    rw [tailHaar_eq_sub (fun q hq => (hQX_info q hq).1) hQ_sub]
    have hsupX : prefixHaar Q_X a ≤ haarMeasure Q a :=
      le_ciSup (f := fun N => prefixHaar (truncQ Q N) a)
        ⟨1, by rintro _ ⟨N, rfl⟩; exact prefixHaar_le_one _ _⟩ X
    linarith
  have htail_bd := hXt X hXt_le Q_X Q₀ a hQX_info hQ₀_info
    (fun q hq => hQbin q (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2)
    (fun w hw d => by
      rcases hQbdd w hw d with ⟨T, hTc, hTq⟩
      exact ⟨T, hTc, fun q hq hd =>
        hTq q (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2 hd⟩)
    htau_le
  have hub_cov : logMass X (delayedHit Q a) ≤
      logMass X (fullCong Q₀ a) + logMass X (delayedHit (Q_X : Set ℕ) a \ fullCong Q₀ a) := by
    unfold logMass; rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlogX_pos.le)
    have hsub : (Finset.Icc 1 X).filter (fun n => n ∈ delayedHit Q a) ⊆
        (Finset.Icc 1 X).filter (fun n => n ∈ fullCong Q₀ a) ∪
        (Finset.Icc 1 X).filter (fun n => n ∈ delayedHit (Q_X : Set ℕ) a \ fullCong Q₀ a) := by
      intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnI, hn1, q, hqQ, hqn, hm⟩
      by_cases h0 : n ∈ fullCong Q₀ a
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, h0⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, ⟨hn1, q, ?_, hqn, hm⟩, h0⟩)
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(hQsf q hqQ).1, hqn.trans (Finset.mem_Icc.mp hnI).2⟩, hqQ⟩)
    have hst := (Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun n : ℕ => (n : ℝ)⁻¹)
      fun _ _ _ => by positivity).trans
      (sum_union_le_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) fun _ => by positivity)
    convert hst
  have hlb := logMass_strict_lower (Q := Q) (a := a) Y X hX2
  constructor <;> linarith

private lemma survivor_of_log_density {E : Set ℕ} {L : ℝ}
    (ht : Tendsto (fun X => logMass X E) atTop (nhds L)) :
    Tendsto (fun X => logMass X Eᶜ) atTop (nhds (1 - L)) := by
  have heq : ∀ X : ℕ, logMass X Eᶜ = logMass X Set.univ - logMass X E := fun X => by
    unfold logMass
    rw [← mul_sub]; congr 1
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
      (fun n => n ∈ E) (fun n => (n : ℝ)⁻¹)
    simp only [Set.mem_univ, Finset.filter_true, Set.mem_compl_iff] at *
    linarith
  simp_rw [heq]
  exact tendsto_logMass_univ.sub ht

private lemma haar_le_liminf_strict (Q : Set ℕ) (a : ℕ → ℤ) :
    haarMeasure Q a ≤ liminf (fun X => natMass X (strictDelayedHit Q a)) atTop := by
  refine ciSup_le fun Y => ?_
  let Q₀ : Finset ℕ := truncQ Q Y
  have hM0 : 1 ≤ Q₀.lcm id :=
    lcm_id_pos fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hper0 : IsPeriodic (Q₀.lcm id) (fullCong Q₀ a) := isPeriodic_fullCong fun q hq => Finset.dvd_lcm hq
  have ht_sub : Tendsto (fun X : ℕ => natMass X (fullCong Q₀ a) - (Y : ℝ) / (X : ℝ))
      atTop (nhds (prefixHaar Q₀ a)) := by
    simpa [prefixHaar] using
      (tendsto_natMass_periodic hM0 hper0).sub (tendsto_const_div_atTop_nhds_zero_nat (Y : ℝ))
  rw [← ht_sub.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun X => natMass_strict_lower Y X)
    ⟨-(Y : ℝ), eventually_map.mpr (Eventually.of_forall fun X => by
      have : (Y : ℝ) / (X : ℝ) ≤ Y := by
        by_cases hX : X = 0
        · simp [hX]
        · exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ X))
      linarith [natMass_nonneg X (fullCong Q₀ a)])⟩
    (isCoboundedUnder_ge_of_le atTop (x := (1 : ℝ)) fun X => natMass_le_one X _)

/-- Main theorem (general `C`): logarithmic density of `delayedHit Q a` equals `haarMeasure Q a`. -/
theorem bounded_high_log_density (C : ℕ) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hQbin : IsBinaryResidues Q a)
    (hQbdd : HasBoundedHighTuples C Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)) atTop (nhds (haarMeasure Q a)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := logMass_eventually_close_both C Q a hQsf hQbin hQbdd ε hε
  refine ⟨max 2 X₁, fun X hX => ?_⟩
  have ⟨hlo, hhi⟩ := hX₁ X (le_trans (le_max_right _ _) hX)
  have hmono := logMass_mono_set (strict_subset_delayed Q a) (le_trans (le_max_left _ _) hX)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Main theorem (general `C`, survivor set): logarithmic density of `(delayedHit Q a)ᶜ` equals `1 - μ(U)`. -/
theorem bounded_high_survivor_log_density (C : ℕ) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hQbin : IsBinaryResidues Q a)
    (hQbdd : HasBoundedHighTuples C Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)ᶜ) atTop (nhds (1 - haarMeasure Q a)) :=
  survivor_of_log_density (bounded_high_log_density C Q a hQsf hQbin hQbdd)

/-- Main theorem (general `C`): lower natural density of `delayedHit Q a` equals `haarMeasure Q a`. -/
theorem bounded_high_lower_nat_density (C : ℕ) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hQbin : IsBinaryResidues Q a)
    (hQbdd : HasBoundedHighTuples C Q a) :
    liminf (fun X => natMass X (delayedHit Q a)) atTop = haarMeasure Q a := by
  refine le_antisymm
    (liminf_natMass_le_of_tendsto_logMass (haarMeasure_nonneg Q a)
      (bounded_high_log_density C Q a hQsf hQbin hQbdd)) ?_
  refine (haar_le_liminf_strict Q a).trans ?_
  refine liminf_le_liminf (Eventually.of_forall fun X => ?_)
    ⟨0, eventually_map.mpr (Eventually.of_forall fun X => natMass_nonneg X _)⟩
    (isCoboundedUnder_ge_of_le atTop (x := (1 : ℝ)) fun X => natMass_le_one X _)
  unfold natMass
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun n hn =>
    Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hn).1, strict_subset_delayed Q a (Finset.mem_filter.mp hn).2⟩

/-- Main theorem (general `C`, strict `q < n` variant): logarithmic density equals `μ(U)`. -/
theorem bounded_high_strict_log_density (C : ℕ) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hQbin : IsBinaryResidues Q a)
    (hQbdd : HasBoundedHighTuples C Q a) :
    Tendsto (fun X => logMass X (strictDelayedHit Q a)) atTop (nhds (haarMeasure Q a)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := logMass_eventually_close_both C Q a hQsf hQbin hQbdd ε hε
  refine ⟨max 2 X₁, fun X hX => ?_⟩
  have ⟨hlo, hhi⟩ := hX₁ X (le_trans (le_max_right _ _) hX)
  have hmono := logMass_mono_set (strict_subset_delayed Q a) (le_trans (le_max_left _ _) hX)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Main theorem (general `C`, strict `q < n` survivor set): logarithmic density equals `1 - μ(U)`. -/
theorem bounded_high_strict_survivor_log_density (C : ℕ) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hQbin : IsBinaryResidues Q a)
    (hQbdd : HasBoundedHighTuples C Q a) :
    Tendsto (fun X => logMass X (strictDelayedHit Q a)ᶜ) atTop (nhds (1 - haarMeasure Q a)) :=
  survivor_of_log_density (bounded_high_strict_log_density C Q a hQsf hQbin hQbdd)

/-- Main theorem (general `C`, strict `q < n` variant): lower natural density equals `μ(U)`. -/
theorem bounded_high_strict_lower_nat_density (C : ℕ) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hQbin : IsBinaryResidues Q a)
    (hQbdd : HasBoundedHighTuples C Q a) :
    liminf (fun X => natMass X (strictDelayedHit Q a)) atTop = haarMeasure Q a :=
  le_antisymm
    (liminf_natMass_le_of_tendsto_logMass (haarMeasure_nonneg Q a)
      (bounded_high_strict_log_density C Q a hQsf hQbin hQbdd))
    (haar_le_liminf_strict Q a)

/-- Displayed `C = 1` theorem: logarithmic density of `delayedHit Q a` equals `μ(U)`. -/
theorem larger_prime_rule_log_density (c : ℕ → Finset ℕ → Bool) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hrule : RealizesLargerPrimeRule c Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)) atTop (nhds (haarMeasure Q a)) :=
  have ⟨hbin, hbdd⟩ := realizesLargerPrimeRule_isBinary_and_bounded c Q a hrule
  bounded_high_log_density 1 Q a hQsf hbin hbdd

/-- Displayed `C = 1` theorem (survivor set): logarithmic density of `(delayedHit Q a)ᶜ` equals `1 - μ(U)`. -/
theorem larger_prime_rule_survivor_log_density (c : ℕ → Finset ℕ → Bool) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hrule : RealizesLargerPrimeRule c Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)ᶜ) atTop (nhds (1 - haarMeasure Q a)) :=
  have ⟨hbin, hbdd⟩ := realizesLargerPrimeRule_isBinary_and_bounded c Q a hrule
  bounded_high_survivor_log_density 1 Q a hQsf hbin hbdd

/-- Displayed `C = 1` theorem: lower natural density of `delayedHit Q a` equals `μ(U)`. -/
theorem larger_prime_rule_lower_nat_density (c : ℕ → Finset ℕ → Bool) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hrule : RealizesLargerPrimeRule c Q a) :
    liminf (fun X => natMass X (delayedHit Q a)) atTop = haarMeasure Q a :=
  have ⟨hbin, hbdd⟩ := realizesLargerPrimeRule_isBinary_and_bounded c Q a hrule
  bounded_high_lower_nat_density 1 Q a hQsf hbin hbdd

/-- Displayed `C = 1` theorem (strict `q < n` variant): logarithmic density equals `μ(U)`. -/
theorem larger_prime_rule_strict_log_density (c : ℕ → Finset ℕ → Bool) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hrule : RealizesLargerPrimeRule c Q a) :
    Tendsto (fun X => logMass X (strictDelayedHit Q a)) atTop (nhds (haarMeasure Q a)) :=
  have ⟨hbin, hbdd⟩ := realizesLargerPrimeRule_isBinary_and_bounded c Q a hrule
  bounded_high_strict_log_density 1 Q a hQsf hbin hbdd

/-- Displayed `C = 1` theorem (strict `q < n` variant): lower natural density equals `μ(U)`. -/
theorem larger_prime_rule_strict_lower_nat_density (c : ℕ → Finset ℕ → Bool) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hrule : RealizesLargerPrimeRule c Q a) :
    liminf (fun X => natMass X (strictDelayedHit Q a)) atTop = haarMeasure Q a :=
  have ⟨hbin, hbdd⟩ := realizesLargerPrimeRule_isBinary_and_bounded c Q a hrule
  bounded_high_strict_lower_nat_density 1 Q a hQsf hbin hbdd

/-- Closing exponent inequality of Section 7 (`b = 32`, value `≈ -0.07135 < -0.06`). -/
theorem closing_exponent_lt :
    ((2 : ℝ) / 32 + 4 / 100) * Real.log 2 -
      (9 / 10 : ℝ) * ((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) < -(6 / 100 : ℝ) :=
  Erdos25Agxd3y.Sec7.closing_exponent_lt

end Erdos25Agxd3y.Main
