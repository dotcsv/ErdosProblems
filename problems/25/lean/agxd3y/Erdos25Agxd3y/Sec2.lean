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

public import Erdos25Agxd3y.Sieve
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Section 2: Core Definitions, Pattern Models, Fiber Shift, and Domination

This module formalizes Section 1's problem definitions and all comparison and
domination lemmas of Section 2 of `25/agxd3y`:

* `IsSquarefreeSystem`, `IsBinaryResidues`, `highPart`, `HasBoundedHighTuples`,
  `RealizesLargerPrimeRule`, and the congruence/density definitions.
* Finite binary-with-blanks pattern spaces `patSpace P` represented as disjoint
  pairs `(S0, S1)` of subsets of `P`, with true law `nuWeight P` and high-support
  Bernoulli law `piWeight P`.
* Generic Bernoulli exponential moments and Chernoff upper/lower tail bounds.
* Test predicate `testF`, monotonicity `testF_mono`, and CRT upper bound by
  `tailHaar`.
* Fiber-shift domination for deterministic binary colorings on high supports.
* Arithmetic-to-model domination: eq. `(2)` (`joint_domination_eq2`), low
  domination through `y_0` (`low_domination_y0`), direct summation
  (`direct_sum_prog_le`, `direct_sum_high_bound`, `direct_sum_terminal`).
-/

@[expose] public section

open scoped BigOperators Classical
open Finset Erdos25Arith Erdos25Agxd3y.Mertens Erdos25Agxd3y.Sieve

namespace Erdos25Agxd3y.Sec2

/-! ### 1. Problem definitions -/

/-- Every modulus in `Q` is a positive squarefree integer. -/
def IsSquarefreeSystem (Q : Set ℕ) : Prop :=
  ∀ q ∈ Q, 1 ≤ q ∧ Squarefree q

/-- Every prime factor `p` of `q ∈ Q` receives residue `0` or `1` modulo `p`. -/
def IsBinaryResidues (Q : Set ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ q ∈ Q, ∀ p ∈ q.primeFactors,
    a q ≡ 0 [ZMOD (p : ℤ)] ∨ a q ≡ 1 [ZMOD (p : ℤ)]

/-- Product of prime factors of `q` strictly exceeding `w`. -/
def highPart (w q : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors.filter (fun p => w < p), p

/-- At every integer cutoff `w ≥ 2` and every `d`, at most `C` residue classes modulo `d`
occur among `a q` for `q ∈ Q` with `highPart w q = d`. -/
def HasBoundedHighTuples (C : ℕ) (Q : Set ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ d : ℕ,
    ∃ T : Finset ℤ, T.card ≤ C ∧
      ∀ q ∈ Q, highPart w q = d → ∃ r ∈ T, a q ≡ r [ZMOD (d : ℤ)]

/-- Displayed larger-prime rule: `a q ≡ c p {t > p : t ∣ q, t prime} (mod p)` for `p ∣ q`. -/
def RealizesLargerPrimeRule (c : ℕ → Finset ℕ → Bool) (Q : Set ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ q ∈ Q, ∀ p ∈ q.primeFactors,
    a q ≡ (if c p (q.primeFactors.filter (fun t => p < t)) then 1 else 0) [ZMOD (p : ℤ)]

/-- Delayed congruence set `B = {n ≥ 1 : ∃ q ∈ Q, q ≤ n ∧ n ≡ a q (mod q)}`. -/
def delayedHit (Q : Set ℕ) (a : ℕ → ℤ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)]}

/-- Strict delayed congruence set `{n ≥ 1 : ∃ q ∈ Q, q < n ∧ n ≡ a q (mod q)}`. -/
def strictDelayedHit (Q : Set ℕ) (a : ℕ → ℤ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∃ q ∈ Q, q < n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)]}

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

/-- Profinite Haar probability `μ(U) = sup_N μ(U_{≤ N})`. -/
noncomputable def haarMeasure (Q : Set ℕ) (a : ℕ → ℤ) : ℝ :=
  ⨆ N : ℕ, prefixHaar (truncQ Q N) a

/-- Normalized logarithmic mass `ν_X(E) = (1 / log X) * ∑_{1 ≤ n ≤ X, n ∈ E} 1 / n`. -/
noncomputable def logMass (X : ℕ) (E : Set ℕ) : ℝ :=
  (Real.log (X : ℝ))⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ∈ E), (n : ℝ)⁻¹

/-- Natural counting ratio `d_X(E) = #{1 ≤ n ≤ X : n ∈ E} / X`. -/
noncomputable def natMass (X : ℕ) (E : Set ℕ) : ℝ :=
  (((Finset.Icc 1 X).filter (fun n => n ∈ E)).card : ℝ) / (X : ℝ)

/-- Periodicity of a subset of `ℕ` modulo `M`. -/
def IsPeriodic (M : ℕ) (E : Set ℕ) : Prop :=
  ∀ x y : ℕ, x % M = y % M → (x ∈ E ↔ y ∈ E)

lemma highPart_pos (w q : ℕ) : 0 < highPart w q :=
  prod_primes_pos _ fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

lemma highPart_dvd {w q : ℕ} (hq : Squarefree q) : highPart w q ∣ q := by
  have heq := prod_primeFactors_eq_of_squarefree hq
  conv_rhs => rw [← heq]
  exact Finset.prod_dvd_prod_of_subset _ _ id (filter_subset _ _)

lemma highPart_dvd_int {w q : ℕ} (hq : Squarefree q) : (highPart w q : ℤ) ∣ (q : ℤ) :=
  Int.natCast_dvd_natCast.mpr (highPart_dvd hq)

lemma exists_residues_of_largerPrimeRule (c : ℕ → Finset ℕ → Bool) (Q : Set ℕ) :
    ∃ a : ℕ → ℤ, RealizesLargerPrimeRule c Q a := by
  have h : ∀ q : ℕ, ∃ x : ℤ, ∀ p ∈ q.primeFactors,
      x ≡ (if c p (q.primeFactors.filter (fun t => p < t)) then 1 else 0) [ZMOD (p : ℤ)] :=
    fun q => exists_int_modEq_primes q.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
      (fun p => if c p (q.primeFactors.filter (fun t => p < t)) then 1 else 0)
  exact ⟨fun q => Classical.choose (h q), fun q _ p hp => Classical.choose_spec (h q) p hp⟩

lemma realizesLargerPrimeRule_isBinary_and_bounded (c : ℕ → Finset ℕ → Bool)
    (Q : Set ℕ) (a : ℕ → ℤ) (h : RealizesLargerPrimeRule c Q a) :
    IsBinaryResidues Q a ∧ HasBoundedHighTuples 1 Q a := by
  refine ⟨fun q hq p hp => ?_, fun w _ d => ?_⟩
  · have := h q hq p hp; split_ifs at this <;> [exact Or.inr this; exact Or.inl this]
  · rcases exists_int_modEq_primes d.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
      (fun p => if c p (d.primeFactors.filter (fun t => p < t)) then 1 else 0) with ⟨r, hr⟩
    refine ⟨{r}, by simp, fun q hq hd => ⟨r, mem_singleton_self r, ?_⟩⟩
    have hdpf : d.primeFactors = q.primeFactors.filter (fun p => w < p) := by
      rw [← hd]; exact primeFactors_prod_primes _ fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    rw [← hd]; unfold highPart
    refine (int_modEq_prod_primes (fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).mpr ?_
    intro p hp
    have hpq : p ∈ q.primeFactors := (mem_filter.mp hp).1
    have hpw : w < p := (mem_filter.mp hp).2
    have hpd : p ∈ d.primeFactors := hdpf.symm ▸ hp
    have hfilt : q.primeFactors.filter (fun t => p < t) = d.primeFactors.filter (fun t => p < t) := by
      rw [hdpf]; ext t; simp only [mem_filter]; constructor
      · rintro ⟨ht, hpt⟩; exact ⟨⟨ht, by omega⟩, hpt⟩
      · rintro ⟨⟨ht, _⟩, hpt⟩; exact ⟨ht, hpt⟩
    exact (h q hq p hpq).trans (hfilt ▸ (hr p hpd).symm)

/-- Index the `≤ C` allowed residue classes on each high support `S` by `Fin C` (when `1 ≤ C`). -/
lemma exists_indexed_high_tuples {C : ℕ} (_hC : 1 ≤ C) {Q : Set ℕ} {a : ℕ → ℤ}
    (hb : HasBoundedHighTuples C Q a) (w : ℕ) (hw : 2 ≤ w) :
    ∃ r : Fin C → Finset ℕ → ℤ, ∀ q ∈ Q,
      ∃ idx : Fin C,
        a q ≡ r idx (q.primeFactors.filter (fun p => w < p)) [ZMOD (highPart w q : ℤ)] := by
  have hex : ∀ S : Finset ℕ, ∃ f : Fin C → ℤ,
      ∀ q ∈ Q, q.primeFactors.filter (fun p => w < p) = S →
        ∃ idx : Fin C, a q ≡ f idx [ZMOD (∏ p ∈ S, p : ℕ)] := by
    intro S
    rcases hb w hw (∏ p ∈ S, p) with ⟨T, hTc, hT⟩
    let e := T.equivFin
    refine ⟨fun i => if hi : i.val < T.card then (e.symm ⟨i.val, hi⟩).val else 0, ?_⟩
    intro q hq hSq
    have hdh : highPart w q = ∏ p ∈ S, p := by unfold highPart; rw [hSq]
    rcases hT q hq hdh with ⟨rv, hrv, hmod⟩
    let j := e ⟨rv, hrv⟩
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hTc⟩, ?_⟩
    dsimp only
    simp only [j.isLt, ↓reduceDIte]
    simpa [j] using hmod
  exact ⟨fun idx S => Classical.choose (hex S) idx,
    fun q hq => Classical.choose_spec (hex _) q hq rfl⟩

/-! ### 2. Binary-with-blanks pattern spaces and product distributions -/

/-- Patterns on prime set `P`: disjoint pairs `(S0, S1)` of subsets of `P`,
encoding digit `0` on `S0`, digit `1` on `S1`, and blank on `P \ (S0 ∪ S1)`. -/
def patSpace (P : Finset ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  (P.powerset ×ˢ P.powerset).filter (fun s => Disjoint s.1 s.2)

lemma mem_patSpace {P : Finset ℕ} {u : Finset ℕ × Finset ℕ} :
    u ∈ patSpace P ↔ u.1 ⊆ P ∧ u.2 ⊆ P ∧ Disjoint u.1 u.2 := by
  simp [patSpace, and_assoc]

/-- Filling blanks: `u ≤ v` iff `u.1 ⊆ v.1` and `u.2 ⊆ v.2`. -/
def patLe (u v : Finset ℕ × Finset ℕ) : Prop :=
  u.1 ⊆ v.1 ∧ u.2 ⊆ v.2

lemma patLe_refl (u : Finset ℕ × Finset ℕ) : patLe u u := ⟨Subset.rfl, Subset.rfl⟩
lemma patLe_trans {u v w : Finset ℕ × Finset ℕ} (h1 : patLe u v) (h2 : patLe v w) : patLe u w :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Pointwise union of two patterns (typically on disjoint prime sets). -/
def patUnion (u v : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ := (u.1 ∪ v.1, u.2 ∪ v.2)

/-- Restriction of a pattern to a subset `P'`. -/
def patRestrict (P' : Finset ℕ) (u : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
  (u.1 ∩ P', u.2 ∩ P')

/-- True-law pattern of an integer `n` on a finite set of primes `P`. -/
def natPat (P : Finset ℕ) (n : ℕ) : Finset ℕ × Finset ℕ :=
  (P.filter (fun p => (n : ℤ) ≡ 0 [ZMOD (p : ℤ)]),
   P.filter (fun p => (n : ℤ) ≡ 1 [ZMOD (p : ℤ)]))

/-- Pattern induced by a residue `r` on a finite set of primes `S`. -/
def resPat (S : Finset ℕ) (r : ℤ) : Finset ℕ × Finset ℕ :=
  (S.filter (fun p => r ≡ 0 [ZMOD (p : ℤ)]),
   S.filter (fun p => r ≡ 1 [ZMOD (p : ℤ)]))

/-- Product of nonblank primes of `n` in `P`. -/
def Sprod (P : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ (natPat P n).1 ∪ (natPat P n).2, p

lemma natPat_mem {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    natPat P n ∈ patSpace P := by
  refine mem_patSpace.mpr ⟨filter_subset _ _, filter_subset _ _, Finset.disjoint_left.mpr fun p h0 h1 => ?_⟩
  have hm0 := (mem_filter.mp h0).2
  have hm1 := (mem_filter.mp h1).2
  have hdvd : (p : ℤ) ∣ (1 : ℤ) - 0 := Int.modEq_iff_dvd.mp (hm0.symm.trans hm1)
  have hle : p ≤ 1 := by
    have : p ∣ 1 := by exact_mod_cast (by simpa using hdvd : (p : ℤ) ∣ (1 : ℕ))
    exact Nat.le_of_dvd (by omega) this
  have := (hP p (mem_filter.mp h0).1).two_le; omega

lemma resPat_mem {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (r : ℤ) :
    resPat S r ∈ patSpace S := by
  refine mem_patSpace.mpr ⟨filter_subset _ _, filter_subset _ _, Finset.disjoint_left.mpr fun p h0 h1 => ?_⟩
  have hdvd : (p : ℤ) ∣ (1 : ℤ) - 0 := Int.modEq_iff_dvd.mp ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h1).2)
  have : p ∣ 1 := by exact_mod_cast (by simpa using hdvd : (p : ℤ) ∣ (1 : ℕ))
  have hp2 := (hS p (mem_filter.mp h0).1).two_le; have hle := Nat.le_of_dvd (by omega) this; omega

lemma natPat_nonblank_iff {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (n p : ℕ) (hn : 1 ≤ n) :
    p ∈ (natPat P n).1 ∪ (natPat P n).2 ↔ p ∈ P ∧ p ∣ n * (n - 1) := by
  simp only [natPat, mem_union, mem_filter]
  constructor
  · rintro (⟨hp, h0⟩ | ⟨hp, h1⟩)
    · refine ⟨hp, dvd_mul_of_dvd_left ?_ _⟩
      exact_mod_cast (by simpa using Int.modEq_iff_dvd.mp h0.symm : (p : ℤ) ∣ (n : ℕ))
    · refine ⟨hp, dvd_mul_of_dvd_right ?_ _⟩
      have hd : (p : ℤ) ∣ (n : ℤ) - 1 := Int.modEq_iff_dvd.mp h1.symm
      rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega] at hd
      exact_mod_cast hd
  · rintro ⟨hp, hd⟩
    rcases (hP p hp).dvd_mul.mp hd with h0 | h1
    · exact Or.inl ⟨hp, (Int.modEq_iff_dvd.mpr (by simpa using Int.natCast_dvd_natCast.mpr h0)).symm⟩
    · refine Or.inr ⟨hp, (Int.modEq_iff_dvd.mpr ?_).symm⟩
      have : (p : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h1
      rwa [show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega] at this

/-- True pattern law on `P` (each prime takes `0` w.p. `1/p`, `1` w.p. `1/p`, blank w.p. `1 - 2/p`). -/
noncomputable def nuWeight (P : Finset ℕ) (u : Finset ℕ × Finset ℕ) : ℝ :=
  (∏ p ∈ u.1, (p : ℝ)⁻¹) * (∏ p ∈ u.2, (p : ℝ)⁻¹) *
    (∏ p ∈ P \ (u.1 ∪ u.2), (1 - 2 / (p : ℝ)))

/-- Independent Bernoulli weight `∏_{p ∈ S} q p * ∏_{p ∈ I \ S} (1 - q p)`. -/
noncomputable def indepWeight {ι : Type*} [DecidableEq ι] (I : Finset ι) (q : ι → ℝ) (S : Finset ι) : ℝ :=
  (∏ p ∈ S, q p) * (∏ p ∈ I \ S, (1 - q p))

/-- High-support Bernoulli law `π(S) = ∏_{p ∈ S} (1/p) * ∏_{p ∈ P \ S} (1 - 1/p)`. -/
noncomputable def piWeight (P : Finset ℕ) (S : Finset ℕ) : ℝ :=
  indepWeight P (fun p => (p : ℝ)⁻¹) S

lemma indepWeight_nonneg {ι : Type*} [DecidableEq ι] {I S : Finset ι} {q : ι → ℝ}
    (hq : ∀ p ∈ I, 0 ≤ q p ∧ q p ≤ 1) (hS : S ⊆ I) : 0 ≤ indepWeight I q S :=
  mul_nonneg (Finset.prod_nonneg fun p hp => (hq p (hS hp)).1)
    (Finset.prod_nonneg fun p hp => by linarith [(hq p (mem_sdiff.mp hp).1).2])

lemma piWeight_nonneg {P S : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hS : S ⊆ P) :
    0 ≤ piWeight P S :=
  indepWeight_nonneg (fun p hp => by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).one_le
    exact ⟨by positivity, inv_le_one_of_one_le₀ hp1⟩) hS

lemma nuWeight_nonneg {P : Finset ℕ} {u : Finset ℕ × Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p) (hu : u ∈ patSpace P) : 0 ≤ nuWeight P u := by
  rcases mem_patSpace.mp hu with ⟨_, _, _⟩
  refine mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Finset.prod_nonneg fun p hp => ?_)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (hP p (mem_sdiff.mp hp).1).2
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))

lemma sum_indepWeight_mul {ι : Type*} [DecidableEq ι] (I : Finset ι) (q f : ι → ℝ) :
    ∑ S ∈ I.powerset, indepWeight I q S * ∏ p ∈ S, f p =
      ∏ p ∈ I, (q p * f p + (1 - q p)) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  dsimp [indepWeight]; rw [Finset.prod_mul_distrib]; ring

lemma sum_indepWeight {ι : Type*} [DecidableEq ι] (I : Finset ι) (q : ι → ℝ) :
    ∑ S ∈ I.powerset, indepWeight I q S = 1 := by
  have h := sum_indepWeight_mul I q (fun _ => 1)
  simpa using h

lemma sum_piWeight (P : Finset ℕ) : ∑ S ∈ P.powerset, piWeight P S = 1 :=
  sum_indepWeight P _

/-- Equation `(1)` of `25/agxd3y`: `π(S) ≥ (1 / (3 * cMert3)) * (log w / log X) / ∏_{p ∈ S} p`. -/
lemma piWeight_lower_eq1 {w X : ℝ} (hw : 2 ≤ w) (hwX : w ≤ X) {S : Finset ℕ}
    (hS : S ⊆ primesIoc w X) :
    (1 / (3 * cMert3)) * (Real.log w / Real.log X) * (∏ p ∈ S, (p : ℝ))⁻¹ ≤
      piWeight (primesIoc w X) S := by
  have hsub : ∏ p ∈ primesIoc w X, (1 - (p : ℝ)⁻¹) ≤
      ∏ p ∈ primesIoc w X \ S, (1 - (p : ℝ)⁻¹) := by
    have hsplit : (∏ p ∈ primesIoc w X \ S, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) =
        ∏ p ∈ primesIoc w X, (1 - (p : ℝ)⁻¹) := Finset.prod_sdiff hS
    rw [← hsplit]
    have hle1 : ∏ p ∈ S, (1 - (p : ℝ)⁻¹) ≤ ∏ _p ∈ S, (1 : ℝ) :=
      prod_le_prod_real (fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (primesIoc_prime (hS hp)).two_le
        linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ p)])
        (fun p _ => by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)])
    rw [Finset.prod_const_one] at hle1
    refine mul_le_of_le_one_right (Finset.prod_nonneg fun p hp => ?_) hle1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (primesIoc_prime (mem_sdiff.mp hp).1).two_le
    linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ p)]
  have hb := (prod_one_sub_inv_Ioc_bounds hw hwX).1.trans hsub
  have hinv : (∏ p ∈ S, (p : ℝ))⁻¹ = ∏ p ∈ S, (p : ℝ)⁻¹ := (Finset.prod_inv_distrib _).symm
  dsimp [piWeight, indepWeight]
  rw [← hinv, mul_comm]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

lemma piWeight_disjoint_union {P₁ P₂ S₁ S₂ : Finset ℕ} (hd : Disjoint P₁ P₂)
    (h1 : S₁ ⊆ P₁) (h2 : S₂ ⊆ P₂) :
    piWeight (P₁ ∪ P₂) (S₁ ∪ S₂) = piWeight P₁ S₁ * piWeight P₂ S₂ := by
  dsimp [piWeight, indepWeight]
  rw [Finset.prod_union (hd.mono h1 h2)]
  have hsd : (P₁ ∪ P₂) \ (S₁ ∪ S₂) = (P₁ \ S₁) ∪ (P₂ \ S₂) := by
    ext p; simp only [mem_sdiff, mem_union]
    have h12 : ¬ (p ∈ P₁ ∧ p ∈ P₂) := fun ⟨a, b⟩ => Finset.disjoint_left.mp hd a b
    have := fun hp : p ∈ S₁ => h1 hp
    have := fun hp : p ∈ S₂ => h2 hp
    tauto
  rw [hsd, Finset.prod_union (hd.mono sdiff_subset sdiff_subset)]; ring

/-- Splitting `sum` over `patSpace P` by peeling off a single prime `p ∈ P`. -/
lemma sum_patSpace_insert {P : Finset ℕ} {p : ℕ} (hp : p ∉ P) (g : Finset ℕ × Finset ℕ → ℝ) :
    ∑ u ∈ patSpace (insert p P), g u =
      ∑ w ∈ patSpace P, (g w + g (insert p w.1, w.2) + g (w.1, insert p w.2)) := by
  let A₀ := patSpace P
  let A₁ := (patSpace P).image (fun w => (insert p w.1, w.2))
  let A₂ := (patSpace P).image (fun w => (w.1, insert p w.2))
  have hpart : patSpace (insert p P) = A₀ ∪ (A₁ ∪ A₂) := by
    ext ⟨s0, s1⟩
    simp only [A₀, A₁, A₂, mem_patSpace, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h0, h1, hd⟩
      by_cases hp0 : p ∈ s0
      · have hp1 : p ∉ s1 := fun h => Finset.disjoint_left.mp hd hp0 h
        refine Or.inr (Or.inl ⟨(s0.erase p, s1), ⟨?_, ?_, hd.mono (erase_subset _ _) Subset.rfl⟩,
          insert_erase hp0, rfl⟩)
        · intro x hx; rcases mem_insert.mp (h0 (mem_of_mem_erase hx)) with rfl | h'
          · exact absurd hx (notMem_erase _ _)
          · exact h'
        · intro x hx; rcases mem_insert.mp (h1 hx) with rfl | h'
          · exact absurd hx hp1
          · exact h'
      · by_cases hp1 : p ∈ s1
        · refine Or.inr (Or.inr ⟨(s0, s1.erase p), ⟨?_, ?_, hd.mono Subset.rfl (erase_subset _ _)⟩,
            rfl, insert_erase hp1⟩)
          · intro x hx; rcases mem_insert.mp (h0 hx) with rfl | h'; exact absurd hx hp0; exact h'
          · intro x hx; rcases mem_insert.mp (h1 (mem_of_mem_erase hx)) with rfl | h'
            exact absurd hx (notMem_erase _ _); exact h'
        · refine Or.inl ⟨fun x hx => ?_, fun x hx => ?_, hd⟩
          · rcases mem_insert.mp (h0 hx) with rfl | h'; exact absurd hx hp0; exact h'
          · rcases mem_insert.mp (h1 hx) with rfl | h'; exact absurd hx hp1; exact h'
    · rintro (⟨h0, h1, hd⟩ | ⟨⟨a, b⟩, ⟨h0, h1, hd⟩, rfl, rfl⟩ | ⟨⟨a, b⟩, ⟨h0, h1, hd⟩, rfl, rfl⟩)
      · exact ⟨h0.trans (subset_insert _ _), h1.trans (subset_insert _ _), hd⟩
      · exact ⟨insert_subset_insert p h0, h1.trans (subset_insert _ _),
          Finset.disjoint_insert_left.mpr ⟨fun h => hp (h1 h), hd⟩⟩
      · exact ⟨h0.trans (subset_insert _ _), insert_subset_insert p h1,
          Finset.disjoint_insert_right.mpr ⟨fun h => hp (h0 h), hd⟩⟩
  have hd01 : Disjoint A₀ (A₁ ∪ A₂) := by
    rw [Finset.disjoint_left]; rintro ⟨s0, s1⟩ hs0 hs12
    rcases mem_patSpace.mp hs0 with ⟨h0, h1, _⟩
    simp only [A₁, A₂, mem_union, mem_image, Prod.mk.injEq] at hs12
    rcases hs12 with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩
    · exact hp (h0 (mem_insert_self _ _))
    · exact hp (h1 (mem_insert_self _ _))
  have hd12 : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]; rintro ⟨s0, s1⟩ hs1 hs2
    simp only [A₁, A₂, mem_image, Prod.mk.injEq, mem_patSpace] at hs1 hs2
    rcases hs1 with ⟨⟨_, _⟩, ⟨_, hb1, _⟩, rfl, rfl⟩
    rcases hs2 with ⟨⟨_, _⟩, _, _, heq⟩
    exact hp (hb1 (heq ▸ mem_insert_self _ _))
  have hinj1 : Set.InjOn (fun w : Finset ℕ × Finset ℕ => (insert p w.1, w.2)) (patSpace P) := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    simp only [Prod.mk.injEq] at heq
    have ha1 : p ∉ a1 := fun h => hp ((mem_patSpace.mp h1).1 h)
    have ha2 : p ∉ a2 := fun h => hp ((mem_patSpace.mp h2).1 h)
    have : a1 = a2 := by
      have := congrArg (fun s => s.erase p) heq.1
      simpa [erase_insert ha1, erase_insert ha2] using this
    exact Prod.ext this heq.2
  have hinj2 : Set.InjOn (fun w : Finset ℕ × Finset ℕ => (w.1, insert p w.2)) (patSpace P) := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    simp only [Prod.mk.injEq] at heq
    have hb1 : p ∉ b1 := fun h => hp ((mem_patSpace.mp h1).2.1 h)
    have hb2 : p ∉ b2 := fun h => hp ((mem_patSpace.mp h2).2.1 h)
    have : b1 = b2 := by
      have := congrArg (fun s => s.erase p) heq.2
      simpa [erase_insert hb1, erase_insert hb2] using this
    exact Prod.ext heq.1 this
  rw [hpart, Finset.sum_union hd01, Finset.sum_union hd12,
    Finset.sum_image (fun x hx y hy h => hinj1 hx hy h),
    Finset.sum_image (fun x hx y hy h => hinj2 hx hy h),
    ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

lemma nuWeight_insert_blank {P : Finset ℕ} {p : ℕ} (hp : p ∉ P) {w : Finset ℕ × Finset ℕ}
    (hw : w ∈ patSpace P) :
    nuWeight (insert p P) w = (1 - 2 / (p : ℝ)) * nuWeight P w := by
  rcases mem_patSpace.mp hw with ⟨h1, h2, _⟩
  have hnp : p ∉ w.1 ∪ w.2 := by simp only [mem_union, not_or]; exact ⟨fun h => hp (h1 h), fun h => hp (h2 h)⟩
  have hsd : insert p P \ (w.1 ∪ w.2) = insert p (P \ (w.1 ∪ w.2)) := by
    ext x; simp only [mem_sdiff, mem_insert]; constructor
    · rintro ⟨rfl | hx, hn⟩; exact Or.inl rfl; exact Or.inr ⟨hx, hn⟩
    · rintro (rfl | ⟨hx, hn⟩); exact ⟨Or.inl rfl, hnp⟩; exact ⟨Or.inr hx, hn⟩
  dsimp [nuWeight]; rw [hsd, Finset.prod_insert (by simp [hp])]; ring

lemma nuWeight_insert_zero {P : Finset ℕ} {p : ℕ} (hp : p ∉ P) {w : Finset ℕ × Finset ℕ}
    (hw : w ∈ patSpace P) :
    nuWeight (insert p P) (insert p w.1, w.2) = (p : ℝ)⁻¹ * nuWeight P w := by
  rcases mem_patSpace.mp hw with ⟨h1, h2, _⟩
  have hnp1 : p ∉ w.1 := fun h => hp (h1 h)
  have hsd : insert p P \ (insert p w.1 ∪ w.2) = P \ (w.1 ∪ w.2) := by
    ext x; simp only [mem_sdiff, mem_insert, mem_union]
    by_cases hxp : x = p
    · subst hxp; simp [hp]
    · simp [hxp]
  dsimp [nuWeight]; rw [hsd, Finset.prod_insert hnp1]; ring

lemma nuWeight_insert_one {P : Finset ℕ} {p : ℕ} (hp : p ∉ P) {w : Finset ℕ × Finset ℕ}
    (hw : w ∈ patSpace P) :
    nuWeight (insert p P) (w.1, insert p w.2) = (p : ℝ)⁻¹ * nuWeight P w := by
  rcases mem_patSpace.mp hw with ⟨h1, h2, _⟩
  have hnp2 : p ∉ w.2 := fun h => hp (h2 h)
  have hsd : insert p P \ (w.1 ∪ insert p w.2) = P \ (w.1 ∪ w.2) := by
    ext x; simp only [mem_sdiff, mem_insert, mem_union]
    by_cases hxp : x = p
    · subst hxp; simp [hp]
    · simp [hxp]
  dsimp [nuWeight]; rw [hsd, Finset.prod_insert hnp2]; ring

lemma sum_patSpace_disjoint_union {P₁ P₂ : Finset ℕ} (hd : Disjoint P₁ P₂)
    (g : Finset ℕ × Finset ℕ → ℝ) :
    ∑ w ∈ patSpace (P₁ ∪ P₂), g w =
      ∑ u ∈ patSpace P₁, ∑ v ∈ patSpace P₂, g (patUnion u v) := by
  refine (Finset.sum_product' (patSpace P₁) (patSpace P₂) (fun u v => g (patUnion u v))).symm.trans ?_ |>.symm
  refine Finset.sum_bij (fun uv _ => patUnion uv.1 uv.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ h
    simp only [mem_product, mem_patSpace] at h ⊢
    rcases h with ⟨⟨ha1, hb1, hd1⟩, ⟨ha2, hb2, hd2⟩⟩
    exact ⟨union_subset_union ha1 ha2, union_subset_union hb1 hb2,
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hd1, hd.mono ha1 hb2⟩,
         Finset.disjoint_union_right.mpr ⟨hd.symm.mono ha2 hb1, hd2⟩⟩⟩
  · rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ h1 ⟨⟨c1, d1⟩, ⟨c2, d2⟩⟩ h2 heq
    simp only [mem_product, mem_patSpace] at h1 h2
    simp only [patUnion, Prod.mk.injEq] at heq
    have hdisj_eq : ∀ s1 s2 t1 t2 : Finset ℕ, s1 ⊆ P₁ → t1 ⊆ P₁ → s2 ⊆ P₂ → t2 ⊆ P₂ →
        s1 ∪ s2 = t1 ∪ t2 → s1 = t1 ∧ s2 = t2 := by
      intro s1 s2 t1 t2 hs1 ht1 hs2 ht2 hu
      constructor
      · ext x; have := Finset.ext_iff.mp hu x; simp only [mem_union] at this
        have n2 : ∀ y ∈ P₁, y ∉ P₂ := fun y hy => Finset.disjoint_left.mp hd hy
        exact ⟨fun hx => (this.mp (Or.inl hx)).resolve_right (fun h => n2 x (hs1 hx) (ht2 h)),
          fun hx => (this.mpr (Or.inl hx)).resolve_right (fun h => n2 x (ht1 hx) (hs2 h))⟩
      · ext x; have := Finset.ext_iff.mp hu x; simp only [mem_union] at this
        have n1 : ∀ y ∈ P₂, y ∉ P₁ := fun y hy => Finset.disjoint_right.mp hd hy
        exact ⟨fun hx => (this.mp (Or.inr hx)).resolve_left (fun h => n1 x (hs2 hx) (ht1 h)),
          fun hx => (this.mpr (Or.inr hx)).resolve_left (fun h => n1 x (ht2 hx) (hs1 h))⟩
    rcases hdisj_eq a1 a2 c1 c2 h1.1.1 h2.1.1 h1.2.1 h2.2.1 heq.1 with ⟨rfl, rfl⟩
    rcases hdisj_eq b1 b2 d1 d2 h1.1.2.1 h2.1.2.1 h1.2.2.1 h2.2.2.1 heq.2 with ⟨rfl, rfl⟩
    rfl
  · rintro ⟨a, b⟩ h
    rcases mem_patSpace.mp h with ⟨ha, hb, hab⟩
    refine ⟨((a ∩ P₁, b ∩ P₁), (a ∩ P₂, b ∩ P₂)), ?_, ?_⟩
    · simp only [mem_product, mem_patSpace]
      exact ⟨⟨inter_subset_right, inter_subset_right, hab.mono inter_subset_left inter_subset_left⟩,
        ⟨inter_subset_right, inter_subset_right, hab.mono inter_subset_left inter_subset_left⟩⟩
    · ext x <;> simp only [patUnion, mem_union, mem_inter]
      · exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h => by rcases mem_union.mp (ha h) with h' | h' <;> tauto⟩
      · exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h => by rcases mem_union.mp (hb h) with h' | h' <;> tauto⟩

lemma nuWeight_disjoint_union {P₁ P₂ : Finset ℕ} (hd : Disjoint P₁ P₂)
    {u v : Finset ℕ × Finset ℕ} (hu : u ∈ patSpace P₁) (hv : v ∈ patSpace P₂) :
    nuWeight (P₁ ∪ P₂) (patUnion u v) = nuWeight P₁ u * nuWeight P₂ v := by
  rcases mem_patSpace.mp hu with ⟨hu1, hu2, _⟩
  rcases mem_patSpace.mp hv with ⟨hv1, hv2, _⟩
  have hsd : (P₁ ∪ P₂) \ ((u.1 ∪ v.1) ∪ (u.2 ∪ v.2)) =
      (P₁ \ (u.1 ∪ u.2)) ∪ (P₂ \ (v.1 ∪ v.2)) := by
    ext p; simp only [mem_sdiff, mem_union]
    have h12 : ¬ (p ∈ P₁ ∧ p ∈ P₂) := fun ⟨a, b⟩ => Finset.disjoint_left.mp hd a b
    have := fun h : p ∈ u.1 => hu1 h; have := fun h : p ∈ u.2 => hu2 h
    have := fun h : p ∈ v.1 => hv1 h; have := fun h : p ∈ v.2 => hv2 h
    tauto
  dsimp [nuWeight, patUnion]
  rw [Finset.prod_union (hd.mono hu1 hv1), Finset.prod_union (hd.mono hu2 hv2),
    hsd, Finset.prod_union (hd.mono sdiff_subset sdiff_subset)]
  ring

lemma sum_nuWeight_nonblank_mul (P : Finset ℕ) (f : ℕ → ℝ) :
    ∑ u ∈ patSpace P, nuWeight P u * ∏ p ∈ u.1 ∪ u.2, f p =
      ∏ p ∈ P, (1 + (2 / (p : ℝ)) * (f p - 1)) := by
  induction P using Finset.induction_on with
  | empty =>
    have he : patSpace ∅ = {(∅, ∅)} := by
      ext ⟨a, b⟩; simp only [mem_patSpace, subset_empty, mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, h1 ▸ disjoint_empty_left _⟩⟩
    simp [he, nuWeight]
  | insert p P hp ih =>
    rw [sum_patSpace_insert hp, Finset.prod_insert hp, ← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rcases mem_patSpace.mp hw with ⟨h1, h2, _⟩
    have hnp : p ∉ w.1 ∪ w.2 := by simp only [mem_union, not_or]; exact ⟨fun h => hp (h1 h), fun h => hp (h2 h)⟩
    have hu1 : insert p w.1 ∪ w.2 = insert p (w.1 ∪ w.2) := insert_union _ _ _
    have hu2 : w.1 ∪ insert p w.2 = insert p (w.1 ∪ w.2) := union_insert _ _ _
    rw [nuWeight_insert_blank hp hw, nuWeight_insert_zero hp hw, nuWeight_insert_one hp hw,
      hu1, hu2, Finset.prod_insert hnp]
    ring

lemma sum_nuWeight (P : Finset ℕ) : ∑ u ∈ patSpace P, nuWeight P u = 1 := by
  simpa using sum_nuWeight_nonblank_mul P (fun _ => 1)

/-- Marginal of `nuWeight` onto a sub-set of primes `P₁ ⊆ P`. -/
lemma sum_nuWeight_restrict {P₁ P : Finset ℕ} (hsub : P₁ ⊆ P) (g : Finset ℕ × Finset ℕ → ℝ) :
    ∑ u ∈ patSpace P, nuWeight P u * g (patRestrict P₁ u) =
      ∑ u₁ ∈ patSpace P₁, nuWeight P₁ u₁ * g u₁ := by
  have heq : P = P₁ ∪ (P \ P₁) := (union_sdiff_of_subset hsub).symm
  have hd : Disjoint P₁ (P \ P₁) := disjoint_sdiff
  rw [heq, sum_patSpace_disjoint_union hd]
  refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
  calc ∑ u₂ ∈ patSpace (P \ P₁), nuWeight (P₁ ∪ (P \ P₁)) (patUnion u₁ u₂) *
          g (patRestrict P₁ (patUnion u₁ u₂))
      = ∑ u₂ ∈ patSpace (P \ P₁), (nuWeight P₁ u₁ * g u₁) * nuWeight (P \ P₁) u₂ := by
        refine Finset.sum_congr rfl fun u₂ hu₂ => ?_
        have hres : patRestrict P₁ (patUnion u₁ u₂) = u₁ := by
          rcases mem_patSpace.mp hu₁ with ⟨a1, b1, _⟩
          rcases mem_patSpace.mp hu₂ with ⟨a2, b2, _⟩
          ext x <;> simp only [patRestrict, patUnion, mem_inter, mem_union]
          · exact ⟨by rintro ⟨h | h, hp⟩; exact h; exact absurd hp (mem_sdiff.mp (a2 h)).2,
              fun h => ⟨Or.inl h, a1 h⟩⟩
          · exact ⟨by rintro ⟨h | h, hp⟩; exact h; exact absurd hp (mem_sdiff.mp (b2 h)).2,
              fun h => ⟨Or.inl h, b1 h⟩⟩
        rw [nuWeight_disjoint_union hd hu₁ hu₂, hres]; ring
    _ = nuWeight P₁ u₁ * g u₁ := by rw [← Finset.mul_sum, sum_nuWeight, mul_one]

/-- Marginal of `piWeight` onto a subset `P₁ ⊆ P`. -/
lemma sum_piWeight_restrict {P₁ P : Finset ℕ} (hsub : P₁ ⊆ P) (g : Finset ℕ → ℝ) :
    ∑ S ∈ P.powerset, piWeight P S * g (S ∩ P₁) =
      ∑ S₁ ∈ P₁.powerset, piWeight P₁ S₁ * g S₁ := by
  have heq : P = P₁ ∪ (P \ P₁) := (union_sdiff_of_subset hsub).symm
  have hd : Disjoint P₁ (P \ P₁) := disjoint_sdiff
  rw [heq]
  have hbij : ∑ S ∈ (P₁ ∪ (P \ P₁)).powerset, piWeight (P₁ ∪ (P \ P₁)) S * g (S ∩ P₁) =
      ∑ S₁ ∈ P₁.powerset, ∑ S₂ ∈ (P \ P₁).powerset,
        piWeight (P₁ ∪ (P \ P₁)) (S₁ ∪ S₂) * g ((S₁ ∪ S₂) ∩ P₁) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨s1, s2⟩ h; simp only [mem_product, mem_powerset] at h ⊢; exact union_subset_union h.1 h.2
    · rintro ⟨s1, s2⟩ h1 ⟨t1, t2⟩ h2 hu
      simp only [mem_product, mem_powerset] at h1 h2
      have hu' : s1 ∪ s2 = t1 ∪ t2 := hu
      have eq1 : s1 = t1 := by
        ext x; have hx := Finset.ext_iff.mp hu' x; simp only [mem_union] at hx
        exact ⟨fun h => (hx.mp (Or.inl h)).resolve_right (fun h' => (mem_sdiff.mp (h2.2 h')).2 (h1.1 h)),
          fun h => (hx.mpr (Or.inl h)).resolve_right (fun h' => (mem_sdiff.mp (h1.2 h')).2 (h2.1 h))⟩
      have eq2 : s2 = t2 := by
        ext x; have hx := Finset.ext_iff.mp hu' x; simp only [mem_union] at hx
        exact ⟨fun h => (hx.mp (Or.inr h)).resolve_left (fun h' => (mem_sdiff.mp (h1.2 h)).2 (h2.1 h')),
          fun h => (hx.mpr (Or.inr h)).resolve_left (fun h' => (mem_sdiff.mp (h2.2 h)).2 (h1.1 h'))⟩
      exact Prod.ext eq1 eq2
    · intro S hS; rw [mem_powerset] at hS
      refine ⟨(S ∩ P₁, S ∩ (P \ P₁)), by simp [mem_product, mem_powerset], ?_⟩
      ext x; simp only [mem_union, mem_inter]
      exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h => by rcases mem_union.mp (hS h) with h' | h' <;> tauto⟩
  rw [hbij]
  refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
  have hS1P := mem_powerset.mp hS₁
  calc _ = ∑ S₂ ∈ (P \ P₁).powerset, (piWeight P₁ S₁ * g S₁) * piWeight (P \ P₁) S₂ := by
        refine Finset.sum_congr rfl fun S₂ hS₂ => ?_
        have hS2P := mem_powerset.mp hS₂
        have hint : (S₁ ∪ S₂) ∩ P₁ = S₁ := by
          ext x; simp only [mem_inter, mem_union]
          exact ⟨by rintro ⟨h | h, hp⟩; exact h; exact absurd hp (mem_sdiff.mp (hS2P h)).2,
            fun h => ⟨Or.inl h, hS1P h⟩⟩
        rw [piWeight_disjoint_union hd hS1P hS2P, hint]; ring
    _ = piWeight P₁ S₁ * g S₁ := by rw [← Finset.mul_sum, sum_piWeight, mul_one]

/-- Summing `nuWeight P (S, T)` over all `T ⊆ P \ S` recovers `piWeight P S`. -/
lemma sum_nuWeight_snd_eq_piWeight {P S : Finset ℕ} (_hS : S ⊆ P) :
    ∑ T ∈ (P \ S).powerset, nuWeight P (S, T) = piWeight P S := by
  have heq : ∑ T ∈ (P \ S).powerset, nuWeight P (S, T) =
      (∏ p ∈ S, (p : ℝ)⁻¹) *
        ∑ T ∈ (P \ S).powerset, (∏ p ∈ T, (p : ℝ)⁻¹) * (∏ p ∈ (P \ S) \ T, (1 - 2 / (p : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    dsimp [nuWeight]; rw [show P \ (S ∪ T) = (P \ S) \ T by ext x; simp only [mem_sdiff, mem_union]; tauto]; ring
  rw [heq, ← Finset.prod_add]
  dsimp [piWeight, indepWeight]
  congr 1; refine Finset.prod_congr rfl fun p _ => by ring

/-! ### 3. Generic Bernoulli exponential moments and Chernoff tails -/

lemma indepWeight_exp_card_le {ι : Type*} [DecidableEq ι] (I : Finset ι) (q : ι → ℝ) (t : ℝ)
    (hq : ∀ p ∈ I, 0 ≤ q p ∧ q p ≤ 1) :
    ∑ S ∈ I.powerset, indepWeight I q S * Real.exp (t * (S.card : ℝ)) ≤
      Real.exp ((Real.exp t - 1) * ∑ p ∈ I, q p) := by
  have h1 : ∀ S : Finset ι, Real.exp (t * (S.card : ℝ)) = ∏ _p ∈ S, Real.exp t := fun S => by
    rw [Finset.prod_const, ← Real.exp_natCast_mul, mul_comm]
  simp_rw [h1]
  rw [sum_indepWeight_mul, Finset.mul_sum, Real.exp_sum]
  refine prod_le_prod_real (fun p hp => by
    have ⟨h0, h1⟩ := hq p hp; nlinarith [Real.exp_pos t]) fun p hp => ?_
  have := Real.add_one_le_exp ((Real.exp t - 1) * q p)
  linarith

lemma indepWeight_chernoff_upper {ι : Type*} [DecidableEq ι] (I : Finset ι) (q : ι → ℝ)
    (hq : ∀ p ∈ I, 0 ≤ q p ∧ q p ≤ 1) {t k : ℝ} (ht : 0 ≤ t) :
    ∑ S ∈ I.powerset.filter (fun S : Finset ι => k ≤ (S.card : ℝ)), indepWeight I q S ≤
      Real.exp ((Real.exp t - 1) * (∑ p ∈ I, q p) - t * k) := by
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun S hS => ?_).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun S hS _ =>
      mul_nonneg (indepWeight_nonneg hq (mem_powerset.mp hS)) (Real.exp_pos _).le)).trans
      (indepWeight_exp_card_le I q t hq))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hS).2 ht))
    (indepWeight_nonneg hq (mem_powerset.mp (mem_filter.mp hS).1))

lemma indepWeight_chernoff_lower {ι : Type*} [DecidableEq ι] (I : Finset ι) (q : ι → ℝ)
    (hq : ∀ p ∈ I, 0 ≤ q p ∧ q p ≤ 1) {t k : ℝ} (ht : 0 ≤ t) :
    ∑ S ∈ I.powerset.filter (fun S : Finset ι => (S.card : ℝ) ≤ k), indepWeight I q S ≤
      Real.exp ((Real.exp (-t) - 1) * (∑ p ∈ I, q p) + t * k) := by
  rw [show (Real.exp (-t) - 1) * (∑ p ∈ I, q p) + t * k =
      (Real.exp (-t) - 1) * (∑ p ∈ I, q p) - (-t * k) by ring,
    Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun S hS => ?_).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun S hS _ =>
      mul_nonneg (indepWeight_nonneg hq (mem_powerset.mp hS)) (Real.exp_pos _).le)).trans
      (indepWeight_exp_card_le I q (-t) hq))
  rw [mul_comm]
  have hk : (S.card : ℝ) ≤ k := (mem_filter.mp hS).2
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
    (indepWeight_nonneg hq (mem_powerset.mp (mem_filter.mp hS).1))

lemma piWeight_chernoff_upper_sub {P A : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hAP : A ⊆ P)
    {t k : ℝ} (ht : 0 ≤ t) :
    ∑ S ∈ P.powerset.filter (fun S : Finset ℕ => k ≤ ((S ∩ A).card : ℝ)), piWeight P S ≤
      Real.exp ((Real.exp t - 1) * (∑ p ∈ A, (p : ℝ)⁻¹) - t * k) := by
  have heq : ∑ S ∈ P.powerset.filter (fun S : Finset ℕ => k ≤ ((S ∩ A).card : ℝ)), piWeight P S =
      ∑ S ∈ P.powerset, piWeight P S * (if k ≤ ((S ∩ A).card : ℝ) then 1 else 0) := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
  rw [heq, sum_piWeight_restrict hAP (g := fun S : Finset ℕ => if k ≤ (S.card : ℝ) then (1 : ℝ) else 0)]
  have heq2 : ∑ S₁ ∈ A.powerset, piWeight A S₁ * (if k ≤ (S₁.card : ℝ) then 1 else 0) =
      ∑ S₁ ∈ A.powerset.filter (fun S₁ : Finset ℕ => k ≤ (S₁.card : ℝ)), piWeight A S₁ := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
  rw [heq2]
  exact indepWeight_chernoff_upper A _ (fun p hp =>
    ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast (hP p (hAP hp)).one_le)⟩) ht

lemma piWeight_chernoff_lower_sub {P A : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hAP : A ⊆ P)
    {t k : ℝ} (ht : 0 ≤ t) :
    ∑ S ∈ P.powerset.filter (fun S : Finset ℕ => ((S ∩ A).card : ℝ) ≤ k), piWeight P S ≤
      Real.exp ((Real.exp (-t) - 1) * (∑ p ∈ A, (p : ℝ)⁻¹) + t * k) := by
  have heq : ∑ S ∈ P.powerset.filter (fun S : Finset ℕ => ((S ∩ A).card : ℝ) ≤ k), piWeight P S =
      ∑ S ∈ P.powerset, piWeight P S * (if ((S ∩ A).card : ℝ) ≤ k then 1 else 0) := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
  rw [heq, sum_piWeight_restrict hAP (g := fun S : Finset ℕ => if (S.card : ℝ) ≤ k then (1 : ℝ) else 0)]
  have heq2 : ∑ S₁ ∈ A.powerset, piWeight A S₁ * (if (S₁.card : ℝ) ≤ k then 1 else 0) =
      ∑ S₁ ∈ A.powerset.filter (fun S₁ : Finset ℕ => (S₁.card : ℝ) ≤ k), piWeight A S₁ := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
  rw [heq2]
  exact indepWeight_chernoff_lower A _ (fun p hp =>
    ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast (hP p (hAP hp)).one_le)⟩) ht

lemma nuWeight_exp_sum_le {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p) (c : ℕ → ℝ) :
    ∑ u ∈ patSpace P, nuWeight P u * Real.exp (∑ p ∈ u.1 ∪ u.2, c p) ≤
      Real.exp (2 * ∑ p ∈ P, (Real.exp (c p) - 1) / (p : ℝ)) := by
  simp_rw [Real.exp_sum]
  rw [sum_nuWeight_nonblank_mul, Finset.mul_sum, Real.exp_sum]
  refine prod_le_prod_real (fun p hp => ?_) fun p hp => ?_
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (hP p hp).2
    have h1 : 2 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith [Real.exp_pos (c p), div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ p)]
  · have := Real.add_one_le_exp (2 * ((Real.exp (c p) - 1) / (p : ℝ)))
    have hid : 2 * ((Real.exp (c p) - 1) / (p : ℝ)) = 2 / (p : ℝ) * (Real.exp (c p) - 1) := by ring
    linarith

lemma nuWeight_chernoff_upper_sub {P A : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p)
    (hAP : A ⊆ P) {t k : ℝ} (ht : 0 ≤ t) :
    ∑ u ∈ (patSpace P).filter (fun u => k ≤ (((u.1 ∪ u.2) ∩ A).card : ℝ)), nuWeight P u ≤
      Real.exp (2 * (Real.exp t - 1) * (∑ p ∈ A, (p : ℝ)⁻¹) - t * k) := by
  have heq : ∑ u ∈ (patSpace P).filter (fun u => k ≤ (((u.1 ∪ u.2) ∩ A).card : ℝ)), nuWeight P u =
      ∑ u ∈ patSpace P, nuWeight P u *
        (if k ≤ (((patRestrict A u).1 ∪ (patRestrict A u).2).card : ℝ) then 1 else 0) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ => ?_
    simp only [patRestrict, ← Finset.union_inter_distrib_right]; split_ifs <;> ring
  rw [heq, sum_nuWeight_restrict hAP (g := fun u : Finset ℕ × Finset ℕ => if k ≤ ((u.1 ∪ u.2).card : ℝ) then (1 : ℝ) else 0)]
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm, Finset.mul_sum]
  have hA : ∀ p ∈ A, Nat.Prime p ∧ 3 ≤ p := fun p hp => hP p (hAP hp)
  refine (Finset.sum_le_sum fun u hu => ?_).trans
    ((nuWeight_exp_sum_le hA (fun _ => t)).trans (le_of_eq ?_))
  · simp only [Finset.sum_const, nsmul_eq_mul, mul_comm _ t]
    split_ifs with hk
    · rw [mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk ht))
        (nuWeight_nonneg hA hu)
    · simp; exact mul_nonneg (nuWeight_nonneg hA hu) (Real.exp_pos _).le
  · congr 1; simp_rw [div_eq_mul_inv, ← Finset.mul_sum]; ring

/-- Section 3 MGF tail: under `nuWeight`, `∑_{u, log S_v / log v > D/4} nuWeight u ≤ exp(48 - D/4)`
for `v ≥ 3` and `A = primesIoc Y v ⊆ P`. -/
lemma nuWeight_Sprod_tail {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p)
    {v D : ℝ} (hv : 3 ≤ v) (hvA : ∀ p ∈ P, (p : ℝ) ≤ v) :
    ∑ u ∈ (patSpace P).filter (fun u : Finset ℕ × Finset ℕ => v ^ (D / 4) < ∏ p ∈ u.1 ∪ u.2, (p : ℝ)), nuWeight P u ≤
      Real.exp (52 - D / 4) := by
  have hlv_pos : 0 < Real.log v := Real.log_pos (by linarith)
  have hlv_ge : (1 : ℝ) / 2 ≤ Real.log v := half_le_log_two.trans (Real.log_le_log (by norm_num) (by linarith))
  have hmgf := nuWeight_exp_sum_le hP (fun p => Real.log (p : ℝ) / Real.log v)
  have hexp_bd : 2 * ∑ p ∈ P, (Real.exp (Real.log (p : ℝ) / Real.log v) - 1) / (p : ℝ) ≤ 52 := by
    have hsub : P ⊆ Nat.primesLE (Nat.floor v) := fun p hp =>
      Nat.mem_primesLE.mpr ⟨Nat.le_floor (hvA p hp), (hP p hp).1⟩
    calc 2 * ∑ p ∈ P, (Real.exp (Real.log (p : ℝ) / Real.log v) - 1) / (p : ℝ)
        ≤ 2 * ∑ p ∈ P, (2 * (Real.log (p : ℝ) / Real.log v)) / (p : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by norm_num)
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1.one_le
          have h0 : 0 ≤ Real.log (p : ℝ) / Real.log v := div_nonneg (Real.log_nonneg hp1) hlv_pos.le
          have h1 : Real.log (p : ℝ) / Real.log v ≤ 1 :=
            (div_le_one hlv_pos).mpr (Real.log_le_log (by linarith) (hvA p hp))
          exact div_le_div_of_nonneg_right (exp_sub_one_le_two_mul h0 h1) (by linarith)
      _ = (4 / Real.log v) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (4 / Real.log v) * ∑ p ∈ Nat.primesLE (Nat.floor v), Real.log (p : ℝ) / (p : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
            div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))
              (Nat.cast_nonneg _)) (by positivity)
      _ ≤ (4 / Real.log v) * (Real.log (Nat.floor v : ℝ) + Real.log 4) :=
          mul_le_mul_of_nonneg_left (mertens1_bounds _ (Nat.le_floor (by norm_cast; linarith))).2 (by positivity)
      _ ≤ (4 / Real.log v) * (Real.log v + 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hf : Real.log (Nat.floor v : ℝ) ≤ Real.log v :=
            Real.log_le_log (Nat.cast_pos.mpr (Nat.le_floor (by norm_cast; linarith))) (Nat.floor_le (by linarith))
          have h4 : Real.log 4 ≤ 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [log_two_le_one]
          linarith
      _ ≤ 52 := by rw [div_mul_eq_mul_div, div_le_iff₀ hlv_pos]; linarith
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun u hu => ?_).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u hu _ =>
      mul_nonneg (nuWeight_nonneg hP hu) (Real.exp_pos _).le)).trans
      (hmgf.trans (Real.exp_le_exp.mpr hexp_bd)))
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (nuWeight_nonneg hP (mem_filter.mp hu).1)
  have hgt := (mem_filter.mp hu).2
  have hup := mem_patSpace.mp (mem_filter.mp hu).1
  have hlp : ∑ p ∈ u.1 ∪ u.2, Real.log (p : ℝ) / Real.log v =
      Real.log (∏ p ∈ u.1 ∪ u.2, (p : ℝ)) / Real.log v := by
    rw [Real.log_prod fun p hp => by
      rcases mem_union.mp hp with h | h
      · exact Nat.cast_ne_zero.mpr (hP p (hup.1 h)).1.ne_zero
      · exact Nat.cast_ne_zero.mpr (hP p (hup.2.1 h)).1.ne_zero]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hlp, le_div_iff₀ hlv_pos]
  have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hgt.le
  rwa [Real.log_rpow (by linarith)] at h1

/-! ### 4. Test predicate `testF` and CRT bound by `tailHaar` -/

/-- The monotone test predicate `f(r, u)`: residue `r` is outside `U₀ = fullCong Q₀ a`,
and some `q ∈ Q` matches `r` on primes `≤ Y` and matches `u` on primes `> Y`. -/
def testF (Y : ℕ) (Q Q₀ : Finset ℕ) (a : ℕ → ℤ) (r : ℕ) (u : Finset ℕ × Finset ℕ) : Prop :=
  r ∉ fullCong Q₀ a ∧
    ∃ q ∈ Q,
      (∀ p ∈ q.primeFactors, p ≤ Y → (r : ℤ) ≡ a q [ZMOD (p : ℤ)]) ∧
      (∀ p ∈ q.primeFactors, Y < p →
        (a q ≡ 0 [ZMOD (p : ℤ)] → p ∈ u.1) ∧ (a q ≡ 1 [ZMOD (p : ℤ)] → p ∈ u.2))

lemma testF_mono {Y : ℕ} {Q Q₀ : Finset ℕ} {a : ℕ → ℤ} {r : ℕ}
    {u v : Finset ℕ × Finset ℕ} (huv : patLe u v) (hu : testF Y Q Q₀ a r u) :
    testF Y Q Q₀ a r v := by
  rcases hu with ⟨hr, q, hq, hlo, hhi⟩
  exact ⟨hr, q, hq, hlo, fun p hp hpy => ⟨fun h0 => huv.1 ((hhi p hp hpy).1 h0),
    fun h1 => huv.2 ((hhi p hp hpy).2 h1)⟩⟩

lemma testF_of_hit {Y X : ℕ} {Q Q₀ : Finset ℕ} {a : ℕ → ℤ} {n q : ℕ}
    (hqQ : q ∈ Q) (hqX : q ≤ X) (hnQ0 : n ∉ fullCong Q₀ a) (hQ0Y : ∀ q₀ ∈ Q₀, q₀ ≤ Y ∧ Squarefree q₀)
    (hmod : (n : ℤ) ≡ a q [ZMOD (q : ℤ)]) :
    testF Y Q Q₀ a (n % (∏ p ∈ Nat.primesLE Y, p)) (natPat (primesIoc (Y : ℝ) (X : ℝ)) n) := by
  let F := ∏ p ∈ Nat.primesLE Y, p
  have hmodF : ∀ p, Nat.Prime p → p ≤ Y → ((n % F : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD (p : ℤ)] := by
    intro p hp hpY
    have h1 : n % F ≡ n [MOD F] := Nat.mod_modEq n F
    have hd : p ∣ F := Finset.dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨hpY, hp⟩)
    exact_mod_cast h1.of_dvd hd
  refine ⟨fun h => hnQ0 ?_, q, hqQ, fun p hp hpY => ?_, fun p hp hpy => ?_⟩
  · rcases h with ⟨q₀, hq₀, hm⟩
    rcases hQ0Y q₀ hq₀ with ⟨hq₀Y, hq₀sf⟩
    refine ⟨q₀, hq₀, ?_⟩
    have hmp : (n : ℤ) ≡ a q₀ [ZMOD ((∏ p ∈ q₀.primeFactors, p : ℕ) : ℤ)] := by
      rw [int_modEq_prod_primes (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpq := Nat.le_of_dvd (Nat.pos_of_ne_zero hq₀sf.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
      exact (hmodF p hpr (hpq.trans hq₀Y)).symm.trans
        (hm.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)))
    rwa [prod_primeFactors_eq_of_squarefree hq₀sf] at hmp
  · have hpr := Nat.prime_of_mem_primeFactors hp
    exact (hmodF p hpr hpY).trans (hmod.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)))
  · have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hqpos : 0 < q := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hp)
    have hpX : p ≤ X := (Nat.le_of_dvd hqpos hpd).trans hqX
    have hpP : p ∈ primesIoc (Y : ℝ) (X : ℝ) := mem_primesIoc.mpr ⟨hpr, by exact_mod_cast hpy, by exact_mod_cast hpX⟩
    have hnp : (n : ℤ) ≡ a q [ZMOD (p : ℤ)] := hmod.of_dvd (Int.natCast_dvd_natCast.mpr hpd)
    exact ⟨fun h0 => mem_filter.mpr ⟨hpP, hnp.trans h0⟩, fun h1 => mem_filter.mpr ⟨hpP, hnp.trans h1⟩⟩

/-- Exact CRT fiber count for a fixed residue `r < F` and pattern `u ∈ patSpace P` modulo
`F * ∏ p ∈ P, p` (where `F` is coprime to every `p ∈ P` and every `p ∈ P` is prime `≥ 3`). -/
lemma card_crt_pattern {F : ℕ} (hF : 1 ≤ F) {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ F) {r : ℕ} (hr : r < F)
    {u : Finset ℕ × Finset ℕ} (hu : u ∈ patSpace P) :
    ((((range (F * ∏ p ∈ P, p)).filter (fun n => n % F = r ∧ natPat P n = u)).card : ℝ)) =
      (∏ p ∈ P \ (u.1 ∪ u.2), ((p : ℝ) - 2)) := by
  induction P using Finset.induction_on generalizing u with
  | empty =>
    have he : patSpace ∅ = {(∅, ∅)} := by
      ext ⟨a, b⟩; simp only [mem_patSpace, subset_empty, mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, h1 ▸ disjoint_empty_left _⟩⟩
    rw [he, mem_singleton] at hu; subst hu
    have hf : (range (F * ∏ p ∈ ∅, p)).filter (fun n => n % F = r ∧ natPat ∅ n = (∅, ∅)) = {r} := by
      ext n; simp only [prod_empty, mul_one, mem_filter, mem_range, mem_singleton, natPat, filter_empty, and_true]
      exact ⟨fun ⟨hn, hmr⟩ => by rwa [Nat.mod_eq_of_lt hn] at hmr, by rintro rfl; exact ⟨hr, Nat.mod_eq_of_lt hr⟩⟩
    rw [hf, Finset.card_singleton, Nat.cast_one]
    simp
  | insert p P hp ih =>
    have hpr : Nat.Prime p := (hP p (mem_insert_self _ _)).1
    have hp3 : 3 ≤ p := (hP p (mem_insert_self _ _)).2.1
    have hpF : ¬ p ∣ F := (hP p (mem_insert_self _ _)).2.2
    have hP' : ∀ q ∈ P, Nat.Prime q ∧ 3 ≤ q ∧ ¬ q ∣ F := fun q hq => hP q (mem_insert_of_mem hq)
    let M := F * ∏ q ∈ P, q
    have hM_pos : 0 < M := Nat.mul_pos hF (prod_primes_pos P fun q hq => (hP' q hq).1)
    have hcop : Nat.Coprime p M := by
      refine Nat.Coprime.mul_right (hpr.coprime_iff_not_dvd.mpr hpF) ?_
      rw [coprime_prod_primes_iff (fun q hq => (hP' q hq).1)]
      intro q hq hqp
      exact hp ((Nat.prime_dvd_prime_iff_eq (hP' q hq).1 hpr).mp hqp ▸ hq)
    have hMeq : F * ∏ q ∈ insert p P, q = p * M := by rw [Finset.prod_insert hp]; ring
    let Aset : Finset ℕ := if p ∈ u.1 then {0} else if p ∈ u.2 then {1} else (range p).filter (fun c => c ≠ 0 ∧ c ≠ 1)
    let u' : Finset ℕ × Finset ℕ := (u.1.erase p, u.2.erase p)
    have hu' : u' ∈ patSpace P := by
      rcases mem_patSpace.mp hu with ⟨h1, h2, hd⟩
      refine mem_patSpace.mpr ⟨fun x hx => ?_, fun x hx => ?_, hd.mono (erase_subset _ _) (erase_subset _ _)⟩
      · rcases mem_insert.mp (h1 (mem_of_mem_erase hx)) with rfl | h'; exact absurd hx (notMem_erase _ _); exact h'
      · rcases mem_insert.mp (h2 (mem_of_mem_erase hx)) with rfl | h'; exact absurd hx (notMem_erase _ _); exact h'
    let Sprev := (range M).filter (fun m => m % F = r ∧ natPat P m = u')
    let Scur := (range (p * M)).filter (fun n => n % F = r ∧ natPat (insert p P) n = u)
    have hbij : Scur.card = (Sprev ×ˢ Aset).card := by
      refine Finset.card_bij (fun n _ => (n % M, n % p)) ?_ ?_ ?_
      · intro n hn
        rcases mem_filter.mp hn with ⟨_, hnF, hnpat⟩
        simp only [mem_product, mem_filter, Sprev, mem_range]
        refine ⟨⟨Nat.mod_lt n hM_pos, ?_, ?_⟩, ?_⟩
        · have : n % M ≡ n [MOD F] := (Nat.mod_modEq n M).of_dvd (dvd_mul_right F _)
          rw [Nat.ModEq] at this; exact this.trans hnF
        · have hmM : ∀ q ∈ P, ((n % M : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD (q : ℤ)] := fun q hq => by
            exact_mod_cast (Nat.mod_modEq n M).of_dvd
              (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) F)
          have hp1 : u'.1 = u.1.erase p := rfl
          have hp2 : u'.2 = u.2.erase p := rfl
          rw [← hnpat] at hp1 hp2
          ext q <;> simp only [natPat, mem_filter, hp1, hp2, mem_erase, mem_insert]
          · constructor
            · rintro ⟨hqP, hm⟩; exact ⟨fun h => hp (h ▸ hqP), Or.inr hqP, (hmM q hqP).symm.trans hm⟩
            · rintro ⟨hqp, rfl | hqP, hm⟩; exact absurd rfl hqp; exact ⟨hqP, (hmM q hqP).trans hm⟩
          · constructor
            · rintro ⟨hqP, hm⟩; exact ⟨fun h => hp (h ▸ hqP), Or.inr hqP, (hmM q hqP).symm.trans hm⟩
            · rintro ⟨hqp, rfl | hqP, hm⟩; exact absurd rfl hqp; exact ⟨hqP, (hmM q hqP).trans hm⟩
        · have h0iff : p ∈ u.1 ↔ n % p = 0 := by
            rw [← congrArg Prod.fst hnpat, natPat, mem_filter]
            simp only [mem_insert_self, true_and, Int.ModEq, Int.zero_emod, ← Int.natCast_emod]; omega
          have h1iff : p ∈ u.2 ↔ n % p = 1 := by
            rw [← congrArg Prod.snd hnpat, natPat, mem_filter]
            simp only [mem_insert_self, true_and, Int.ModEq, ← Int.natCast_emod]
            rw [Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (by omega : 1 < p))]; omega
          dsimp [Aset]; split_ifs with h1 h2
          · simp [h0iff.mp h1]
          · simp [h1iff.mp h2]
          · exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hpr.pos), mt h0iff.mpr h1, mt h1iff.mpr h2⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Prod.mk.injEq] at heq
        have hlt1 := mem_range.mp (mem_filter.mp hn₁).1
        have hlt2 := mem_range.mp (mem_filter.mp hn₂).1
        have h1 : n₁ ≡ n₂ [MOD p] := heq.2
        have h2 : n₁ ≡ n₂ [MOD M] := heq.1
        have h3 : n₁ ≡ n₂ [MOD p * M] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h3
      · rintro ⟨m, c⟩ hmc
        simp only [mem_product, mem_filter, Sprev, mem_range] at hmc
        rcases hmc with ⟨⟨hmM, hmF, hmpat⟩, hcA⟩
        have hc_lt : c < p := by
          dsimp [Aset] at hcA; split_ifs at hcA
          · simp at hcA; omega
          · simp at hcA; omega
          · exact mem_range.mp (mem_filter.mp hcA).1
        rcases exists_int_modEq_pair hcop (c : ℤ) (m : ℤ) with ⟨x, hxc, hxm⟩
        let pM := p * M
        have hpM_pos : 0 < pM := Nat.mul_pos hpr.pos hM_pos
        let n := (x % (pM : ℤ)).toNat
        have hxn : (n : ℤ) = x % (pM : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
        have hn_lt : n < p * M := by have := Int.emod_lt_of_pos x (show (0 : ℤ) < pM by omega); omega
        have hnx : (n : ℤ) ≡ x [ZMOD (pM : ℤ)] := hxn ▸ Int.mod_modEq x pM
        have hnp : n % p = c := by
          have : (n : ℤ) ≡ (c : ℤ) [ZMOD (p : ℤ)] := (hnx.of_dvd (by dsimp [pM]; exact_mod_cast dvd_mul_right p M)).trans hxc
          have : n ≡ c [MOD p] := by exact_mod_cast this
          rwa [Nat.ModEq, Nat.mod_eq_of_lt hc_lt] at this
        have hnM : n % M = m := by
          have : (n : ℤ) ≡ (m : ℤ) [ZMOD (M : ℤ)] := (hnx.of_dvd (by dsimp [pM]; exact_mod_cast dvd_mul_left M p)).trans hxm
          have : n ≡ m [MOD M] := by exact_mod_cast this
          rwa [Nat.ModEq, Nat.mod_eq_of_lt hmM] at this
        refine ⟨n, mem_filter.mpr ⟨mem_range.mpr hn_lt, ?_, ?_⟩, Prod.ext hnM hnp⟩
        · have : n ≡ m [MOD M] := hnM.trans (Nat.mod_eq_of_lt hmM).symm
          have hF : n ≡ m [MOD F] := this.of_dvd (dvd_mul_right F _)
          rw [Nat.ModEq] at hF; exact hF.trans hmF
        · have hdisj := (mem_patSpace.mp hu).2.2
          have hc0 : p ∈ u.1 ↔ c = 0 := by
            dsimp only [Aset] at hcA; split_ifs at hcA with h1 h2
            · simp only [mem_singleton] at hcA; simp [h1, hcA]
            · simp only [mem_singleton] at hcA; simp [h1, hcA]
            · simp [h1, (mem_filter.mp hcA).2.1]
          have hc1 : p ∈ u.2 ↔ c = 1 := by
            dsimp only [Aset] at hcA; split_ifs at hcA with h1 h2
            · simp only [mem_singleton] at hcA
              have : p ∉ u.2 := fun h => Finset.disjoint_left.mp hdisj h1 h
              simp [this, hcA]
            · simp only [mem_singleton] at hcA; simp [h2, hcA]
            · simp [h2, (mem_filter.mp hcA).2.2]
          have hnm : ∀ q ∈ P, (n : ℤ) ≡ (m : ℤ) [ZMOD (q : ℤ)] := fun q hq => by
            have : n ≡ m [MOD M] := hnM.trans (Nat.mod_eq_of_lt hmM).symm
            exact_mod_cast this.of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) F)
          ext q
          · simp only [natPat, mem_filter, mem_insert]
            by_cases hqp : q = p
            · subst hqp; simp only [true_or, true_and, hc0, Int.ModEq]
              rw [Int.zero_emod, ← Int.natCast_emod, hnp]; omega
            · have heq1 : q ∈ u.1 ↔ q ∈ (natPat P m).1 := by rw [hmpat]; simp [u', hqp]
              rw [heq1]; simp only [natPat, mem_filter, hqp, false_or]
              exact and_congr_right fun hqP => ⟨fun h => (hnm q hqP).symm.trans h, fun h => (hnm q hqP).trans h⟩
          · simp only [natPat, mem_filter, mem_insert]
            by_cases hqp : q = p
            · subst hqp; simp only [true_or, true_and, hc1, Int.ModEq]
              rw [← Int.natCast_emod, hnp, Int.emod_eq_of_lt (by norm_num) (by omega)]; omega
            · have heq2 : q ∈ u.2 ↔ q ∈ (natPat P m).2 := by rw [hmpat]; simp [u', hqp]
              rw [heq2]; simp only [natPat, mem_filter, hqp, false_or]
              exact and_congr_right fun hqP => ⟨fun h => (hnm q hqP).symm.trans h, fun h => (hnm q hqP).trans h⟩
    have hcardA : (Aset.card : ℝ) * (∏ q ∈ P \ (u'.1 ∪ u'.2), ((q : ℝ) - 2)) =
        ∏ q ∈ insert p P \ (u.1 ∪ u.2), ((q : ℝ) - 2) := by
      have hsd_u' : P \ (u'.1 ∪ u'.2) = P \ (u.1 ∪ u.2) := by
        ext x; simp only [mem_sdiff, mem_union, u', mem_erase]
        by_cases hxp : x = p
        · subst hxp; simp [hp]
        · simp [hxp]
      rw [hsd_u']
      dsimp [Aset]; split_ifs with h1 h2
      · have hsd : insert p P \ (u.1 ∪ u.2) = P \ (u.1 ∪ u.2) := by
          ext x; simp only [mem_sdiff, mem_insert, mem_union]; by_cases h : x = p <;> simp [h, hp, h1]
        simp [hsd]
      · have hsd : insert p P \ (u.1 ∪ u.2) = P \ (u.1 ∪ u.2) := by
          ext x; simp only [mem_sdiff, mem_insert, mem_union]; by_cases h : x = p <;> simp [h, hp, h2]
        simp [hsd]
      · have hsd : insert p P \ (u.1 ∪ u.2) = insert p (P \ (u.1 ∪ u.2)) := by
          ext x; simp only [mem_sdiff, mem_insert, mem_union]; by_cases h : x = p <;> simp [h, hp, h1, h2]
        have hfc : ((range p).filter (fun c => c ≠ 0 ∧ c ≠ 1)).card = p - 2 := by
          have : (range p).filter (fun c => c ≠ 0 ∧ c ≠ 1) = (range p) \ {0, 1} := by
            ext c; simp [mem_filter, mem_sdiff]
          rw [this, Finset.card_sdiff]
          have hsub : {0, 1} ⊆ range p := by intro c hc; simp at hc ⊢; omega
          rw [Finset.inter_eq_left.mpr hsub, Finset.card_range, Finset.card_pair (by norm_num)]
        rw [hsd, Finset.prod_insert (by simp [hp]), hfc, Nat.cast_sub (by omega : 2 ≤ p)]; norm_num
    change ((((range (F * ∏ q ∈ insert p P, q)).filter _).card : ℝ)) = _
    rw [hMeq]
    have hcr : (Scur.card : ℝ) = (Sprev.card : ℝ) * (Aset.card : ℝ) := by
      rw [hbij, Finset.card_product, Nat.cast_mul]
    rw [hcr, ih hP' hu', mul_comm, hcardA]

/-- True-law probability of `testF` equals `periodicDensityOf (∏_{p ≤ X} p) (fullCong Q a \ fullCong Q₀ a)`. -/
lemma sum_nuWeight_testF_le_periodic {Y X : ℕ} (hY : 3 ≤ Y) (hYX : Y ≤ X)
    {Q Q₀ : Finset ℕ} {a : ℕ → ℤ}
    (hQsf : ∀ q ∈ Q, 1 ≤ q ∧ Squarefree q ∧ q ≤ X)
    (hQbin : ∀ q ∈ Q, ∀ p ∈ q.primeFactors, a q ≡ 0 [ZMOD (p : ℤ)] ∨ a q ≡ 1 [ZMOD (p : ℤ)])
    (hQ0 : ∀ q₀ ∈ Q₀, 1 ≤ q₀ ∧ Squarefree q₀ ∧ q₀ ≤ Y) :
    ((∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹) *
        ∑ r ∈ range (∏ p ∈ Nat.primesLE Y, p),
          ∑ u ∈ patSpace (primesIoc (Y : ℝ) (X : ℝ)),
            (if testF Y Q Q₀ a r u then nuWeight (primesIoc (Y : ℝ) (X : ℝ)) u else 0) ≤
      periodicDensityOf (∏ p ∈ Nat.primesLE X, p) (fullCong Q a \ fullCong Q₀ a) := by
  let F := ∏ p ∈ Nat.primesLE Y, p
  let P := primesIoc (Y : ℝ) (X : ℝ)
  let M := F * ∏ p ∈ P, p
  have hF_pos : 0 < F := prod_primes_pos _ fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hP_prop : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ F := fun p hp => by
    rcases mem_primesIoc.mp hp with ⟨hpr, hYp, _⟩
    have hYpn : Y < p := by exact_mod_cast hYp
    refine ⟨hpr, by omega, fun hd => ?_⟩
    have hm := (prime_dvd_prod_primes (fun _ h => (Nat.mem_primesLE.mp h).2) hpr).mp hd
    have := (Nat.mem_primesLE.mp hm).1; omega
  have hMeq : ∏ p ∈ Nat.primesLE X, p = M := by
    have hsplit := primesIoc_eq_sdiff (u := (Y : ℝ)) (v := (X : ℝ)) (by positivity) (by exact_mod_cast hYX)
    simp only [Nat.floor_natCast] at hsplit
    have hsub := primesLE_subset_mono hYX
    dsimp [M, F, P]; rw [hsplit, mul_comm, Finset.prod_sdiff hsub]
  have hP_pos : (0 : ℝ) < ∏ p ∈ P, (p : ℝ) := Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hP_prop p hp).1.pos
  have hM_pos : 0 < M := Nat.mul_pos hF_pos (prod_primes_pos P fun p hp => (hP_prop p hp).1)
  have hnu_eq : ∀ r ∈ range F, ∀ u ∈ patSpace P,
      (F : ℝ)⁻¹ * nuWeight P u =
        (((range M).filter (fun n => n % F = r ∧ natPat P n = u)).card : ℝ) / (M : ℝ) := by
    intro r hr u hu
    rw [card_crt_pattern hF_pos hP_prop (mem_range.mp hr) hu]
    rcases mem_patSpace.mp hu with ⟨hu1, hu2, hud⟩
    have hMcast : (M : ℝ) = (F : ℝ) * (∏ p ∈ P, (p : ℝ)) := by dsimp [M]; push_cast; rfl
    have hPsplit : ∏ p ∈ P, (p : ℝ) =
        (∏ p ∈ P \ (u.1 ∪ u.2), (p : ℝ)) * ((∏ p ∈ u.1, (p : ℝ)) * (∏ p ∈ u.2, (p : ℝ))) := by
      rw [← Finset.prod_union hud, Finset.prod_sdiff (union_subset hu1 hu2)]
    have hfrac : ∏ p ∈ P \ (u.1 ∪ u.2), (1 - 2 / (p : ℝ)) =
        (∏ p ∈ P \ (u.1 ∪ u.2), ((p : ℝ) - 2)) / (∏ p ∈ P \ (u.1 ∪ u.2), (p : ℝ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP_prop p (mem_sdiff.mp hp).1).1.ne_zero
      field_simp [hpp]
    dsimp [nuWeight]
    rw [hfrac, hMcast, hPsplit, Finset.prod_inv_distrib, Finset.prod_inv_distrib]
    have h1 : (∏ p ∈ u.1, (p : ℝ)) ≠ 0 := (Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hP_prop p (hu1 hp)).1.pos).ne'
    have h2 : (∏ p ∈ u.2, (p : ℝ)) ≠ 0 := (Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hP_prop p (hu2 hp)).1.pos).ne'
    have h3 : (∏ p ∈ P \ (u.1 ∪ u.2), (p : ℝ)) ≠ 0 :=
      (Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hP_prop p (mem_sdiff.mp hp).1).1.pos).ne'
    have h4 : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF_pos.ne'
    field_simp [h1, h2, h3, h4]
  rw [hMeq, periodicDensityOf]
  have hFcast : (∏ p ∈ Nat.primesLE Y, (p : ℝ)) = (F : ℝ) := by dsimp [F]; push_cast; rfl
  rw [hFcast, Finset.mul_sum]
  let Good := (range F ×ˢ patSpace P).filter (fun ru => testF Y Q Q₀ a ru.1 ru.2)
  have hlhs : ∑ r ∈ range F, (F : ℝ)⁻¹ * ∑ u ∈ patSpace P, (if testF Y Q Q₀ a r u then nuWeight P u else 0) =
      ((Good.biUnion (fun ru => (range M).filter (fun n => n % F = ru.1 ∧ natPat P n = ru.2))).card : ℝ) / (M : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (Good : Set (ℕ × (Finset ℕ × Finset ℕ)))
        (fun ru => (range M).filter (fun n => n % F = ru.1 ∧ natPat P n = ru.2)) := by
      intro ru₁ _ ru₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro n h1 h2
      rcases mem_filter.mp h1 with ⟨_, a1, b1⟩
      rcases mem_filter.mp h2 with ⟨_, a2, b2⟩
      exact hne (Prod.ext (a1.symm.trans a2) (b1.symm.trans b2))
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    split_ifs
    · simpa [div_eq_mul_inv] using hnu_eq r hr u hu
    · ring
  rw [hlhs]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_)) (Nat.cast_nonneg _)
  rcases mem_biUnion.mp hn with ⟨⟨r, u⟩, hru, hnru⟩
  rcases mem_filter.mp hru with ⟨hru_mem, htf⟩
  rcases mem_filter.mp hnru with ⟨hnM, hnr, hnu⟩
  rcases htf with ⟨hrnot, q, hqQ, hlo, hhi⟩
  suffices hmem : (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧ n ∉ fullCong Q₀ a by
    have := Finset.mem_filter (p := fun n => n ∈ fullCong Q a \ fullCong Q₀ a) (s := range M) (a := n)
    convert this.mpr ⟨hnM, ⟨q, hqQ, hmem.1⟩, hmem.2⟩
  constructor
  · have hqsf := (hQsf q hqQ).2.1
    have hmp : (n : ℤ) ≡ a q [ZMOD ((∏ p ∈ q.primeFactors, p : ℕ) : ℤ)] := by
      rw [int_modEq_prod_primes (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      by_cases hpY : p ≤ Y
      · have h1 : n % F ≡ n [MOD F] := Nat.mod_modEq n F
        have h2 : (n : ℤ) ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
          dsimp only at hnr; rw [← hnr]
          exact_mod_cast (h1.of_dvd (Finset.dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨hpY, hpr⟩))).symm
        exact h2.trans (hlo p hp hpY)
      · have hpy : Y < p := by omega
        rcases hQbin q hqQ p hp with h0 | h1
        · have hm : p ∈ (natPat P n).1 := hnu ▸ (hhi p hp hpy).1 h0
          exact (mem_filter.mp hm).2.trans h0.symm
        · have hm : p ∈ (natPat P n).2 := hnu ▸ (hhi p hp hpy).2 h1
          exact (mem_filter.mp hm).2.trans h1.symm
    rwa [prod_primeFactors_eq_of_squarefree hqsf] at hmp
  · rintro ⟨q₀, hq₀, hmq⟩
    apply hrnot; refine ⟨q₀, hq₀, ?_⟩
    have hq₀sf := (hQ0 q₀ hq₀).2.1
    have hq₀Y := (hQ0 q₀ hq₀).2.2
    have hmp : (r : ℤ) ≡ a q₀ [ZMOD ((∏ p ∈ q₀.primeFactors, p : ℕ) : ℤ)] := by
      rw [int_modEq_prod_primes (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpY : p ≤ Y := (Nat.le_of_dvd (hQ0 q₀ hq₀).1 (Nat.dvd_of_mem_primeFactors hp)).trans hq₀Y
      have h1 : (r : ℤ) ≡ (n : ℤ) [ZMOD (p : ℤ)] := by
        dsimp only at hnr; rw [← hnr]
        exact_mod_cast (Nat.mod_modEq n F).of_dvd
          (Finset.dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨hpY, hpr⟩))
      exact h1.trans (hmq.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)))
    rwa [prod_primeFactors_eq_of_squarefree hq₀sf] at hmp

/-! ### 5. Fiber-shift domination on high supports -/

/-- Flip digit `1` at prime `p` to digit `0`, leaving `0` and blank unchanged. -/
def flip1 (p : ℕ) (v : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
  (if p ∈ v.2 then insert p v.1 else v.1, v.2.erase p)

/-- Flip digit `1` at all primes in `K` to digit `0`. -/
def flipSet (K : Finset ℕ) (v : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
  (v.1 ∪ (v.2 ∩ K), v.2 \ K)

/-- Upward closure of a finite family of patterns. -/
def upClose (fam : Finset (Finset ℕ × Finset ℕ)) (u : Finset ℕ × Finset ℕ) : Prop :=
  ∃ v ∈ fam, patLe v u

private lemma flip1_nu_le {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q ∧ 3 ≤ q)
    {p : ℕ} (hp : p ∈ P) (fam : Finset (Finset ℕ × Finset ℕ))
    (hfam : fam ⊆ patSpace P) :
    ∑ u ∈ patSpace P, (if upClose (fam.image (flip1 p)) u then nuWeight P u else 0) ≤
      ∑ u ∈ patSpace P, (if upClose fam u then nuWeight P u else 0) := by
  have heq : P = insert p (P.erase p) := (insert_erase hp).symm
  have hnp : p ∉ P.erase p := notMem_erase _ _
  conv_lhs => rw [heq, sum_patSpace_insert hnp]
  conv_rhs => rw [heq, sum_patSpace_insert hnp]
  refine Finset.sum_le_sum fun w hw => ?_
  have hwP : ∀ q ∈ P.erase p, Nat.Prime q ∧ 3 ≤ q := fun q hq => hP q (mem_of_mem_erase hq)
  have hwnn : 0 ≤ nuWeight (P.erase p) w := nuWeight_nonneg hwP hw
  have hpp : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (hP p hp).1.pos)
  have hwp1 : p ∉ w.1 := fun h => hnp ((mem_patSpace.mp hw).1 h)
  have hwp2 : p ∉ w.2 := fun h => hnp ((mem_patSpace.mp hw).2.1 h)
  rw [nuWeight_insert_blank hnp hw, nuWeight_insert_zero hnp hw, nuWeight_insert_one hnp hw]
  have h_bl : upClose (fam.image (flip1 p)) w ↔ upClose fam w := by
    simp only [upClose, mem_image, exists_exists_and_eq_and]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    simp only [patLe, flip1, subset_iff, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      have hvp2 : p ∉ v.2 := fun h => by
        rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)] at h1
        exact hwp1 (h1 (mem_insert_self _ _))
      have hvp1 : ∀ x ∈ v.1, x ∈ w.1 := fun x hx => by
        have := @h1 x; simp only [ite_eq_right_iff.mpr (fun h => absurd h hvp2)] at this; exact this hx
      exact ⟨hvp1, fun x hx => h2 ⟨fun h => hvp2 (h ▸ hx), hx⟩⟩
    · rintro ⟨h1, h2⟩
      have hvp2 : p ∉ v.2 := fun h => hwp2 (h2 h)
      refine ⟨fun x hx => ?_, fun x hx => h2 hx.2⟩
      simp only [ite_eq_right_iff.mpr (fun h => absurd h hvp2)] at hx; exact h1 hx
  have h_one : upClose (fam.image (flip1 p)) (w.1, insert p w.2) → upClose fam w := by
    rintro ⟨_, hv, h1, h2⟩
    rcases mem_image.mp hv with ⟨v, hvf, rfl⟩
    refine h_bl.mp ⟨flip1 p v, mem_image_of_mem _ hvf, h1, fun x hx => ?_⟩
    rcases mem_insert.mp (h2 hx) with rfl | h'
    · exact absurd hx (notMem_erase _ _)
    · exact h'
  have h_zero : upClose (fam.image (flip1 p)) (insert p w.1, w.2) →
      upClose fam (insert p w.1, w.2) ∨ upClose fam (w.1, insert p w.2) := by
    rintro ⟨_, hv, h1, h2⟩
    rcases mem_image.mp hv with ⟨v, hvf, rfl⟩
    by_cases hvp2 : p ∈ v.2
    · refine Or.inr ⟨v, hvf, fun x hx => ?_, fun x hx => ?_⟩
      · have hxp : x ≠ p := fun h => Finset.disjoint_left.mp (mem_patSpace.mp (hfam hvf)).2.2 (h ▸ hx) hvp2
        have hm := @h1 x (by dsimp [flip1]; simp [hvp2, hx])
        exact (mem_insert.mp hm).resolve_left hxp
      · by_cases hxp : x = p
        · exact hxp ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (@h2 x (mem_erase.mpr ⟨hxp, hx⟩))
    · refine Or.inl ⟨v, hvf, fun x hx => @h1 x (by dsimp [flip1]; simp [hvp2, hx]),
        fun x hx => @h2 x (mem_erase.mpr ⟨fun h => hvp2 (h ▸ hx), hx⟩)⟩
  by_cases hbw : upClose fam w
  · have hb0 : upClose fam (insert p w.1, w.2) := by
      rcases hbw with ⟨v, hv, hle⟩; exact ⟨v, hv, patLe_trans hle ⟨subset_insert _ _, Subset.rfl⟩⟩
    have hb1 : upClose fam (w.1, insert p w.2) := by
      rcases hbw with ⟨v, hv, hle⟩; exact ⟨v, hv, patLe_trans hle ⟨Subset.rfl, subset_insert _ _⟩⟩
    have hnp : (0 : ℝ) < (p : ℝ)⁻¹ := hpp
    have hnb : (0 : ℝ) ≤ 1 - 2 / (p : ℝ) := by
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (hP p hp).2
      have : 2 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    simp only [hbw, hb0, hb1, ↓reduceIte]
    split_ifs <;> nlinarith
  · have h1f : ¬ upClose (fam.image (flip1 p)) w := mt h_bl.mp hbw
    have h2f : ¬ upClose (fam.image (flip1 p)) (w.1, insert p w.2) := mt h_one hbw
    simp only [hbw, h1f, h2f, ↓reduceIte, zero_add]
    split_ifs with hz0 hz1 hz2
    all_goals try nlinarith
    · exact absurd (h_zero hz0) (by tauto)

/-- Fiber-shift domination (Section 2, l.37): for any monotone predicate `g` on patterns
and any deterministic binary coloring `col0 S ⊆ S` of each high support `S ⊆ P`,
`∑_{S ⊆ P, g (col0 S, S \ col0 S)} π(S) ≤ ∑_{u ∈ patSpace P, g u} ν(u)`. -/
theorem fiber_shift_high_domination {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p)
    (g : Finset ℕ × Finset ℕ → Prop)
    (hg : ∀ u v, patLe u v → g u → g v)
    (col0 : Finset ℕ → Finset ℕ) (hcol : ∀ S ∈ P.powerset, col0 S ⊆ S) :
    ∑ S ∈ P.powerset, (if g (col0 S, S \ col0 S) then piWeight P S else 0) ≤
      ∑ u ∈ patSpace P, (if g u then nuWeight P u else 0) := by
  let fam0 : Finset (Finset ℕ × Finset ℕ) :=
    (P.powerset.filter (fun S => g (col0 S, S \ col0 S))).image (fun S => (col0 S, S \ col0 S))
  have hstep : ∀ K : Finset ℕ, K ⊆ P →
      fam0.image (flipSet K) ⊆ patSpace P ∧
      ∑ u ∈ patSpace P, (if upClose (fam0.image (flipSet K)) u then nuWeight P u else 0) ≤
        ∑ u ∈ patSpace P, (if upClose fam0 u then nuWeight P u else 0) := by
    intro K hKP
    induction K using Finset.induction_on with
    | empty =>
      have he : fam0.image (flipSet ∅) = fam0 := by
        ext v; simp [flipSet]
      rw [he]; refine ⟨fun v hv => ?_, le_rfl⟩
      rcases mem_image.mp hv with ⟨S, hS, rfl⟩
      have hSP := mem_powerset.mp (mem_filter.mp hS).1
      exact mem_patSpace.mpr ⟨(hcol S (mem_filter.mp hS).1).trans hSP, sdiff_subset.trans hSP, disjoint_sdiff⟩
    | insert p K hp ih =>
      rcases ih ((subset_insert _ _).trans hKP) with ⟨hsub, hle⟩
      have himg : fam0.image (flipSet (insert p K)) = (fam0.image (flipSet K)).image (flip1 p) := by
        have hpt : ∀ v : Finset ℕ × Finset ℕ, flipSet (insert p K) v = flip1 p (flipSet K v) := by
          intro v; dsimp only [flipSet, flip1]
          refine Prod.ext (Finset.ext fun x => ?_) (Finset.ext fun x => ?_)
          · simp only [mem_union, mem_inter, mem_insert, mem_sdiff]
            by_cases hxp : x = p
            · rcases hxp with rfl; by_cases hv2 : x ∈ v.2 <;> simp [hv2, hp]
            · by_cases hv2 : p ∈ v.2 <;> simp [hxp, hv2, hp]
          · simp only [mem_sdiff, mem_insert, mem_erase]; tauto
        ext w; simp only [mem_image]; constructor
        · rintro ⟨v, hv, rfl⟩; exact ⟨flipSet K v, ⟨v, hv, rfl⟩, (hpt v).symm⟩
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, hpt v⟩
      rw [himg]
      refine ⟨fun v hv => ?_, (flip1_nu_le hP (hKP (mem_insert_self _ _)) _ hsub).trans hle⟩
      rcases mem_image.mp hv with ⟨w, hw, rfl⟩
      rcases mem_patSpace.mp (hsub hw) with ⟨w1, w2, wd⟩
      refine mem_patSpace.mpr ⟨?_, (erase_subset _ _).trans w2, ?_⟩
      · dsimp [flip1]; split_ifs; exact insert_subset (hKP (mem_insert_self _ _)) w1; exact w1
      · dsimp [flip1]; split_ifs
        · exact Finset.disjoint_insert_left.mpr ⟨notMem_erase _ _, wd.mono Subset.rfl (erase_subset _ _)⟩
        · exact wd.mono Subset.rfl (erase_subset _ _)
  have h1 : ∑ S ∈ P.powerset, (if g (col0 S, S \ col0 S) then piWeight P S else 0) ≤
      ∑ u ∈ patSpace P, (if upClose (fam0.image (flipSet P)) u then nuWeight P u else 0) := by
    let pairSet := (P.powerset).biUnion (fun S => (P \ S).powerset.image (fun T => (S, T)))
    have hps_eq : patSpace P = pairSet := by
      ext ⟨S, T⟩; simp only [pairSet, mem_patSpace, mem_biUnion, mem_powerset, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hS, hT, hd⟩; exact ⟨S, hS, T, fun x hx => mem_sdiff.mpr ⟨hT hx, Finset.disjoint_right.mp hd hx⟩, rfl, rfl⟩
      · rintro ⟨_, hS, _, hT, rfl, rfl⟩
        exact ⟨hS, hT.trans sdiff_subset, Finset.disjoint_right.mpr fun x hx => (mem_sdiff.mp (hT hx)).2⟩
    have hdisj : Set.PairwiseDisjoint (P.powerset : Set (Finset ℕ))
        (fun S => (P \ S).powerset.image (fun T => (S, T))) := by
      intro S₁ _ S₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2; simp only [mem_image, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨_, _, rfl, _⟩; rcases h2 with ⟨_, _, h, _⟩; exact hne h.symm
    rw [hps_eq, Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum fun S hS => ?_
    rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2)]
    split_ifs with hgS
    · rw [← sum_nuWeight_snd_eq_piWeight (mem_powerset.mp hS)]
      refine Finset.sum_le_sum fun T _ => ?_
      have hup : upClose (fam0.image (flipSet P)) (S, T) := by
        refine ⟨flipSet P (col0 S, S \ col0 S),
          mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mpr ⟨hS, hgS⟩)), ?_, ?_⟩
        · dsimp [flipSet]; intro x hx
          rcases mem_union.mp hx with h | h
          · exact hcol S hS h
          · exact (mem_sdiff.mp (mem_inter.mp h).1).1
        · dsimp [flipSet]; intro x hx
          rcases mem_sdiff.mp hx with ⟨h1, h2⟩
          exact absurd (mem_powerset.mp hS (mem_sdiff.mp h1).1) h2
      simp [hup]
    · exact Finset.sum_nonneg fun T hT => by
        split_ifs
        · exact nuWeight_nonneg hP (mem_patSpace.mpr ⟨mem_powerset.mp hS,
            (mem_powerset.mp hT).trans sdiff_subset,
            Finset.disjoint_right.mpr fun x hx => (mem_sdiff.mp (mem_powerset.mp hT hx)).2⟩)
        · exact le_rfl
  have h2 := (hstep P Subset.rfl).2
  have h3 : ∑ u ∈ patSpace P, (if upClose fam0 u then nuWeight P u else 0) ≤
      ∑ u ∈ patSpace P, (if g u then nuWeight P u else 0) := by
    refine Finset.sum_le_sum fun u hu => ?_
    split_ifs with hup hgu
    · exact le_rfl
    · rcases hup with ⟨v, hv, hle⟩
      rcases mem_image.mp hv with ⟨S, hS, rfl⟩
      exact absurd (hg _ u hle (mem_filter.mp hS).2) hgu
    · exact nuWeight_nonneg hP hu
    · exact le_rfl
  exact h1.trans (h2.trans h3)

/-! ### 6. Arithmetic-to-model domination (eq. (2), low `y_0`, and direct sums) -/

/-- Fixed Selberg-sieve constants for `b = 2` and `B₁ = 2 * B₀(2) + 8`. -/
noncomputable def Cs2 : ℝ := Classical.choose (selberg_multi_sieve_ap 2 (by omega))
noncomputable def B0_2 : ℕ := Classical.choose (Classical.choose_spec (selberg_multi_sieve_ap 2 (by omega)))
noncomputable def B1 : ℕ := 2 * B0_2 + 8

lemma Cs2_B0_2_spec :
    0 < Cs2 ∧ 2 ≤ B0_2 ∧
      ∀ (z H step : ℕ) (a r₀ : ℤ) (F : ℕ → Finset ℤ),
        2 ≤ z → 1 ≤ step → (step : ℝ) * (z : ℝ) ^ B0_2 ≤ (H : ℝ) →
        (∀ p ∈ Nat.primesLE z, p ∣ step → F p = ∅) →
        (∀ p ∈ Nat.primesLE z, IsDistinctMod p (F p) ∧ (F p).card ≤ 2 ∧ (F p).card < p) →
        (((Ico a (a + (H : ℤ))).filter (fun n => n ≡ r₀ [ZMOD (step : ℤ)] ∧
            ∀ p ∈ Nat.primesLE z, ¬ hitsClass F p n)).card : ℝ) ≤
          Cs2 * ((H : ℝ) / (step : ℝ)) *
            ∏ p ∈ Nat.primesLE z, (1 - ((F p).card : ℝ) / (p : ℝ)) :=
  Classical.choose_spec (Classical.choose_spec (selberg_multi_sieve_ap 2 (by omega)))

lemma Cs2_pos : 0 < Cs2 := Cs2_B0_2_spec.1
lemma B0_2_ge : 2 ≤ B0_2 := Cs2_B0_2_spec.2.1
lemma B1_ge : 12 ≤ B1 := by unfold B1; have := B0_2_ge; omega

/-- Dyadic block sieve count for eq. `(2)` with fixed `d, r_d, rF, u`. -/
lemma joint_domination_dyadic {Y : ℕ} (hY : 3 ≤ Y) {z : ℝ} (hYz : (Y : ℝ) ≤ z)
    {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hd_cop : ∀ p ∈ Nat.primesLE (Nat.floor z), ¬ p ∣ d)
    (r_d : ℤ) (rF : ℕ) (u : Finset ℕ × Finset ℕ) (hu : u ∈ patSpace (primesIoc (Y : ℝ) z))
    (hNz : (z : ℝ) ^ B1 ≤ 2 * (N : ℝ))
    (hFS : ((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ)) ≤
      Real.sqrt (2 * (N : ℝ))) :
    (((Ico (d * N) (d * N + d * N)).filter (fun n : ℕ =>
        n % (∏ p ∈ Nat.primesLE Y, p) = rF ∧ natPat (primesIoc (Y : ℝ) z) n = u ∧
        (n : ℤ) ≡ r_d [ZMOD (d : ℤ)])).card : ℝ) ≤
      Cs2 * (N : ℝ) * (∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight (primesIoc (Y : ℝ) z) u := by
  let F := ∏ p ∈ Nat.primesLE Y, p
  let P := primesIoc (Y : ℝ) z
  let S := u.1 ∪ u.2
  let Sp := ∏ p ∈ S, p
  let zf := Nat.floor z
  have hzf2 : 2 ≤ zf := Nat.le_floor (((by norm_cast; omega : (2 : ℝ) ≤ Y)).trans hYz)
  have hF_pos : 0 < F := prod_primes_pos _ fun _ hp => (Nat.mem_primesLE.mp hp).2
  rcases mem_patSpace.mp hu with ⟨hu1, hu2, hud⟩
  have hS_sub : S ⊆ P := union_subset hu1 hu2
  have hS_pr : ∀ p ∈ S, Nat.Prime p := fun p hp => primesIoc_prime (hS_sub hp)
  have hSp_pos : 0 < Sp := prod_primes_pos S hS_pr
  have hcop_FS : Nat.Coprime F Sp := by
    refine coprime_prod_primes_of_disjoint (fun _ h => (Nat.mem_primesLE.mp h).2) hS_pr ?_
    rw [Finset.disjoint_left]; intro p hpF hpS
    have h1 := (Nat.mem_primesLE.mp hpF).1
    have h2 : (Y : ℝ) < (p : ℝ) := (mem_primesIoc.mp (hS_sub hpS)).2.1
    have : Y < p := by exact_mod_cast h2
    omega
  have hcop_d_FS : Nat.Coprime d (F * Sp) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [coprime_prod_primes_iff (fun _ h => (Nat.mem_primesLE.mp h).2)]
      intro p hp
      exact hd_cop p (Nat.mem_primesLE.mpr
        ⟨Nat.le_floor ((by exact_mod_cast (Nat.mem_primesLE.mp hp).1 : (p : ℝ) ≤ Y).trans hYz),
         (Nat.mem_primesLE.mp hp).2⟩)
    · rw [coprime_prod_primes_iff hS_pr]
      intro p hp
      exact hd_cop p (Nat.mem_primesLE.mpr
        ⟨Nat.le_floor (mem_primesIoc.mp (hS_sub hp)).2.2, hS_pr p hp⟩)
  -- Build CRT target residue r₀ modulo step = d * (F * Sp)
  rcases exists_int_modEq_primes S hS_pr (fun p => if p ∈ u.1 then 0 else 1) with ⟨rS, hrS⟩
  rcases exists_int_modEq_pair hcop_FS (rF : ℤ) rS with ⟨rFS, hrFS_F, hrFS_S⟩
  rcases exists_int_modEq_pair hcop_d_FS r_d rFS with ⟨r₀, hr₀_d, hr₀_FS⟩
  let step := d * (F * Sp)
  have hstep_pos : 1 ≤ step := Nat.mul_pos hd (Nat.mul_pos hF_pos hSp_pos)
  let forb : ℕ → Finset ℤ := fun p => if p ∈ P \ S then {0, 1} else ∅
  have hrange_ok : (step : ℝ) * (zf : ℝ) ^ B0_2 ≤ ((d * N : ℕ) : ℝ) := by
    have hz_ge2 : (2 : ℝ) ≤ z := ((by norm_cast; omega : (2 : ℝ) ≤ Y)).trans hYz
    have hzf_le : (zf : ℝ) ≤ z := Nat.floor_le (by linarith)
    have hFS_sq : ((F : ℝ) * (Sp : ℝ)) ^ 2 ≤ 2 * (N : ℝ) := by
      have hnn : 0 ≤ (F : ℝ) * (Sp : ℝ) := by positivity
      have hcast : ((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (∏ p ∈ S, (p : ℝ)) = (F : ℝ) * (Sp : ℝ) := by
        dsimp [F, Sp]; push_cast; rfl
      rw [hcast] at hFS
      calc ((F : ℝ) * (Sp : ℝ)) ^ 2 ≤ (Real.sqrt (2 * (N : ℝ))) ^ 2 :=
            pow_le_pow_left₀ hnn hFS 2
        _ = 2 * (N : ℝ) := Real.sq_sqrt (by positivity)
    have hz8 : (4 : ℝ) ≤ z ^ 8 := by
      calc (4 : ℝ) ≤ 2 ^ 8 := by norm_num
        _ ≤ z ^ 8 := pow_le_pow_left₀ (by norm_num) hz_ge2 8
    have hz_sq : 2 * z ^ (2 * B0_2) ≤ (N : ℝ) := by
      have h1 : 4 * z ^ (2 * B0_2) ≤ z ^ B1 := by
        rw [show B1 = 2 * B0_2 + 8 from rfl, pow_add, mul_comm (4 : ℝ)]
        exact mul_le_mul_of_nonneg_left hz8 (by positivity)
      linarith
    have hzf_sq : (zf : ℝ) ^ (2 * B0_2) ≤ z ^ (2 * B0_2) := pow_le_pow_left₀ (Nat.cast_nonneg _) hzf_le _
    have hprod_sq : ((F : ℝ) * (Sp : ℝ) * (zf : ℝ) ^ B0_2) ^ 2 ≤ (N : ℝ) ^ 2 := by
      calc ((F : ℝ) * (Sp : ℝ) * (zf : ℝ) ^ B0_2) ^ 2
          = ((F : ℝ) * (Sp : ℝ)) ^ 2 * ((zf : ℝ) ^ (2 * B0_2)) := by rw [mul_pow, ← pow_mul, mul_comm B0_2 2]
        _ ≤ (2 * (N : ℝ)) * z ^ (2 * B0_2) := mul_le_mul hFS_sq hzf_sq (by positivity) (by positivity)
        _ = (N : ℝ) * (2 * z ^ (2 * B0_2)) := by ring
        _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hz_sq (Nat.cast_nonneg _)
        _ = (N : ℝ) ^ 2 := (sq _).symm
    have hprod_le : (F : ℝ) * (Sp : ℝ) * (zf : ℝ) ^ B0_2 ≤ (N : ℝ) :=
      le_of_sq_le_sq hprod_sq (Nat.cast_nonneg _)
    dsimp [step]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hforb_cop : ∀ p ∈ Nat.primesLE zf, p ∣ step → forb p = ∅ := by
    intro p hp hps
    have hpr := (Nat.mem_primesLE.mp hp).2
    dsimp [forb]; rw [ite_eq_right_iff]; intro hmem
    exfalso
    rcases mem_sdiff.mp hmem with ⟨hpP, hpS⟩
    rcases hpr.dvd_mul.mp hps with hpd | hpFS
    · exact hd_cop p hp hpd
    · rcases hpr.dvd_mul.mp hpFS with hpF | hpSp
      · have hpY1 := (Nat.mem_primesLE.mp ((prime_dvd_prod_primes (fun _ h => (Nat.mem_primesLE.mp h).2) hpr).mp hpF)).1
        have hYp : (Y : ℝ) < p := (mem_primesIoc.mp hpP).2.1
        have hYp' : Y < p := by exact_mod_cast hYp
        omega
      · exact hpS ((prime_dvd_prod_primes hS_pr hpr).mp hpSp)
  have hforb_ok : ∀ p ∈ Nat.primesLE zf, IsDistinctMod p (forb p) ∧ (forb p).card ≤ 2 ∧ (forb p).card < p := by
    intro p hp
    have hpr := (Nat.mem_primesLE.mp hp).2
    dsimp [forb]; split_ifs with hmem
    · have hYp : Y < p := by exact_mod_cast (mem_primesIoc.mp (mem_sdiff.mp hmem).1).2.1
      refine ⟨fun x hx y hy hxy => ?_, by rw [Finset.card_pair (by norm_num)], by rw [Finset.card_pair (by norm_num)]; omega⟩
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> try rfl
      · have : p ∣ 1 := by exact_mod_cast (by simpa using Int.modEq_iff_dvd.mp hxy : (p : ℤ) ∣ (1 : ℕ))
        have := Nat.le_of_dvd (by omega) this; omega
      · have : p ∣ 1 := by exact_mod_cast (by simpa using Int.modEq_iff_dvd.mp hxy.symm : (p : ℤ) ∣ (1 : ℕ))
        have := Nat.le_of_dvd (by omega) this; omega
    · simp [IsDistinctMod, hpr.pos]
  have hs := Cs2_B0_2_spec.2.2 zf (d * N) step ((d * N : ℕ) : ℤ) r₀ forb hzf2 hstep_pos hrange_ok hforb_cop hforb_ok
  have hcard_le : (((Ico (d * N) (d * N + d * N)).filter (fun n : ℕ =>
      n % F = rF ∧ natPat P n = u ∧ (n : ℤ) ≡ r_d [ZMOD (d : ℤ)])).card : ℝ) ≤
      (((Ico ((d * N : ℕ) : ℤ) (((d * N : ℕ) : ℤ) + ((d * N : ℕ) : ℤ))).filter
        (fun n => n ≡ r₀ [ZMOD (step : ℤ)] ∧ ∀ p ∈ Nat.primesLE zf, ¬ hitsClass forb p n)).card : ℝ) := by
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun n : ℕ => (n : ℤ)) (fun n hn => ?_)
      (fun a _ b _ h => Int.ofNat.inj h))
    simp only [mem_coe, mem_filter, mem_Ico] at hn ⊢
    rcases hn with ⟨⟨h1, h2⟩, hnF, hnpat, hnd⟩
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · have hmF : (n : ℤ) ≡ rFS [ZMOD (F : ℤ)] := by
        have h1 : n ≡ rF [MOD F] := by rw [Nat.ModEq, hnF, Nat.mod_eq_of_lt (hnF ▸ Nat.mod_lt n hF_pos)]
        exact ((by exact_mod_cast h1 : (n : ℤ) ≡ (rF : ℤ) [ZMOD (F : ℤ)])).trans hrFS_F.symm
      have hmS : (n : ℤ) ≡ rFS [ZMOD (Sp : ℤ)] := by
        refine ((int_modEq_prod_primes hS_pr).mpr fun p hp => ?_).trans hrFS_S.symm
        have hrsp := hrS p hp
        split_ifs at hrsp with hp1
        · have : p ∈ (natPat P n).1 := hnpat ▸ hp1
          exact (mem_filter.mp this).2.trans hrsp.symm
        · have hp2 : p ∈ u.2 := (mem_union.mp hp).resolve_left hp1
          have : p ∈ (natPat P n).2 := hnpat ▸ hp2
          exact (mem_filter.mp this).2.trans hrsp.symm
      have mod_mul : ∀ {x y : ℤ} {m₁ m₂ : ℕ}, Nat.Coprime m₁ m₂ →
          x ≡ y [ZMOD (m₁ : ℤ)] → x ≡ y [ZMOD (m₂ : ℤ)] → x ≡ y [ZMOD ((m₁ * m₂ : ℕ) : ℤ)] := by
        intro x y m₁ m₂ hcop h1 h2
        rw [Nat.cast_mul, Int.modEq_iff_dvd]
        exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd (Int.modEq_iff_dvd.mp h1) (Int.modEq_iff_dvd.mp h2)
      have hmFS : (n : ℤ) ≡ rFS [ZMOD ((F * Sp : ℕ) : ℤ)] := mod_mul hcop_FS hmF hmS
      have hmd : (n : ℤ) ≡ r₀ [ZMOD (d : ℤ)] := hnd.trans hr₀_d.symm
      have hmFS' : (n : ℤ) ≡ r₀ [ZMOD ((F * Sp : ℕ) : ℤ)] := hmFS.trans hr₀_FS.symm
      exact mod_mul hcop_d_FS hmd hmFS'
    · intro p hp hhit
      rcases hhit with ⟨rv, hrv, hmr⟩
      dsimp [forb] at hrv; split_ifs at hrv with hmem
      · rcases mem_sdiff.mp hmem with ⟨hpP, hpS⟩
        simp only [mem_insert, mem_singleton] at hrv
        rcases hrv with rfl | rfl
        · have : p ∈ u.1 := hnpat ▸ mem_filter.mpr ⟨hpP, hmr⟩
          exact hpS (mem_union_left _ this)
        · have : p ∈ u.2 := hnpat ▸ mem_filter.mpr ⟨hpP, hmr⟩
          exact hpS (mem_union_right _ this)
      · exact notMem_empty _ hrv
  have hPS_sub : P \ S ⊆ Nat.primesLE zf := fun p hp => by
    rcases mem_primesIoc.mp (mem_sdiff.mp hp).1 with ⟨hpr, _, hpz⟩
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hpz, hpr⟩
  have hprod_eq : ∏ p ∈ Nat.primesLE zf, (1 - ((forb p).card : ℝ) / (p : ℝ)) =
      ∏ p ∈ P \ S, (1 - 2 / (p : ℝ)) := by
    symm
    refine Finset.prod_subset_one_on_sdiff hPS_sub (fun p hp => ?_) (fun p hp => ?_)
    · have hnp : p ∉ P \ S := (mem_sdiff.mp hp).2
      simp only [forb, ite_eq_right_iff.mpr (fun h => absurd h hnp), card_empty, Nat.cast_zero, zero_div, sub_zero]
    · simp only [forb, ite_eq_left_iff.mpr (fun h => absurd hp h), Finset.card_pair (by norm_num : (0 : ℤ) ≠ 1), Nat.cast_ofNat]
  refine hcard_le.trans (hs.trans_eq ?_)
  rw [hprod_eq]
  have hS_prod : (Sp : ℝ) = (∏ p ∈ u.1, (p : ℝ)) * (∏ p ∈ u.2, (p : ℝ)) := by
    dsimp [Sp, S]; rw [Finset.prod_union hud]; push_cast; rfl
  have hF_cast : (F : ℝ) = ∏ p ∈ Nat.primesLE Y, (p : ℝ) := by dsimp [F]; push_cast; rfl
  dsimp [nuWeight, step, P, S]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hS_prod, ← hF_cast,
    Finset.prod_inv_distrib, Finset.prod_inv_distrib]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hF0 : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF_pos.ne'
  have h10 : (∏ p ∈ u.1, (p : ℝ)) ≠ 0 := (Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hS_pr p (mem_union_left _ hp)).pos).ne'
  have h20 : (∏ p ∈ u.2, (p : ℝ)) ≠ 0 := (Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hS_pr p (mem_union_right _ hp)).pos).ne'
  field_simp [hd0, hF0, h10, h20]

/-- Constant for Section 2 domination `(2)`. -/
noncomputable def cDom2 : ℝ := 12 * Cs2 * cMert3

lemma cDom2_pos : 0 < cDom2 := mul_pos (mul_pos (by norm_num) Cs2_pos) cMert3_pos

/-- Equation `(2)` for a single fixed high residue `r_d` modulo `d = ∏ p ∈ S_d, p`. -/
lemma joint_domination_fixed_res {Y X : ℕ} (hY : 3 ≤ Y) {z w M : ℝ}
    (hYz : (Y : ℝ) ≤ z) (hzw : z ≤ w) (hwX : w ≤ (X : ℝ)) (hM : 0 ≤ M)
    {S_d : Finset ℕ} (hSd : S_d ⊆ primesIoc w (X : ℝ)) (r_d : ℤ)
    (rF : ℕ) (u : Finset ℕ × Finset ℕ) (hu : u ∈ patSpace (primesIoc (Y : ℝ) z)) :
    let d := ∏ p ∈ S_d, p
    (Real.log (X : ℝ))⁻¹ *
        ∑ n ∈ (Icc 1 X).filter (fun n : ℕ =>
            n % (∏ p ∈ Nat.primesLE Y, p) = rF ∧ natPat (primesIoc (Y : ℝ) z) n = u ∧
            (n : ℤ) ≡ r_d [ZMOD (d : ℤ)] ∧
            (z : ℝ) ^ B1 * (d : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (d : ℝ) * w ^ M ∧
            ((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ)) *
              (((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ))) * (d : ℝ) ≤ (n : ℝ)),
          (n : ℝ)⁻¹ ≤
      cDom2 * (1 + M) * piWeight (primesIoc w (X : ℝ)) S_d *
        (∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight (primesIoc (Y : ℝ) z) u := by
  intro d
  have hw2 : 2 ≤ w := (by exact_mod_cast (show 2 ≤ Y by omega) : (2 : ℝ) ≤ Y).trans (hYz.trans hzw)
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := hw2.trans hwX
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlw_ge : (1 : ℝ) / 2 ≤ Real.log w := half_le_log_two.trans (Real.log_le_log (by norm_num) hw2)
  have hSd_pr : ∀ p ∈ S_d, Nat.Prime p := fun p hp => primesIoc_prime (hSd hp)
  have hd_pos : 1 ≤ d := prod_primes_pos S_d hSd_pr
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hd_cop : ∀ p ∈ Nat.primesLE (Nat.floor z), ¬ p ∣ d := fun p hp hpd => by
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hm := (prime_dvd_prod_primes hSd_pr hpr).mp hpd
    have h1 : (p : ℝ) ≤ z := (by exact_mod_cast (Nat.mem_primesLE.mp hp).1 : (p : ℝ) ≤ Nat.floor z).trans
      (Nat.floor_le (by linarith))
    have h2 : w < (p : ℝ) := (mem_primesIoc.mp (hSd hm)).2.1
    linarith
  let Kmax : ℕ := Nat.floor (M * Real.log w / Real.log 2)
  let Nset := (Icc 1 X).filter (fun n : ℕ =>
    n % (∏ p ∈ Nat.primesLE Y, p) = rF ∧ natPat (primesIoc (Y : ℝ) z) n = u ∧
    (n : ℤ) ≡ r_d [ZMOD (d : ℤ)] ∧
    (z : ℝ) ^ B1 * (d : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (d : ℝ) * w ^ M ∧
    ((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ)) *
      (((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ))) * (d : ℝ) ≤ (n : ℝ))
  let blk : ℕ → Finset ℕ := fun k =>
    (Ico (d * 2 ^ k) (d * 2 ^ k + d * 2 ^ k)).filter (fun n : ℕ =>
      n % (∏ p ∈ Nat.primesLE Y, p) = rF ∧ natPat (primesIoc (Y : ℝ) z) n = u ∧
      (n : ℤ) ≡ r_d [ZMOD (d : ℤ)])
  let goodK := (Icc 0 Kmax).filter (fun k : ℕ =>
    z ^ B1 ≤ 2 * ((2 ^ k : ℕ) : ℝ) ∧
    ((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ)) ≤ Real.sqrt (2 * ((2 ^ k : ℕ) : ℝ)))
  have hcov : Nset ⊆ goodK.biUnion blk := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnI, hnF, hnpat, hnd, hnz, hnw, hnfs⟩
    let q := n / d
    have hdn : d ≤ n := by
      have hz1 : (1 : ℝ) ≤ z ^ B1 := one_le_pow₀ (((by norm_cast; omega : (1 : ℝ) ≤ Y)).trans hYz)
      exact_mod_cast (by nlinarith : (d : ℝ) ≤ n)
    have hq_pos : 1 ≤ q := Nat.div_pos hdn hd_pos
    let k := Nat.log 2 q
    have hk_lo : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hk_hi : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hn_lo : d * 2 ^ k ≤ n := (Nat.mul_le_mul_left d hk_lo).trans (Nat.mul_div_le n d)
    have hn_hi : n < d * 2 ^ k + d * 2 ^ k := by
      have hdm : d * q + n % d = n := Nat.div_add_mod n d
      have hml : n % d < d := Nat.mod_lt n hd_pos
      have hle : d * q + d ≤ d * 2 ^ (k + 1) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left d hk_hi
      rw [pow_succ, mul_two, Nat.mul_add] at hle; omega
    have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ w ^ M := by
      have : (d : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
      nlinarith
    have hk_le_K : k ≤ Kmax := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      have h1 := Real.log_le_log (by positivity) h2k_le
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_rpow (by linarith)] at h1
      exact h1
    have hn_le_2 : (n : ℝ) ≤ (d : ℝ) * (2 * ((2 ^ k : ℕ) : ℝ)) := by
      have : (n : ℝ) ≤ ((d * 2 ^ k + d * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast hn_hi.le
      rw [Nat.cast_add, Nat.cast_mul] at this; linarith
    refine mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hk_le_K⟩, by nlinarith, ?_⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hn_lo, hn_hi⟩, hnF, hnpat, hnd⟩⟩
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq (((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ)))])
  have hsum_blk : ∀ k ∈ goodK, ∑ n ∈ blk k, (n : ℝ)⁻¹ ≤
      Cs2 * (d : ℝ)⁻¹ * (∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight (primesIoc (Y : ℝ) z) u := by
    intro k hk
    rcases mem_filter.mp hk with ⟨_, hkz, hkfs⟩
    have h2kp : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    calc ∑ n ∈ blk k, (n : ℝ)⁻¹
        ≤ ∑ _n ∈ blk k, ((d : ℝ) * ((2 ^ k : ℕ) : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun n hn => inv_anti₀ (by positivity) ?_
          exact_mod_cast (mem_Ico.mp (mem_filter.mp hn).1).1
      _ = ((blk k).card : ℝ) * ((d : ℝ) * ((2 ^ k : ℕ) : ℝ))⁻¹ := by simp
      _ ≤ (Cs2 * ((2 ^ k : ℕ) : ℝ) * (∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight (primesIoc (Y : ℝ) z) u) *
            ((d : ℝ) * ((2 ^ k : ℕ) : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right
            (joint_domination_dyadic hY hYz hd_pos (Nat.one_le_two_pow) hd_cop r_d rF u hu hkz hkfs)
            (by positivity)
      _ = _ := by field_simp [hd_r.ne', h2kp.ne']
  have hcard_K : (goodK.card : ℝ) ≤ 4 * (1 + M) * Real.log w := by
    have h1 : goodK.card ≤ Kmax + 1 :=
      (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    have h2 : (Kmax : ℝ) ≤ M * Real.log w / Real.log 2 := Nat.floor_le (by positivity)
    have h3 : (Kmax : ℝ) ≤ 2 * M * Real.log w := by
      rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at h2
      nlinarith [half_le_log_two, mul_nonneg hM (show 0 ≤ Real.log w by linarith)]
    have h1r : (goodK.card : ℝ) ≤ (Kmax : ℝ) + 1 := by exact_mod_cast h1
    nlinarith
  have hFnu_nn : 0 ≤ (∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight (primesIoc (Y : ℝ) z) u :=
    mul_nonneg (by positivity) (nuWeight_nonneg (fun p hp => by
      rcases mem_primesIoc.mp hp with ⟨hpr, hYp, _⟩
      have hYp' : Y < p := by exact_mod_cast hYp
      exact ⟨hpr, by omega⟩) hu)
  have hpi := piWeight_lower_eq1 hw2 hwX hSd
  have hd_cast : (d : ℝ) = ∏ p ∈ S_d, (p : ℝ) := by dsimp [d]; push_cast; rfl
  have htot : ∑ n ∈ Nset, (n : ℝ)⁻¹ ≤
      (4 * Cs2) * (1 + M) * (Real.log w * (d : ℝ)⁻¹) *
        ((∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight (primesIoc (Y : ℝ) z) u) := by
    calc ∑ n ∈ Nset, (n : ℝ)⁻¹
        ≤ ∑ n ∈ goodK.biUnion blk, (n : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
      _ ≤ ∑ k ∈ goodK, ∑ n ∈ blk k, (n : ℝ)⁻¹ :=
          sum_biUnion_le_of_nonneg fun _ => by positivity
      _ ≤ ∑ _k ∈ goodK, Cs2 * (d : ℝ)⁻¹ * (∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight (primesIoc (Y : ℝ) z) u :=
          Finset.sum_le_sum hsum_blk
      _ = (goodK.card : ℝ) * (Cs2 * (d : ℝ)⁻¹ *
            ((∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight (primesIoc (Y : ℝ) z) u)) := by simp [mul_assoc]
      _ ≤ (4 * (1 + M) * Real.log w) * (Cs2 * (d : ℝ)⁻¹ *
            ((∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight (primesIoc (Y : ℝ) z) u)) :=
          mul_le_mul_of_nonneg_right hcard_K (mul_nonneg (mul_nonneg Cs2_pos.le (by positivity)) hFnu_nn)
      _ = _ := by ring
  have hd_pi : (Real.log (X : ℝ))⁻¹ * (Real.log w * (d : ℝ)⁻¹) ≤
      3 * cMert3 * piWeight (primesIoc w (X : ℝ)) S_d := by
    rw [hd_cast]
    have hc := cMert3_pos
    have h1 := mul_le_mul_of_nonneg_left hpi (show 0 ≤ 3 * cMert3 by linarith)
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel (by linarith : 3 * cMert3 ≠ 0), one_mul] at h1
    linarith [show (Real.log (X : ℝ))⁻¹ * (Real.log w * (∏ p ∈ S_d, (p : ℝ))⁻¹) =
      (Real.log w / Real.log (X : ℝ)) * (∏ p ∈ S_d, (p : ℝ))⁻¹ by ring]
  calc (Real.log (X : ℝ))⁻¹ * ∑ n ∈ Nset, (n : ℝ)⁻¹
      ≤ (Real.log (X : ℝ))⁻¹ * ((4 * Cs2) * (1 + M) * (Real.log w * (d : ℝ)⁻¹) *
          ((∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight (primesIoc (Y : ℝ) z) u)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hL_pos.le)
    _ = ((4 * Cs2) * (1 + M) * ((∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight (primesIoc (Y : ℝ) z) u)) *
          ((Real.log (X : ℝ))⁻¹ * (Real.log w * (d : ℝ)⁻¹)) := by ring
    _ ≤ ((4 * Cs2) * (1 + M) * ((∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight (primesIoc (Y : ℝ) z) u)) *
          (3 * cMert3 * piWeight (primesIoc w (X : ℝ)) S_d) :=
        mul_le_mul_of_nonneg_left hd_pi (mul_nonneg (mul_nonneg (by linarith [Cs2_pos]) (by linarith)) hFnu_nn)
    _ = _ := by unfold cDom2; ring

/-- Low domination through `y_0`: specialization of `joint_domination_fixed_res` to `w = X, S_d = ∅, M = 1`. -/
lemma low_domination_y0 {Y X : ℕ} (hY : 3 ≤ Y) {y0 : ℝ} (hYy : (Y : ℝ) ≤ y0) (hyX : y0 ≤ (X : ℝ))
    (rF : ℕ) (u : Finset ℕ × Finset ℕ) (hu : u ∈ patSpace (primesIoc (Y : ℝ) y0)) :
    (Real.log (X : ℝ))⁻¹ *
        ∑ n ∈ (Icc 1 X).filter (fun n : ℕ =>
            n % (∏ p ∈ Nat.primesLE Y, p) = rF ∧ natPat (primesIoc (Y : ℝ) y0) n = u ∧
            y0 ^ B1 ≤ (n : ℝ) ∧
            ((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ)) *
              (((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ))) ≤ (n : ℝ)),
          (n : ℝ)⁻¹ ≤
      (2 * cDom2) * (∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight (primesIoc (Y : ℝ) y0) u := by
  have h := joint_domination_fixed_res (Y := Y) (X := X) hY (z := y0) (w := (X : ℝ)) (M := 1)
    hYy hyX le_rfl (by norm_num) (empty_subset _) 0 rF u hu
  have hemp : primesIoc (X : ℝ) (X : ℝ) = ∅ := by ext p; simp only [mem_primesIoc, notMem_empty, iff_false, not_and, not_le]; intro _ h; exact h
  have hpi : piWeight (primesIoc (X : ℝ) (X : ℝ)) ∅ = 1 := by simp [piWeight, indepWeight, hemp]
  have hfilt : (Icc 1 X).filter (fun n : ℕ =>
        n % (∏ p ∈ Nat.primesLE Y, p) = rF ∧ natPat (primesIoc (Y : ℝ) y0) n = u ∧
        y0 ^ B1 ≤ (n : ℝ) ∧
        ((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ)) *
          (((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ))) ≤ (n : ℝ)) =
      (Icc 1 X).filter (fun n : ℕ =>
        n % (∏ p ∈ Nat.primesLE Y, p) = rF ∧ natPat (primesIoc (Y : ℝ) y0) n = u ∧
        (n : ℤ) ≡ 0 [ZMOD ((∏ p ∈ ∅, p : ℕ) : ℤ)] ∧
        y0 ^ B1 * ((∏ p ∈ ∅, p : ℕ) : ℝ) ≤ (n : ℝ) ∧
        (n : ℝ) ≤ ((∏ p ∈ ∅, p : ℕ) : ℝ) * (X : ℝ) ^ (1 : ℝ) ∧
        ((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ)) *
          (((∏ p ∈ Nat.primesLE Y, p : ℕ) : ℝ) * (∏ p ∈ u.1 ∪ u.2, (p : ℝ))) *
          ((∏ p ∈ ∅, p : ℕ) : ℝ) ≤ (n : ℝ)) := by
    ext n; simp only [mem_filter, mem_Icc, prod_empty, Nat.cast_one, mul_one, one_mul,
      Real.rpow_one, Int.modEq_one, true_and]
    exact and_congr_right fun hnI => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ⟨fun h => ⟨by exact_mod_cast hnI.2, h⟩, fun h => h.2⟩
  rw [hfilt]; dsimp only at h; rw [hpi, mul_one] at h; linarith [h]

/-- Direct summation on a single progression `n ≡ r (mod d)` with `d ≤ n ≤ d * w^M`. -/
lemma direct_sum_prog_le {d : ℕ} (hd : 1 ≤ d) (r : ℤ) {w M : ℝ} (hw : 2 ≤ w) (hM : 0 ≤ M) :
    ∑ n ∈ (Icc 1 (Nat.floor ((d : ℝ) * w ^ M))).filter
        (fun n : ℕ => d ≤ n ∧ (n : ℤ) ≡ r [ZMOD (d : ℤ)]), (n : ℝ)⁻¹ ≤
      (2 + M * Real.log w) / (d : ℝ) := by
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let B := Nat.floor (w ^ M)
  have hB1 : 1 ≤ B := Nat.le_floor (by exact_mod_cast Real.one_le_rpow (by linarith : (1 : ℝ) ≤ w) hM)
  let S := (Icc 1 (Nat.floor ((d : ℝ) * w ^ M))).filter
    (fun n : ℕ => d ≤ n ∧ (n : ℤ) ≡ r [ZMOD (d : ℤ)])
  have hinj : Set.InjOn (fun n => n / d) (S : Set ℕ) := by
    intro n₁ h1 n₂ h2 hq
    have hm1 := (mem_filter.mp h1).2.2
    have hm2 := (mem_filter.mp h2).2.2
    have hmod : n₁ % d = n₂ % d := by
      have : (n₁ : ℤ) % (d : ℤ) = (n₂ : ℤ) % (d : ℤ) := hm1.trans hm2.symm
      rw [← Int.natCast_emod, ← Int.natCast_emod] at this
      exact Int.ofNat.inj this
    have hq' : n₁ / d = n₂ / d := hq
    rw [← Nat.div_add_mod n₁ d, ← Nat.div_add_mod n₂ d, hq', hmod]
  calc ∑ n ∈ S, (n : ℝ)⁻¹
      ≤ ∑ n ∈ S, (d : ℝ)⁻¹ * ((n / d : ℕ) : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hdn := (mem_filter.mp hn).2.1
        have hq : 1 ≤ n / d := Nat.div_pos hdn hd
        rw [← mul_inv]
        exact inv_anti₀ (mul_pos hd_r (Nat.cast_pos.mpr hq)) (by exact_mod_cast Nat.mul_div_le n d)
    _ = (d : ℝ)⁻¹ * ∑ q ∈ S.image (fun n => n / d), (q : ℝ)⁻¹ := by
        rw [← Finset.mul_sum, Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    _ ≤ (d : ℝ)⁻¹ * ∑ q ∈ Icc 1 B, (q : ℝ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_)
          (fun _ _ _ => by positivity)) (by positivity)
        rcases mem_image.mp hq with ⟨n, hn, rfl⟩
        rcases mem_filter.mp hn with ⟨hnI, hdn, _⟩
        refine mem_Icc.mpr ⟨Nat.div_pos hdn hd, Nat.le_floor ?_⟩
        have h1 : (d : ℝ) * ((n / d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n d
        have h2 : (n : ℝ) ≤ (d : ℝ) * w ^ M :=
          (by exact_mod_cast (mem_Icc.mp hnI).2 : (n : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
        nlinarith
    _ ≤ (d : ℝ)⁻¹ * (1 + Real.log (w ^ M)) :=
        mul_le_mul_of_nonneg_left
          (sum_inv_Icc_one_le_of_nonneg B (Real.one_le_rpow (by linarith) hM) (Nat.floor_le (by positivity)))
          (by positivity)
    _ ≤ (2 + M * Real.log w) / (d : ℝ) := by
        rw [Real.log_rpow (by linarith), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Direct summation bound in terms of `piWeight` (Section 2, l.54 & Section 5, l.109). -/
lemma direct_sum_fixed_res_pi {X : ℕ} {w M : ℝ} (hw : 2 ≤ w) (hwX : w ≤ (X : ℝ)) (hM : 0 ≤ M)
    {S_d : Finset ℕ} (hSd : S_d ⊆ primesIoc w (X : ℝ)) (r_d : ℤ) :
    let d := ∏ p ∈ S_d, p
    (Real.log (X : ℝ))⁻¹ *
        ∑ n ∈ (Icc 1 X).filter (fun n : ℕ =>
            d ≤ n ∧ (n : ℝ) ≤ (d : ℝ) * w ^ M ∧ (n : ℤ) ≡ r_d [ZMOD (d : ℤ)]), (n : ℝ)⁻¹ ≤
      (12 * cMert3) * (1 + M) * piWeight (primesIoc w (X : ℝ)) S_d := by
  intro d
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlw_ge : (1 : ℝ) / 2 ≤ Real.log w := half_le_log_two.trans (Real.log_le_log (by norm_num) hw)
  have hd_pos : 1 ≤ d := prod_primes_pos S_d fun p hp => primesIoc_prime (hSd hp)
  have hsub : (Icc 1 X).filter (fun n : ℕ => d ≤ n ∧ (n : ℝ) ≤ (d : ℝ) * w ^ M ∧ (n : ℤ) ≡ r_d [ZMOD (d : ℤ)]) ⊆
      (Icc 1 (Nat.floor ((d : ℝ) * w ^ M))).filter (fun n : ℕ => d ≤ n ∧ (n : ℤ) ≡ r_d [ZMOD (d : ℤ)]) := by
    intro n hn; rcases mem_filter.mp hn with ⟨hnI, hdn, hnw, hmr⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hnI).1, Nat.le_floor hnw⟩, hdn, hmr⟩
  have hpi := piWeight_lower_eq1 hw hwX hSd
  have hd_cast : (d : ℝ) = ∏ p ∈ S_d, (p : ℝ) := by dsimp [d]; push_cast; rfl
  have hd_pi : (Real.log (X : ℝ))⁻¹ * (Real.log w / (d : ℝ)) ≤
      3 * cMert3 * piWeight (primesIoc w (X : ℝ)) S_d := by
    rw [hd_cast]
    have hc := cMert3_pos
    have h1 := mul_le_mul_of_nonneg_left hpi (show 0 ≤ 3 * cMert3 by linarith)
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel (by linarith : 3 * cMert3 ≠ 0), one_mul] at h1
    linarith [show (Real.log (X : ℝ))⁻¹ * (Real.log w / ∏ p ∈ S_d, (p : ℝ)) =
      (Real.log w / Real.log (X : ℝ)) * (∏ p ∈ S_d, (p : ℝ))⁻¹ by ring]
  have hnum : 2 + M * Real.log w ≤ 4 * (1 + M) * Real.log w := by nlinarith
  calc (Real.log (X : ℝ))⁻¹ * ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => d ≤ n ∧ (n : ℝ) ≤ (d : ℝ) * w ^ M ∧ (n : ℤ) ≡ r_d [ZMOD (d : ℤ)]), (n : ℝ)⁻¹
      ≤ (Real.log (X : ℝ))⁻¹ * ((2 + M * Real.log w) / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
            (direct_sum_prog_le hd_pos r_d hw hM))
          (inv_nonneg.mpr hL_pos.le)
    _ ≤ (4 * (1 + M)) * ((Real.log (X : ℝ))⁻¹ * (Real.log w / (d : ℝ))) := by
        rw [show (4 * (1 + M)) * ((Real.log (X : ℝ))⁻¹ * (Real.log w / (d : ℝ))) =
            (Real.log (X : ℝ))⁻¹ * ((4 * (1 + M) * Real.log w) / (d : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)) (inv_nonneg.mpr hL_pos.le)
    _ ≤ (4 * (1 + M)) * (3 * cMert3 * piWeight (primesIoc w (X : ℝ)) S_d) :=
        mul_le_mul_of_nonneg_left hd_pi (by linarith)
    _ = _ := by ring

/-- Lower bound on `F⁻¹ * nuWeight (primesIoc Y Y*) u` for `u ∈ patSpace (primesIoc Y Y*)`. -/
lemma inv_F_mul_nuWeight_ge {Y Ystar : ℕ} (hY : 3 ≤ Y) (hYY : Y ≤ Ystar)
    {u : Finset ℕ × Finset ℕ} (hu : u ∈ patSpace (primesIoc (Y : ℝ) (Ystar : ℝ))) :
    ((∏ p ∈ Nat.primesLE Ystar, p : ℕ) : ℝ)⁻¹ ≤
      (∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight (primesIoc (Y : ℝ) (Ystar : ℝ)) u := by
  let P := primesIoc (Y : ℝ) (Ystar : ℝ)
  rcases mem_patSpace.mp hu with ⟨hu1, hu2, hud⟩
  have hP_ge : ∀ p ∈ P \ (u.1 ∪ u.2), (p : ℝ)⁻¹ ≤ 1 - 2 / (p : ℝ) := fun p hp => by
    have hYp : (Y : ℝ) < p := (mem_primesIoc.mp (mem_sdiff.mp hp).1).2.1
    have hp3 : (3 : ℝ) ≤ p := by linarith [show (3 : ℝ) ≤ Y by exact_mod_cast hY]
    rw [inv_eq_one_div, le_sub_iff_add_le, ← add_div]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hsplit := primesIoc_eq_sdiff (u := (Y : ℝ)) (v := (Ystar : ℝ)) (by positivity) (by exact_mod_cast hYY)
  simp only [Nat.floor_natCast] at hsplit
  have hprodY : (∏ p ∈ Nat.primesLE Ystar, (p : ℝ)) =
      (∏ p ∈ Nat.primesLE Y, (p : ℝ)) * (∏ p ∈ P, (p : ℝ)) := by
    dsimp [P]; rw [hsplit, mul_comm, Finset.prod_sdiff (primesLE_subset_mono hYY)]
  have hprodP : (∏ p ∈ P, (p : ℝ))⁻¹ =
      (∏ p ∈ u.1, (p : ℝ)⁻¹) * (∏ p ∈ u.2, (p : ℝ)⁻¹) * (∏ p ∈ P \ (u.1 ∪ u.2), (p : ℝ)⁻¹) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_sdiff (union_subset hu1 hu2),
      Finset.prod_union hud]; ring
  rw [Nat.cast_prod, hprodY, mul_inv, hprodP, nuWeight]
  refine mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (prod_le_prod_real (fun _ _ => by positivity) hP_ge) (by positivity))
    (by positivity)

/-- Direct summation at the terminal mark `w = z = Y_*` yielding a model domination with a fixed
`Y_*`-dependent constant `12 * cMert3 * ∏_{p ≤ Y_*} p`. -/
lemma direct_sum_terminal_fixed_res {Y Ystar X : ℕ} (hY : 3 ≤ Y) (hYY : Y ≤ Ystar)
    (hYX : Ystar ≤ X) {M : ℝ} (hM : 0 ≤ M)
    {S_d : Finset ℕ} (hSd : S_d ⊆ primesIoc (Ystar : ℝ) (X : ℝ)) (r_d : ℤ)
    (rF : ℕ) (u : Finset ℕ × Finset ℕ) (hu : u ∈ patSpace (primesIoc (Y : ℝ) (Ystar : ℝ))) :
    let d := ∏ p ∈ S_d, p
    (Real.log (X : ℝ))⁻¹ *
        ∑ n ∈ (Icc 1 X).filter (fun n : ℕ =>
            n % (∏ p ∈ Nat.primesLE Y, p) = rF ∧ natPat (primesIoc (Y : ℝ) (Ystar : ℝ)) n = u ∧
            d ≤ n ∧ (n : ℝ) ≤ (d : ℝ) * (Ystar : ℝ) ^ M ∧ (n : ℤ) ≡ r_d [ZMOD (d : ℤ)]),
          (n : ℝ)⁻¹ ≤
      (12 * cMert3 * ((∏ p ∈ Nat.primesLE Ystar, p : ℕ) : ℝ)) * (1 + M) *
        piWeight (primesIoc (Ystar : ℝ) (X : ℝ)) S_d *
        (∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight (primesIoc (Y : ℝ) (Ystar : ℝ)) u := by
  intro d
  have hYs_pos : (0 : ℝ) < ((∏ p ∈ Nat.primesLE Ystar, p : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (prod_primes_pos _ fun _ hp => (Nat.mem_primesLE.mp hp).2)
  have h1 : (1 : ℝ) ≤ ((∏ p ∈ Nat.primesLE Ystar, p : ℕ) : ℝ) *
      ((∏ p ∈ Nat.primesLE Y, (p : ℝ))⁻¹ * nuWeight (primesIoc (Y : ℝ) (Ystar : ℝ)) u) := by
    have := mul_le_mul_of_nonneg_left (inv_F_mul_nuWeight_ge hY hYY hu) hYs_pos.le
    rwa [mul_inv_cancel₀ hYs_pos.ne'] at this
  have hsub : (Icc 1 X).filter (fun n : ℕ =>
        n % (∏ p ∈ Nat.primesLE Y, p) = rF ∧ natPat (primesIoc (Y : ℝ) (Ystar : ℝ)) n = u ∧
        d ≤ n ∧ (n : ℝ) ≤ (d : ℝ) * (Ystar : ℝ) ^ M ∧ (n : ℤ) ≡ r_d [ZMOD (d : ℤ)]) ⊆
      (Icc 1 X).filter (fun n : ℕ => d ≤ n ∧ (n : ℝ) ≤ (d : ℝ) * (Ystar : ℝ) ^ M ∧ (n : ℤ) ≡ r_d [ZMOD (d : ℤ)]) :=
    fun n hn => by rcases mem_filter.mp hn with ⟨a, _, _, b, c, e⟩; exact mem_filter.mpr ⟨a, b, c, e⟩
  have hdir := direct_sum_fixed_res_pi (X := X) (w := (Ystar : ℝ)) (M := M)
    (by exact_mod_cast (show 2 ≤ Ystar by omega)) (by exact_mod_cast hYX) hM hSd r_d
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hbase : (Real.log (X : ℝ))⁻¹ * ∑ n ∈ (Icc 1 X).filter (fun n : ℕ =>
        n % (∏ p ∈ Nat.primesLE Y, p) = rF ∧ natPat (primesIoc (Y : ℝ) (Ystar : ℝ)) n = u ∧
        d ≤ n ∧ (n : ℝ) ≤ (d : ℝ) * (Ystar : ℝ) ^ M ∧ (n : ℤ) ≡ r_d [ZMOD (d : ℤ)]), (n : ℝ)⁻¹ ≤
      (12 * cMert3) * (1 + M) * piWeight (primesIoc (Ystar : ℝ) (X : ℝ)) S_d :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      (inv_nonneg.mpr hL_pos.le)).trans hdir
  have hpi_nn : 0 ≤ piWeight (primesIoc (Ystar : ℝ) (X : ℝ)) S_d :=
    piWeight_nonneg (fun _ hp => primesIoc_prime hp) hSd
  have hmul := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ (12 * cMert3) * (1 + M) * piWeight (primesIoc (Ystar : ℝ) (X : ℝ)) S_d by
      have := cMert3_pos; positivity)
  linarith

end Erdos25Agxd3y.Sec2
