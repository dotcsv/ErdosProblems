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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

import Erdos25Agxd3y.Main

/-!
# Verified Solution for Erdős Problem #25 (`25/agxd3y`)

Exports the exact public interface of `Challenge.lean` (identical `public import`s,
definitions, and theorem signatures in `namespace Erdos25_agxd3y`) and discharges
all 24 theorems unconditionally via the private import `Erdos25Agxd3y.Main`,
using zero `sorry`, zero `admit`, and only the three standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open scoped BigOperators Classical
open Filter Topology

namespace Erdos25_agxd3y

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

private lemma periodicDensityOf_eq (M : ℕ) (E : Set ℕ) :
    periodicDensityOf M E = Erdos25Agxd3y.Sec2.periodicDensityOf M E := by
  unfold periodicDensityOf Erdos25Agxd3y.Sec2.periodicDensityOf
  convert rfl

private lemma truncQ_eq (Q : Set ℕ) (N : ℕ) :
    truncQ Q N = Erdos25Agxd3y.Sec2.truncQ Q N := by
  unfold truncQ Erdos25Agxd3y.Sec2.truncQ
  ext q; simp

private lemma prefixHaar_eq (Q : Finset ℕ) (a : ℕ → ℤ) :
    prefixHaar Q a = Erdos25Agxd3y.Sec2.prefixHaar Q a :=
  periodicDensityOf_eq _ _

private lemma tailHaar_eq (Q Q₀ : Finset ℕ) (a : ℕ → ℤ) :
    tailHaar Q Q₀ a = Erdos25Agxd3y.Sec2.tailHaar Q Q₀ a :=
  periodicDensityOf_eq _ _

private lemma haarMeasure_eq (Q : Set ℕ) (a : ℕ → ℤ) :
    haarMeasure Q a = Erdos25Agxd3y.Sec2.haarMeasure Q a := rfl

private lemma logMass_eq (X : ℕ) (E : Set ℕ) :
    logMass X E = Erdos25Agxd3y.Sec2.logMass X E := by
  unfold logMass Erdos25Agxd3y.Sec2.logMass
  convert rfl

private lemma natMass_eq (X : ℕ) (E : Set ℕ) :
    natMass X E = Erdos25Agxd3y.Sec2.natMass X E := by
  unfold natMass Erdos25Agxd3y.Sec2.natMass
  convert rfl

/-- Periodic density is invariant under multiplying a valid period by `d ≥ 1`. -/
theorem periodicDensityOf_mul_eq {M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) {E : Set ℕ}
    (hE : IsPeriodic M E) :
    periodicDensityOf (d * M) E = periodicDensityOf M E := by
  simp_rw [periodicDensityOf_eq]
  exact Erdos25Agxd3y.Main.periodicDensityOf_mul_eq hM hd hE

/-- The finite-prefix periodic densities converge to `haarMeasure`. -/
theorem tendsto_prefixHaar (Q : Set ℕ) (a : ℕ → ℤ) :
    Tendsto (fun N => prefixHaar (truncQ Q N) a) atTop (nhds (haarMeasure Q a)) := by
  rw [haarMeasure_eq]
  simp_rw [prefixHaar_eq, truncQ_eq]
  exact Erdos25Agxd3y.Main.tendsto_prefixHaar Q a

/-- Every `M`-periodic set has natural density equal to its periodic density modulo `M`. -/
theorem tendsto_natMass_periodic {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) :
    Tendsto (fun X => natMass X E) atTop (nhds (periodicDensityOf M E)) := by
  simp_rw [natMass_eq, periodicDensityOf_eq]
  exact Erdos25Agxd3y.Main.tendsto_natMass_periodic hM hE

/-- Existence of natural density `L ≥ 0` implies existence of logarithmic density `L`. -/
theorem tendsto_logMass_of_tendsto_natMass {E : Set ℕ} {L : ℝ} (hL0 : 0 ≤ L)
    (ht : Tendsto (fun X => natMass X E) atTop (nhds L)) :
    Tendsto (fun X => logMass X E) atTop (nhds L) := by
  simp_rw [logMass_eq]
  simp_rw [natMass_eq] at ht
  exact Erdos25Agxd3y.Main.tendsto_logMass_of_tendsto_natMass hL0 ht

/-- Every `M`-periodic set has logarithmic density equal to its periodic density modulo `M`. -/
theorem tendsto_logMass_periodic {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) :
    Tendsto (fun X => logMass X E) atTop (nhds (periodicDensityOf M E)) := by
  simp_rw [logMass_eq, periodicDensityOf_eq]
  exact Erdos25Agxd3y.Main.tendsto_logMass_periodic hM hE

/-- Normalized harmonic mass of all positive integers converges to `1`. -/
theorem tendsto_logMass_univ :
    Tendsto (fun X => logMass X Set.univ) atTop (nhds 1) := by
  simp_rw [logMass_eq]
  exact Erdos25Agxd3y.Main.tendsto_logMass_univ

/-- The lower natural density cannot exceed the logarithmic density (when the latter exists). -/
theorem liminf_natMass_le_of_tendsto_logMass {E : Set ℕ} {L : ℝ} (hL0 : 0 ≤ L)
    (ht : Tendsto (fun X => logMass X E) atTop (nhds L)) :
    liminf (fun X => natMass X E) atTop ≤ L := by
  simp_rw [natMass_eq]
  simp_rw [logMass_eq] at ht
  exact Erdos25Agxd3y.Main.liminf_natMass_le_of_tendsto_logMass hL0 ht

/-- Every larger-prime binary rule `c` is realized by some residue assignment `a : ℕ → ℤ`. -/
theorem exists_residues_of_largerPrimeRule (c : ℕ → Finset ℕ → Bool) (Q : Set ℕ) :
    ∃ a : ℕ → ℤ, RealizesLargerPrimeRule c Q a :=
  Erdos25Agxd3y.Sec2.exists_residues_of_largerPrimeRule c Q

/-- Any assignment realizing a larger-prime binary rule is binary and satisfies `C = 1`. -/
theorem realizesLargerPrimeRule_isBinary_and_bounded (c : ℕ → Finset ℕ → Bool)
    (Q : Set ℕ) (a : ℕ → ℤ) (h : RealizesLargerPrimeRule c Q a) :
    IsBinaryResidues Q a ∧ HasBoundedHighTuples 1 Q a :=
  Erdos25Agxd3y.Sec2.realizesLargerPrimeRule_isBinary_and_bounded c Q a h

/-- When `C = 0`, `HasBoundedHighTuples 0 Q a` forces `Q = ∅`. -/
theorem bounded_high_tuples_zero_empty {Q : Set ℕ} {a : ℕ → ℤ}
    (h : HasBoundedHighTuples 0 Q a) : Q = ∅ :=
  Erdos25Agxd3y.Main.bounded_high_tuples_zero_empty h

/-- Explicit zero-tail case: when `tailHaar Q Q₀ a = 0`, the delayed tail mass vanishes. -/
theorem bounded_high_tail_zero {X : ℕ} {Q Q₀ : Finset ℕ} {a : ℕ → ℤ}
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hsub : Q₀ ⊆ Q) (hzero : tailHaar Q Q₀ a = 0) :
    logMass X (delayedHit (Q : Set ℕ) a \ fullCong Q₀ a) = 0 := by
  rw [logMass_eq]
  rw [tailHaar_eq] at hzero
  exact Erdos25Agxd3y.Main.bounded_high_tail_zero hQ hsub hzero

/-- Uniform finite quantitative tail estimate assembling Sections 2–7 of `25/agxd3y`. -/
theorem uniform_finite_tail_estimate (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y : ℕ, 3 ≤ Y → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ (Q_X Q₀ : Finset ℕ) (a : ℕ → ℤ),
        (∀ q ∈ Q_X, 1 ≤ q ∧ Squarefree q ∧ q ≤ X) →
        (∀ q₀ ∈ Q₀, 1 ≤ q₀ ∧ Squarefree q₀ ∧ q₀ ≤ Y) →
        IsBinaryResidues (Q_X : Set ℕ) a →
        HasBoundedHighTuples C (Q_X : Set ℕ) a →
        tailHaar Q_X Q₀ a ≤ δ →
        logMass X (delayedHit (Q_X : Set ℕ) a \ fullCong Q₀ a) ≤ ε := by
  simp_rw [logMass_eq, tailHaar_eq]
  exact Erdos25Agxd3y.Main.uniform_finite_tail_estimate C hε

/-- Main theorem (general `C`): logarithmic density of `delayedHit Q a` equals `μ(U)`. -/
theorem bounded_high_log_density (C : ℕ) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hQbin : IsBinaryResidues Q a)
    (hQbdd : HasBoundedHighTuples C Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)) atTop (nhds (haarMeasure Q a)) := by
  simp_rw [logMass_eq, haarMeasure_eq]
  exact Erdos25Agxd3y.Main.bounded_high_log_density C Q a hQsf hQbin hQbdd

/-- Main theorem (general `C`, survivor set): logarithmic density equals `1 - μ(U)`. -/
theorem bounded_high_survivor_log_density (C : ℕ) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hQbin : IsBinaryResidues Q a)
    (hQbdd : HasBoundedHighTuples C Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)ᶜ) atTop (nhds (1 - haarMeasure Q a)) := by
  simp_rw [logMass_eq, haarMeasure_eq]
  exact Erdos25Agxd3y.Main.bounded_high_survivor_log_density C Q a hQsf hQbin hQbdd

/-- Main theorem (general `C`): lower natural density of `delayedHit Q a` equals `μ(U)`. -/
theorem bounded_high_lower_nat_density (C : ℕ) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hQbin : IsBinaryResidues Q a)
    (hQbdd : HasBoundedHighTuples C Q a) :
    liminf (fun X => natMass X (delayedHit Q a)) atTop = haarMeasure Q a := by
  simp_rw [natMass_eq, haarMeasure_eq]
  exact Erdos25Agxd3y.Main.bounded_high_lower_nat_density C Q a hQsf hQbin hQbdd

/-- Main theorem (general `C`, strict `q < n` variant): logarithmic density equals `μ(U)`. -/
theorem bounded_high_strict_log_density (C : ℕ) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hQbin : IsBinaryResidues Q a)
    (hQbdd : HasBoundedHighTuples C Q a) :
    Tendsto (fun X => logMass X (strictDelayedHit Q a)) atTop (nhds (haarMeasure Q a)) := by
  simp_rw [logMass_eq, haarMeasure_eq]
  exact Erdos25Agxd3y.Main.bounded_high_strict_log_density C Q a hQsf hQbin hQbdd

/-- Main theorem (general `C`, strict `q < n` survivor set): logarithmic density equals `1 - μ(U)`. -/
theorem bounded_high_strict_survivor_log_density (C : ℕ) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hQbin : IsBinaryResidues Q a)
    (hQbdd : HasBoundedHighTuples C Q a) :
    Tendsto (fun X => logMass X (strictDelayedHit Q a)ᶜ) atTop
      (nhds (1 - haarMeasure Q a)) := by
  simp_rw [logMass_eq, haarMeasure_eq]
  exact Erdos25Agxd3y.Main.bounded_high_strict_survivor_log_density C Q a hQsf hQbin hQbdd

/-- Main theorem (general `C`, strict `q < n` variant): lower natural density equals `μ(U)`. -/
theorem bounded_high_strict_lower_nat_density (C : ℕ) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hQbin : IsBinaryResidues Q a)
    (hQbdd : HasBoundedHighTuples C Q a) :
    liminf (fun X => natMass X (strictDelayedHit Q a)) atTop = haarMeasure Q a := by
  simp_rw [natMass_eq, haarMeasure_eq]
  exact Erdos25Agxd3y.Main.bounded_high_strict_lower_nat_density C Q a hQsf hQbin hQbdd

/-- Displayed `C = 1` theorem: logarithmic density of `delayedHit Q a` equals `μ(U)`. -/
theorem larger_prime_rule_log_density (c : ℕ → Finset ℕ → Bool) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hrule : RealizesLargerPrimeRule c Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)) atTop (nhds (haarMeasure Q a)) := by
  simp_rw [logMass_eq, haarMeasure_eq]
  exact Erdos25Agxd3y.Main.larger_prime_rule_log_density c Q a hQsf hrule

/-- Displayed `C = 1` theorem (survivor set): logarithmic density equals `1 - μ(U)`. -/
theorem larger_prime_rule_survivor_log_density (c : ℕ → Finset ℕ → Bool) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hrule : RealizesLargerPrimeRule c Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)ᶜ) atTop (nhds (1 - haarMeasure Q a)) := by
  simp_rw [logMass_eq, haarMeasure_eq]
  exact Erdos25Agxd3y.Main.larger_prime_rule_survivor_log_density c Q a hQsf hrule

/-- Displayed `C = 1` theorem: lower natural density of `delayedHit Q a` equals `μ(U)`. -/
theorem larger_prime_rule_lower_nat_density (c : ℕ → Finset ℕ → Bool) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hrule : RealizesLargerPrimeRule c Q a) :
    liminf (fun X => natMass X (delayedHit Q a)) atTop = haarMeasure Q a := by
  simp_rw [natMass_eq, haarMeasure_eq]
  exact Erdos25Agxd3y.Main.larger_prime_rule_lower_nat_density c Q a hQsf hrule

/-- Displayed `C = 1` theorem (strict `q < n` variant): logarithmic density equals `μ(U)`. -/
theorem larger_prime_rule_strict_log_density (c : ℕ → Finset ℕ → Bool) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hrule : RealizesLargerPrimeRule c Q a) :
    Tendsto (fun X => logMass X (strictDelayedHit Q a)) atTop (nhds (haarMeasure Q a)) := by
  simp_rw [logMass_eq, haarMeasure_eq]
  exact Erdos25Agxd3y.Main.larger_prime_rule_strict_log_density c Q a hQsf hrule

/-- Displayed `C = 1` theorem (strict `q < n` variant): lower natural density equals `μ(U)`. -/
theorem larger_prime_rule_strict_lower_nat_density (c : ℕ → Finset ℕ → Bool) (Q : Set ℕ) (a : ℕ → ℤ)
    (hQsf : IsSquarefreeSystem Q) (hrule : RealizesLargerPrimeRule c Q a) :
    liminf (fun X => natMass X (strictDelayedHit Q a)) atTop = haarMeasure Q a := by
  simp_rw [natMass_eq, haarMeasure_eq]
  exact Erdos25Agxd3y.Main.larger_prime_rule_strict_lower_nat_density c Q a hQsf hrule

/-- Closing exponent inequality of Section 7 (`b = 32`, value `≈ -0.07135 < -0.06`). -/
theorem closing_exponent_lt :
    ((2 : ℝ) / 32 + 4 / 100) * Real.log 2 -
      (9 / 10 : ℝ) * ((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) < -(6 / 100 : ℝ) :=
  Erdos25Agxd3y.Main.closing_exponent_lt

end Erdos25_agxd3y
