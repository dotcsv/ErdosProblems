/-
Copyright 2026 Formalization of Erdős Problem 25 Submission 4g4rzh.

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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

import Erdos25.Main

/-!
# Verified Solution for Erdős Problem #25 (`25/4g4rzh`)

Exports the exact public interface of `Challenge.lean` (identical `public import`s,
definitions, and theorem signatures in `namespace Erdos25_4g4rzh`) and discharges
all 16 theorems unconditionally via the private import `Erdos25.Main`, using
zero `sorry`, zero `admit`, and only the three standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open scoped BigOperators Classical
open Filter Topology

namespace Erdos25_4g4rzh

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

/-- Periodicity of a subset of `ℕ` modulo `M`. -/
def IsPeriodic (M : ℕ) (E : Set ℕ) : Prop :=
  ∀ x y : ℕ, x % M = y % M → (x ∈ E ↔ y ∈ E)

private lemma periodicDensityOf_eq (M : ℕ) (E : Set ℕ) :
    periodicDensityOf M E = Erdos25Main.periodicDensityOf M E := by
  unfold periodicDensityOf Erdos25Main.periodicDensityOf
  convert rfl

private lemma truncQ_eq (Q : Set ℕ) (N : ℕ) :
    truncQ Q N = Erdos25Main.truncQ Q N := by
  unfold truncQ Erdos25Main.truncQ
  ext q; simp

private lemma prefixHaar_eq (Q : Finset ℕ) (a : ℕ → ℤ) :
    prefixHaar Q a = Erdos25Main.prefixHaar Q a :=
  periodicDensityOf_eq _ _

private lemma tailHaar_eq (Q Q₀ : Finset ℕ) (a : ℕ → ℤ) :
    tailHaar Q Q₀ a = Erdos25Main.tailHaar Q Q₀ a :=
  periodicDensityOf_eq _ _

private lemma haarMeasure_eq (Q : Set ℕ) (a : ℕ → ℤ) :
    haarMeasure Q a = Erdos25Main.haarMeasure Q a := by
  rfl

private lemma unionPrefixHaar_eq {k : ℕ} (Qs : Fin k → Finset ℕ) (as : Fin k → ℕ → ℤ) :
    unionPrefixHaar Qs as = Erdos25Main.unionPrefixHaar Qs as :=
  periodicDensityOf_eq _ _

private lemma unionHaarMeasure_eq {k : ℕ} (Qs : Fin k → Set ℕ) (as : Fin k → ℕ → ℤ) :
    unionHaarMeasure Qs as = Erdos25Main.unionHaarMeasure Qs as := by
  rfl

private lemma logMass_eq (X : ℕ) (E : Set ℕ) :
    logMass X E = Erdos25Main.logMass X E := by
  unfold logMass Erdos25Main.logMass
  convert rfl

private lemma natMass_eq (X : ℕ) (E : Set ℕ) :
    natMass X E = Erdos25Main.natMass X E := by
  unfold natMass Erdos25Main.natMass
  convert rfl

/-- Periodic density is invariant under multiplying a valid period by `d ≥ 1`. -/
theorem periodicDensityOf_mul_eq {M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) {E : Set ℕ}
    (hE : IsPeriodic M E) :
    periodicDensityOf (d * M) E = periodicDensityOf M E := by
  simp_rw [periodicDensityOf_eq]
  exact Erdos25Main.periodicDensityOf_mul_eq hM hd hE

/-- The finite-prefix periodic densities of a finite union converge to `unionHaarMeasure`. -/
theorem tendsto_unionPrefixHaar (k : ℕ) (Qs : Fin k → Set ℕ) (as : Fin k → ℕ → ℤ) :
    Tendsto (fun N => unionPrefixHaar (fun i => truncQ (Qs i) N) as) atTop
      (nhds (unionHaarMeasure Qs as)) := by
  rw [unionHaarMeasure_eq]
  simp_rw [unionPrefixHaar_eq, truncQ_eq]
  exact Erdos25Main.tendsto_unionPrefixHaar k Qs as

/-- The finite-prefix periodic densities of a single system converge to `haarMeasure`. -/
theorem tendsto_prefixHaar (Q : Set ℕ) (a : ℕ → ℤ) :
    Tendsto (fun N => prefixHaar (truncQ Q N) a) atTop (nhds (haarMeasure Q a)) := by
  rw [haarMeasure_eq]
  simp_rw [prefixHaar_eq, truncQ_eq]
  exact Erdos25Main.tendsto_prefixHaar Q a

/-- Finite quantitative estimate `(1)` of `25/4g4rzh` with an absolute constant `C > 0`. -/
theorem finite_tail_estimate :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X Y : ℕ) (Q Q₀ : Finset ℕ) (a : ℕ → ℤ),
        2 ≤ X → 2 ≤ Y → Y ≤ X → (Real.log (Y : ℝ)) ^ 2 ≤ Real.log (X : ℝ) →
        (∀ q ∈ Q, 1 ≤ q ∧ q ≤ X) → Q₀ ⊆ Q → (∀ r ∈ Q₀, r ≤ Y) →
        IsCompatible (Q : Set ℕ) a →
        logMass X (delayedHit (Q : Set ℕ) a \ fullCong Q₀ a) ≤
          C * tailHaar Q Q₀ a * Real.log (Real.exp 1 / tailHaar Q Q₀ a) := by
  simp_rw [logMass_eq, tailHaar_eq]
  exact Erdos25Main.finite_tail_estimate

/-- Explicit zero-tail statement for `(1)`: when `tailHaar Q Q₀ a = 0`, the mass vanishes. -/
theorem finite_tail_estimate_zero {X : ℕ} {Q Q₀ : Finset ℕ} {a : ℕ → ℤ}
    (hX : 2 ≤ X) (hQ : ∀ q ∈ Q, 1 ≤ q ∧ q ≤ X) (hsub : Q₀ ⊆ Q)
    (hcompat : IsCompatible (Q : Set ℕ) a) (hzero : tailHaar Q Q₀ a = 0) :
    logMass X (delayedHit (Q : Set ℕ) a \ fullCong Q₀ a) = 0 := by
  rw [logMass_eq]
  rw [tailHaar_eq] at hzero
  exact Erdos25Main.finite_tail_estimate_zero hX hQ hsub hcompat hzero

/-- Every `M`-periodic set has natural density equal to its periodic density modulo `M`. -/
theorem tendsto_natMass_periodic {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) :
    Tendsto (fun X => natMass X E) atTop (nhds (periodicDensityOf M E)) := by
  simp_rw [natMass_eq, periodicDensityOf_eq]
  exact Erdos25Main.tendsto_natMass_periodic hM hE

/-- Existence of natural density `L ≥ 0` implies existence of logarithmic density `L`. -/
theorem tendsto_logMass_of_tendsto_natMass {E : Set ℕ} {L : ℝ} (hL0 : 0 ≤ L)
    (ht : Tendsto (fun X => natMass X E) atTop (nhds L)) :
    Tendsto (fun X => logMass X E) atTop (nhds L) := by
  simp_rw [logMass_eq]
  simp_rw [natMass_eq] at ht
  exact Erdos25Main.tendsto_logMass_of_tendsto_natMass hL0 ht

/-- Every `M`-periodic set has logarithmic density equal to its periodic density modulo `M`. -/
theorem tendsto_logMass_periodic {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) :
    Tendsto (fun X => logMass X E) atTop (nhds (periodicDensityOf M E)) := by
  simp_rw [logMass_eq, periodicDensityOf_eq]
  exact Erdos25Main.tendsto_logMass_periodic hM hE

/-- Normalized harmonic mass of all positive integers converges to `1`. -/
theorem tendsto_logMass_univ :
    Tendsto (fun X => logMass X Set.univ) atTop (nhds 1) := by
  simp_rw [logMass_eq]
  exact Erdos25Main.tendsto_logMass_univ

/-- The lower natural density cannot exceed the logarithmic density (when the latter exists). -/
theorem liminf_natMass_le_of_tendsto_logMass {E : Set ℕ} {L : ℝ} (hL0 : 0 ≤ L)
    (ht : Tendsto (fun X => logMass X E) atTop (nhds L)) :
    liminf (fun X => natMass X E) atTop ≤ L := by
  simp_rw [natMass_eq]
  simp_rw [logMass_eq] at ht
  exact Erdos25Main.liminf_natMass_le_of_tendsto_logMass hL0 ht

/-- Main theorem (finite union): logarithmic density of `⋃_i B_i` equals `μ(⋃_i U_i)`. -/
theorem finite_union_log_density (k : ℕ) (Qs : Fin k → Set ℕ) (as : Fin k → ℕ → ℤ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q) (hcompat : ∀ i, IsCompatible (Qs i) (as i)) :
    Tendsto (fun X => logMass X (unionDelayedHit Qs as)) atTop
      (nhds (unionHaarMeasure Qs as)) := by
  simp_rw [logMass_eq, unionHaarMeasure_eq]
  exact Erdos25Main.finite_union_log_density k Qs as hQ hcompat

/-- Main theorem (finite union, survivor set): logarithmic density of `(⋃_i B_i)ᶜ` equals `1 - μ(⋃_i U_i)`. -/
theorem finite_union_survivor_log_density (k : ℕ) (Qs : Fin k → Set ℕ) (as : Fin k → ℕ → ℤ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q) (hcompat : ∀ i, IsCompatible (Qs i) (as i)) :
    Tendsto (fun X => logMass X (unionDelayedHit Qs as)ᶜ) atTop
      (nhds (1 - unionHaarMeasure Qs as)) := by
  simp_rw [logMass_eq, unionHaarMeasure_eq]
  exact Erdos25Main.finite_union_survivor_log_density k Qs as hQ hcompat

/-- Main theorem (finite union): lower natural density of `⋃_i B_i` equals `μ(⋃_i U_i)`. -/
theorem finite_union_lower_nat_density (k : ℕ) (Qs : Fin k → Set ℕ) (as : Fin k → ℕ → ℤ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q) (hcompat : ∀ i, IsCompatible (Qs i) (as i)) :
    liminf (fun X => natMass X (unionDelayedHit Qs as)) atTop =
      unionHaarMeasure Qs as := by
  simp_rw [natMass_eq, unionHaarMeasure_eq]
  exact Erdos25Main.finite_union_lower_nat_density k Qs as hQ hcompat

/-- Main theorem (single center): logarithmic density of `B` equals `μ(U)`. -/
theorem single_center_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hcompat : IsCompatible Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)) atTop (nhds (haarMeasure Q a)) := by
  simp_rw [logMass_eq, haarMeasure_eq]
  exact Erdos25Main.single_center_log_density Q a hQ hcompat

/-- Main theorem (single center, survivor set): logarithmic density of `Bᶜ` equals `1 - μ(U)`. -/
theorem single_center_survivor_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hcompat : IsCompatible Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)ᶜ) atTop
      (nhds (1 - haarMeasure Q a)) := by
  simp_rw [logMass_eq, haarMeasure_eq]
  exact Erdos25Main.single_center_survivor_log_density Q a hQ hcompat

/-- Main theorem (single center): lower natural density of `B` equals `μ(U)`. -/
theorem single_center_lower_nat_density (Q : Set ℕ) (a : ℕ → ℤ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hcompat : IsCompatible Q a) :
    liminf (fun X => natMass X (delayedHit Q a)) atTop = haarMeasure Q a := by
  simp_rw [natMass_eq, haarMeasure_eq]
  exact Erdos25Main.single_center_lower_nat_density Q a hQ hcompat

end Erdos25_4g4rzh
