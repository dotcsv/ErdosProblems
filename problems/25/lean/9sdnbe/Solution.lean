/-
Copyright 2026 Formalization of Erdős Problem 25 Submission 9sdnbe.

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
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

import Erdos25Sdnbe.Main

/-!
# Verified Solution for Erdős Problem #25 (`25/9sdnbe`)

Exports the exact public interface of `Challenge.lean` (identical `public import`s,
definitions, and theorem signatures in `namespace Erdos25_9sdnbe`) and discharges
all 24 theorems unconditionally via the private import `Erdos25Sdnbe.Main`, using
zero `sorry`, zero `admit`, and only the three standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open scoped BigOperators Classical
open Filter Topology

namespace Erdos25_9sdnbe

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
def unionDelayedHit {m : ℕ} (Qs : Fin m → Set ℕ) (as : Fin m → ℕ → ℤ) : Set ℕ :=
  {n : ℕ | ∃ i : Fin m, n ∈ delayedHit (Qs i) (as i)}

/-- Finite union of full congruence unions for finite modulus families. -/
def unionFullCong {m : ℕ} (Qs : Fin m → Finset ℕ) (as : Fin m → ℕ → ℤ) : Set ℕ :=
  {n : ℕ | ∃ i : Fin m, n ∈ fullCong (Qs i) (as i)}

/-- Periodic density of a finite union of finite congruence unions. -/
noncomputable def unionPrefixHaar {m : ℕ} (Qs : Fin m → Finset ℕ) (as : Fin m → ℕ → ℤ) : ℝ :=
  periodicDensityOf (((Finset.univ : Finset (Fin m)).biUnion Qs).lcm id) (unionFullCong Qs as)

/-- Profinite Haar probability of a finite union of congruence systems. -/
noncomputable def unionHaarMeasure {m : ℕ} (Qs : Fin m → Set ℕ) (as : Fin m → ℕ → ℤ) : ℝ :=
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

private def toInternal (h : ProfiniteInt) : Erdos25SdnbeDensity.ProfiniteInt :=
  ⟨h.rep, h.compat⟩

private def ofInternal (h : Erdos25SdnbeDensity.ProfiniteInt) : ProfiniteInt :=
  ⟨h.rep, h.compat⟩

private lemma exceptionalPrimes_eq (h : ProfiniteInt) (q : ℕ) (a : ℤ) :
    exceptionalPrimes h q a = Erdos25SdnbeDensity.exceptionalPrimes (toInternal h) q a := by
  unfold exceptionalPrimes Erdos25SdnbeDensity.exceptionalPrimes toInternal
  ext p; simp

private lemma hasAtMostK_iff (Q : Set ℕ) (a : ℕ → ℤ) (h : ProfiniteInt) (k : ℕ) :
    HasAtMostKExceptions Q a h k ↔ Erdos25SdnbeDensity.HasAtMostKExceptions Q a (toInternal h) k := by
  unfold HasAtMostKExceptions Erdos25SdnbeDensity.HasAtMostKExceptions
  simp_rw [exceptionalPrimes_eq]

private lemma periodicDensityOf_eq (M : ℕ) (E : Set ℕ) :
    periodicDensityOf M E = Erdos25SdnbeDensity.periodicDensityOf M E := by
  unfold periodicDensityOf Erdos25SdnbeDensity.periodicDensityOf
  convert rfl

private lemma truncQ_eq (Q : Set ℕ) (N : ℕ) :
    truncQ Q N = Erdos25SdnbeDensity.truncQ Q N := by
  unfold truncQ Erdos25SdnbeDensity.truncQ
  ext q; simp

private lemma prefixHaar_eq (Q : Finset ℕ) (a : ℕ → ℤ) :
    prefixHaar Q a = Erdos25SdnbeDensity.prefixHaar Q a :=
  periodicDensityOf_eq _ _

private lemma tailHaar_eq (Q Q₀ : Finset ℕ) (a : ℕ → ℤ) :
    tailHaar Q Q₀ a = Erdos25SdnbeDensity.tailHaar Q Q₀ a :=
  periodicDensityOf_eq _ _

private lemma haarMeasure_eq (Q : Set ℕ) (a : ℕ → ℤ) :
    haarMeasure Q a = Erdos25SdnbeDensity.haarMeasure Q a := by
  unfold haarMeasure Erdos25SdnbeDensity.haarMeasure
  simp_rw [prefixHaar_eq, truncQ_eq]

private lemma unionPrefixHaar_eq {m : ℕ} (Qs : Fin m → Finset ℕ) (as : Fin m → ℕ → ℤ) :
    unionPrefixHaar Qs as = Erdos25SdnbeDensity.unionPrefixHaar Qs as :=
  periodicDensityOf_eq _ _

private lemma unionHaarMeasure_eq {m : ℕ} (Qs : Fin m → Set ℕ) (as : Fin m → ℕ → ℤ) :
    unionHaarMeasure Qs as = Erdos25SdnbeDensity.unionHaarMeasure Qs as := by
  unfold unionHaarMeasure Erdos25SdnbeDensity.unionHaarMeasure
  simp_rw [unionPrefixHaar_eq, truncQ_eq]

private lemma logMass_eq (X : ℕ) (E : Set ℕ) :
    logMass X E = Erdos25SdnbeDensity.logMass X E := by
  unfold logMass Erdos25SdnbeDensity.logMass
  convert rfl

private lemma natMass_eq (X : ℕ) (E : Set ℕ) :
    natMass X E = Erdos25SdnbeDensity.natMass X E := by
  unfold natMass Erdos25SdnbeDensity.natMass
  convert rfl

/-- Periodic density is invariant under multiplying a valid period by `d ≥ 1`. -/
theorem periodicDensityOf_mul_eq {M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) {E : Set ℕ}
    (hE : IsPeriodic M E) :
    periodicDensityOf (d * M) E = periodicDensityOf M E := by
  simp_rw [periodicDensityOf_eq]
  exact Erdos25SdnbeDensity.periodicDensityOf_mul_eq hM hd hE

/-- The finite-prefix periodic densities of a finite union converge to `unionHaarMeasure`. -/
theorem tendsto_unionPrefixHaar (m : ℕ) (Qs : Fin m → Set ℕ) (as : Fin m → ℕ → ℤ) :
    Tendsto (fun N => unionPrefixHaar (fun i => truncQ (Qs i) N) as) atTop
      (nhds (unionHaarMeasure Qs as)) := by
  rw [unionHaarMeasure_eq]
  simp_rw [unionPrefixHaar_eq, truncQ_eq]
  exact Erdos25SdnbeDensity.tendsto_unionPrefixHaar m Qs as

/-- The finite-prefix periodic densities of a single system converge to `haarMeasure`. -/
theorem tendsto_prefixHaar (Q : Set ℕ) (a : ℕ → ℤ) :
    Tendsto (fun N => prefixHaar (truncQ Q N) a) atTop (nhds (haarMeasure Q a)) := by
  rw [haarMeasure_eq]
  simp_rw [prefixHaar_eq, truncQ_eq]
  exact Erdos25SdnbeDensity.tendsto_prefixHaar Q a

/-- Every `M`-periodic set has natural density equal to its periodic density modulo `M`. -/
theorem tendsto_natMass_periodic {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) :
    Tendsto (fun X => natMass X E) atTop (nhds (periodicDensityOf M E)) := by
  simp_rw [natMass_eq, periodicDensityOf_eq]
  exact Erdos25SdnbeDensity.tendsto_natMass_periodic hM hE

/-- Existence of natural density `L ≥ 0` implies existence of logarithmic density `L`. -/
theorem tendsto_logMass_of_tendsto_natMass {E : Set ℕ} {L : ℝ} (hL0 : 0 ≤ L)
    (ht : Tendsto (fun X => natMass X E) atTop (nhds L)) :
    Tendsto (fun X => logMass X E) atTop (nhds L) := by
  simp_rw [logMass_eq]
  simp_rw [natMass_eq] at ht
  exact Erdos25SdnbeDensity.tendsto_logMass_of_tendsto_natMass hL0 ht

/-- Every `M`-periodic set has logarithmic density equal to its periodic density modulo `M`. -/
theorem tendsto_logMass_periodic {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) :
    Tendsto (fun X => logMass X E) atTop (nhds (periodicDensityOf M E)) := by
  simp_rw [logMass_eq, periodicDensityOf_eq]
  exact Erdos25SdnbeDensity.tendsto_logMass_periodic hM hE

/-- Normalized harmonic mass of all positive integers converges to `1`. -/
theorem tendsto_logMass_univ :
    Tendsto (fun X => logMass X Set.univ) atTop (nhds 1) := by
  simp_rw [logMass_eq]
  exact Erdos25SdnbeDensity.tendsto_logMass_univ

/-- The lower natural density cannot exceed the logarithmic density (when the latter exists). -/
theorem liminf_natMass_le_of_tendsto_logMass {E : Set ℕ} {L : ℝ} (hL0 : 0 ≤ L)
    (ht : Tendsto (fun X => logMass X E) atTop (nhds L)) :
    liminf (fun X => natMass X E) atTop ≤ L := by
  simp_rw [natMass_eq]
  simp_rw [logMass_eq] at ht
  exact Erdos25SdnbeDensity.liminf_natMass_le_of_tendsto_logMass hL0 ht

/-- Every pairwise-compatible system admits a profinite center `h ∈ Ẑ` with zero exceptions. -/
theorem compatible_exists_profiniteCenter {Q : Set ℕ} {a : ℕ → ℤ}
    (hcompat : IsCompatible Q a) :
    ∃ h : ProfiniteInt, HasAtMostKExceptions Q a h 0 := by
  obtain ⟨h, hh⟩ := Erdos25SdnbeDensity.compatible_exists_profiniteCenter hcompat
  exact ⟨ofInternal h, (hasAtMostK_iff Q a (ofInternal h) 0).mpr hh⟩

/-- Conversely, `HasAtMostKExceptions Q a h 0` implies pairwise CRT compatibility. -/
theorem isCompatible_of_zero_exceptions {Q : Set ℕ} {a : ℕ → ℤ} {h : ProfiniteInt}
    (hQ : ∀ q ∈ Q, 1 ≤ q) (h0 : HasAtMostKExceptions Q a h 0) :
    IsCompatible Q a := by
  exact Erdos25SdnbeDensity.isCompatible_of_zero_exceptions hQ ((hasAtMostK_iff Q a h 0).mp h0)

/-- When `tailHaar Q Q₀ a = 0` (`Q₀ ⊆ Q`), the delayed tail mass vanishes unconditionally. -/
theorem tail_logMass_zero {X : ℕ} {Q Q₀ : Finset ℕ} {a : ℕ → ℤ}
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hsub : Q₀ ⊆ Q) (hzero : tailHaar Q Q₀ a = 0) :
    logMass X (delayedHit (Q : Set ℕ) a \ fullCong Q₀ a) = 0 := by
  rw [logMass_eq]
  rw [tailHaar_eq] at hzero
  exact Erdos25SdnbeDensity.tail_logMass_zero hQ hsub hzero

/-- Vanishing-tail estimate: `logMass X (delayedHit (truncQ Q X) a \ fullCong (truncQ Q Y) a)`
vanishes as `Y → ∞` followed by `X → ∞` when every `q ∈ Q` has at most `k` exceptional primes. -/
theorem single_system_vanishing_tail {Q : Set ℕ} {a : ℕ → ℤ} {h : ProfiniteInt} {k : ℕ}
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hExc : HasAtMostKExceptions Q a h k) :
    ∀ δ : ℝ, 0 < δ → ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      logMass X (delayedHit ((truncQ Q X : Finset ℕ) : Set ℕ) a \ fullCong (truncQ Q Y) a) ≤ δ := by
  simp_rw [logMass_eq, truncQ_eq]
  exact Erdos25SdnbeMain.single_system_vanishing_tail hQ ((hasAtMostK_iff Q a h k).mp hExc)

/-- Main theorem (finite union, distinct centers and exception bounds):
the logarithmic density of `⋃_i B_i` equals `μ(⋃_i U_i)`. -/
theorem finite_union_log_density (m : ℕ) (Qs : Fin m → Set ℕ) (as : Fin m → ℕ → ℤ)
    (hs : Fin m → ProfiniteInt) (ks : Fin m → ℕ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q)
    (hExc : ∀ i, HasAtMostKExceptions (Qs i) (as i) (hs i) (ks i)) :
    Tendsto (fun X => logMass X (unionDelayedHit Qs as)) atTop
      (nhds (unionHaarMeasure Qs as)) := by
  simp_rw [logMass_eq, unionHaarMeasure_eq]
  exact Erdos25SdnbeMain.finite_union_log_density Qs as (fun i => toInternal (hs i)) ks hQ
    (fun i => (hasAtMostK_iff _ _ _ _).mp (hExc i))

/-- Main theorem (finite union, survivor set):
the logarithmic density of `(⋃_i B_i)ᶜ` equals `1 - μ(⋃_i U_i)`. -/
theorem finite_union_survivor_log_density (m : ℕ) (Qs : Fin m → Set ℕ) (as : Fin m → ℕ → ℤ)
    (hs : Fin m → ProfiniteInt) (ks : Fin m → ℕ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q)
    (hExc : ∀ i, HasAtMostKExceptions (Qs i) (as i) (hs i) (ks i)) :
    Tendsto (fun X => logMass X (unionDelayedHit Qs as)ᶜ) atTop
      (nhds (1 - unionHaarMeasure Qs as)) := by
  simp_rw [logMass_eq, unionHaarMeasure_eq]
  exact Erdos25SdnbeMain.finite_union_survivor_log_density Qs as (fun i => toInternal (hs i)) ks hQ
    (fun i => (hasAtMostK_iff _ _ _ _).mp (hExc i))

/-- Main theorem (finite union, lower natural density):
`liminf_{X → ∞} d_X(⋃_i B_i) = μ(⋃_i U_i)`. -/
theorem finite_union_lower_nat_density (m : ℕ) (Qs : Fin m → Set ℕ) (as : Fin m → ℕ → ℤ)
    (hs : Fin m → ProfiniteInt) (ks : Fin m → ℕ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q)
    (hExc : ∀ i, HasAtMostKExceptions (Qs i) (as i) (hs i) (ks i)) :
    liminf (fun X => natMass X (unionDelayedHit Qs as)) atTop =
      unionHaarMeasure Qs as := by
  simp_rw [natMass_eq, unionHaarMeasure_eq]
  exact Erdos25SdnbeMain.finite_union_lower_nat_density Qs as (fun i => toInternal (hs i)) ks hQ
    (fun i => (hasAtMostK_iff _ _ _ _).mp (hExc i))

/-- Main theorem (single center, at most `k` exceptions per modulus):
the logarithmic density of `B` equals `μ(U)`. -/
theorem single_center_log_density (Q : Set ℕ) (a : ℕ → ℤ) (h : ProfiniteInt) (k : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hExc : HasAtMostKExceptions Q a h k) :
    Tendsto (fun X => logMass X (delayedHit Q a)) atTop (nhds (haarMeasure Q a)) := by
  simp_rw [logMass_eq, haarMeasure_eq]
  exact Erdos25SdnbeMain.single_center_log_density Q a (toInternal h) k hQ
    ((hasAtMostK_iff Q a h k).mp hExc)

/-- Main theorem (single center, survivor set):
the logarithmic density of `Bᶜ` equals `1 - μ(U)`. -/
theorem single_center_survivor_log_density (Q : Set ℕ) (a : ℕ → ℤ) (h : ProfiniteInt) (k : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hExc : HasAtMostKExceptions Q a h k) :
    Tendsto (fun X => logMass X (delayedHit Q a)ᶜ) atTop (nhds (1 - haarMeasure Q a)) := by
  simp_rw [logMass_eq, haarMeasure_eq]
  exact Erdos25SdnbeMain.single_center_survivor_log_density Q a (toInternal h) k hQ
    ((hasAtMostK_iff Q a h k).mp hExc)

/-- Main theorem (single center, lower natural density):
`liminf_{X → ∞} d_X(B) = μ(U)`. -/
theorem single_center_lower_nat_density (Q : Set ℕ) (a : ℕ → ℤ) (h : ProfiniteInt) (k : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hExc : HasAtMostKExceptions Q a h k) :
    liminf (fun X => natMass X (delayedHit Q a)) atTop = haarMeasure Q a := by
  simp_rw [natMass_eq, haarMeasure_eq]
  exact Erdos25SdnbeMain.single_center_lower_nat_density Q a (toInternal h) k hQ
    ((hasAtMostK_iff Q a h k).mp hExc)

/-- Corollary (`k = 0`, finite union): logarithmic density of `⋃_i B_i` equals `μ(⋃_i U_i)`. -/
theorem compatible_finite_union_log_density (m : ℕ) (Qs : Fin m → Set ℕ) (as : Fin m → ℕ → ℤ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q) (hcompat : ∀ i, IsCompatible (Qs i) (as i)) :
    Tendsto (fun X => logMass X (unionDelayedHit Qs as)) atTop
      (nhds (unionHaarMeasure Qs as)) := by
  simp_rw [logMass_eq, unionHaarMeasure_eq]
  exact Erdos25SdnbeMain.compatible_finite_union_log_density m Qs as hQ hcompat

/-- Corollary (`k = 0`, finite union, survivor set):
the logarithmic density of `(⋃_i B_i)ᶜ` equals `1 - μ(⋃_i U_i)`. -/
theorem compatible_finite_union_survivor_log_density (m : ℕ) (Qs : Fin m → Set ℕ) (as : Fin m → ℕ → ℤ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q) (hcompat : ∀ i, IsCompatible (Qs i) (as i)) :
    Tendsto (fun X => logMass X (unionDelayedHit Qs as)ᶜ) atTop
      (nhds (1 - unionHaarMeasure Qs as)) := by
  simp_rw [logMass_eq, unionHaarMeasure_eq]
  exact Erdos25SdnbeMain.compatible_finite_union_survivor_log_density m Qs as hQ hcompat

/-- Corollary (`k = 0`, finite union, lower natural density):
`liminf_{X → ∞} d_X(⋃_i B_i) = μ(⋃_i U_i)`. -/
theorem compatible_finite_union_lower_nat_density (m : ℕ) (Qs : Fin m → Set ℕ) (as : Fin m → ℕ → ℤ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q) (hcompat : ∀ i, IsCompatible (Qs i) (as i)) :
    liminf (fun X => natMass X (unionDelayedHit Qs as)) atTop =
      unionHaarMeasure Qs as := by
  simp_rw [natMass_eq, unionHaarMeasure_eq]
  exact Erdos25SdnbeMain.compatible_finite_union_lower_nat_density m Qs as hQ hcompat

/-- Corollary (`k = 0`, single compatible system): logarithmic density of `B` equals `μ(U)`. -/
theorem compatible_single_center_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hcompat : IsCompatible Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)) atTop (nhds (haarMeasure Q a)) := by
  simp_rw [logMass_eq, haarMeasure_eq]
  exact Erdos25SdnbeMain.compatible_single_center_log_density Q a hQ hcompat

/-- Corollary (`k = 0`, single compatible system, survivor set):
the logarithmic density of `Bᶜ` equals `1 - μ(U)`. -/
theorem compatible_single_center_survivor_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hcompat : IsCompatible Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)ᶜ) atTop (nhds (1 - haarMeasure Q a)) := by
  simp_rw [logMass_eq, haarMeasure_eq]
  exact Erdos25SdnbeMain.compatible_single_center_survivor_log_density Q a hQ hcompat

/-- Corollary (`k = 0`, single compatible system, lower natural density):
`liminf_{X → ∞} d_X(B) = μ(U)`. -/
theorem compatible_single_center_lower_nat_density (Q : Set ℕ) (a : ℕ → ℤ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hcompat : IsCompatible Q a) :
    liminf (fun X => natMass X (delayedHit Q a)) atTop = haarMeasure Q a := by
  simp_rw [natMass_eq, haarMeasure_eq]
  exact Erdos25SdnbeMain.compatible_single_center_lower_nat_density Q a hQ hcompat

end Erdos25_9sdnbe
