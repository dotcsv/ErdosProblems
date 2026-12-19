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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Erdos25Kdyj4.Main

/-!
# Verified Solution for Erdős Problem #25 (`25/9kdyj4`)

Exports the exact public interface of `Challenge.lean` (identical `public import`s,
definitions, and theorem signatures in `namespace Erdos25_9kdyj4`) and discharges
all 19 theorems unconditionally via the private import `Erdos25Kdyj4.Main`, using
no unfinished proofs and only the three standard Lean declarations
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open scoped BigOperators Classical
open Filter Topology

namespace Erdos25_9kdyj4

/-- Delayed congruence set `B = {n ≥ 1 : ∃ q ∈ Q, q ≤ n ∧ n ≡ a q (mod q)}`. -/
def delayedHit (Q : Set ℕ) (a : ℕ → ℤ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)]}

/-- Strict delayed congruence set `{n ≥ 1 : ∃ q ∈ Q, q < n ∧ n ≡ a q (mod q)}`. -/
def strictDelayedHit (Q : Set ℕ) (a : ℕ → ℤ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∃ q ∈ Q, q < n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)]}

/-- Full (undelayed) congruence union `{n : ∃ q ∈ Q₀, n ≡ a q (mod q)}`. -/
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

/-- Normalized logarithmic mass `ν_X(E) = (1 / log X) * ∑_{1 ≤ n ≤ X, n ∈ E} 1 / n`. -/
noncomputable def logMass (X : ℕ) (E : Set ℕ) : ℝ :=
  (Real.log (X : ℝ))⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ∈ E), (n : ℝ)⁻¹

/-- Natural counting ratio `d_X(E) = #{1 ≤ n ≤ X : n ∈ E} / X`. -/
noncomputable def natMass (X : ℕ) (E : Set ℕ) : ℝ :=
  (((Finset.Icc 1 X).filter (fun n => n ∈ E)).card : ℝ) / (X : ℝ)

/-- Periodicity of a subset of `ℕ` modulo `M`. -/
def IsPeriodic (M : ℕ) (E : Set ℕ) : Prop :=
  ∀ x y : ℕ, x % M = y % M → (x ∈ E ↔ y ∈ E)

/-- A word of exact prime powers `(p, e)` (`p` prime, `e ≥ 1`) in strictly decreasing prime order. -/
def IsDecPPWord (h : List (ℕ × ℕ)) : Prop :=
  (∀ pe ∈ h, Nat.Prime pe.1 ∧ 1 ≤ pe.2) ∧ h.Pairwise (fun x y => y.1 < x.1)

/-- A word of primes in strictly decreasing order. -/
def IsDecPrimeWord (h : List ℕ) : Prop :=
  (∀ p ∈ h, Nat.Prime p) ∧ h.Pairwise (fun x y => y < x)

/-- Exact prime-power factorization of `q` in strictly decreasing prime order. -/
noncomputable def ppWord (q : ℕ) : List (ℕ × ℕ) :=
  (q.primeFactors.sort (fun x y => y ≤ x)).map (fun p => (p, q.factorization p))

/-- Canonical residue in `{0, ..., p^e - 1}` emitted by rule `ρ` at `(h, p^e)`. -/
def emittedDigit (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (h : List (ℕ × ℕ)) (p e : ℕ) : ℕ :=
  (ρ h p e % ((p ^ e : ℕ) : ℤ)).toNat

/-- Set of possible residues modulo `p^e` emitted by `ρ` over all valid histories strictly above `p`. -/
noncomputable def palette (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (p e : ℕ) : Finset ℕ :=
  (Finset.range (p ^ e)).filter (fun r =>
    ∃ h : List (ℕ × ℕ), IsDecPPWord h ∧ (∀ pe ∈ h, p < pe.1) ∧
      ρ h p e ≡ (r : ℤ) [ZMOD ((p ^ e : ℕ) : ℤ)])

/-- Palette cardinality `r_{p,e}` at prime power `p^e`. -/
noncomputable def paletteCard (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (p e : ℕ) : ℕ :=
  (palette ρ p e).card

/-- Rule `ρ` realizes the prescribed residues `(a q)_{q ∈ Q}` when reading prime powers downward. -/
def Realizes (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (Q : Set ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ q ∈ Q, ∀ (j : ℕ) (hj : j < (ppWord q).length),
    let pe := (ppWord q)[j]
    a q ≡ ρ ((ppWord q).take j) pe.1 pe.2 [ZMOD ((pe.1 ^ pe.2 : ℕ) : ℤ)]

/-- First half of condition `(1)`: `sup_{v ≥ 2} ∑_{v < p ≤ v^2} r_p / p ≤ A`. -/
def HasBoundedPrimePalette (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) : Prop :=
  ∀ v : ℝ, 2 ≤ v →
    ∑ p ∈ (Finset.Ioc ⌊v⌋₊ ⌊v ^ 2⌋₊).filter Nat.Prime,
      (paletteCard ρ p 1 : ℝ) / (p : ℝ) ≤ A

/-- Second half of condition `(1)`: `∑_p ∑_{e ≥ 2} r_{p,e} / p^e < ∞`. -/
def HasSummablePowerPalette (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) : Prop :=
  Summable (fun pe : ℕ × ℕ =>
    if Nat.Prime pe.1 ∧ 2 ≤ pe.2 then
      (paletteCard ρ pe.1 pe.2 : ℝ) / ((pe.1 ^ pe.2 : ℕ) : ℝ)
    else 0)

/-- Continuation of prime-only history `h` through cutoff `z`. -/
noncomputable def continuation (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (z : ℕ) (h : List ℕ) :
    List ℕ → List ℕ :=
  fun u =>
    if IsDecPrimeWord u ∧ ∀ p ∈ u, p ≤ z then
      (List.range u.length).map (fun j =>
        let p := u.getD j 0
        emittedDigit ρ ((h ++ u.take j).map (fun q => (q, 1))) p 1)
    else []

/-- Bounded-continuation hypothesis on prime-only words with suffix length `k` and bound `C`. -/
def HasBoundedContinuations (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (k C : ℕ) : Prop :=
  ∀ (z : ℕ) (G : List ℕ),
    IsDecPrimeWord G → G.length = k → (∀ p ∈ G, z < p) →
    ∃ F : Finset (List ℕ → List ℕ), F.card ≤ C ∧
      ∀ h' : List ℕ, IsDecPrimeWord h' → (∀ p ∈ h', z < p ∧ ∀ q ∈ G, q < p) →
        continuation ρ z (h' ++ G) ∈ F

/-- A modulus `q` is reduced relative to `(Y, F)` if `q ≥ 1`, its `≤ Y` part divides `F`,
and its `> Y` part is squarefree. -/
def IsReducedModulus (Y F q : ℕ) : Prop :=
  1 ≤ q ∧
    (∀ p ∈ q.primeFactors, p ≤ Y → p ^ q.factorization p ∣ F) ∧
    (∀ p ∈ q.primeFactors, Y < p → q.factorization p = 1)

private lemma periodicDensityOf_eq (M : ℕ) (E : Set ℕ) :
    periodicDensityOf M E = Erdos25Kdyj4.periodicDensityOf M E := by
  unfold periodicDensityOf Erdos25Kdyj4.periodicDensityOf; convert rfl

private lemma truncQ_eq (Q : Set ℕ) (N : ℕ) :
    truncQ Q N = Erdos25Kdyj4.truncQ Q N := by
  unfold truncQ Erdos25Kdyj4.truncQ; ext q; simp

private lemma prefixHaar_eq (Q : Finset ℕ) (a : ℕ → ℤ) :
    prefixHaar Q a = Erdos25Kdyj4.prefixHaar Q a :=
  periodicDensityOf_eq _ _

private lemma tailHaar_eq (Q Q₀ : Finset ℕ) (a : ℕ → ℤ) :
    tailHaar Q Q₀ a = Erdos25Kdyj4.tailHaar Q Q₀ a :=
  periodicDensityOf_eq _ _

private lemma haarMeasure_eq (Q : Set ℕ) (a : ℕ → ℤ) :
    haarMeasure Q a = Erdos25Kdyj4.haarMeasure Q a := rfl

private lemma logMass_eq (X : ℕ) (E : Set ℕ) :
    logMass X E = Erdos25Kdyj4.logMass X E := by
  unfold logMass Erdos25Kdyj4.logMass; convert rfl

private lemma natMass_eq (X : ℕ) (E : Set ℕ) :
    natMass X E = Erdos25Kdyj4.natMass X E := by
  unfold natMass Erdos25Kdyj4.natMass; convert rfl

private lemma palette_eq (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (p e : ℕ) :
    palette ρ p e = Erdos25Kdyj4.palette ρ p e := by
  ext r; simp [palette, Erdos25Kdyj4.palette, IsDecPPWord, Erdos25Kdyj4.IsDecPPWord]

private lemma paletteCard_eq (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (p e : ℕ) :
    paletteCard ρ p e = Erdos25Kdyj4.paletteCard ρ p e :=
  congrArg Finset.card (palette_eq ρ p e)

private lemma realizes_eq (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (Q : Set ℕ) (a : ℕ → ℤ) :
    Realizes ρ Q a = Erdos25Kdyj4.Realizes ρ Q a := by
  rfl

private lemma hasBoundedPrimePalette_eq (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) :
    HasBoundedPrimePalette ρ A = Erdos25Kdyj4.HasBoundedPrimePalette ρ A := by
  unfold HasBoundedPrimePalette Erdos25Kdyj4.HasBoundedPrimePalette
  simp_rw [paletteCard_eq]

private lemma hasSummablePowerPalette_eq (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) :
    HasSummablePowerPalette ρ = Erdos25Kdyj4.HasSummablePowerPalette ρ := by
  unfold HasSummablePowerPalette Erdos25Kdyj4.HasSummablePowerPalette
  simp_rw [paletteCard_eq]

private lemma continuation_eq (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (z : ℕ) (h : List ℕ) :
    continuation ρ z h = Erdos25Kdyj4.continuation ρ z h := by
  funext u
  unfold continuation Erdos25Kdyj4.continuation
  simp only [IsDecPrimeWord, Erdos25Kdyj4.IsDecPrimeWord, emittedDigit, Erdos25Kdyj4.emittedDigit]
  split_ifs <;> rfl

private lemma hasBoundedContinuations_eq (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (k C : ℕ) :
    HasBoundedContinuations ρ k C = Erdos25Kdyj4.HasBoundedContinuations ρ k C := by
  unfold HasBoundedContinuations Erdos25Kdyj4.HasBoundedContinuations
  simp_rw [continuation_eq]
  rfl

/-- Periodic density is invariant under multiplying a valid period by `d ≥ 1`. -/
theorem periodicDensityOf_mul_eq {M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) {E : Set ℕ}
    (hE : IsPeriodic M E) :
    periodicDensityOf (d * M) E = periodicDensityOf M E := by
  simp_rw [periodicDensityOf_eq]
  exact Erdos25Kdyj4.periodicDensityOf_mul_eq hM hd hE

/-- The finite-prefix periodic densities `prefixHaar (truncQ Q N) a` converge to `haarMeasure Q a`. -/
theorem tendsto_prefixHaar (Q : Set ℕ) (a : ℕ → ℤ) :
    Tendsto (fun N => prefixHaar (truncQ Q N) a) atTop (nhds (haarMeasure Q a)) := by
  rw [haarMeasure_eq]
  simp_rw [prefixHaar_eq, truncQ_eq]
  exact Erdos25Kdyj4.tendsto_prefixHaar Q a

/-- Every `M`-periodic set (`M ≥ 1`) has natural density equal to its periodic density modulo `M`. -/
theorem tendsto_natMass_periodic {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) :
    Tendsto (fun X => natMass X E) atTop (nhds (periodicDensityOf M E)) := by
  simp_rw [natMass_eq, periodicDensityOf_eq]
  exact Erdos25Kdyj4.tendsto_natMass_periodic hM hE

/-- Existence of natural density `L ≥ 0` implies existence of logarithmic density `L`. -/
theorem tendsto_logMass_of_tendsto_natMass {E : Set ℕ} {L : ℝ} (hL0 : 0 ≤ L)
    (ht : Tendsto (fun X => natMass X E) atTop (nhds L)) :
    Tendsto (fun X => logMass X E) atTop (nhds L) := by
  simp_rw [logMass_eq]
  simp_rw [natMass_eq] at ht
  exact Erdos25Kdyj4.tendsto_logMass_of_tendsto_natMass hL0 ht

/-- Every `M`-periodic set (`M ≥ 1`) has logarithmic density equal to its periodic density modulo `M`. -/
theorem tendsto_logMass_periodic {M : ℕ} (hM : 1 ≤ M) {E : Set ℕ} (hE : IsPeriodic M E) :
    Tendsto (fun X => logMass X E) atTop (nhds (periodicDensityOf M E)) := by
  simp_rw [logMass_eq, periodicDensityOf_eq]
  exact Erdos25Kdyj4.tendsto_logMass_periodic hM hE

/-- Normalized harmonic mass of all positive integers converges to `1`. -/
theorem tendsto_logMass_univ :
    Tendsto (fun X => logMass X Set.univ) atTop (nhds 1) := by
  simp_rw [logMass_eq]
  exact Erdos25Kdyj4.tendsto_logMass_univ

/-- The lower natural density cannot exceed the logarithmic density (when the latter exists). -/
theorem liminf_natMass_le_of_tendsto_logMass {E : Set ℕ} {L : ℝ} (hL0 : 0 ≤ L)
    (ht : Tendsto (fun X => logMass X E) atTop (nhds L)) :
    liminf (fun X => natMass X E) atTop ≤ L := by
  simp_rw [natMass_eq]
  simp_rw [logMass_eq] at ht
  exact Erdos25Kdyj4.liminf_natMass_le_of_tendsto_logMass hL0 ht

/-- Uniform reduced tail estimate driving Sections 1 and 4–6 of `25/9kdyj4`: given `(A, k, C)`
and `ε > 0`, there is `τ₀ > 0` (independent of `Y, F, X, Q, a, ρ`) such that for every `Y ≥ 2`
and `Y`-smooth `F ≥ 1`, all sufficiently large `X` satisfy
`logMass X (delayedHit Q a \ fullCong (Q.filter (· ≤ Y)) a) ≤ ε` whenever `(Q, a)` is
`Y, F`-reduced, supported in `[1, X]`, realized by `ρ`, and has `tailHaar ≤ τ₀`. -/
theorem uniform_reduced_tail_bound (A : ℝ) (k C : ℕ) (hA : 0 ≤ A) (hC : 1 ≤ C) :
    ∀ ε > 0, ∃ τ₀ > 0, ∀ (Y F : ℕ), 2 ≤ Y → 1 ≤ F → (∀ p ∈ F.primeFactors, p ≤ Y) →
      ∃ X₀ : ℕ, ∀ (X : ℕ) (Q : Finset ℕ) (a : ℕ → ℤ) (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ),
        X₀ ≤ X →
        HasBoundedPrimePalette ρ A →
        HasBoundedContinuations ρ k C →
        (∀ q ∈ Q, q ≤ X ∧ IsReducedModulus Y F q) →
        Realizes ρ (Q : Set ℕ) a →
        tailHaar Q (Q.filter (fun q => q ≤ Y)) a ≤ τ₀ →
        logMass X (delayedHit (Q : Set ℕ) a \ fullCong (Q.filter (fun q => q ≤ Y)) a) ≤ ε := by
  simp_rw [logMass_eq, tailHaar_eq, hasBoundedPrimePalette_eq, hasBoundedContinuations_eq,
    realizes_eq]
  exact Erdos25Kdyj4.uniform_reduced_tail_bound A k C hA hC

/-- Main theorem (truncation-varying remark): logarithmic density of `delayedHit Q a` equals
`haarMeasure Q a` when each truncation `Q ∩ [1, X]` is realized by a rule `ρ X` with uniform
`A, k, C` (`C ≥ 1`) and a common summable majorant `M` at `e ≥ 2`. -/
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
  simp_rw [logMass_eq, haarMeasure_eq]
  simp_rw [hasBoundedPrimePalette_eq] at hpal
  simp_rw [hasBoundedContinuations_eq] at hcont
  simp_rw [paletteCard_eq] at hM_le
  simp_rw [realizes_eq, truncQ_eq] at hreal
  exact Erdos25Kdyj4.varying_rule_log_density Q a ρ A k C M hQ hC hpal hcont hM_sum hM_le hreal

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
  simp_rw [logMass_eq, haarMeasure_eq]
  simp_rw [hasBoundedPrimePalette_eq] at hpal
  simp_rw [hasBoundedContinuations_eq] at hcont
  simp_rw [paletteCard_eq] at hM_le
  simp_rw [realizes_eq, truncQ_eq] at hreal
  exact Erdos25Kdyj4.varying_rule_survivor_log_density Q a ρ A k C M hQ hC hpal hcont hM_sum
    hM_le hreal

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
    liminf (fun X => natMass X (delayedHit Q a)) atTop = haarMeasure Q a := by
  simp_rw [natMass_eq, haarMeasure_eq]
  simp_rw [hasBoundedPrimePalette_eq] at hpal
  simp_rw [hasBoundedContinuations_eq] at hcont
  simp_rw [paletteCard_eq] at hM_le
  simp_rw [realizes_eq, truncQ_eq] at hreal
  exact Erdos25Kdyj4.varying_rule_lower_nat_density Q a ρ A k C M hQ hC hpal hcont hM_sum
    hM_le hreal

/-- Main theorem of `25/9kdyj4`: logarithmic density of `delayedHit Q a` equals `haarMeasure Q a`. -/
theorem main_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hC : 1 ≤ C)
    (hpal : HasBoundedPrimePalette ρ A)
    (hpow : HasSummablePowerPalette ρ)
    (hcont : HasBoundedContinuations ρ k C)
    (hreal : Realizes ρ Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)) atTop (nhds (haarMeasure Q a)) := by
  simp_rw [logMass_eq, haarMeasure_eq]
  rw [hasBoundedPrimePalette_eq] at hpal
  rw [hasSummablePowerPalette_eq] at hpow
  rw [hasBoundedContinuations_eq] at hcont
  rw [realizes_eq] at hreal
  exact Erdos25Kdyj4.main_log_density Q a ρ A k C hQ hC hpal hpow hcont hreal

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
  simp_rw [logMass_eq, haarMeasure_eq]
  rw [hasBoundedPrimePalette_eq] at hpal
  rw [hasSummablePowerPalette_eq] at hpow
  rw [hasBoundedContinuations_eq] at hcont
  rw [realizes_eq] at hreal
  exact Erdos25Kdyj4.main_survivor_log_density Q a ρ A k C hQ hC hpal hpow hcont hreal

/-- Main theorem of `25/9kdyj4`: lower natural density of `delayedHit Q a` equals
`haarMeasure Q a`. -/
theorem main_lower_nat_density (Q : Set ℕ) (a : ℕ → ℤ)
    (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hC : 1 ≤ C)
    (hpal : HasBoundedPrimePalette ρ A)
    (hpow : HasSummablePowerPalette ρ)
    (hcont : HasBoundedContinuations ρ k C)
    (hreal : Realizes ρ Q a) :
    liminf (fun X => natMass X (delayedHit Q a)) atTop = haarMeasure Q a := by
  simp_rw [natMass_eq, haarMeasure_eq]
  rw [hasBoundedPrimePalette_eq] at hpal
  rw [hasSummablePowerPalette_eq] at hpow
  rw [hasBoundedContinuations_eq] at hcont
  rw [realizes_eq] at hreal
  exact Erdos25Kdyj4.main_lower_nat_density Q a ρ A k C hQ hC hpal hpow hcont hreal

/-- Strict-delay (`q < n`) counterpart of `main_log_density`. -/
theorem strictDelayed_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hC : 1 ≤ C)
    (hpal : HasBoundedPrimePalette ρ A)
    (hpow : HasSummablePowerPalette ρ)
    (hcont : HasBoundedContinuations ρ k C)
    (hreal : Realizes ρ Q a) :
    Tendsto (fun X => logMass X (strictDelayedHit Q a)) atTop (nhds (haarMeasure Q a)) := by
  simp_rw [logMass_eq, haarMeasure_eq]
  rw [hasBoundedPrimePalette_eq] at hpal
  rw [hasSummablePowerPalette_eq] at hpow
  rw [hasBoundedContinuations_eq] at hcont
  rw [realizes_eq] at hreal
  exact Erdos25Kdyj4.strictDelayed_log_density Q a ρ A k C hQ hC hpal hpow hcont hreal

/-- Strict-delay (`q < n`) counterpart of `main_survivor_log_density`. -/
theorem strictDelayed_survivor_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hC : 1 ≤ C)
    (hpal : HasBoundedPrimePalette ρ A)
    (hpow : HasSummablePowerPalette ρ)
    (hcont : HasBoundedContinuations ρ k C)
    (hreal : Realizes ρ Q a) :
    Tendsto (fun X => logMass X (strictDelayedHit Q a)ᶜ) atTop (nhds (1 - haarMeasure Q a)) := by
  simp_rw [logMass_eq, haarMeasure_eq]
  rw [hasBoundedPrimePalette_eq] at hpal
  rw [hasSummablePowerPalette_eq] at hpow
  rw [hasBoundedContinuations_eq] at hcont
  rw [realizes_eq] at hreal
  exact Erdos25Kdyj4.strictDelayed_survivor_log_density Q a ρ A k C hQ hC hpal hpow hcont hreal

/-- Strict-delay (`q < n`) counterpart of `main_lower_nat_density`. -/
theorem strictDelayed_lower_nat_density (Q : Set ℕ) (a : ℕ → ℤ)
    (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hC : 1 ≤ C)
    (hpal : HasBoundedPrimePalette ρ A)
    (hpow : HasSummablePowerPalette ρ)
    (hcont : HasBoundedContinuations ρ k C)
    (hreal : Realizes ρ Q a) :
    liminf (fun X => natMass X (strictDelayedHit Q a)) atTop = haarMeasure Q a := by
  simp_rw [natMass_eq, haarMeasure_eq]
  rw [hasBoundedPrimePalette_eq] at hpal
  rw [hasSummablePowerPalette_eq] at hpow
  rw [hasBoundedContinuations_eq] at hcont
  rw [realizes_eq] at hreal
  exact Erdos25Kdyj4.strictDelayed_lower_nat_density Q a ρ A k C hQ hC hpal hpow hcont hreal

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
  rw [hasBoundedContinuations_eq]
  exact Erdos25Kdyj4.finite_control_hasBoundedContinuations s₀ k step out

/-- If a rule has uniformly bounded palettes (`r_{p,e} ≤ K` for all prime powers `p^e`),
then it automatically satisfies both halves of condition `(1)`. -/
theorem uniform_palette_bound_implies_cond1 (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (K : ℕ)
    (hK : ∀ p e, Nat.Prime p → 1 ≤ e → paletteCard ρ p e ≤ K) :
    (∃ A : ℝ, 0 ≤ A ∧ HasBoundedPrimePalette ρ A) ∧ HasSummablePowerPalette ρ := by
  simp_rw [hasBoundedPrimePalette_eq, hasSummablePowerPalette_eq]
  simp_rw [paletteCard_eq] at hK
  exact Erdos25Kdyj4.uniform_palette_bound_implies_cond1 ρ K hK

end Erdos25_9kdyj4
