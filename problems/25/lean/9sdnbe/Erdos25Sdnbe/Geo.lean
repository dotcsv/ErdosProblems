/-
Copyright 2026 Formalization of Erdős Problem 25 (Geometric Valuation Law & CRT).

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
public import Erdos25Sdnbe.Smooth
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Independent Geometric Valuations, Periodic Density, and CRT (`25/4g4rzh`)

Defines the `ℝ≥0∞`-valued independent geometric valuation weight on `S`-smooth natural numbers:
`geoWeight S m = ∏_{p ∈ S} (1 - p⁻¹) * (p⁻¹)^{v_p(m)}` (for `IsSmooth S m`, else `0`).
Working in `ℝ≥0∞` eliminates all summability boilerplate. Proves:
1. Insertion factorization, total mass `1`, disjoint-union factorization, and product expectations.
2. Exact Euler-product identity `geoWeight S m = ENNReal.ofReal (m⁻¹ * ∏_{p ∈ S} (1 - p⁻¹))`
   and explicit Mertens comparisons for `eulerProd ⌊y⌋₊`.
3. `restrictSmooth` (restricting an `ℕ` to its `S`-smooth part) and pushforward marginalization.
4. Compatibility → CRT nonpositive integer representative `b = -c` (`1 ≤ c`), and exact equality
   between periodic density of `U \ U₀` and `geoWeight (primesLE X)` mass.
5. `ennreal_tsum_prod_indep` for finite-product `ENNReal` sums over `Fin m → Ω` and Bernoulli
   Chernoff exponential Markov inequality.
-/

@[expose] public section

open scoped ENNReal NNReal
open Finset Erdos25Arith Erdos25Smooth

namespace Erdos25Geo

/-! ### 1. Restricting a positive integer to a prime set `S` -/

/-- The `S`-smooth part of `m`: product of `p^{v_p(m)}` over `p ∈ S`. -/
def restrictSmooth (S : Finset ℕ) (m : ℕ) : ℕ :=
  ∏ p ∈ S, p ^ m.factorization p

lemma restrictSmooth_pos {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (m : ℕ) :
    0 < restrictSmooth S m :=
  Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _

lemma factorization_restrictSmooth {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (m p : ℕ) :
    (restrictSmooth S m).factorization p = if p ∈ S then m.factorization p else 0 :=
  factorization_prod_primes S hS (fun q => m.factorization q) p

lemma restrictSmooth_isSmooth {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (m : ℕ) :
    IsSmooth S (restrictSmooth S m) := by
  refine ⟨restrictSmooth_pos hS m, fun p hp => ?_⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_restrictSmooth hS] at hp
  by_contra hnot
  simp [hnot] at hp

lemma restrictSmooth_eq_self {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {m : ℕ}
    (hm : IsSmooth S m) : restrictSmooth S m = m := by
  apply Nat.eq_of_factorization_eq (restrictSmooth_pos hS m).ne' hm.1.ne'
  intro p
  rw [factorization_restrictSmooth hS]
  by_cases hp : p ∈ S
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    symm
    by_contra hne
    exact hp (hm.2 p (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne))

lemma restrictSmooth_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (m : ℕ) :
    restrictSmooth S m ∣ m := by
  by_cases hm : m = 0
  · subst hm; exact dvd_zero _
  refine (Nat.factorization_le_iff_dvd (restrictSmooth_pos hS m).ne' hm).mp fun p => ?_
  rw [factorization_restrictSmooth hS]
  split_ifs <;> omega

lemma restrictSmooth_union {S T : Finset ℕ} (hST : Disjoint S T) (m : ℕ) :
    restrictSmooth (S ∪ T) m = restrictSmooth S m * restrictSmooth T m :=
  Finset.prod_union hST

lemma isSmooth_mul {S T : Finset ℕ} {a b : ℕ} (ha : IsSmooth S a) (hb : IsSmooth T b) :
    IsSmooth (S ∪ T) (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp => ?_⟩
  rw [Nat.primeFactors_mul ha.1.ne' hb.1.ne', Finset.mem_union] at hp
  exact hp.elim (fun h => Finset.mem_union_left T (ha.2 p h))
    (fun h => Finset.mem_union_right S (hb.2 p h))

lemma isSmooth_mono {S T : Finset ℕ} (hST : S ⊆ T) {m : ℕ} (hm : IsSmooth S m) :
    IsSmooth T m :=
  ⟨hm.1, fun p hp => hST (hm.2 p hp)⟩

lemma isSmooth_one (S : Finset ℕ) : IsSmooth S 1 :=
  ⟨Nat.one_pos, fun _ hp => absurd hp (by simp)⟩

lemma isSmooth_pow_prime {p : ℕ} (hp : Nat.Prime p) (k : ℕ) : IsSmooth {p} (p ^ k) := by
  refine ⟨pow_pos hp.pos k, fun q hq => ?_⟩
  have h1 : q ∣ p ^ k := Nat.dvd_of_mem_primeFactors hq
  have h2 : q ∣ p := (Nat.prime_of_mem_primeFactors hq).dvd_of_dvd_pow h1
  exact Finset.mem_singleton.mpr ((hp.eq_one_or_self_of_dvd q h2).resolve_left
    (Nat.prime_of_mem_primeFactors hq).ne_one)

lemma isSmooth_of_le {X m : ℕ} (hm1 : 1 ≤ m) (hmX : m ≤ X) : IsSmooth (Nat.primesLE X) m :=
  ⟨hm1, fun _p hp => Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hp)).trans hmX,
      Nat.prime_of_mem_primeFactors hp⟩⟩

lemma factorization_eq_zero_of_not_mem {S : Finset ℕ} {m p : ℕ} (hm : IsSmooth S m) (hp : p ∉ S) :
    m.factorization p = 0 := by
  by_contra hne
  exact hp (hm.2 p (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne))

private lemma restrictSmooth_eq_self_of_isSmooth {U : Finset ℕ} {m : ℕ}
    (hm : IsSmooth U m) : restrictSmooth U m = m := by
  unfold restrictSmooth
  have hsub : m.primeFactors ⊆ U := hm.2
  rw [← Finset.prod_subset hsub (fun q _ hnot => by
    have h0 : m.factorization q = 0 := by
      by_contra hne
      exact hnot (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
    simp [h0])]
  have h1 := Nat.prod_factorization_pow_eq_self hm.1.ne'
  rwa [Finsupp.prod, Nat.support_factorization] at h1

lemma isSmooth_sdiff_of_eq_mul {S T : Finset ℕ} (_hTS : T ⊆ S) {a b : ℕ}
    (ha : IsSmooth T a) (hb : IsSmooth (S \ T) b) :
    restrictSmooth T (a * b) = a ∧ restrictSmooth (S \ T) (a * b) = b := by
  constructor
  · have h1 : restrictSmooth T (a * b) = restrictSmooth T a := by
      unfold restrictSmooth
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.factorization_mul ha.1.ne' hb.1.ne', add_apply,
        factorization_eq_zero_of_not_mem hb (by simp [hp]), add_zero]
    rw [h1, restrictSmooth_eq_self_of_isSmooth ha]
  · have h1 : restrictSmooth (S \ T) (a * b) = restrictSmooth (S \ T) b := by
      unfold restrictSmooth
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.factorization_mul ha.1.ne' hb.1.ne', add_apply,
        factorization_eq_zero_of_not_mem ha (Finset.mem_sdiff.mp hp).2, zero_add]
    rw [h1, restrictSmooth_eq_self_of_isSmooth hb]

/-! ### 2. `ℝ≥0∞`-valued geometric valuation law -/

/-- Single-prime geometric probability `(1 - p⁻¹) * (p⁻¹)^k` in `ℝ≥0∞`. -/
noncomputable def geoProb (p k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ k)

lemma geoProb_eq_real {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    geoProb p k = ENNReal.ofReal (1 - (p : ℝ)⁻¹) * ENNReal.ofReal (((p : ℝ)⁻¹) ^ k) := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 ≤ 1 - (p : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  exact ENNReal.ofReal_mul h1

lemma tsum_geoProb {p : ℕ} (hp : 2 ≤ p) : ∑' k : ℕ, geoProb p k = 1 := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h1 : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr hlt
  have hhs := (hasSum_geometric_of_lt_one (by positivity) hlt).mul_left (1 - (p : ℝ)⁻¹)
  rw [mul_inv_cancel₀ h1.ne'] at hhs
  have hts : ∑' k : ℕ, (1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ k = 1 := hhs.tsum_eq
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← hts,
    ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hhs.summable]
  rfl

lemma tsum_geoProb_tail {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    ∑' k : ℕ, (if a ≤ k then geoProb p k else 0) = ENNReal.ofReal (((p : ℝ)⁻¹) ^ a) := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 ≤ 1 - (p : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have hshift' : ∑' k : ℕ, (if a ≤ k then geoProb p k else 0) = ∑' j : ℕ, geoProb p (j + a) := by
    have heq : (fun k : ℕ => if a ≤ k then geoProb p k else 0) =
        Set.indicator {k : ℕ | a ≤ k} (geoProb p) := by
      ext k; simp [Set.indicator]
    rw [heq]
    refine tsum_eq_tsum_of_ne_zero_bij (fun j => j.1 + a) ?_ ?_ ?_
    · rintro ⟨j₁, _⟩ ⟨j₂, _⟩ h
      change j₁ + a = j₂ + a at h
      exact Subtype.ext (Nat.add_right_cancel h)
    · intro k hk
      simp only [Function.mem_support, Set.indicator_apply_ne_zero] at hk
      refine ⟨⟨k - a, ?_⟩, Nat.sub_add_cancel hk.1⟩
      simp only [Function.mem_support]
      rw [Nat.sub_add_cancel hk.1]
      exact hk.2
    · rintro ⟨j, _⟩; simp [Set.indicator]
  rw [hshift']
  have hfac : ∀ j : ℕ, geoProb p (j + a) = ENNReal.ofReal (((p : ℝ)⁻¹) ^ a) * geoProb p j := by
    intro j; unfold geoProb
    rw [← ENNReal.ofReal_mul (by positivity), pow_add]; congr 1; ring
  simp_rw [hfac, ENNReal.tsum_mul_left, tsum_geoProb hp, mul_one]

/-- Geometric valuation probability weight on `S`-smooth positive integers in `ℝ≥0∞`. -/
noncomputable def geoWeight (S : Finset ℕ) (m : ℕ) : ℝ≥0∞ :=
  open Classical in
  if IsSmooth S m then ∏ p ∈ S, geoProb p (m.factorization p) else 0

lemma geoWeight_empty (m : ℕ) : geoWeight ∅ m = if m = 1 then 1 else 0 := by
  classical
  unfold geoWeight
  by_cases hm : m = 1
  · subst hm; simp [isSmooth_one]
  · simp only [hm, ↓reduceIte, ite_eq_right_iff]
    intro hsm
    have hpf : m.primeFactors = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => Finset.notMem_empty p (hsm.2 p hp)
    have h1 := Nat.prod_factorization_pow_eq_self hsm.1.ne'
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_empty] at h1
    exact absurd h1.symm hm

lemma geoWeight_eq_inv_mul_prod {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {m : ℕ}
    (hm : IsSmooth S m) :
    geoWeight S m = ENNReal.ofReal ((m : ℝ)⁻¹ * ∏ p ∈ S, (1 - (p : ℝ)⁻¹)) := by
  classical
  unfold geoWeight
  simp only [hm, ↓reduceIte, geoProb]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun p hp => by
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have : 0 ≤ 1 - (p : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
    positivity)]
  congr 1
  rw [Finset.prod_mul_distrib, mul_comm]
  congr 1
  have hm_eq : (m : ℝ) = ∏ p ∈ S, (p : ℝ) ^ m.factorization p := by
    have h1 := restrictSmooth_eq_self hS hm
    unfold restrictSmooth at h1
    rw [show (m : ℝ) = ((∏ p ∈ S, p ^ m.factorization p : ℕ) : ℝ) from congrArg Nat.cast h1.symm,
      Nat.cast_prod]
    simp_rw [Nat.cast_pow]
  rw [hm_eq, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p _ => inv_pow (p : ℝ) _

lemma geoWeight_disjoint_mul {S T : Finset ℕ} (hST : Disjoint S T) {a b : ℕ}
    (ha : IsSmooth S a) (hb : IsSmooth T b) :
    geoWeight (S ∪ T) (a * b) = geoWeight S a * geoWeight T b := by
  classical
  have hab : IsSmooth (S ∪ T) (a * b) := isSmooth_mul ha hb
  simp only [geoWeight, ha, hb, hab, ↓reduceIte, Finset.prod_union hST]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul ha.1.ne' hb.1.ne', add_apply,
      factorization_eq_zero_of_not_mem hb (Finset.disjoint_left.mp hST hp), add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul ha.1.ne' hb.1.ne', add_apply,
      factorization_eq_zero_of_not_mem ha (Finset.disjoint_right.mp hST hp), zero_add]

lemma tsum_geoWeight_union {S T : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hT : ∀ p ∈ T, Nat.Prime p) (hST : Disjoint S T) (g : ℕ → ℝ≥0∞) :
    ∑' m : ℕ, geoWeight (S ∪ T) m * g m =
      ∑' a : ℕ, ∑' b : ℕ, geoWeight S a * geoWeight T b * g (a * b) := by
  classical
  have hU : ∀ p ∈ S ∪ T, Nat.Prime p := fun p hp => (Finset.mem_union.mp hp).elim (hS p) (hT p)
  rw [show (∑' a : ℕ, ∑' b : ℕ, geoWeight S a * geoWeight T b * g (a * b)) =
      ∑' ab : ℕ × ℕ, geoWeight S ab.1 * geoWeight T ab.2 * g (ab.1 * ab.2) from (tsum_prod' (f := fun ab : ℕ × ℕ => geoWeight S ab.1 * geoWeight T ab.2 * g (ab.1 * ab.2))).symm]
  refine tsum_eq_tsum_of_ne_zero_bij (fun ab => ab.1.1 * ab.1.2) ?_ ?_ ?_
  · rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at h₁ h₂
    have ha₁ : IsSmooth S a₁ := by by_contra h; exact h₁.1.1 (by simp [geoWeight, h])
    have hb₁ : IsSmooth T b₁ := by by_contra h; exact h₁.1.2 (by simp [geoWeight, h])
    have ha₂ : IsSmooth S a₂ := by by_contra h; exact h₂.1.1 (by simp [geoWeight, h])
    have hb₂ : IsSmooth T b₂ := by by_contra h; exact h₂.1.2 (by simp [geoWeight, h])
    have hsdiff : (S ∪ T) \ S = T := Finset.union_sdiff_cancel_left hST
    have h1 := isSmooth_sdiff_of_eq_mul Finset.subset_union_left ha₁ (hsdiff.symm ▸ hb₁)
    have h2 := isSmooth_sdiff_of_eq_mul Finset.subset_union_left ha₂ (hsdiff.symm ▸ hb₂)
    dsimp at heq
    have hae : a₁ = a₂ := by rw [← h1.1, heq, h2.1]
    have hbe : b₁ = b₂ := by rw [← h1.2, heq, h2.2]
    exact Subtype.ext (Prod.ext hae hbe)
  · rintro m hm
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hm
    have hsm : IsSmooth (S ∪ T) m := by by_contra h; exact hm.1 (by simp [geoWeight, h])
    let a := restrictSmooth S m
    let b := restrictSmooth T m
    have ha : IsSmooth S a := restrictSmooth_isSmooth hS m
    have hb : IsSmooth T b := restrictSmooth_isSmooth hT m
    have hab : a * b = m := by
      dsimp only [a, b]; rw [← restrictSmooth_union hST, restrictSmooth_eq_self hU hsm]
    refine ⟨⟨(a, b), ?_⟩, hab⟩
    simp only [Function.mem_support, ne_eq, ← geoWeight_disjoint_mul hST ha hb, hab]
    exact fun h => hm.1 ((mul_eq_zero.mp h).resolve_right hm.2)
  · rintro ⟨⟨a, b⟩, hab⟩
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hab
    have ha : IsSmooth S a := by by_contra h; exact hab.1.1 (by simp [geoWeight, h])
    have hb : IsSmooth T b := by by_contra h; exact hab.1.2 (by simp [geoWeight, h])
    dsimp only
    rw [geoWeight_disjoint_mul hST ha hb]

lemma tsum_geoWeight_singleton {p : ℕ} (hp : Nat.Prime p) (g : ℕ → ℝ≥0∞) :
    ∑' m : ℕ, geoWeight {p} m * g m = ∑' k : ℕ, geoProb p k * g (p ^ k) := by
  classical
  refine tsum_eq_tsum_of_ne_zero_bij (fun k => p ^ k.1) ?_ ?_ ?_
  · rintro ⟨k₁, _⟩ ⟨k₂, _⟩ heq
    dsimp at heq
    exact Subtype.ext (Nat.pow_right_injective hp.two_le heq)
  · intro m hm
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hm
    have hsm : IsSmooth {p} m := by by_contra h; exact hm.1 (by simp [geoWeight, h])
    have heq : p ^ m.factorization p = m := by
      have := restrictSmooth_eq_self (fun q hq => Finset.mem_singleton.mp hq ▸ hp) hsm
      simpa [restrictSmooth] using this
    refine ⟨⟨m.factorization p, ?_⟩, heq⟩
    simp only [Function.mem_support, ne_eq]
    rw [heq]
    have hgw : geoWeight {p} m = geoProb p (m.factorization p) := by simp [geoWeight, hsm]
    rw [← hgw]
    exact fun h => hm.1 ((mul_eq_zero.mp h).resolve_right hm.2)
  · rintro ⟨k, _⟩
    dsimp
    have hsm : IsSmooth {p} (p ^ k) := isSmooth_pow_prime hp k
    simp [geoWeight, hsm, hp.factorization_pow]

lemma tsum_geoWeight_insert {S : Finset ℕ} {p : ℕ} (hp : Nat.Prime p) (hpS : p ∉ S)
    (hS : ∀ q ∈ S, Nat.Prime q) (g : ℕ → ℝ≥0∞) :
    ∑' m : ℕ, geoWeight (insert p S) m * g m =
      ∑' k : ℕ, geoProb p k * ∑' m : ℕ, geoWeight S m * g (p ^ k * m) := by
  rw [Finset.insert_eq, tsum_geoWeight_union (fun q hq => Finset.mem_singleton.mp hq ▸ hp) hS
    (Finset.disjoint_singleton_left.mpr hpS)]
  have h1 : ∀ a : ℕ, (∑' b : ℕ, geoWeight {p} a * geoWeight S b * g (a * b)) =
      geoWeight {p} a * ∑' b : ℕ, geoWeight S b * g (a * b) := by
    intro a; simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  simp_rw [h1]
  exact tsum_geoWeight_singleton hp (fun a => ∑' b : ℕ, geoWeight S b * g (a * b))

theorem tsum_geoWeight {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ∑' m : ℕ, geoWeight S m = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp_rw [geoWeight_empty]; rw [tsum_ite_eq]
  | insert p T hpT ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have := tsum_geoWeight_insert hp hpT hT (fun _ => 1)
    simp_rw [mul_one] at this
    rw [this, ih hT]
    simp_rw [mul_one, tsum_geoProb hp.two_le]

theorem tsum_geoWeight_prod {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (h : ℕ → ℕ → ℝ≥0∞) :
    ∑' m : ℕ, geoWeight S m * (∏ p ∈ S, h p (m.factorization p)) =
      ∏ p ∈ S, ∑' k : ℕ, geoProb p k * h p k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp_rw [Finset.prod_empty, mul_one, geoWeight_empty, tsum_ite_eq]
  | insert p T hpT ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [tsum_geoWeight_insert hp hpT hT, Finset.prod_insert hpT]
    have hinner : ∀ k : ℕ,
        (∑' m : ℕ, geoWeight T m * ∏ q ∈ insert p T, h q ((p ^ k * m).factorization q)) =
        h p k * ∑' m : ℕ, geoWeight T m * ∏ q ∈ T, h q (m.factorization q) := by
      intro k
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun m => ?_
      by_cases hsm : IsSmooth T m
      · rw [Finset.prod_insert hpT]
        have hfp : (p ^ k * m).factorization p = k := by
          rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hsm.1.ne', add_apply,
            hp.factorization_pow, Finsupp.single_eq_same,
            factorization_eq_zero_of_not_mem hsm hpT, add_zero]
        have hfT : ∀ q ∈ T, (p ^ k * m).factorization q = m.factorization q := by
          intro q hq
          have hpq : p ≠ q := fun heq => hpT (heq ▸ hq)
          rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hsm.1.ne', add_apply,
            hp.factorization_pow, Finsupp.single_eq_of_ne hpq.symm, zero_add]
        rw [hfp, Finset.prod_congr rfl fun q hq => by rw [hfT q hq]]
        ring
      · simp [geoWeight, hsm]
    simp_rw [hinner, ih hT, ← mul_assoc, ENNReal.tsum_mul_right]

lemma tsum_geoWeight_marginal {S T : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (hTS : T ⊆ S)
    (g : ℕ → ℝ≥0∞) :
    ∑' m : ℕ, geoWeight S m * g (restrictSmooth T m) = ∑' a : ℕ, geoWeight T a * g a := by
  have hun : T ∪ (S \ T) = S := Finset.union_sdiff_of_subset hTS
  have hT : ∀ p ∈ T, Nat.Prime p := fun p hp => hS p (hTS hp)
  have hD : ∀ p ∈ S \ T, Nat.Prime p := fun p hp => hS p (Finset.mem_sdiff.mp hp).1
  rw [← hun, tsum_geoWeight_union hT hD Finset.disjoint_sdiff]
  refine tsum_congr fun a => ?_
  by_cases ha : IsSmooth T a
  · have hb_eq : ∀ b : ℕ, geoWeight T a * geoWeight (S \ T) b * g (restrictSmooth T (a * b)) =
        geoWeight T a * g a * geoWeight (S \ T) b := by
      intro b
      by_cases hb : IsSmooth (S \ T) b
      · rw [(isSmooth_sdiff_of_eq_mul hTS ha hb).1]; ring
      · simp [geoWeight, hb]
    simp_rw [hb_eq, ENNReal.tsum_mul_left, tsum_geoWeight hD, mul_one]
  · simp [geoWeight, ha]

lemma tsum_geoWeight_le_one {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (E : ℕ → Prop)
    [DecidablePred E] :
    (∑' m : ℕ, if E m then geoWeight S m else 0) ≤ 1 := by
  rw [← tsum_geoWeight hS]
  exact tsum_le_tsum fun m => by split_ifs <;> simp

/-! ### 3. Explicit Mertens / Euler-product bounds for real cutoffs `y ≥ 2` -/

lemma eulerProd_pos (N : ℕ) : 0 < eulerProd N := by
  unfold eulerProd
  refine Finset.prod_pos fun p hp => ?_
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))

lemma eulerProd_mono {M N : ℕ} (hMN : M ≤ N) : eulerProd M ≤ eulerProd N := by
  have hsub : Nat.primesLE M ⊆ Nat.primesLE N := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hMN, (Nat.mem_primesLE.mp hp).2⟩
  have hmul := Finset.prod_sdiff hsub (f := fun p : ℕ => (1 - (p : ℝ)⁻¹)⁻¹)
  have hge1 : 1 ≤ ∏ p ∈ Nat.primesLE N \ Nat.primesLE M, (1 - (p : ℝ)⁻¹)⁻¹ := by
    have hfac : ∀ p ∈ Nat.primesLE N \ Nat.primesLE M, 1 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := fun p hp => by
      have hpr : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2.two_le
      exact (one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))).mpr
        (by linarith [inv_pos.mpr (by linarith : (0 : ℝ) < p)])
    revert hfac
    generalize Nat.primesLE N \ Nat.primesLE M = s
    intro hfac
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat]
      have ha := hfac a (Finset.mem_insert_self a t)
      have ht := ih (fun p hp => hfac p (Finset.mem_insert_of_mem hp))
      nlinarith
  have hpos : 0 < eulerProd M := eulerProd_pos M
  unfold eulerProd at hpos ⊢
  nlinarith

/-- For any real `y ≥ 2`, `log y ≤ eulerProd ⌊y⌋₊ ≤ 12288 * log y`. -/
theorem eulerProd_floor_bounds {y : ℝ} (hy : 2 ≤ y) :
    Real.log y ≤ eulerProd ⌊y⌋₊ ∧ eulerProd ⌊y⌋₊ ≤ 12288 * Real.log y := by
  have hfl2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor hy
  rcases eulerProd_bounds ⌊y⌋₊ hfl2 with ⟨hlo, hhi⟩
  have hy_lt : y < ((⌊y⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one y
  have hfl_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogy : (1 : ℝ) / 2 ≤ Real.log y := hlog2.trans (Real.log_le_log (by norm_num) hy)
  have hC : Real.exp (6 * Real.log 4) = 4096 := by
    rw [show 6 * Real.log 4 = Real.log ((4 : ℝ) ^ 6) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by norm_num)]
    norm_num
  constructor
  · exact (Real.log_le_log (by linarith) hy_lt.le).trans hlo
  · have hlogfl : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log y :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊y⌋₊)) hfl_le
    rw [hC] at hhi
    nlinarith

lemma prod_one_sub_inv_primesLE (N : ℕ) :
    ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹) = (eulerProd N)⁻¹ := by
  unfold eulerProd; rw [Finset.prod_inv_distrib]; simp

lemma prod_one_sub_inv_sdiff {M N : ℕ} (hMN : M ≤ N) :
    ∏ p ∈ Nat.primesLE N \ Nat.primesLE M, (1 - (p : ℝ)⁻¹) = eulerProd M / eulerProd N := by
  have hsub : Nat.primesLE M ⊆ Nat.primesLE N := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hMN, (Nat.mem_primesLE.mp hp).2⟩
  have hmul := Finset.prod_sdiff hsub (f := fun p : ℕ => 1 - (p : ℝ)⁻¹)
  rw [prod_one_sub_inv_primesLE, prod_one_sub_inv_primesLE] at hmul
  have hM := (eulerProd_pos M).ne'
  have hN := (eulerProd_pos N).ne'
  have := congrArg (· * eulerProd M) hmul
  rw [mul_assoc, inv_mul_cancel₀ hM, mul_one, ← div_eq_inv_mul] at this
  exact this

/-! ### 4. CRT negative representative & exact equality of periodic density and `geoWeight` -/

/-- A pairwise compatible system of congruences `a q ≡ a r [ZMOD gcd q r]` on a finite set `Q`
of positive integers admits a negative integer representative `b = -c` with `c : ℕ`, `c ≥ 1`. -/
theorem exists_neg_crt (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 ≤ q) (a : ℕ → ℤ)
    (hcompat : ∀ q ∈ Q, ∀ r ∈ Q, a q ≡ a r [ZMOD Nat.gcd q r]) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ q ∈ Q, (-(c : ℤ)) ≡ a q [ZMOD q] := by
  classical
  have hex : ∃ r₀ : ℤ, ∀ q ∈ Q, r₀ ≡ a q [ZMOD q] := by
    induction Q using Finset.induction_on with
    | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert q T hqT ih =>
      have hT : ∀ r ∈ T, 1 ≤ r := fun r hr => hQ r (Finset.mem_insert_of_mem hr)
      have hTc : ∀ r₁ ∈ T, ∀ r₂ ∈ T, a r₁ ≡ a r₂ [ZMOD Nat.gcd r₁ r₂] :=
        fun r₁ h₁ r₂ h₂ => hcompat r₁ (Finset.mem_insert_of_mem h₁) r₂ (Finset.mem_insert_of_mem h₂)
      rcases ih hT hTc with ⟨rT, hrT⟩
      let M : ℕ := T.lcm id
      have hM_pos : 0 < M := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun r hr => (Nat.one_le_iff_ne_zero.mp (hT r hr)))
      have hgcd_dvd : ∀ d : ℕ, d ∈ (Nat.gcd q M).primeFactors →
          ((d ^ (Nat.gcd q M).factorization d : ℕ) : ℤ) ∣ a q - rT := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have he_q : (Nat.gcd q M).factorization p ≤ q.factorization p :=
          (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_right q hM_pos).ne'
            (by have := hQ q (Finset.mem_insert_self q T); omega)).mpr (Nat.gcd_dvd_left q M) p
        have he_M : (Nat.gcd q M).factorization p ≤ M.factorization p :=
          (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_right q hM_pos).ne' hM_pos.ne').mpr
            (Nat.gcd_dvd_right q M) p
        have hpp_dvd_M : p ^ M.factorization p ∣ M := Nat.ordProj_dvd M p
        -- Since p^e ∣ lcm T id, some t ∈ T satisfies p^e ∣ t
        have hex_t : ∃ t ∈ T, (Nat.gcd q M).factorization p ≤ t.factorization p := by
          by_cases hT0 : T = ∅
          · subst hT0; simp [M] at hp
          have hsup : ∃ t ∈ T, ∀ s ∈ T, s.factorization p ≤ t.factorization p :=
            Finset.exists_max_image T (fun s => s.factorization p) (Finset.ne_empty_iff_nonempty.mp hT0)
          rcases hsup with ⟨t, ht, hmax⟩
          refine ⟨t, ht, he_M.trans ?_⟩
          have hM_le : M.factorization p ≤ t.factorization p := by
            have hd1 : ∀ s ∈ T, s ∣ ∏ r ∈ (T.biUnion Nat.primeFactors),
                r ^ (T.sup (fun x => x.factorization r)) := by
              intro s hs
              have hs_ne : s ≠ 0 := Nat.one_le_iff_ne_zero.mp (hT s hs)
              rw [← Nat.prod_factorization_pow_eq_self hs_ne]
              calc ∏ r ∈ s.primeFactors, r ^ s.factorization r
                  ∣ ∏ r ∈ s.primeFactors, r ^ (T.sup (fun x => x.factorization r)) :=
                    Finset.prod_dvd_prod_of_dvd _ _ fun r _ =>
                      Nat.pow_dvd_pow r (Finset.le_sup (f := fun x => x.factorization r) hs)
                _ ∣ _ := Finset.prod_dvd_prod_of_subset s.primeFactors (T.biUnion Nat.primeFactors) (fun r => r ^ (T.sup (fun x => x.factorization r))) (Finset.subset_biUnion_of_mem Nat.primeFactors hs)
            have hM_dvd := Finset.lcm_dvd hd1
            have hprod_pos : ∀ r ∈ T.biUnion Nat.primeFactors, Nat.Prime r := fun r hr => by
              rcases Finset.mem_biUnion.mp hr with ⟨_, _, hrs⟩
              exact Nat.prime_of_mem_primeFactors hrs
            have hle := (Nat.factorization_le_iff_dvd hM_pos.ne'
              (Finset.prod_pos fun r hr => pow_pos (hprod_pos r hr).pos _).ne').mpr hM_dvd p
            rw [factorization_prod_primes _ hprod_pos] at hle
            by_cases hp_in : p ∈ T.biUnion Nat.primeFactors
            · simp only [hp_in, ↓reduceIte] at hle
              exact hle.trans (Finset.sup_le hmax)
            · simp only [hp_in, ↓reduceIte] at hle; omega
          exact hM_le
        rcases hex_t with ⟨t, ht, he_t⟩
        have hpe_gcd : p ^ (Nat.gcd q M).factorization p ∣ Nat.gcd q t := by
          refine Nat.dvd_gcd ?_ ?_
          · exact (Nat.pow_dvd_pow p he_q).trans (Nat.ordProj_dvd q p)
          · exact (Nat.pow_dvd_pow p he_t).trans (Nat.ordProj_dvd t p)
        have hpe_t : p ^ (Nat.gcd q M).factorization p ∣ t := hpe_gcd.trans (Nat.gcd_dvd_right q t)
        have hc1 := hcompat q (Finset.mem_insert_self q T) t (Finset.mem_insert_of_mem ht)
        have hc2 := (hrT t ht).symm
        have hc3 : a q ≡ rT [ZMOD p ^ (Nat.gcd q M).factorization p] :=
          (hc1.of_dvd (Int.ofNat_dvd.mpr hpe_gcd)).trans (hc2.of_dvd (Int.ofNat_dvd.mpr hpe_t))
        exact Int.modEq_iff_dvd.mp hc3.symm
      -- Assemble a q ≡ rT [ZMOD gcd q M] from prime powers
      have hmod_gcd : a q ≡ rT [ZMOD Nat.gcd q M] := by
        rw [Int.modEq_iff_dvd]
        have hprod := Nat.prod_factorization_pow_eq_self (Nat.gcd_pos_of_pos_right q hM_pos).ne'
        rw [Finsupp.prod, Nat.support_factorization] at hprod
        rw [← hprod, Nat.cast_prod]
        refine Finset.prod_dvd_of_coprime ?_ fun p hp => ?_
        · intro p₁ h₁ p₂ h₂ hne
          exact Int.isCoprime_iff_gcd_eq_one.mpr (by
            exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors h₁)
              (Nat.prime_of_mem_primeFactors h₂)).mpr hne |>.pow _ _)
        · simpa using dvd_neg.mpr (hgcd_dvd p hp)
      -- Bézout combination
      rcases Int.modEq_iff_dvd.mp hmod_gcd.symm with ⟨k, hk⟩
      let u := Nat.gcdA q M
      let v := Nat.gcdB q M
      have hbez : (Nat.gcd q M : ℤ) = (q : ℤ) * u + (M : ℤ) * v := Nat.gcd_eq_gcd_ab q M
      refine ⟨a q - (q : ℤ) * u * k, fun r hr => ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hrT'
      · rw [Int.modEq_iff_dvd]; exact ⟨u * k, by ring⟩
      · have hrM : r ∣ M := Finset.dvd_lcm (f := id) hrT'
        have heq : a q - (q : ℤ) * u * k = rT + (M : ℤ) * v * k := by
          linear_combination hk + k * hbez
        rw [heq]
        have hshift : rT + (M : ℤ) * v * k ≡ rT [ZMOD M] := by
          rw [Int.modEq_iff_dvd]; exact ⟨-(v * k), by ring⟩
        exact (hshift.of_dvd (Int.ofNat_dvd.mpr hrM)).trans (hrT r hrT')
  rcases hex with ⟨r₀, hr₀⟩
  let M : ℕ := Q.lcm id
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun q hq => (Nat.one_le_iff_ne_zero.mp (hQ q hq)))
  have hmod_nn : 0 ≤ r₀ % (M : ℤ) := Int.emod_nonneg r₀ (by exact_mod_cast hM_pos.ne')
  have hmod_lt : r₀ % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos r₀ (by exact_mod_cast hM_pos)
  let c : ℕ := ((M : ℤ) - r₀ % (M : ℤ)).toNat
  refine ⟨c, by omega, fun q hq => ?_⟩
  have hc_eq : -(c : ℤ) = r₀ % (M : ℤ) - (M : ℤ) := by dsimp only [c]; omega
  rw [hc_eq]
  have h1 : r₀ % (M : ℤ) - (M : ℤ) ≡ r₀ [ZMOD M] := by
    have h2 : r₀ % (M : ℤ) - (M : ℤ) ≡ r₀ % (M : ℤ) [ZMOD M] := by
      rw [Int.modEq_iff_dvd]; exact ⟨1, by ring⟩
    exact h2.trans (Int.mod_modEq r₀ M)
  exact (h1.of_dvd (Int.ofNat_dvd.mpr (Finset.dvd_lcm (f := id) hq))).trans (hr₀ q hq)

/-- Exact equality between finite periodic density modulo `M = ∏_{p ∈ S} p^e` and `geoWeight S`
for any predicate `P : ℕ → Prop` determined by divisibility by prime powers `p^a` (`p ∈ S, a ≤ e`). -/
theorem periodicDensity_eq_geoWeight {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (e : ℕ)
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ x y : ℕ, (∀ p ∈ S, ∀ a ≤ e, p ^ a ∣ x ↔ p ^ a ∣ y) → (P x ↔ P y)) :
    (((Finset.range (∏ p ∈ S, p ^ e)).filter P).card : ℝ≥0∞) /
      ((∏ p ∈ S, p ^ e : ℕ) : ℝ≥0∞) =
    ∑' m : ℕ, if P m then geoWeight S m else 0 := by
  classical
  -- Count residues in `range (∏_{p ∈ S} p^e)` having prescribed capped valuation `v : S → Fin (e + 1)`
  -- (equivalently via `S`-induction).
  revert P
  induction S using Finset.induction_on with
  | empty =>
    intro P _ hP
    simp only [Finset.prod_empty, Finset.range_one, Nat.cast_one, div_one, geoWeight_empty]
    have hconst : ∀ x : ℕ, P x ↔ P 0 := fun x => hP x 0 (fun _ h => absurd h (Finset.notMem_empty _))
    have hrew : (fun m : ℕ => if P m then (if m = 1 then (1 : ℝ≥0∞) else 0) else 0) =
        fun m : ℕ => if m = 1 then (if P 0 then 1 else 0) else 0 := by
      funext m
      by_cases hm : m = 1
      · subst hm; simp [hconst 1]
      · simp [hm]
    rw [hrew, tsum_ite_eq]
    by_cases h0 : P 0 <;> simp [h0, Finset.filter_singleton]
  | insert p T hpT ih =>
    intro P _ hP
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    let M : ℕ := ∏ q ∈ T, q ^ e
    have hM_pos : 0 < M := Finset.prod_pos fun q hq => pow_pos (hT q hq).pos e
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    have hcop : Nat.Coprime (p ^ e) M := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact ((Nat.coprime_primes hp (hT q hq)).mpr (fun heq => hpT (heq ▸ hq))).pow e e
    -- Split `range (p^e * M)` via CRT into `range (p^e) × range M`
    let f_crt : ℕ → ℕ → ℕ := fun u w => (Nat.chineseRemainder hcop u w).val
    have hcard_crt : ((Finset.range (p ^ e * M)).filter P).card =
        ∑ u ∈ Finset.range (p ^ e), ((Finset.range M).filter (fun w => P (f_crt u w))).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun x _ => ⟨x % p ^ e, x % M⟩) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, hPx⟩
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
        refine ⟨Nat.mod_lt x hpe_pos, Nat.mod_lt x hM_pos, (hP x _ ?_).mp hPx⟩
        intro q hq a ha
        have hcr := (Nat.chineseRemainder hcop (x % p ^ e) (x % M)).property
        rcases Finset.mem_insert.mp hq with hqp | hqT
        · rw [hqp]
          have hmod : f_crt (x % p ^ e) (x % M) ≡ x [MOD p ^ e] := hcr.1.trans (Nat.mod_modEq x _)
          exact (Nat.ModEq.dvd_iff (hmod.of_dvd (Nat.pow_dvd_pow p ha)) dvd_rfl).symm
        · have hmod : f_crt (x % p ^ e) (x % M) ≡ x [MOD M] := hcr.2.trans (Nat.mod_modEq x _)
          have hd : q ^ a ∣ M := (Nat.pow_dvd_pow q ha).trans (Finset.dvd_prod_of_mem _ hqT)
          exact (Nat.ModEq.dvd_iff (hmod.of_dvd hd) dvd_rfl).symm
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : x₁ % p ^ e = x₂ % p ^ e := congrArg Sigma.fst heq
        have h2 : x₁ % M = x₂ % M := by
          have := (Sigma.mk.inj_iff.mp heq).2; exact eq_of_heq this
        have hmod : x₁ ≡ x₂ [MOD p ^ e * M] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        exact Nat.ModEq.eq_of_lt_of_lt hmod (Finset.mem_range.mp (Finset.mem_filter.mp hx₁).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp hx₂).1)
      · rintro ⟨u, w⟩ huw
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at huw
        rcases huw with ⟨hu, hw, hPuw⟩
        let x := f_crt u w % (p ^ e * M)
        have hcr := (Nat.chineseRemainder hcop u w).property
        have hx_u : x % p ^ e = u := by
          calc x % p ^ e = f_crt u w % p ^ e := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
            _ = u % p ^ e := hcr.1
            _ = u := Nat.mod_eq_of_lt hu
        have hx_w : x % M = w := by
          calc x % M = f_crt u w % M := Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
            _ = w % M := hcr.2
            _ = w := Nat.mod_eq_of_lt hw
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hpe_pos hM_pos)), ?_⟩, ?_⟩
        · refine (hP (f_crt u w) x ?_).mp hPuw
          intro q hq a ha
          rcases Finset.mem_insert.mp hq with hqp | hqT
          · rw [hqp]
            have hmod : f_crt u w ≡ x [MOD p ^ e] := by
              change f_crt u w % p ^ e = x % p ^ e
              rw [hcr.1, Nat.mod_eq_of_lt hu, hx_u]
            exact Nat.ModEq.dvd_iff (hmod.of_dvd (Nat.pow_dvd_pow p ha)) dvd_rfl
          · have hmod : f_crt u w ≡ x [MOD M] := by
              change f_crt u w % M = x % M
              rw [hcr.2, Nat.mod_eq_of_lt hw, hx_w]
            have hd : q ^ a ∣ M := (Nat.pow_dvd_pow q ha).trans (Finset.dvd_prod_of_mem _ hqT)
            exact Nat.ModEq.dvd_iff (hmod.of_dvd hd) dvd_rfl
        · exact Sigma.ext hx_u (heq_of_eq hx_w)
    -- For each `u ∈ range (p^e)`, `P (f_crt u w) ↔ P (f_crt (p ^ vu u) w)`
    let vu : ℕ → ℕ := fun u => if u = 0 then e else u.factorization p
    have hvu_le : ∀ u ∈ Finset.range (p ^ e), vu u < e + 1 := by
      intro u hu
      by_cases hu0 : u = 0
      · simp [vu, hu0]
      · simp only [vu, hu0, ↓reduceIte]
        have hlt : p ^ u.factorization p < p ^ e :=
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) (Nat.ordProj_dvd u p)).trans_lt (Finset.mem_range.mp hu)
        have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
        omega
    let Pk : ℕ → ℕ → Prop := fun k w => P (f_crt (p ^ k) w)
    have hP_u : ∀ u ∈ Finset.range (p ^ e), ∀ w : ℕ, P (f_crt u w) ↔ Pk (vu u) w := by
      intro u hu w
      have hcr1 := (Nat.chineseRemainder hcop u w).property
      have hcr2 := (Nat.chineseRemainder hcop (p ^ vu u) w).property
      refine hP _ _ fun q hq a ha => ?_
      rcases Finset.mem_insert.mp hq with hqp | hqT
      · rw [hqp]
        have d1 : p ^ a ∣ f_crt u w ↔ p ^ a ∣ u :=
          Nat.ModEq.dvd_iff (hcr1.1.of_dvd (Nat.pow_dvd_pow p ha)) dvd_rfl
        have d2 : p ^ a ∣ f_crt (p ^ vu u) w ↔ p ^ a ∣ p ^ vu u :=
          Nat.ModEq.dvd_iff (hcr2.1.of_dvd (Nat.pow_dvd_pow p ha)) dvd_rfl
        rw [d1, d2]
        by_cases hu0 : u = 0
        · simp [hu0, vu, Nat.pow_dvd_pow p ha]
        · simp only [vu, hu0, ↓reduceIte, hp.pow_dvd_iff_le_factorization hu0,
            Nat.pow_dvd_pow_iff_le_right hp.one_lt]
      · have hd : q ^ a ∣ M := (Nat.pow_dvd_pow q ha).trans (Finset.dvd_prod_of_mem (fun x => x ^ e) hqT)
        have d1 : q ^ a ∣ f_crt u w ↔ q ^ a ∣ w := Nat.ModEq.dvd_iff (hcr1.2.of_dvd hd) dvd_rfl
        have d2 : q ^ a ∣ f_crt (p ^ vu u) w ↔ q ^ a ∣ w := Nat.ModEq.dvd_iff (hcr2.2.of_dvd hd) dvd_rfl
        rw [d1, d2]
    have hPk_inv : ∀ k : ℕ, ∀ x y : ℕ, (∀ q ∈ T, ∀ a ≤ e, q ^ a ∣ x ↔ q ^ a ∣ y) → (Pk k x ↔ Pk k y) := by
      intro k x y hxy
      have hcr1 := (Nat.chineseRemainder hcop (p ^ k) x).property
      have hcr2 := (Nat.chineseRemainder hcop (p ^ k) y).property
      refine hP _ _ fun q hq a ha => ?_
      rcases Finset.mem_insert.mp hq with hqp | hqT
      · rw [hqp]
        have d1 : p ^ a ∣ f_crt (p ^ k) x ↔ p ^ a ∣ p ^ k :=
          Nat.ModEq.dvd_iff (hcr1.1.of_dvd (Nat.pow_dvd_pow p ha)) dvd_rfl
        have d2 : p ^ a ∣ f_crt (p ^ k) y ↔ p ^ a ∣ p ^ k :=
          Nat.ModEq.dvd_iff (hcr2.1.of_dvd (Nat.pow_dvd_pow p ha)) dvd_rfl
        rw [d1, d2]
      · have hd : q ^ a ∣ M := (Nat.pow_dvd_pow q ha).trans (Finset.dvd_prod_of_mem (fun x => x ^ e) hqT)
        have d1 : q ^ a ∣ f_crt (p ^ k) x ↔ q ^ a ∣ x := Nat.ModEq.dvd_iff (hcr1.2.of_dvd hd) dvd_rfl
        have d2 : q ^ a ∣ f_crt (p ^ k) y ↔ q ^ a ∣ y := Nat.ModEq.dvd_iff (hcr2.2.of_dvd hd) dvd_rfl
        rw [d1, d2, hxy q hqT a ha]
    have hPk_mul : ∀ k : ℕ, ∀ m : ℕ, IsSmooth T m → (Pk (min k e) m ↔ P (p ^ k * m)) := by
      intro k m hm
      have hcr := (Nat.chineseRemainder hcop (p ^ min k e) m).property
      refine hP _ _ fun q hq a ha => ?_
      rcases Finset.mem_insert.mp hq with hqp | hqT
      · rw [hqp]
        have d1 : p ^ a ∣ f_crt (p ^ min k e) m ↔ p ^ a ∣ p ^ min k e :=
          Nat.ModEq.dvd_iff (hcr.1.of_dvd (Nat.pow_dvd_pow p ha)) dvd_rfl
        have hpm_cop : Nat.Coprime (p ^ a) m := by
          refine Nat.Coprime.pow_left a ?_
          rw [hp.coprime_iff_not_dvd]
          intro hd
          exact hpT (hm.2 p (Nat.mem_primeFactors.mpr ⟨hp, hd, hm.1.ne'⟩))
        rw [d1, hpm_cop.dvd_mul_right, Nat.pow_dvd_pow_iff_le_right hp.one_lt,
          Nat.pow_dvd_pow_iff_le_right hp.one_lt]
        omega
      · have hd : q ^ a ∣ M := (Nat.pow_dvd_pow q ha).trans (Finset.dvd_prod_of_mem (fun x => x ^ e) hqT)
        have d1 : q ^ a ∣ f_crt (p ^ min k e) m ↔ q ^ a ∣ m := Nat.ModEq.dvd_iff (hcr.2.of_dvd hd) dvd_rfl
        have hqp_cop : Nat.Coprime (q ^ a) (p ^ k) :=
          ((Nat.coprime_primes (hT q hqT) hp).mpr (fun heq => hpT (heq ▸ hqT))).pow a k
        rw [d1, hqp_cop.dvd_mul_left]
    -- Count `{u ∈ range (p^e) | vu u = k}`
    have hcnt_u : ∀ k ∈ Finset.range (e + 1),
        (((Finset.range (p ^ e)).filter (fun u => vu u = k)).card : ℝ≥0∞) / ((p ^ e : ℕ) : ℝ≥0∞) =
          if k < e then geoProb p k else ENNReal.ofReal (((p : ℝ)⁻¹) ^ e) := by
      intro k hk
      have hke : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpe_ne : ((p ^ e : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hpe_pos.ne'
      have hpe_top : ((p ^ e : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      by_cases hlt : k < e
      · simp only [hlt, ↓reduceIte]
        have hcnt : ((Finset.range (p ^ e)).filter (fun u => vu u = k)).card =
            p ^ (e - k) - p ^ (e - k - 1) := by
          have hdiv : ∀ j ≤ e, ((Finset.range (p ^ e)).filter (fun u => p ^ j ∣ u)).card = p ^ (e - j) := by
            intro j hj
            rw [← Finset.card_range (p ^ (e - j))]
            refine Finset.card_bij (fun u _ => u / p ^ j) ?_ ?_ ?_
            · intro u hu
              rcases Finset.mem_filter.mp hu with ⟨hu1, _⟩
              rw [Finset.mem_range] at hu1 ⊢
              exact Nat.div_lt_of_lt_mul (by rwa [← pow_add, Nat.add_sub_cancel' hj])
            · intro u₁ hu₁ u₂ hu₂ h
              have d1 := (Finset.mem_filter.mp hu₁).2
              have d2 := (Finset.mem_filter.mp hu₂).2
              rw [← Nat.mul_div_cancel' d1, ← Nat.mul_div_cancel' d2, h]
            · intro t ht
              rw [Finset.mem_range] at ht
              refine ⟨p ^ j * t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right _ _⟩,
                Nat.mul_div_cancel_left t (pow_pos hp.pos j)⟩
              calc p ^ j * t < p ^ j * p ^ (e - j) := Nat.mul_lt_mul_of_pos_left ht (pow_pos hp.pos j)
                _ = p ^ e := by rw [← pow_add, Nat.add_sub_cancel' hj]
          have hset : (Finset.range (p ^ e)).filter (fun u => vu u = k) =
              ((Finset.range (p ^ e)).filter (fun u => p ^ k ∣ u)) \ ((Finset.range (p ^ e)).filter (fun u => p ^ (k + 1) ∣ u)) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
            by_cases hu0 : u = 0
            · subst hu0; simp [vu, show e ≠ k by omega, hp.ne_zero]
            · simp only [vu, hu0, ↓reduceIte, hp.pow_dvd_iff_le_factorization hu0]; omega
          have hsub : (Finset.range (p ^ e)).filter (fun u => p ^ (k + 1) ∣ u) ⊆
              (Finset.range (p ^ e)).filter (fun u => p ^ k ∣ u) := fun u hu => by
            rcases Finset.mem_filter.mp hu with ⟨hu1, hd⟩
            exact Finset.mem_filter.mpr ⟨hu1, (Nat.pow_dvd_pow p (by omega)).trans hd⟩
          rw [hset, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hdiv k hlt.le, hdiv (k + 1) hlt,
            show e - (k + 1) = e - k - 1 by omega]
        rw [hcnt]
        unfold geoProb
        have hle_pow : p ^ (e - k - 1) ≤ p ^ (e - k) := Nat.pow_le_pow_right hp.pos (by omega)
        have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (p ^ e : ℕ))]
        congr 1
        rw [Nat.cast_sub hle_pow]; push_cast
        have hp_ne : (p : ℝ) ≠ 0 := by linarith
        have heq1 : (p : ℝ) ^ (e - k) = (p : ℝ) ^ (e - k - 1) * (p : ℝ) := by
          rw [← pow_succ, show e - k - 1 + 1 = e - k by omega]
        have heq2 : (p : ℝ) ^ e = (p : ℝ) ^ (e - k - 1) * (p : ℝ) * (p : ℝ) ^ k := by
          rw [← heq1, ← pow_add, Nat.sub_add_cancel hlt.le]
        rw [heq2, heq1, inv_pow]
        field_simp [hp_ne, pow_ne_zero (e - k - 1) hp_ne, pow_ne_zero k hp_ne]
      · have hkeq : k = e := by omega
        subst k
        simp only [lt_irrefl, ↓reduceIte]
        have hsing : (Finset.range (p ^ e)).filter (fun u => vu u = e) = {0} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hu, hve⟩
            by_contra hu0
            simp only [vu, hu0, ↓reduceIte] at hve
            have := Nat.ordProj_dvd u p
            rw [hve] at this
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) this
            omega
          · rintro rfl; simp [vu, hpe_pos]
        rw [hsing, Finset.card_singleton, Nat.cast_one, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (p ^ e : ℕ))]
        congr 1; push_cast; rw [inv_pow, one_div]
    -- Group `hcard_crt` by `k = vu u` and apply IH
    have hgroup : ∑ u ∈ Finset.range (p ^ e), ((Finset.range M).filter (fun w => P (f_crt u w))).card =
        ∑ k ∈ Finset.range (e + 1),
          ((Finset.range (p ^ e)).filter (fun u => vu u = k)).card *
            ((Finset.range M).filter (Pk k)).card := by
      have h1 : ∀ u ∈ Finset.range (p ^ e),
          ((Finset.range M).filter (fun w => P (f_crt u w))).card =
            ((Finset.range M).filter (Pk (vu u))).card := fun u hu => by
        congr 1; ext w; simp only [Finset.mem_filter]; exact and_congr_right fun _ => hP_u u hu w
      rw [Finset.sum_congr rfl h1, ← Finset.sum_fiberwise_of_maps_to
        (fun u hu => Finset.mem_range.mpr (hvu_le u hu))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2],
        Finset.sum_const, smul_eq_mul]
    rw [Finset.prod_insert hpT]
    change (((Finset.range (p ^ e * M)).filter P).card : ℝ≥0∞) / ((p ^ e * M : ℕ) : ℝ≥0∞) = _
    rw [hcard_crt, hgroup, Nat.cast_mul, Nat.cast_sum, ENNReal.sum_div]
    have hterm_eq : ∀ k ∈ Finset.range (e + 1),
        ((((Finset.range (p ^ e)).filter (fun u => vu u = k)).card *
          ((Finset.range M).filter (Pk k)).card : ℕ) : ℝ≥0∞) / (((p ^ e : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞)) =
        (if k < e then geoProb p k else ENNReal.ofReal (((p : ℝ)⁻¹) ^ e)) *
          ∑' m : ℕ, if Pk k m then geoWeight T m else 0 := by
      intro k hk
      rw [Nat.cast_mul, show ∀ a b : ℝ≥0∞, a * b / (((p ^ e : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞)) =
          (a / ((p ^ e : ℕ) : ℝ≥0∞)) * (b / (M : ℝ≥0∞)) by
            intro a b
            simp only [div_eq_mul_inv]
            rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hpe_pos.ne'))
              (Or.inl (ENNReal.natCast_ne_top _))]
            ring,
        hcnt_u k hk, ih hT (Pk k) (hPk_inv k)]
    rw [Finset.sum_congr rfl hterm_eq]
    -- Convert RHS using `tsum_geoWeight_insert`
    have hrhs_rw : (∑' m : ℕ, if P m then geoWeight (insert p T) m else 0) =
        ∑' k : ℕ, geoProb p k * ∑' m : ℕ, if Pk (min k e) m then geoWeight T m else 0 := by
      have h1 := tsum_geoWeight_insert hp hpT hT (fun m => if P m then (1 : ℝ≥0∞) else 0)
      simp only [mul_ite, mul_one, mul_zero] at h1
      rw [h1]
      refine tsum_congr fun k => congrArg (geoProb p k * ·) (tsum_congr fun m => ?_)
      by_cases hsm : IsSmooth T m
      · by_cases hpk : Pk (min k e) m
        · simp [hpk, (hPk_mul k m hsm).mp hpk]
        · simp [hpk, show ¬ P (p ^ k * m) from fun h => hpk ((hPk_mul k m hsm).mpr h)]
      · simp [geoWeight, hsm]
    rw [hrhs_rw, Finset.sum_range_succ, ← tsum_geoProb_tail hp.two_le e]
    simp only [lt_irrefl, ↓reduceIte, ← ENNReal.tsum_mul_right]
    have hlt_part : (∑ k ∈ Finset.range e,
          (if k < e then geoProb p k else ∑' j : ℕ, if e ≤ j then geoProb p j else 0) *
            ∑' m : ℕ, if Pk k m then geoWeight T m else 0) =
        ∑ k ∈ Finset.range e,
          geoProb p k * ∑' m : ℕ, if Pk (min k e) m then geoWeight T m else 0 :=
      Finset.sum_congr rfl fun k hk => by
        have hke : k < e := Finset.mem_range.mp hk
        simp only [hke, ↓reduceIte, Nat.min_eq_left hke.le]
    have hge_part : (∑' k : ℕ, (if e ≤ k then geoProb p k else 0) *
          ∑' m : ℕ, if Pk e m then geoWeight T m else 0) =
        ∑' k : ℕ, if e ≤ k then geoProb p k * ∑' m : ℕ, if Pk (min k e) m then geoWeight T m else 0 else 0 :=
      tsum_congr fun k => by
        by_cases hke : e ≤ k
        · simp [hke]
        · simp [hke]
    rw [hlt_part, hge_part]
    have hsplit := (sum_add_tsum_compl (Finset.range e) (f := fun k => geoProb p k * ∑' m : ℕ, if Pk (min k e) m then geoWeight T m else 0))
    rw [← hsplit]
    congr 1
    have : (∑' k : ℕ, if e ≤ k then geoProb p k * ∑' m : ℕ, if Pk (min k e) m then geoWeight T m else 0 else 0) =
        ∑' k : ↥(Finset.range e : Set ℕ)ᶜ, geoProb p k.1 * ∑' m : ℕ, if Pk (min k.1 e) m then geoWeight T m else 0 := by
      exact (_root_.tsum_subtype (((Finset.range e : Finset ℕ) : Set ℕ)ᶜ)
        (fun k => geoProb p k * ∑' m : ℕ, if Pk (min k e) m then geoWeight T m else 0)).trans
        (tsum_congr fun k => by
          by_cases hke : e ≤ k
          · simp [hke, Set.indicator]
          · simp [hke, Set.indicator]) |>.symm
    exact this

/-! ### 5. Elementary Bernoulli exponential Markov (Chernoff) bound -/

/-- Upper tail bound for a sum of independent `[0,1]` random variables on `geoWeight S`:
if `A : Fin m → ℕ → Prop` depend on pairwise disjoint subsets `B_i ⊆ S` with probabilities `≤ q`,
and `t ≥ q`, `λ ≥ 0`, then `P(#{i : A_i} ≥ t * m) ≤ exp(-λ t m) * (1 + q (exp λ - 1))^m`.
More concretely, with `λ = log 2`, `1 + q ≤ exp q`, so for `q ≤ t / 4`:
`P(count ≥ a) ≤ (2⁻¹)^a * exp(∑_i q_i)`. -/
theorem tsum_geoWeight_prod_blocks {ι : Type} [DecidableEq ι] (J : Finset ι)
    (B : ι → Finset ℕ) (hB_prime : ∀ i ∈ J, ∀ p ∈ B i, Nat.Prime p)
    (hB_disj : Set.PairwiseDisjoint (J : Set ι) B) (h : ι → ℕ → ℝ≥0∞) :
    ∑' m : ℕ, geoWeight (J.biUnion B) m * ∏ i ∈ J, h i (restrictSmooth (B i) m) =
      ∏ i ∈ J, ∑' a : ℕ, geoWeight (B i) a * h i a := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp_rw [Finset.biUnion_empty, Finset.prod_empty, mul_one, geoWeight_empty, tsum_ite_eq]
  | insert i K hiK ih =>
    have hBi : ∀ p ∈ B i, Nat.Prime p := hB_prime i (Finset.mem_insert_self i K)
    have hK_prime : ∀ j ∈ K, ∀ p ∈ B j, Nat.Prime p := fun j hj => hB_prime j (Finset.mem_insert_of_mem hj)
    have hBK : ∀ p ∈ K.biUnion B, Nat.Prime p := fun p hp => by
      rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩; exact hK_prime j hj p hpj
    have hK_disj : Set.PairwiseDisjoint (K : Set ι) B := hB_disj.subset (by simp)
    have hdisj : Disjoint (B i) (K.biUnion B) := by
      refine Finset.disjoint_left.mpr fun p hpi hpK => ?_
      rcases Finset.mem_biUnion.mp hpK with ⟨j, hj, hpj⟩
      have hne : i ≠ j := fun heq => hiK (heq ▸ hj)
      exact Finset.disjoint_left.mp (hB_disj (by simp) (by simp [hj]) hne) hpi hpj
    rw [Finset.biUnion_insert, Finset.prod_insert hiK, tsum_geoWeight_union hBi hBK hdisj]
    have hstep : ∀ a : ℕ, (∑' b : ℕ, geoWeight (B i) a * geoWeight (K.biUnion B) b *
          ∏ j ∈ insert i K, h j (restrictSmooth (B j) (a * b))) =
        (geoWeight (B i) a * h i a) *
          ∑' b : ℕ, geoWeight (K.biUnion B) b * ∏ j ∈ K, h j (restrictSmooth (B j) b) := by
      intro a
      by_cases ha : IsSmooth (B i) a
      · rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun b => ?_
        by_cases hb : IsSmooth (K.biUnion B) b
        · rw [Finset.prod_insert hiK]
          have hri : restrictSmooth (B i) (a * b) = a := by
            have := (isSmooth_sdiff_of_eq_mul (S := B i ∪ K.biUnion B) Finset.subset_union_left ha
              ((Finset.union_sdiff_cancel_left hdisj).symm ▸ hb)).1
            exact this
          have hrK : ∀ j ∈ K, restrictSmooth (B j) (a * b) = restrictSmooth (B j) b := by
            intro j hj
            unfold restrictSmooth
            refine Finset.prod_congr rfl fun p hp => ?_
            have hp_not : p ∉ B i := Finset.disjoint_right.mp hdisj (Finset.mem_biUnion.mpr ⟨j, hj, hp⟩)
            rw [Nat.factorization_mul ha.1.ne' hb.1.ne', add_apply,
              factorization_eq_zero_of_not_mem ha hp_not, zero_add]
          rw [hri, Finset.prod_congr rfl (fun j hj => by rw [hrK j hj])]; ring
        · simp [geoWeight, hb]
      · simp [geoWeight, ha]
    simp_rw [hstep, ENNReal.tsum_mul_right, ih hK_prime hK_disj]

end Erdos25Geo
