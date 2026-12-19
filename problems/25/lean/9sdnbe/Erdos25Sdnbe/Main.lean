/-
Copyright 2026 Formalization of Erdős Problem 25 Submission 9sdnbe (Main Theorem & Reduction).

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

public import Erdos25Sdnbe.Density
public import Erdos25Sdnbe.Induct

import Erdos25Sdnbe.Sieve
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 1 Reduction and Main Theorems for Erdős Problem #25 (`25/9sdnbe`)

Completes the unconditional formalization of DotCSV's partial-result submission `25/9sdnbe`
(*Logarithmic density with finitely many exceptional primes per congruence*, 18 December 2026)
by combining `mainInd_all` (equation `(3)` from `Erdos25Sdnbe.Induct`) with the Section 1
reduction:

1. **Unit-average & periodic-density bridge**: `jointExp_le_periodicDensity` shows by induction on
   a finite set of primes `S` that the joint geometric-valuation and Haar-unit probability of any
   exact-valuation predicate is bounded above by the periodic density modulo `∏_{p ∈ S} p^{E + D_p}`
   of any residue predicate it implies.
2. **Factor-`2^k` relaxation**: `expF_le_two_pow_mul_exact` assigns each `(T, ξ)` its first
   eligible tuple `e₀` in a fixed order and drops the valuations of `T` on `e₀.supp` to `r_p`,
   showing `expF X k b ≤ 2^k * expFExact X k b`.
3. **Prime-power tail discard**: `nuX_bad_prime_pow_le` discards moduli `q ≤ X` divisible by some
   prime power `p^a > (log X)^4` (`a ≥ 2`) via `prime_power_tail_le`, contributing `≤ 40 / log X`.
4. **Mod-`F` shift & Markov averaging**: `single_system_vanishing_tail` fixes a prefix through `Y`
   of period `F = (truncQ Q Y).lcm id`, shifts each uncovered residue `0 ≤ x < F` via
   `n = x + F * v`, constructs local centers `(h - x) / F` (and `0` where non-integral), picks a
   negative integer representative `-c_x` (`c_x ≥ 1`) via `exists_neg_crt`, splits each compatible
   transformed modulus `q' = q / gcd(q, F)` into its ordinary factor and a valid tuple `e` of size
   `≤ k`, and applies Markov's inequality together with `mainInd_all k`.
5. **Main theorems & `k = 0` corollaries**: single-center and finite-union (with possibly distinct
   profinite centers `hs : Fin m → ProfiniteInt` and exception counts `ks : Fin m → ℕ`) theorems for
   logarithmic density, survivor logarithmic density `1 - μ(U)`, and lower natural density `μ(U)`,
   plus the `k = 0` pairwise-compatibility corollaries recovering the main theorem of `25/4g4rzh`.

Note: this proves the partial result of `25/9sdnbe` unconditionally; unbounded `k` (full Erdős
problem #25) remains open.
-/

@[expose] public section

open scoped BigOperators ENNReal Classical
open Filter Topology
open Erdos25Arith Erdos25Smooth Erdos25Geo Erdos25SdnbeDensity Erdos25SdnbeSieve
open Erdos25SdnbeUnits Erdos25SdnbeModel Erdos25SdnbeInduct

namespace Erdos25SdnbeMain

/-! ### 1. Elementary prime-power & factorization helpers -/

private lemma ennreal_sum_div {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) (c : ℝ≥0∞) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

private lemma ennreal_div_mul (a b c : ℝ≥0∞) (hb0 : b ≠ 0) (hbt : b ≠ ⊤) :
    a / (b * c) = a / c / b := by
  simp_rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hb0) (Or.inl hbt), mul_assoc, mul_comm b⁻¹]

private lemma nat_prod_dvd_of_coprime {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℕ} {n : ℕ}
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hdvd a (Finset.mem_insert_self a t))
      (ih (fun i hi j hj => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
          (fun i hi => hdvd i (Finset.mem_insert_of_mem hi)))
    have hcr : ∀ (u : Finset ι), (∀ j ∈ u, Nat.Coprime (f a) (f j)) → Nat.Coprime (f a) (∏ j ∈ u, f j) := by
      intro u
      induction u using Finset.induction_on with
      | empty => intro _; simp
      | insert b v hbv ihu =>
        intro hu; rw [Finset.prod_insert hbv]
        exact (hu b (Finset.mem_insert_self b v)).mul_right (ihu fun j hj => hu j (Finset.mem_insert_of_mem hj))
    exact hcr t fun j hj => hcop a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj) (fun h => hat (h ▸ hj))

private lemma coprime_prod_right {α : Type*} {s : Finset α} {f : α → ℕ} {a : ℕ}
    (h : ∀ i ∈ s, Nat.Coprime a (f i)) : Nat.Coprime a (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    rw [Finset.prod_insert hit]
    exact (h i (Finset.mem_insert_self i t)).mul_right
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma factorization_prod_pow {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (e : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ S, q ^ e q).factorization p = if p ∈ S then e p else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q T hqT ih =>
    have hq := hS q (Finset.mem_insert_self q T)
    have hT : ∀ r ∈ T, Nat.Prime r := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hTpos : 0 < ∏ r ∈ T, r ^ e r := Finset.prod_pos fun r hr => pow_pos (hT r hr).pos _
    rw [Finset.prod_insert hqT, Nat.factorization_mul (pow_pos hq.pos _).ne' hTpos.ne',
      add_apply, hq.factorization_pow, ih hT]
    by_cases hpq : p = q
    · subst hpq
      simp [hqT]
    · simp [hpq]

private lemma isSmooth_prod_pow {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (e : ℕ → ℕ) :
    IsSmooth S (∏ p ∈ S, p ^ e p) := by
  refine ⟨Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _, fun p hp => ?_⟩
  obtain ⟨q, hq, hpq⟩ := Prime.exists_mem_finset_dvd (Nat.prime_of_mem_primeFactors hp).prime
    (Nat.dvd_of_mem_primeFactors hp)
  have hpr := Nat.prime_of_mem_primeFactors hp
  rwa [(Nat.prime_dvd_prime_iff_eq hpr (hS q hq)).mp (hpr.dvd_of_dvd_pow hpq)]

private lemma dvd_restrictSmooth_iff {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {d m : ℕ} (hd : IsSmooth S d) (hm : 1 ≤ m) :
    d ∣ restrictSmooth S m ↔ d ∣ m := by
  have hr_pos : 0 < restrictSmooth S m := restrictSmooth_pos hS m
  rw [← Nat.factorization_le_iff_dvd hd.1.ne' hr_pos.ne',
      ← Nat.factorization_le_iff_dvd hd.1.ne' (by omega)]
  constructor <;> intro h p
  · have hp0 := h p
    rw [factorization_restrictSmooth hS] at hp0
    by_cases hpS : p ∈ S
    · simpa [hpS] using hp0
    · rw [factorization_eq_zero_of_not_mem hd hpS]; exact Nat.zero_le _
  · rw [factorization_restrictSmooth hS]
    split_ifs with hpS
    · exact h p
    · rw [factorization_eq_zero_of_not_mem hd hpS]

private lemma factorization_lt_self {n p : ℕ} (hn : 1 ≤ n) : n.factorization p < n := by
  by_cases hp : p ∈ n.primeFactors
  · have hpr := Nat.prime_of_mem_primeFactors hp
    have h1 : 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hpr.two_le _
    have h2 : p ^ n.factorization p ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
    exact (Nat.lt_two_pow_self).trans_le (h1.trans h2)
  · by_cases hpr : Nat.Prime p
    · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hp (Nat.mem_primeFactors.mpr ⟨hpr, hd, by omega⟩))]
      exact hn
    · rw [Nat.factorization_eq_zero_of_not_prime n hpr]; exact hn

private lemma int_modEq_of_prime_pow {q : ℕ} (hq : 1 ≤ q) {x y : ℤ}
    (h : ∀ p ∈ q.primeFactors, x ≡ y [ZMOD ((p ^ q.factorization p : ℕ) : ℤ)]) :
    x ≡ y [ZMOD (q : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  have hprod := Nat.prod_factorization_pow_eq_self (by omega : q ≠ 0)
  rw [Finsupp.prod, Nat.support_factorization] at hprod
  rw [← hprod, Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime ?_ fun p hp => Int.modEq_iff_dvd.mp (h p hp)
  intro p₁ h₁ p₂ h₂ hne
  exact Int.isCoprime_iff_gcd_eq_one.mpr
    (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors h₁)
      (Nat.prime_of_mem_primeFactors h₂)).mpr hne).pow _ _)

private lemma nat_modEq_of_prime_pow {q : ℕ} (hq : 1 ≤ q) {x y : ℕ}
    (h : ∀ p ∈ q.primeFactors, x % p ^ q.factorization p = y % p ^ q.factorization p) :
    x % q = y % q := by
  have hz : (x : ℤ) ≡ (y : ℤ) [ZMOD (q : ℤ)] :=
    int_modEq_of_prime_pow hq fun p hp => by exact_mod_cast (show x ≡ y [MOD p ^ q.factorization p] from h p hp)
  exact_mod_cast hz

private lemma pow_dvd_of_mod_eq_mul {p a d y u : ℕ} (hmod : y % p ^ (a + d) = p ^ a * u) :
    p ^ a ∣ y := by
  have h1 := Nat.div_add_mod y (p ^ (a + d))
  rw [hmod] at h1
  rw [← h1]
  exact dvd_add ((pow_dvd_pow p (Nat.le_add_right a d)).mul_right _) (dvd_mul_right _ _)

/-! ### 2. Unit average and exact periodic-density upper bound -/

/-- Uniform average of `G : (ℕ → ℕ) → ℝ≥0∞` over `∏_{p ∈ S} unitSet p (D p)`. -/
private noncomputable def unitAvg (S : Finset ℕ) (D : ℕ → ℕ) (G : (ℕ → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ ξ : (∀ p : {q // q ∈ S}, {u // u ∈ unitSet p.val (D p.val)}),
    G (fun q => if hq : q ∈ S then (ξ ⟨q, hq⟩).val else 0)) /
  ((∏ p ∈ S, (unitSet p (D p)).card : ℕ) : ℝ≥0∞)

private lemma unitAvg_empty (D : ℕ → ℕ) (G : (ℕ → ℕ) → ℝ≥0∞) :
    unitAvg ∅ D G = G (fun _ => 0) := by
  unfold unitAvg
  simp only [Finset.prod_empty, Nat.cast_one, div_one]
  let ξ₀ : ∀ p : {q // q ∈ (∅ : Finset ℕ)}, {u // u ∈ unitSet p.val (D p.val)} :=
    fun p => absurd p.property (Finset.notMem_empty _)
  have huniv : (Finset.univ : Finset (∀ p : {q // q ∈ (∅ : Finset ℕ)}, _)) = {ξ₀} := by
    ext ξ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext p; exact absurd p.property (Finset.notMem_empty _)
  rw [huniv, Finset.sum_singleton]
  exact congrArg G (funext fun q => dite_eq_right_of_eq_false (eq_false (Finset.notMem_empty q)))

private lemma unitAvg_insert {S : Finset ℕ} {p : ℕ} (hpS : p ∉ S) (D : ℕ → ℕ)
    (G : (ℕ → ℕ) → ℝ≥0∞) :
    unitAvg (insert p S) D G =
      (∑ u : {u // u ∈ unitSet p (D p)},
        unitAvg S D (fun ξ => G (Function.update ξ p u.val))) /
      ((unitSet p (D p)).card : ℝ≥0∞) := by
  unfold unitAvg
  let A := {u // u ∈ unitSet p (D p)}
  let B := ∀ r : {q // q ∈ S}, {u // u ∈ unitSet r.val (D r.val)}
  let C := ∀ r : {q // q ∈ insert p S}, {u // u ∈ unitSet r.val (D r.val)}
  let e : C ≃ A × B :=
    { toFun := fun ξ =>
        (ξ ⟨p, Finset.mem_insert_self p S⟩, fun r => ξ ⟨r.val, Finset.mem_insert_of_mem r.property⟩)
      invFun := fun ⟨u, ξ⟩ r =>
        if h : r.val = p then
          ⟨u.val, by rw [h]; exact u.property⟩
        else
          ξ ⟨r.val, (Finset.mem_insert.mp r.property).resolve_left h⟩
      left_inv := fun ξ => by
        funext r
        by_cases h : r.val = p
        · cases r with | mk rv hr =>
          dsimp at h; subst h; simp
        · simp [h]
      right_inv := fun ⟨u, ξ⟩ => by
        apply Prod.ext
        · ext; simp
        · funext r
          have hr : r.val ≠ p := fun h => hpS (h ▸ r.property)
          simp [hr] }
  have hsum : (∑ ξ : C, G (fun q => if hq : q ∈ insert p S then (ξ ⟨q, hq⟩).val else 0)) =
      ∑ u : A, ∑ ξ : B, G (Function.update (fun q => if hq : q ∈ S then (ξ ⟨q, hq⟩).val else 0) p u.val) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun ξ => ?_
    congr 1; funext q
    by_cases hqp : q = p
    · subst hqp; simp [e]
    · by_cases hqS : q ∈ S
      · have hqi : q ∈ insert p S := Finset.mem_insert_of_mem hqS
        simp [e, hqp, hqS, hqi]
      · have hqi : q ∉ insert p S := by simp [hqp, hqS]
        simp [e, hqp, hqS, hqi]
  by_cases hcp : (unitSet p (D p)).card = 0
  · have hsum0 : (∑ ξ : C, G fun q => if hq : q ∈ insert p S then (ξ ⟨q, hq⟩).val else 0) = 0 :=
      Finset.sum_eq_zero fun ξ _ =>
        absurd (Finset.card_pos.mpr ⟨(ξ ⟨p, Finset.mem_insert_self p S⟩).val,
          (ξ ⟨p, Finset.mem_insert_self p S⟩).property⟩) (by dsimp only; omega)
    have hsum0' : (∑ u : A, unitAvg S D fun ξ => G (Function.update ξ p u.val)) = 0 :=
      Finset.sum_eq_zero fun u _ =>
        absurd (Finset.card_pos.mpr ⟨u.val, u.property⟩) (by omega)
    change (∑ ξ : C, G fun q => if hq : q ∈ insert p S then (ξ ⟨q, hq⟩).val else 0) / _ =
      (∑ u : A, unitAvg S D fun ξ => G (Function.update ξ p u.val)) / _
    rw [hsum0, hsum0', ENNReal.zero_div, ENNReal.zero_div]
  · rw [hsum, ← ennreal_sum_div, Finset.prod_insert hpS, Nat.cast_mul,
        ennreal_div_mul _ _ _ (Nat.cast_ne_zero.mpr hcp) (ENNReal.natCast_ne_top _)]

private lemma unitAvg_mono {S : Finset ℕ} {D : ℕ → ℕ} {G₁ G₂ : (ℕ → ℕ) → ℝ≥0∞}
    (h : ∀ ξ, (∀ p ∈ S, ξ p ∈ unitSet p (D p)) → G₁ ξ ≤ G₂ ξ) :
    unitAvg S D G₁ ≤ unitAvg S D G₂ := by
  unfold unitAvg
  refine ENNReal.div_le_div_right (Finset.sum_le_sum fun ξ _ => ?_) _
  exact h _ fun p hp => by simp [hp]

private lemma unitAvg_congr {S : Finset ℕ} {D : ℕ → ℕ} {G₁ G₂ : (ℕ → ℕ) → ℝ≥0∞}
    (h : ∀ ξ, (∀ p ∈ S, ξ p ∈ unitSet p (D p)) → G₁ ξ = G₂ ξ) :
    unitAvg S D G₁ = unitAvg S D G₂ :=
  le_antisymm (unitAvg_mono fun ξ hξ => (h ξ hξ).le) (unitAvg_mono fun ξ hξ => (h ξ hξ).ge)

private lemma unitAvg_const {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {D : ℕ → ℕ}
    (hD : ∀ p ∈ S, 1 ≤ D p) (c : ℝ≥0∞) :
    unitAvg S D (fun _ => c) = c := by
  unfold unitAvg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi]
  have hcard : (∏ i : {q // q ∈ S}, Fintype.card {u // u ∈ unitSet i.val (D i.val)}) =
      ∏ p ∈ S, (unitSet p (D p)).card := by
    simp_rw [Fintype.card_coe]
    exact Finset.prod_coe_sort S (fun p => (unitSet p (D p)).card)
  rw [hcard]
  have hpos : 0 < ∏ p ∈ S, (unitSet p (D p)).card :=
    Finset.prod_pos fun p hp => by rw [card_unitSet (hS p hp) (hD p hp)]; exact Nat.totient_pos.mpr (pow_pos (hS p hp).pos _)
  rw [mul_comm, ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)]

private lemma geoProb_div_card_unitSet {p D E a : ℕ} (hp : Nat.Prime p) (hD : 1 ≤ D) (ha : a < E) :
    geoProb p a / ((unitSet p D).card : ℝ≥0∞) =
      ((p ^ (E - a) : ℕ) : ℝ≥0∞) / ((p ^ (E + D) : ℕ) : ℝ≥0∞) := by
  rw [card_unitSet hp hD, Nat.totient_prime_pow hp (by omega)]
  unfold geoProb
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have htot_eq : ((p ^ (D - 1) * (p - 1) : ℕ) : ℝ) = (p : ℝ) ^ D * (1 - (p : ℝ)⁻¹) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
    have hD1 : D - 1 + 1 = D := by omega
    conv_rhs => rw [← hD1, pow_succ]
    field_simp
  have htot_pos : (0 : ℝ) < ((p ^ (D - 1) * (p - 1) : ℕ) : ℝ) := by
    rw [htot_eq]; exact mul_pos (pow_pos hp_pos D) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp_gt1))
  rw [← ENNReal.ofReal_natCast (p ^ (D - 1) * (p - 1)),
      ← ENNReal.ofReal_div_of_pos htot_pos,
      ← ENNReal.ofReal_natCast (p ^ (E - a)),
      ← ENNReal.ofReal_natCast (p ^ (E + D)),
      ← ENNReal.ofReal_div_of_pos (by exact_mod_cast pow_pos hp.pos (E + D))]
  congr 1
  rw [htot_eq, Nat.cast_pow, Nat.cast_pow]
  have hexp : (p : ℝ) ^ (E + D) = (p : ℝ) ^ (E - a) * (p : ℝ) ^ a * (p : ℝ) ^ D := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel ha.le]
  rw [hexp, inv_pow]
  have h1m : 1 - (p : ℝ)⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp_gt1)).ne'
  field_simp

private lemma tsum_geoProb_tail_eq_div {p D E : ℕ} (hp : Nat.Prime p) :
    (∑' a : ℕ, if E ≤ a then geoProb p a else 0) =
      ((p ^ D : ℕ) : ℝ≥0∞) / ((p ^ (E + D) : ℕ) : ℝ≥0∞) := by
  rw [tsum_geoProb_tail hp.two_le E,
      ← ENNReal.ofReal_natCast (p ^ D),
      ← ENNReal.ofReal_natCast (p ^ (E + D)),
      ← ENNReal.ofReal_div_of_pos (by exact_mod_cast pow_pos hp.pos (E + D))]
  congr 1
  rw [Nat.cast_pow, Nat.cast_pow, pow_add, inv_pow]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp

/-- Local matching between a residue `x` and `(a, z)` at prime `p` with valuation cap `E`
and unit precision `D`. -/
private def localEq (p E D x a z : ℕ) : Prop :=
  if a < E then x % p ^ (a + D) = p ^ a * z else p ^ E ∣ x

/-- For any finite set of primes `S`, valuation cutoff `E`, precisions `D p ≥ 1`, if an event
`P T ξ` implies a residue predicate `R x` whenever `x` matches `(T, ξ)` locally on `S`, then the
joint `(T, ξ)` probability of `P` is at most the periodic density of `R` modulo
`∏_{p ∈ S} p^{E + D p}`. -/
private lemma jointExp_le_periodicDensity {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (E : ℕ) (D : ℕ → ℕ) (hD : ∀ p ∈ S, 1 ≤ D p)
    (P : ℕ → (ℕ → ℕ) → Prop) (R : ℕ → Prop)
    (hPR : ∀ x T ξ, IsSmooth S T → (∀ p ∈ S, ξ p ∈ unitSet p (D p)) →
      (∀ p ∈ S, localEq p E (D p) x (T.factorization p) (ξ p)) → P T ξ → R x) :
    (∑' T : ℕ, geoWeight S T * unitAvg S D (fun ξ => if P T ξ then (1 : ℝ≥0∞) else 0)) ≤
      (((Finset.range (∏ p ∈ S, p ^ (E + D p))).filter R).card : ℝ≥0∞) /
        ((∏ p ∈ S, p ^ (E + D p) : ℕ) : ℝ≥0∞) := by
  revert P R
  induction S using Finset.induction_on with
  | empty =>
    intro P R hPR
    simp only [unitAvg_empty, Finset.prod_empty, Finset.range_one, Nat.cast_one, div_one]
    have hrew : (fun T : ℕ => geoWeight ∅ T * (if P T (fun _ => 0) then (1 : ℝ≥0∞) else 0)) =
        fun T => if T = 1 then (if P 1 (fun _ => 0) then 1 else 0) else 0 := by
      funext T; rw [geoWeight_empty]; by_cases hT : T = 1 <;> simp [hT]
    rw [hrew, tsum_ite_eq]
    by_cases hP1 : P 1 (fun _ => 0)
    · have hR0 : R 0 := hPR 0 1 (fun _ => 0) (isSmooth_one ∅)
        (fun _ h => absurd h (Finset.notMem_empty _))
        (fun _ h => absurd h (Finset.notMem_empty _)) hP1
      simp [hP1, Finset.filter_singleton, hR0]
    · simp [hP1]
  | insert p T hpT ih =>
    intro P R hPR
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hDp : 1 ≤ D p := hD p (Finset.mem_insert_self p T)
    have hDT : ∀ q ∈ T, 1 ≤ D q := fun q hq => hD q (Finset.mem_insert_of_mem hq)
    let Mp : ℕ := p ^ (E + D p)
    let MT : ℕ := ∏ q ∈ T, q ^ (E + D q)
    have hMp_pos : 0 < Mp := pow_pos hp.pos _
    have hMT_pos : 0 < MT := Finset.prod_pos fun q hq => pow_pos (hT q hq).pos _
    have hcop : Nat.Coprime Mp MT :=
      coprime_prod_right fun q hq =>
        ((Nat.coprime_primes hp (hT q hq)).mpr (fun heq => hpT (heq ▸ hq))).pow _ _
    let crt : ℕ → ℕ → ℕ := fun u w => (Nat.chineseRemainder hcop u w).val
    -- Slice `J a u` for `a : ℕ` and `u ∈ unitSet p (D p)`
    let J : ℕ → ℕ → ℝ≥0∞ := fun a u =>
      ∑' m : ℕ, geoWeight T m *
        unitAvg T D (fun ξ => if P (p ^ a * m) (Function.update ξ p u) then 1 else 0)
    -- Step 1: rewrite LHS via `tsum_geoWeight_insert` and `unitAvg_insert`
    have hlhs : (∑' m : ℕ, geoWeight (insert p T) m *
          unitAvg (insert p T) D (fun ξ => if P m ξ then 1 else 0)) =
        ∑' a : ℕ, geoProb p a *
          ((∑ u : {u // u ∈ unitSet p (D p)}, J a u.val) / ((unitSet p (D p)).card : ℝ≥0∞)) := by
      rw [tsum_geoWeight_insert hp hpT hT]
      refine tsum_congr fun a => ?_
      congr 1
      simp_rw [unitAvg_insert hpT, div_eq_mul_inv, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
      simp_rw [ENNReal.tsum_mul_right, ← Finset.sum_mul]
      rfl
    -- Step 2: IH bound for any `(a, u)` and `u₀` matching `localEq p E (D p) u₀ a u`
    let sliceCard : ℕ → ℕ := fun u₀ => ((Finset.range MT).filter (fun w => R (crt u₀ w))).card
    have hJ_le : ∀ a (u : ℕ), u ∈ unitSet p (D p) → ∀ u₀ : ℕ,
        localEq p E (D p) u₀ a u → J a u ≤ (sliceCard u₀ : ℝ≥0∞) / (MT : ℝ≥0∞) := by
      intro a u hu u₀ hloc_p
      refine ih hT hDT (fun m ξ => P (p ^ a * m) (Function.update ξ p u))
        (fun w => R (crt u₀ w)) fun w m ξ hm hξ hloc_T hP => ?_
      have hcr := (Nat.chineseRemainder hcop u₀ w).property
      refine hPR (crt u₀ w) (p ^ a * m) (Function.update ξ p u) ?_ ?_ ?_ hP
      · rw [Finset.insert_eq]; exact isSmooth_mul (isSmooth_pow_prime hp a) hm
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqT
        · simpa using hu
        · have hqp : q ≠ p := fun h => hpT (h ▸ hqT)
          simpa [hqp] using hξ q hqT
      · intro q hq
        have hfac : (p ^ a * m).factorization q = (p ^ a).factorization q + m.factorization q := by
          rw [Nat.factorization_mul (pow_pos hp.pos _).ne' hm.1.ne', add_apply]
        rcases Finset.mem_insert.mp hq with hqp | hqT
        · rw [hqp] at hfac ⊢
          have hmf : m.factorization p = 0 := factorization_eq_zero_of_not_mem hm hpT
          rw [hfac, hp.factorization_pow, Finsupp.single_eq_same, hmf, add_zero, Function.update_self]
          unfold localEq at hloc_p ⊢
          split_ifs at hloc_p ⊢ with ha
          · rw [← Nat.mod_mod_of_dvd (crt u₀ w) (pow_dvd_pow p (by omega : a + D p ≤ E + D p)),
                hcr.1, Nat.mod_mod_of_dvd u₀ (pow_dvd_pow p (by omega : a + D p ≤ E + D p))]
            exact hloc_p
          · exact (Nat.ModEq.dvd_iff (hcr.1.of_dvd (pow_dvd_pow p (by omega : E ≤ E + D p))) dvd_rfl).mpr hloc_p
        · have hqp : q ≠ p := fun h => hpT (h ▸ hqT)
          have hsq : (Finsupp.single p a) q = 0 := by simp [hqp]
          rw [hfac, hp.factorization_pow, hsq, zero_add,
              Function.update_of_ne hqp]
          have hqD : q ^ (E + D q) ∣ MT := Finset.dvd_prod_of_mem (fun r => r ^ (E + D r)) hqT
          have hlq := hloc_T q hqT
          unfold localEq at hlq ⊢
          split_ifs at hlq ⊢ with ha
          · have hd : q ^ (m.factorization q + D q) ∣ MT :=
              (pow_dvd_pow q (by omega : m.factorization q + D q ≤ E + D q)).trans hqD
            rw [← Nat.mod_mod_of_dvd (crt u₀ w) hd, hcr.2, Nat.mod_mod_of_dvd w hd]
            exact hlq
          · have hd : q ^ E ∣ MT := (pow_dvd_pow q (by omega : E ≤ E + D q)).trans hqD
            exact (Nat.ModEq.dvd_iff (hcr.2.of_dvd hd) dvd_rfl).mpr hlq
    -- Step 3: partition `range Mp` into `S_low a u` (`a < E, u ∈ unitSet p (D p)`) and `S_high`
    let Slow : ℕ → ℕ → Finset ℕ := fun a u =>
      (Finset.range Mp).filter (fun u₀ => u₀ % p ^ (a + D p) = p ^ a * u)
    let Shigh : Finset ℕ := (Finset.range Mp).filter (fun u₀ => p ^ E ∣ u₀)
    have hSlow_card : ∀ a < E, ∀ u ∈ unitSet p (D p), (Slow a u).card = p ^ (E - a) := by
      intro a ha u hu
      have hu_lt : u < p ^ D p := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      rw [← Finset.card_range (p ^ (E - a))]
      refine (Finset.card_bij (fun t _ => p ^ a * u + p ^ (a + D p) * t) ?_ ?_ ?_).symm
      · intro t ht
        have ht_lt := Finset.mem_range.mp ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · have h1 : p ^ a * u < p ^ (a + D p) := by
            rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hu_lt (pow_pos hp.pos _)
          have h2 : p ^ (a + D p) * (t + 1) ≤ Mp := by
            dsimp [Mp]; conv_rhs => rw [show E + D p = (a + D p) + (E - a) by omega, pow_add]
            exact Nat.mul_le_mul_left (p ^ (a + D p)) ht_lt
          rw [mul_add, mul_one] at h2; omega
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
          rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hu_lt (pow_pos hp.pos _)
      · intro t₁ _ t₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (Nat.add_left_cancel heq)
      · intro u₀ hu₀
        rcases Finset.mem_filter.mp hu₀ with ⟨hu₀r, hu₀m⟩
        refine ⟨u₀ / p ^ (a + D p), Finset.mem_range.mpr ?_, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← pow_add,
              show E - a + (a + D p) = E + D p by omega]
          exact Finset.mem_range.mp hu₀r
        · rw [← hu₀m, add_comm, Nat.div_add_mod]
    have hShigh_card : Shigh.card = p ^ D p := by
      rw [← Finset.card_range (p ^ D p)]
      refine (Finset.card_bij (fun t _ => p ^ E * t) ?_ ?_ ?_).symm
      · intro t ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right _ _⟩
        dsimp [Mp]; rw [pow_add]
        exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp ht) (pow_pos hp.pos _)
      · intro t₁ _ t₂ _ heq; exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) heq
      · intro u₀ hu₀
        rcases Finset.mem_filter.mp hu₀ with ⟨hu₀r, ⟨t, rfl⟩⟩
        refine ⟨t, Finset.mem_range.mpr ?_, rfl⟩
        have := Finset.mem_range.mp hu₀r; dsimp [Mp] at this; rw [pow_add] at this
        exact Nat.lt_of_mul_lt_mul_left this
    -- Step 4: split `tsum` over `a` into `a < E` and `E ≤ a`
    have hlow_term : ∀ a < E, ∀ u ∈ unitSet p (D p),
        geoProb p a / ((unitSet p (D p)).card : ℝ≥0∞) * J a u ≤
          (∑ u₀ ∈ Slow a u, (sliceCard u₀ : ℝ≥0∞)) / ((Mp * MT : ℕ) : ℝ≥0∞) := by
      intro a ha u hu
      have hsc_pos : 0 < p ^ (E - a) := pow_pos hp.pos _
      have hsum_ge : ((p ^ (E - a) : ℕ) : ℝ≥0∞) * J a u ≤
          (∑ u₀ ∈ Slow a u, (sliceCard u₀ : ℝ≥0∞)) / (MT : ℝ≥0∞) := by
        rw [← hSlow_card a ha u hu, ← nsmul_eq_mul, ← Finset.sum_const, ennreal_sum_div]
        exact Finset.sum_le_sum fun u₀ hu₀ => hJ_le a u hu u₀ (by
          simp [localEq, ha, (Finset.mem_filter.mp hu₀).2])
      dsimp only [Mp]
      rw [geoProb_div_card_unitSet hp hDp ha, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
          Nat.cast_mul, ennreal_div_mul _ _ _ (Nat.cast_ne_zero.mpr (pow_pos hp.pos _).ne') (ENNReal.natCast_ne_top _)]
      exact ENNReal.div_le_div_right hsum_ge _
    have hlow_sum : (∑ a ∈ Finset.range E, geoProb p a *
          ((∑ u : {u // u ∈ unitSet p (D p)}, J a u.val) / ((unitSet p (D p)).card : ℝ≥0∞))) ≤
        (∑ u₀ ∈ (Finset.range E ×ˢ unitSet p (D p)).biUnion (fun au => Slow au.1 au.2),
          (sliceCard u₀ : ℝ≥0∞)) / ((Mp * MT : ℕ) : ℝ≥0∞) := by
      rw [Finset.sum_biUnion]
      · rw [Finset.sum_product, ennreal_sum_div]
        refine Finset.sum_le_sum fun a ha => ?_
        have hl : geoProb p a * ((∑ u : {u // u ∈ unitSet p (D p)}, J a u.val) / ((unitSet p (D p)).card : ℝ≥0∞)) =
            ∑ u : {u // u ∈ unitSet p (D p)}, geoProb p a / ((unitSet p (D p)).card : ℝ≥0∞) * J a u.val := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hl, ennreal_sum_div, ← Finset.sum_coe_sort (unitSet p (D p))]
        exact Finset.sum_le_sum fun u _ => hlow_term a (Finset.mem_range.mp ha) u.val u.property
      · rintro ⟨a₁, u₁⟩ h₁ ⟨a₂, u₂⟩ h₂ hne
        rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
        refine Finset.disjoint_left.mpr fun u₀ m₁ m₂ => hne ?_
        have c₁ := (cong_prime_pow_iff hp hDp h₁.2).mp (Finset.mem_filter.mp m₁).2
        have c₂ := (cong_prime_pow_iff hp hDp h₂.2).mp (Finset.mem_filter.mp m₂).2
        have ha_eq : a₁ = a₂ := c₁.2.1.symm.trans c₂.2.1
        subst ha_eq
        exact Prod.ext rfl (c₁.2.2.symm.trans c₂.2.2)
    have hhigh_avg : ∀ a, E ≤ a →
        (∑ u : {u // u ∈ unitSet p (D p)}, J a u.val) / ((unitSet p (D p)).card : ℝ≥0∞) ≤
          (∑ u₀ ∈ Shigh, (sliceCard u₀ : ℝ≥0∞)) / ((p ^ D p : ℕ) : ℝ≥0∞) / (MT : ℝ≥0∞) := by
      intro a ha
      have hcard_pos : 0 < (unitSet p (D p)).card := by
        rw [card_unitSet hp hDp]; exact Nat.totient_pos.mpr (pow_pos hp.pos _)
      have hJu : ∀ u : {u // u ∈ unitSet p (D p)},
          J a u.val ≤ (∑ u₀ ∈ Shigh, (sliceCard u₀ : ℝ≥0∞)) / ((p ^ D p : ℕ) : ℝ≥0∞) / (MT : ℝ≥0∞) := by
        intro u
        have h1 : ((p ^ D p : ℕ) : ℝ≥0∞) * J a u.val ≤
            (∑ u₀ ∈ Shigh, (sliceCard u₀ : ℝ≥0∞)) / (MT : ℝ≥0∞) := by
          rw [← hShigh_card, ← nsmul_eq_mul, ← Finset.sum_const, ennreal_sum_div]
          exact Finset.sum_le_sum fun u₀ hu₀ => hJ_le a u.val u.property u₀ (by
            have hnot : ¬ a < E := by omega
            simp [localEq, hnot, (Finset.mem_filter.mp hu₀).2])
        rw [ENNReal.div_right_comm]
        exact (ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr (pow_pos hp.pos _).ne'))
          (Or.inl (ENNReal.natCast_ne_top _))).mpr (mul_comm (J a u.val) ((p ^ D p : ℕ) : ℝ≥0∞) ▸ h1)
      calc (∑ u : {u // u ∈ unitSet p (D p)}, J a u.val) / ((unitSet p (D p)).card : ℝ≥0∞)
          ≤ (∑ _u : {u // u ∈ unitSet p (D p)},
              (∑ u₀ ∈ Shigh, (sliceCard u₀ : ℝ≥0∞)) / ((p ^ D p : ℕ) : ℝ≥0∞) / (MT : ℝ≥0∞)) /
              ((unitSet p (D p)).card : ℝ≥0∞) :=
            ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ => hJu u) _
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
                mul_comm ((unitSet p (D p)).card : ℝ≥0∞),
                ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr hcard_pos.ne') (ENNReal.natCast_ne_top _)]
    have hhigh_sum : (∑' a : ℕ, if E ≤ a then geoProb p a *
          ((∑ u : {u // u ∈ unitSet p (D p)}, J a u.val) / ((unitSet p (D p)).card : ℝ≥0∞)) else 0) ≤
        (∑ u₀ ∈ Shigh, (sliceCard u₀ : ℝ≥0∞)) / ((Mp * MT : ℕ) : ℝ≥0∞) := by
      let B := (∑ u₀ ∈ Shigh, (sliceCard u₀ : ℝ≥0∞)) / ((p ^ D p : ℕ) : ℝ≥0∞) / (MT : ℝ≥0∞)
      calc _ ≤ ∑' a : ℕ, (if E ≤ a then geoProb p a else 0) * B := by
            refine tsum_le_tsum fun a => ?_
            split_ifs with ha
            · exact mul_le_mul_right (hhigh_avg a ha) _
            · simp
        _ = ((p ^ D p : ℕ) : ℝ≥0∞) / (Mp : ℝ≥0∞) * B := by
            rw [ENNReal.tsum_mul_right, tsum_geoProb_tail_eq_div hp]
        _ = (∑ u₀ ∈ Shigh, (sliceCard u₀ : ℝ≥0∞)) / ((Mp * MT : ℕ) : ℝ≥0∞) := by
            dsimp only [B, Mp]
            have hpD0 : ((p ^ D p : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp.pos _).ne'
            have hpDt : ((p ^ D p : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul,
                ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hMp_pos.ne')) (Or.inl (ENNReal.natCast_ne_top _))]
            calc _ = (((p ^ D p : ℕ) : ℝ≥0∞) * ((p ^ D p : ℕ) : ℝ≥0∞)⁻¹) *
                  ((∑ u₀ ∈ Shigh, (sliceCard u₀ : ℝ≥0∞)) * ((p ^ (E + D p) : ℕ) : ℝ≥0∞)⁻¹ * (MT : ℝ≥0∞)⁻¹) := by ring
              _ = _ := by rw [ENNReal.mul_inv_cancel hpD0 hpDt, one_mul]; ring
    have hsplit_tsum : (∑' a : ℕ, geoProb p a *
          ((∑ u : {u // u ∈ unitSet p (D p)}, J a u.val) / ((unitSet p (D p)).card : ℝ≥0∞))) =
        (∑ a ∈ Finset.range E, geoProb p a *
          ((∑ u : {u // u ∈ unitSet p (D p)}, J a u.val) / ((unitSet p (D p)).card : ℝ≥0∞))) +
        (∑' a : ℕ, if E ≤ a then geoProb p a *
          ((∑ u : {u // u ∈ unitSet p (D p)}, J a u.val) / ((unitSet p (D p)).card : ℝ≥0∞)) else 0) := by
      let g : ℕ → ℝ≥0∞ := fun a => geoProb p a *
        ((∑ u : {u // u ∈ unitSet p (D p)}, J a u.val) / ((unitSet p (D p)).card : ℝ≥0∞))
      change (∑' a : ℕ, g a) = (∑ a ∈ Finset.range E, g a) + (∑' a : ℕ, if E ≤ a then g a else 0)
      have hpw : g = fun a => (if a < E then g a else 0) + (if E ≤ a then g a else 0) := by
        funext a; by_cases h : a < E
        · have hne : ¬ E ≤ a := by omega
          simp [h, hne]
        · have hle : E ≤ a := by omega
          simp [h, hle]
      conv_lhs => rw [hpw]
      rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
          tsum_eq_sum (s := Finset.range E)]
      · congr 1; exact Finset.sum_congr rfl fun a ha => by simp [Finset.mem_range.mp ha]
      · intro a ha; have hlt : ¬ a < E := by simpa using ha
        simp [hlt]
    -- Step 5: recombine slices via CRT bijection
    have hdisj_lh : Disjoint ((Finset.range E ×ˢ unitSet p (D p)).biUnion (fun au => Slow au.1 au.2)) Shigh := by
      refine Finset.disjoint_left.mpr fun u₀ h1 h2 => ?_
      rcases Finset.mem_biUnion.mp h1 with ⟨⟨a, u⟩, hau, hu₀1⟩
      rcases Finset.mem_product.mp hau with ⟨ha, hu⟩
      have c := (cong_prime_pow_iff hp hDp hu).mp (Finset.mem_filter.mp hu₀1).2
      have hdv := (hp.pow_dvd_iff_le_factorization c.1).mp (Finset.mem_filter.mp h2).2
      have := Finset.mem_range.mp ha; omega
    have hsub_Mp : (Finset.range E ×ˢ unitSet p (D p)).biUnion (fun au => Slow au.1 au.2) ∪ Shigh ⊆
        Finset.range Mp := by
      intro u₀ hu₀
      rcases Finset.mem_union.mp hu₀ with h1 | h2
      · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h⟩; exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h2).1
    have hcrt_card : (∑ u₀ ∈ Finset.range Mp, sliceCard u₀) =
        ((Finset.range (Mp * MT)).filter R).card := by
      dsimp only [sliceCard]
      rw [← Finset.card_sigma]
      symm
      refine Finset.card_bij (fun x _ => ⟨x % Mp, x % MT⟩) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxlt, hRx⟩
        have hcr := (Nat.chineseRemainder hcop (x % Mp) (x % MT)).property
        have hlt := (Nat.chineseRemainder_lt_mul hcop (x % Mp) (x % MT) hMp_pos.ne' hMT_pos.ne')
        have heq : crt (x % Mp) (x % MT) = x :=
          Nat.ModEq.eq_of_lt_of_lt ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
            ⟨hcr.1.trans (Nat.mod_modEq x Mp), hcr.2.trans (Nat.mod_modEq x MT)⟩)
            hlt (Finset.mem_range.mp hxlt)
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, heq]
        exact ⟨Nat.mod_lt x hMp_pos, Nat.mod_lt x hMT_pos, hRx⟩
      · intro x₁ h₁ x₂ h₂ heq
        have m1 : x₁ % Mp = x₂ % Mp := congrArg Sigma.fst heq
        have m2 : x₁ % MT = x₂ % MT := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        exact Nat.ModEq.eq_of_lt_of_lt ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨m1, m2⟩)
          (Finset.mem_range.mp (Finset.mem_filter.mp h₁).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp h₂).1)
      · rintro ⟨u₀, w⟩ huw
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at huw
        rcases huw with ⟨hu₀, hw, hRuw⟩
        have hcr := (Nat.chineseRemainder hcop u₀ w).property
        have hlt := Nat.chineseRemainder_lt_mul hcop u₀ w hMp_pos.ne' hMT_pos.ne'
        refine ⟨crt u₀ w, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hRuw⟩, ?_⟩
        refine Sigma.ext ?_ (heq_of_eq ?_)
        · change crt u₀ w % Mp = u₀; exact Eq.trans hcr.1 (Nat.mod_eq_of_lt hu₀)
        · change crt u₀ w % MT = w; exact Eq.trans hcr.2 (Nat.mod_eq_of_lt hw)
    rw [Finset.prod_insert hpT]
    change _ ≤ (((Finset.range (Mp * MT)).filter R).card : ℝ≥0∞) / ((Mp * MT : ℕ) : ℝ≥0∞)
    rw [hlhs, hsplit_tsum]
    calc _ ≤ (∑ u₀ ∈ (Finset.range E ×ˢ unitSet p (D p)).biUnion (fun au => Slow au.1 au.2),
              (sliceCard u₀ : ℝ≥0∞)) / ((Mp * MT : ℕ) : ℝ≥0∞) +
            (∑ u₀ ∈ Shigh, (sliceCard u₀ : ℝ≥0∞)) / ((Mp * MT : ℕ) : ℝ≥0∞) :=
          add_le_add hlow_sum hhigh_sum
      _ = (∑ u₀ ∈ (Finset.range E ×ˢ unitSet p (D p)).biUnion (fun au => Slow au.1 au.2) ∪ Shigh,
            (sliceCard u₀ : ℝ≥0∞)) / ((Mp * MT : ℕ) : ℝ≥0∞) := by
          rw [← ENNReal.add_div, Finset.sum_union hdisj_lh]
      _ ≤ (∑ u₀ ∈ Finset.range Mp, (sliceCard u₀ : ℝ≥0∞)) / ((Mp * MT : ℕ) : ℝ≥0∞) :=
          ENNReal.div_le_div_right (Finset.sum_le_sum_of_subset hsub_Mp) _
      _ = (((Finset.range (Mp * MT)).filter R).card : ℝ≥0∞) / ((Mp * MT : ℕ) : ℝ≥0∞) := by
          rw [← Nat.cast_sum, hcrt_card]

/-! ### 3. Factor-`2^k` bridge from exact-valuation `fExact` to `expF` -/

private def unitMatchesFun (e : UnitTuple) (ξ : ℕ → ℕ) : Prop :=
  ∀ p ∈ e.supp, ξ p % p ^ e.dOf p = e.cOf p

private def fTestFun (X k : ℕ) (b : UnitTuple → ℕ → Bool) (T : ℕ) (ξ : ℕ → ℕ) : Prop :=
  ∃ e ∈ validTuples X k, e.Be ∣ T ∧ b e T = true ∧ unitMatchesFun e ξ

private def fExactFun (X k : ℕ) (b : UnitTuple → ℕ → Bool) (T : ℕ) (ξ : ℕ → ℕ) : Prop :=
  ∃ e ∈ validTuples X k, (∀ p ∈ e.supp, T.factorization p = e.rOf p) ∧
    b e T = true ∧ unitMatchesFun e ξ

private lemma tsum_geoWeight_dvd_prod_pow {E : Finset ℕ} (hE : ∀ p ∈ E, Nat.Prime p)
    (r : ℕ → ℕ) :
    (∑' B : ℕ, geoWeight E B * (if (∏ p ∈ E, p ^ r p) ∣ B then (1 : ℝ≥0∞) else 0)) =
      ∏ p ∈ E, ENNReal.ofReal (((p : ℝ)⁻¹) ^ r p) := by
  induction E using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, one_dvd, ↓reduceIte, mul_one, geoWeight_empty, tsum_ite_eq]
  | insert p T hpT ih =>
    have hp := hE p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hE q (Finset.mem_insert_of_mem hq)
    rw [tsum_geoWeight_insert hp hpT hT, Finset.prod_insert hpT]
    have hcop_fn : ∀ a B, IsSmooth T B →
        ((p ^ r p * ∏ q ∈ T, q ^ r q) ∣ p ^ a * B ↔ r p ≤ a ∧ (∏ q ∈ T, q ^ r q) ∣ B) := by
      intro a B hB
      have hcop1 : Nat.Coprime (p ^ r p) (∏ q ∈ T, q ^ r q) :=
        coprime_prod_right fun q hq => ((Nat.coprime_primes hp (hT q hq)).mpr (fun h => hpT (h ▸ hq))).pow _ _
      have hcop_pB : Nat.Coprime (p ^ r p) B :=
        (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => hpT (hB.2 p (Nat.mem_primeFactors.mpr ⟨hp, hd, hB.1.ne'⟩))) |>.pow_left _
      have hcop_ap : Nat.Coprime (∏ q ∈ T, q ^ r q) (p ^ a) :=
        (coprime_prod_right fun q hq => ((Nat.coprime_primes hp (hT q hq)).mpr (fun h => hpT (h ▸ hq))).pow _ _).symm
      have hmd : (p ^ r p * ∏ q ∈ T, q ^ r q) ∣ p ^ a * B ↔ p ^ r p ∣ p ^ a * B ∧ (∏ q ∈ T, q ^ r q) ∣ p ^ a * B :=
        ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩, fun ⟨h1, h2⟩ => hcop1.mul_dvd_of_dvd_of_dvd h1 h2⟩
      rw [hmd]
      exact ⟨fun ⟨h1, h2⟩ =>
        ⟨(Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hcop_pB.dvd_of_dvd_mul_right h1),
         hcop_ap.dvd_of_dvd_mul_left h2⟩,
        fun ⟨h1, h2⟩ =>
        ⟨(pow_dvd_pow p h1).mul_right B, h2.mul_left _⟩⟩
    have hinner : ∀ a : ℕ,
        (∑' B : ℕ, geoWeight T B * (if (p ^ r p * ∏ q ∈ T, q ^ r q) ∣ p ^ a * B then (1 : ℝ≥0∞) else 0)) =
        (if r p ≤ a then (1 : ℝ≥0∞) else 0) * ∏ q ∈ T, ENNReal.ofReal (((q : ℝ)⁻¹) ^ r q) := by
      intro a
      rw [← ih hT, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun B => ?_
      by_cases hB : IsSmooth T B
      · by_cases ha : r p ≤ a <;> by_cases hdv : (∏ q ∈ T, q ^ r q) ∣ B <;> simp [hcop_fn a B hB, ha, hdv]
      · simp [geoWeight, hB]
    simp_rw [hinner, ← mul_assoc, ENNReal.tsum_mul_right]
    rw [Finset.prod_insert hpT]
    congr 1
    rw [← tsum_geoProb_tail hp.two_le (r p)]
    exact tsum_congr fun a => by split_ifs <;> simp

private lemma sum_fTest_le_two_pow_fExact {X k : ℕ} {b : UnitTuple → ℕ → Bool}
    (hb : IsValidTest X k b) (ξ : ℕ → ℕ) :
    (∑' T : ℕ, geoWeight (Nat.primesLE X) T * (if fTestFun X k b T ξ then (1 : ℝ≥0∞) else 0)) ≤
      (2 : ℝ≥0∞) ^ k *
        (∑' T : ℕ, geoWeight (Nat.primesLE X) T * (if fExactFun X k b T ξ then (1 : ℝ≥0∞) else 0)) := by
  let S := Nat.primesLE X
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ hp => (Nat.mem_primesLE.mp hp).2
  let ι := (validTuples X k).equivFin
  let N := (validTuples X k).card
  let elig : UnitTuple → ℕ → Prop := fun e T =>
    e ∈ validTuples X k ∧ e.Be ∣ T ∧ b e T = true ∧ unitMatchesFun e ξ
  let win : Fin N → ℕ → Prop := fun i T =>
    IsSmooth S T ∧ elig (ι.symm i).val T ∧ ∀ j : Fin N, j < i → ¬ elig (ι.symm j).val T
  -- Each `T` with `IsSmooth S T ∧ fTestFun X k b T ξ` belongs to a unique `win i`
  have hcov : ∀ T : ℕ,
      geoWeight S T * (if fTestFun X k b T ξ then (1 : ℝ≥0∞) else 0) ≤
        ∑ i : Fin N, geoWeight S T * (if win i T then (1 : ℝ≥0∞) else 0) := by
    intro T
    by_cases hsm : IsSmooth S T
    · by_cases hf : fTestFun X k b T ξ
      · rcases hf with ⟨e, he, hBe, hb1, hum⟩
        let cand := (Finset.univ : Finset (Fin N)).filter (fun i => elig (ι.symm i).val T)
        have hne : cand.Nonempty := ⟨ι ⟨e, he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (⟨he, hBe, hb1, hum⟩ : elig e T)⟩⟩
        let i₀ := cand.min' hne
        have hi₀ : win i₀ T := ⟨hsm, (Finset.mem_filter.mp (Finset.min'_mem cand hne)).2,
          fun j hj hej => not_le_of_gt hj (Finset.min'_le cand j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej⟩))⟩
        have hf' : fTestFun X k b T ξ := ⟨e, he, hBe, hb1, hum⟩
        simp only [hf', ↓reduceIte, mul_one]
        let term : Fin N → ℝ≥0∞ := fun i => geoWeight S T * (if win i T then 1 else 0)
        calc geoWeight S T = term i₀ := by dsimp [term]; rw [ite_eq_left_of_eq_true _ _ (eq_true hi₀), mul_one]
          _ ≤ ∑ i : Fin N, term i := Finset.single_le_sum (fun _ _ => by exact zero_le) (Finset.mem_univ i₀)
      · simp [hf]
    · simp [geoWeight, hsm]
  have hdisj_sum : ∀ T : ℕ,
      (∑ i : Fin N, geoWeight S T * (if win i T ∧ fExactFun X k b T ξ then (1 : ℝ≥0∞) else 0)) ≤
        geoWeight S T * (if fExactFun X k b T ξ then (1 : ℝ≥0∞) else 0) := by
    intro T
    by_cases hex : ∃ i : Fin N, win i T ∧ fExactFun X k b T ξ
    · rcases hex with ⟨i₀, hi₀⟩
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hne
        have hnot : ¬ win i T := fun hi => by
          rcases lt_or_gt_of_ne hne with h | h
          · exact hi₀.1.2.2 i h hi.2.1
          · exact hi.2.2 i₀ h hi₀.1.2.1
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · push Not at hex
      rw [Finset.sum_eq_zero fun i _ => by by_cases h : win i T <;> simp [h, hex i]]
      exact zero_le
  -- Per-tuple bound on `win i`
  have hi_bound : ∀ i : Fin N,
      (∑' T : ℕ, geoWeight S T * (if win i T then (1 : ℝ≥0∞) else 0)) ≤
        (2 : ℝ≥0∞) ^ k *
          (∑' T : ℕ, geoWeight S T * (if win i T ∧ fExactFun X k b T ξ then (1 : ℝ≥0∞) else 0)) := by
    intro i
    let e := (ι.symm i).val
    have he_mem : e ∈ validTuples X k := (ι.symm i).property
    have he : IsValidTuple X k e := mem_validTuples_iff.mp he_mem
    have hE_sub : e.supp ⊆ S := he.supp_subset
    have hEp : ∀ p ∈ e.supp, Nat.Prime p := fun p hp => hS p (hE_sub hp)
    let R := S \ e.supp
    have hRp : ∀ p ∈ R, Nat.Prime p := fun p hp => hS p (Finset.mem_sdiff.mp hp).1
    have hdisj : Disjoint R e.supp := disjoint_sdiff_self_left
    have hun : R ∪ e.supp = S := Finset.sdiff_union_of_subset hE_sub
    have hBe_sm : IsSmooth e.supp e.Be := isSmooth_prod_pow hEp e.rOf
    have hgw : ∀ T, geoWeight S T = geoWeight (R ∪ e.supp) T := fun T => by rw [hun]
    simp_rw [hgw]
    rw [tsum_geoWeight_union hRp hEp hdisj, tsum_geoWeight_union hRp hEp hdisj,
        ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => ?_
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    rw [mul_left_comm]
    by_cases hA : IsSmooth R A
    · refine mul_le_mul_right ?_ _
      by_cases hexB : ∃ B : ℕ, IsSmooth e.supp B ∧ win i (A * B)
      · rcases hexB with ⟨B₁, hB₁, hwin₁⟩
        have hcop_AE : Nat.Coprime e.Be A := by
          unfold UnitTuple.Be
          refine (coprime_prod_right fun p hp =>
            ((Nat.Prime.coprime_iff_not_dvd (hEp p hp)).mpr fun hd =>
              (Finset.mem_sdiff.mp (hA.2 p (Nat.mem_primeFactors.mpr ⟨hEp p hp, hd, hA.1.ne'⟩))).2 hp).symm.pow_right _).symm
        have hBe_dvd_B₁ : e.Be ∣ B₁ := hcop_AE.dvd_of_dvd_mul_left hwin₁.2.1.2.1
        have hres_eq : ∀ B : ℕ, IsSmooth e.supp B → restrictSmooth R (A * B) = A := by
          intro B hB
          refine Nat.eq_of_factorization_eq (restrictSmooth_pos hRp _).ne' hA.1.ne' ?_
          intro p
          rw [factorization_restrictSmooth hRp]
          split_ifs with hpR
          · rw [Nat.factorization_mul hA.1.ne' hB.1.ne', add_apply,
                factorization_eq_zero_of_not_mem hB (Finset.mem_sdiff.mp hpR).2, add_zero]
          · exact (factorization_eq_zero_of_not_mem hA hpR).symm
        -- Claim `A * e.Be` satisfies `win i` and `fExactFun`
        have hwin_min : win i (A * e.Be) ∧ fExactFun X k b (A * e.Be) ξ := by
          have hAB_pos : 1 ≤ A * e.Be := Nat.mul_pos hA.1 he.Be_pos
          have hb_min : b e (A * e.Be) = true := by
            rw [hb.2 e he _ hAB_pos, hres_eq e.Be hBe_sm, ← hres_eq B₁ hB₁,
                ← hb.2 e he _ (Nat.mul_pos hA.1 hB₁.1)]
            exact hwin₁.2.1.2.2.1
          have helig_min : elig e (A * e.Be) := ⟨he_mem, dvd_mul_left _ _, hb_min, hwin₁.2.1.2.2.2⟩
          have hfac_min : ∀ p ∈ e.supp, (A * e.Be).factorization p = e.rOf p := by
            intro p hp
            rw [Nat.factorization_mul hA.1.ne' he.Be_pos.ne', add_apply,
                factorization_eq_zero_of_not_mem hA (fun h => (Finset.mem_sdiff.mp h).2 hp), zero_add]
            unfold UnitTuple.Be; rw [factorization_prod_pow hEp]; simp [hp]
          refine ⟨⟨hun ▸ isSmooth_mul hA hBe_sm, helig_min, fun j hj hej => ?_⟩,
            ⟨e, he_mem, hfac_min, hb_min, hwin₁.2.1.2.2.2⟩⟩
          apply hwin₁.2.2 j hj
          have hdvd_AB : A * e.Be ∣ A * B₁ := Nat.mul_dvd_mul_left A hBe_dvd_B₁
          exact ⟨hej.1, hej.2.1.trans hdvd_AB,
            hb.1 _ (mem_validTuples_iff.mp hej.1) _ _ hAB_pos (Nat.mul_pos hA.1 hB₁.1) hdvd_AB hej.2.2.1,
            hej.2.2.2⟩
        have hge_min : geoWeight e.supp e.Be ≤
            ∑' B : ℕ, geoWeight e.supp B * (if win i (A * B) ∧ fExactFun X k b (A * B) ξ then 1 else 0) := by
          calc geoWeight e.supp e.Be =
                geoWeight e.supp e.Be * (if win i (A * e.Be) ∧ fExactFun X k b (A * e.Be) ξ then 1 else 0) := by
                  simp [hwin_min]
            _ ≤ _ := le_tsum (fun B : ℕ => geoWeight e.supp B * (if win i (A * B) ∧ fExactFun X k b (A * B) ξ then 1 else 0)) e.Be
        have hle_dvd : (∑' B : ℕ, geoWeight e.supp B * (if win i (A * B) then 1 else 0)) ≤
            ∑' B : ℕ, geoWeight e.supp B * (if e.Be ∣ B then 1 else 0) := by
          refine tsum_le_tsum fun B => ?_
          by_cases hw : win i (A * B)
          · have hdv : e.Be ∣ B := hcop_AE.dvd_of_dvd_mul_left hw.2.1.2.1
            simp [hw, hdv]
          · simp [hw]
        have htail_le : (∑' B : ℕ, geoWeight e.supp B * (if e.Be ∣ B then (1 : ℝ≥0∞) else 0)) ≤
            (2 : ℝ≥0∞) ^ k * geoWeight e.supp e.Be := by
          rw [show (∑' B : ℕ, geoWeight e.supp B * (if e.Be ∣ B then (1 : ℝ≥0∞) else 0)) =
                ∏ p ∈ e.supp, ENNReal.ofReal (((p : ℝ)⁻¹) ^ e.rOf p) from tsum_geoWeight_dvd_prod_pow hEp e.rOf,
              geoWeight_eq_inv_mul_prod hEp hBe_sm]
          rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
              show (2 : ℝ≥0∞) ^ k = ENNReal.ofReal ((2 : ℝ) ^ k) by simp,
              ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hBe_inv : ∏ p ∈ e.supp, ((p : ℝ)⁻¹) ^ e.rOf p = ((e.Be : ℕ) : ℝ)⁻¹ := by
            unfold UnitTuple.Be; rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
            exact Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow, inv_pow]
          rw [hBe_inv]
          have hprod_ge : ((2 : ℝ) ^ k)⁻¹ ≤ ∏ p ∈ e.supp, (1 - (p : ℝ)⁻¹) := by
            calc ((2 : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ e.supp.card)⁻¹ :=
                  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) he.supp_card_le)
              _ = ∏ _p ∈ e.supp, (2 : ℝ)⁻¹ := by rw [Finset.prod_const, inv_pow]
              _ ≤ ∏ p ∈ e.supp, (1 - (p : ℝ)⁻¹) :=
                  real_prod_le (fun _ _ => by positivity) fun p hp => by
                    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hEp p hp).two_le
                    have : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hp2
                    linarith
          calc ((e.Be : ℕ) : ℝ)⁻¹ = (2 : ℝ) ^ k * (((e.Be : ℕ) : ℝ)⁻¹ * ((2 : ℝ) ^ k)⁻¹) := by field_simp
            _ ≤ (2 : ℝ) ^ k * (((e.Be : ℕ) : ℝ)⁻¹ * ∏ p ∈ e.supp, (1 - (p : ℝ)⁻¹)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_ge (by positivity)) (by positivity)
        exact hle_dvd.trans (htail_le.trans (mul_le_mul_right hge_min _))
      · push Not at hexB
        have hz : ∀ B : ℕ, geoWeight e.supp B * (if win i (A * B) then (1 : ℝ≥0∞) else 0) = 0 := by
          intro B; by_cases hB : IsSmooth e.supp B
          · simp [hexB B hB]
          · simp [geoWeight, hB]
        simp_rw [hz]; simp
    · simp [geoWeight, hA]
  calc (∑' T : ℕ, geoWeight S T * (if fTestFun X k b T ξ then 1 else 0))
      ≤ ∑' T : ℕ, ∑ i : Fin N, geoWeight S T * (if win i T then 1 else 0) := tsum_le_tsum hcov
    _ = ∑ i : Fin N, ∑' T : ℕ, geoWeight S T * (if win i T then 1 else 0) :=
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ ≤ ∑ i : Fin N, (2 : ℝ≥0∞) ^ k *
          (∑' T : ℕ, geoWeight S T * (if win i T ∧ fExactFun X k b T ξ then 1 else 0)) :=
        Finset.sum_le_sum fun i _ => hi_bound i
    _ = (2 : ℝ≥0∞) ^ k * ∑ i : Fin N,
          ∑' T : ℕ, geoWeight S T * (if win i T ∧ fExactFun X k b T ξ then 1 else 0) :=
        (Finset.mul_sum _ _ _).symm
    _ = (2 : ℝ≥0∞) ^ k * ∑' T : ℕ, ∑ i : Fin N,
          geoWeight S T * (if win i T ∧ fExactFun X k b T ξ then 1 else 0) := by
        rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    _ ≤ (2 : ℝ≥0∞) ^ k *
          ∑' T : ℕ, geoWeight S T * (if fExactFun X k b T ξ then 1 else 0) :=
        mul_le_mul_right (tsum_le_tsum hdisj_sum) _

private lemma expF_le_two_pow_mul_exact {X k : ℕ} {b : UnitTuple → ℕ → Bool}
    (hb : IsValidTest X k b) :
    expF X k b ≤ (2 : ℝ≥0∞) ^ k *
      ∑' T : ℕ, geoWeight (Nat.primesLE X) T *
        unitAvg (Nat.primesLE X) (precMax X) (fun ξ => if fExactFun X k b T ξ then 1 else 0) := by
  let S := Nat.primesLE X
  let D := precMax X
  let denom : ℕ := ∏ p ∈ S, (unitSet p (D p)).card
  have hcard : Fintype.card (UType X) = denom := by
    unfold UType; rw [Fintype.card_pi]; simp_rw [Fintype.card_coe]
    exact Finset.prod_coe_sort S (fun p => (unitSet p (D p)).card)
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hdenom_pos : 0 < denom := Finset.prod_pos fun p hp => by
    rw [card_unitSet (hS p hp) (precMax_pos X p)]; exact Nat.totient_pos.mpr (pow_pos (hS p hp).pos _)
  have hofReal_eq : ∀ T : ℕ,
      ENNReal.ofReal (prodAvg (fTestReal X k b T)) =
        unitAvg S D (fun ξ => if fTestFun X k b T ξ then 1 else 0) := by
    intro T
    unfold prodAvg unitAvg
    rw [hcard, ENNReal.ofReal_div_of_pos (by exact_mod_cast hdenom_pos), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun ξ _ => by unfold fTestReal; split_ifs <;> norm_num)]
    congr 1; refine Finset.sum_congr rfl fun ξ _ => ?_
    have hiff : fTest X k b T ξ ↔
        fTestFun X k b T (fun q => if hq : q ∈ S then (ξ ⟨q, hq⟩).val else 0) := by
      unfold fTest fTestFun
      refine exists_congr fun e => and_congr_right fun he => and_congr_right fun _ =>
        and_congr_right fun _ => ?_
      have hev := mem_validTuples_iff.mp he
      unfold unitMatches unitMatchesFun
      constructor
      · intro hm p hp; have hpS : p ∈ S := hev.supp_subset hp
        dsimp only; rw [dite_eq_left_of_eq_true (eq_true hpS)]; exact hm ⟨p, hpS⟩ hp
      · intro hm ⟨p, hpS⟩ hp
        have h1 := hm p hp; have hpS' : p ∈ S := hpS
        simpa only [dite_eq_left_of_eq_true (eq_true hpS')] using h1
    unfold fTestReal
    by_cases h : fTest X k b T ξ
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  unfold expF
  simp_rw [hofReal_eq]
  have hswap : ∀ P : ℕ → (ℕ → ℕ) → Prop,
      (∑' T : ℕ, geoWeight S T * unitAvg S D (fun ξ => if P T ξ then 1 else 0)) =
        (∑ ξ : UType X, ∑' T : ℕ, geoWeight S T *
          (if P T (fun q => if hq : q ∈ S then (ξ ⟨q, hq⟩).val else 0) then 1 else 0)) / (denom : ℝ≥0∞) := by
    intro P
    unfold unitAvg
    simp_rw [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    simp_rw [ENNReal.tsum_mul_right, ← Finset.sum_mul]
    rfl
  rw [hswap (fTestFun X k b), hswap (fExactFun X k b), mul_div_assoc']
  refine ENNReal.div_le_div_right ?_ _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun ξ _ => sum_fTest_le_two_pow_fExact hb _

/-! ### 4. Discarding moduli with a large prime-power divisor (`p^a > L^4`, `a ≥ 2`) -/

private lemma sum_inv_delayed_cong_le {X q : ℕ} (hq : 1 ≤ q) (hX : 1 ≤ X) (r : ℤ) :
    (∑ n ∈ (Finset.Icc 1 X).filter (fun n => q ≤ n ∧ (n : ℤ) ≡ r [ZMOD (q : ℤ)]), (n : ℝ)⁻¹) ≤
      (q : ℝ)⁻¹ * (1 + logX X) := by
  let T := (Finset.Icc 1 X).filter (fun n => q ≤ n ∧ (n : ℤ) ≡ r [ZMOD (q : ℤ)])
  have hinj : Set.InjOn (fun n => n / q) T := by
    intro n₁ h₁ n₂ h₂ hdiv
    have m₁ := (Finset.mem_filter.mp h₁).2.2
    have m₂ := (Finset.mem_filter.mp h₂).2.2
    have hm : n₁ % q = n₂ % q := by exact_mod_cast (m₁.trans m₂.symm)
    dsimp only at hdiv
    rw [← Nat.div_add_mod n₁ q, ← Nat.div_add_mod n₂ q, hdiv, hm]
  have hsub : T.image (fun n => n / q) ⊆ Finset.Icc 1 X := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨n, hn, rfl⟩
    have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hqn := (Finset.mem_filter.mp hn).2.1
    exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hq).mpr (by omega), (Nat.div_le_self n q).trans hnI.2⟩
  calc ∑ n ∈ T, (n : ℝ)⁻¹
      ≤ ∑ n ∈ T, (q : ℝ)⁻¹ * ((n / q : ℕ) : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hqn := (Finset.mem_filter.mp hn).2.1
        have hj1 : 1 ≤ n / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
        have hmul : q * (n / q) ≤ n := Nat.mul_div_le n q
        rw [← mul_inv]
        exact inv_anti₀ (by exact_mod_cast Nat.mul_pos hq hj1) (by exact_mod_cast hmul)
    _ = (q : ℝ)⁻¹ * ∑ n ∈ T, ((n / q : ℕ) : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ = (q : ℝ)⁻¹ * ∑ j ∈ T.image (fun n => n / q), (j : ℝ)⁻¹ := by rw [Finset.sum_image hinj]
    _ ≤ (q : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 X, (j : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
    _ ≤ (q : ℝ)⁻¹ * (1 + logX X) :=
        mul_le_mul_of_nonneg_left (sum_inv_Icc_one_le X hX) (by positivity)

private lemma nuX_bad_prime_pow_le {X : ℕ} (hL : 2 ≤ logX X) (Qbad : Finset ℕ) (a : ℕ → ℤ)
    (hQbad : ∀ q ∈ Qbad, 1 ≤ q ∧ q ≤ X ∧
      ∃ p ∈ q.primeFactors, 2 ≤ q.factorization p ∧ (logX X) ^ 4 < ((p ^ q.factorization p : ℕ) : ℝ)) :
    nuX X (fun n => n ∈ delayedHit (Qbad : Set ℕ) a) ≤ ENNReal.ofReal (40 / logX X) := by
  have hX2 : 2 ≤ X := by
    by_contra hlt; push Not at hlt
    have hX1 : X = 0 ∨ X = 1 := by omega
    rcases hX1 with rfl | rfl <;> simp [logX] at hL <;> linarith
  have hLpos : 0 < logX X := by linarith
  -- Bound `∑_{q ∈ Qbad} 1 / q ≤ (10 / L^2) * (1 + L)`
  let box : Finset (ℕ × ℕ × ℕ) :=
    (Nat.primesLE X).biUnion fun p =>
      ((Finset.Icc 2 X).filter (fun r => (logX X) ^ 4 < ((p ^ r : ℕ) : ℝ))).biUnion fun r =>
        (Finset.Icc 1 X).image fun t => (p, r, t)
  have hQ_sub : (∑ q ∈ Qbad, (q : ℝ)⁻¹) ≤ (10 / (logX X) ^ 2) * (1 + logX X) := by
    let pickP : ℕ → ℕ := fun q =>
      if h : q ∈ Qbad then Classical.choose (hQbad q h).2.2 else 1
    let emb : ℕ → ℕ × ℕ × ℕ := fun q =>
      let p := pickP q; let r := q.factorization p; (p, r, q / p ^ r)
    have hemb_mem : ∀ q ∈ Qbad, emb q ∈ box := by
      intro q hq
      have hspec := Classical.choose_spec (hQbad q hq).2.2
      let p := pickP q
      have hp_eq : p = Classical.choose (hQbad q hq).2.2 := by simp [p, pickP, hq]
      rw [← hp_eq] at hspec
      have hpr := Nat.prime_of_mem_primeFactors hspec.1
      have hpX : p ∈ Nat.primesLE X :=
        Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (hQbad q hq).1 (Nat.dvd_of_mem_primeFactors hspec.1)).trans (hQbad q hq).2.1, hpr⟩
      have hrX : q.factorization p ≤ X := (factorization_lt_self (hQbad q hq).1).le.trans (hQbad q hq).2.1
      have hdv : p ^ q.factorization p ∣ q := Nat.ordProj_dvd q p
      have htle : p ^ q.factorization p ≤ q := Nat.le_of_dvd (hQbad q hq).1 hdv
      have ht1 : 1 ≤ q / p ^ q.factorization p := (Nat.le_div_iff_mul_le (pow_pos hpr.pos _)).mpr (by omega)
      have htX : q / p ^ q.factorization p ≤ X := (Nat.div_le_self _ _).trans (hQbad q hq).2.1
      simp only [box, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨p, hpX, q.factorization p, ⟨⟨hspec.2.1, hrX⟩, hspec.2.2⟩,
        q / p ^ q.factorization p, ⟨ht1, htX⟩, rfl⟩
    have hemb_inj : Set.InjOn emb Qbad := by
      intro q₁ h₁ q₂ h₂ heq
      have hrec : ∀ q, q = (emb q).1 ^ (emb q).2.1 * (emb q).2.2 := fun q =>
        (Nat.mul_div_cancel' (Nat.ordProj_dvd q (pickP q))).symm
      rw [hrec q₁, hrec q₂, heq]
    have hterm : ∀ q ∈ Qbad, (q : ℝ)⁻¹ = (((emb q).1 ^ (emb q).2.1 : ℕ) : ℝ)⁻¹ * ((emb q).2.2 : ℝ)⁻¹ := by
      intro q _
      dsimp only [emb]
      rw [← mul_inv, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.ordProj_dvd q _)]
    have hbox_sum : (∑ z ∈ box, (((z.1 ^ z.2.1 : ℕ) : ℝ)⁻¹ * (z.2.2 : ℝ)⁻¹)) ≤
        (10 / (logX X) ^ 2) * (1 + logX X) := by
      let f : ℕ × ℕ × ℕ → ℝ := fun z => (((z.1 ^ z.2.1 : ℕ) : ℝ)⁻¹ * (z.2.2 : ℝ)⁻¹)
      have hf_nn : ∀ z, 0 ≤ f z := fun _ => by dsimp [f]; positivity
      calc ∑ z ∈ box, f z
          ≤ ∑ p ∈ Nat.primesLE X,
              ∑ z ∈ ((Finset.Icc 2 X).filter (fun r => (logX X) ^ 4 < ((p ^ r : ℕ) : ℝ))).biUnion
                (fun r => (Finset.Icc 1 X).image fun t => (p, r, t)), f z := sum_biUnion_le_of_nonneg hf_nn
        _ ≤ ∑ p ∈ Nat.primesLE X,
              ∑ r ∈ (Finset.Icc 2 X).filter (fun r => (logX X) ^ 4 < ((p ^ r : ℕ) : ℝ)),
                ∑ z ∈ (Finset.Icc 1 X).image (fun t => (p, r, t)), f z :=
            Finset.sum_le_sum fun _ _ => sum_biUnion_le_of_nonneg hf_nn
        _ = (∑ p ∈ Nat.primesLE X,
              ∑ r ∈ (Finset.Icc 2 X).filter (fun r => (logX X) ^ 4 < ((p ^ r : ℕ) : ℝ)), ((p ^ r : ℕ) : ℝ)⁻¹) *
            (∑ t ∈ Finset.Icc 1 X, (t : ℝ)⁻¹) := by
            refine (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ =>
              Finset.sum_image (f := f) (fun t₁ _ t₂ _ h => congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) h)).trans ?_
            simp_rw [f, ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ (10 / (logX X) ^ 2) * (1 + logX X) :=
            mul_le_mul (prime_power_tail_le X hL) (sum_inv_Icc_one_le X (by omega))
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    calc ∑ q ∈ Qbad, (q : ℝ)⁻¹
        = ∑ q ∈ Qbad, (((emb q).1 ^ (emb q).2.1 : ℕ) : ℝ)⁻¹ * ((emb q).2.2 : ℝ)⁻¹ :=
          Finset.sum_congr rfl hterm
      _ = ∑ z ∈ Qbad.image emb, (((z.1 ^ z.2.1 : ℕ) : ℝ)⁻¹ * (z.2.2 : ℝ)⁻¹) := (Finset.sum_image (f := fun z : ℕ × ℕ × ℕ => (((z.1 ^ z.2.1 : ℕ) : ℝ)⁻¹ * (z.2.2 : ℝ)⁻¹)) hemb_inj).symm
      _ ≤ ∑ z ∈ box, (((z.1 ^ z.2.1 : ℕ) : ℝ)⁻¹ * (z.2.2 : ℝ)⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hemb_mem) fun _ _ _ => by positivity
      _ ≤ (10 / (logX X) ^ 2) * (1 + logX X) := hbox_sum
  calc nuX X (fun n => n ∈ delayedHit (Qbad : Set ℕ) a)
      ≤ nuX X (fun n => ∃ q ∈ Qbad, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)]) :=
        nuX_mono fun n _ _ ⟨_, q, hq, hqn, hm⟩ => ⟨q, hq, hqn, hm⟩
    _ ≤ ∑ q ∈ Qbad, nuX X (fun n => q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)]) := nuX_exists_le Qbad _
    _ ≤ ∑ q ∈ Qbad, ENNReal.ofReal ((q : ℝ)⁻¹ * (1 + logX X) / logX X) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [nuX_eq_sum_ite, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (∑ n ∈ (Finset.Icc 1 X).filter (fun n => q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)]),
            ((n : ℝ) * Real.log (X : ℝ))⁻¹) =
            (∑ n ∈ (Finset.Icc 1 X).filter (fun n => q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)]), (n : ℝ)⁻¹) / logX X := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun n _ => by unfold logX; rw [mul_inv, div_eq_mul_inv]
        rw [h1]
        exact div_le_div_of_nonneg_right (sum_inv_delayed_cong_le (hQbad q hq).1 (by omega) (a q)) hLpos.le
    _ = ENNReal.ofReal ((∑ q ∈ Qbad, (q : ℝ)⁻¹) * (1 + logX X) / logX X) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
            Finset.sum_mul, Finset.sum_div]
    _ ≤ ENNReal.ofReal (40 / logX X) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (∑ q ∈ Qbad, (q : ℝ)⁻¹) * (1 + logX X) ≤ (10 / (logX X) ^ 2) * (1 + logX X) ^ 2 := by
          calc _ ≤ ((10 / (logX X) ^ 2) * (1 + logX X)) * (1 + logX X) :=
                mul_le_mul_of_nonneg_right hQ_sub (by linarith)
            _ = _ := by ring
        have h2 : (1 + logX X) ^ 2 ≤ (2 * logX X) ^ 2 := by nlinarith
        have h3 : (10 / (logX X) ^ 2) * (1 + logX X) ^ 2 ≤ 40 := by
          calc _ ≤ (10 / (logX X) ^ 2) * (2 * logX X) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 40 := by field_simp; ring
        exact div_le_div_of_nonneg_right (h1.trans h3) hLpos.le

/-! ### 5. Single-residue mod-`F` construction and shift bound -/

private lemma residue_shift_setup {X k F x : ℕ} (hX : 1 ≤ X) (hL : 2 ≤ logX X)
    (hF : 1 ≤ F) (hx : x < F)
    {Qgood : Finset ℕ} {a : ℕ → ℤ} {h : ProfiniteInt}
    (hQg_sub : ∀ q ∈ Qgood, 1 ≤ q ∧ q ≤ X ∧ (exceptionalPrimes h q (a q)).card ≤ k ∧
      ∀ p ∈ q.primeFactors, 2 ≤ q.factorization p → ((p ^ q.factorization p : ℕ) : ℝ) ≤ (logX X) ^ 4) :
    ∃ (c : ℕ) (b : UnitTuple → ℕ → Bool),
      1 ≤ c ∧ IsValidTest X k b ∧
      (∀ n : ℕ, F ≤ n → n ≤ X → n % F = x → n ∈ delayedHit (Qgood : Set ℕ) a →
        hitsCond2 X k (2 * F) c b (n / F)) ∧
      expF X k b ≤ (2 : ℝ≥0∞) ^ k *
        ENNReal.ofReal (periodicDensityOf (∏ p ∈ Nat.primesLE X, p ^ (X + precMax X p))
          {v : ℕ | x + F * v ∈ fullCong Qgood a}) := by
  let S := Nat.primesLE X
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ hp => (Nat.mem_primesLE.mp hp).2
  let D : ℕ → ℕ := precMax X
  let Ep : ℕ → ℕ := fun p => X + D p
  let MX : ℕ := ∏ p ∈ S, p ^ Ep p
  have hMX_pos : 1 ≤ MX := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
  -- Step 1: Construct local center `hloc p` for each `p ∈ S` and CRT representative `-c` (`c ≥ 1`)
  let hloc : ℕ → ℤ := fun p =>
    let fp := F.factorization p
    if ((p ^ fp : ℕ) : ℤ) ∣ h.rep (p ^ (Ep p + fp)) - (x : ℤ) then
      Nat.gcdA (F / p ^ fp) (p ^ Ep p) * ((h.rep (p ^ (Ep p + fp)) - (x : ℤ)) / ((p ^ fp : ℕ) : ℤ))
    else 0
  have hcrt_S : ∃ c : ℕ, 1 ≤ c ∧ ∀ p ∈ S, (-(c : ℤ)) ≡ hloc p [ZMOD ((p ^ Ep p : ℕ) : ℤ)] := by
    let Spow := S.image (fun p => p ^ Ep p)
    let f : ℕ → ℤ := fun m => hloc m.minFac
    have hEp_pos : ∀ p, 1 ≤ Ep p := fun p => by dsimp [Ep]; omega
    have hSpow1 : ∀ m ∈ Spow, 1 ≤ m := by
      intro m hm; rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
      exact Nat.one_le_pow _ _ (hS p hp).pos
    have hcomp : ∀ m₁ ∈ Spow, ∀ m₂ ∈ Spow, f m₁ ≡ f m₂ [ZMOD (Nat.gcd m₁ m₂ : ℤ)] := by
      intro m₁ h₁ m₂ h₂
      rcases Finset.mem_image.mp h₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨p₂, hp₂, rfl⟩
      by_cases heq : p₁ = p₂
      · subst heq; rfl
      · have hcop : Nat.Coprime (p₁ ^ Ep p₁) (p₂ ^ Ep p₂) :=
          ((Nat.coprime_primes (hS p₁ hp₁) (hS p₂ hp₂)).mpr heq).pow _ _
        rw [hcop]; simp [Int.modEq_one]
    obtain ⟨c, hc1, hc⟩ := exists_neg_crt Spow hSpow1 f hcomp
    refine ⟨c, hc1, fun p hp => ?_⟩
    have hpr := hS p hp
    have hmf : (p ^ Ep p).minFac = p := by
      have h1 := Nat.minFac_prime (Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp (hEp_pos p)) hpr.one_lt).ne'
      exact (Nat.prime_dvd_prime_iff_eq h1 hpr).mp (h1.dvd_of_dvd_pow (Nat.minFac_dvd _))
    simpa [f, hmf] using hc (p ^ Ep p) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  obtain ⟨c, hc1, hc_mod⟩ := hcrt_S
  -- Step 2: Compatible moduli `Qcompat` and shifted parameters `(q', a', shift)`
  let Qcompat := Qgood.filter (fun q => ((Nat.gcd q F : ℕ) : ℤ) ∣ a q - (x : ℤ))
  let qRed : ℕ → ℕ := fun q => q / Nat.gcd q F
  let aRed : ℕ → ℤ := fun q =>
    let g := Nat.gcd q F
    Nat.gcdA (F / g) (q / g) * ((a q - (x : ℤ)) / (g : ℤ))
  let sh : ℕ → ℕ := fun q => ((aRed q + (c : ℤ)) % (qRed q : ℤ)).toNat
  have hqRed_props : ∀ q ∈ Qcompat,
      1 ≤ qRed q ∧ qRed q ≤ q ∧ qRed q ≤ X ∧ qRed q ∣ q ∧
      Nat.Coprime (F / Nat.gcd q F) (qRed q) ∧
      ((sh q : ℤ) ≡ aRed q + (c : ℤ) [ZMOD (qRed q : ℤ)]) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqg, _⟩
    have hq1 := (hQg_sub q hqg).1
    have hqX := (hQg_sub q hqg).2.1
    have hg_pos : 0 < Nat.gcd q F := Nat.gcd_pos_of_pos_left F hq1
    have hqr1 : 1 ≤ qRed q :=
      (Nat.le_div_iff_mul_le hg_pos).mpr (by rw [one_mul]; exact Nat.gcd_le_left F hq1)
    have hqr_nn : 0 ≤ (aRed q + (c : ℤ)) % (qRed q : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast (by omega : qRed q ≠ 0))
    refine ⟨hqr1, Nat.div_le_self _ _, (Nat.div_le_self _ _).trans hqX, Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q F),
      Nat.coprime_div_gcd_div_gcd hg_pos |>.symm, ?_⟩
    dsimp only [sh]; rw [Int.toNat_of_nonneg hqr_nn]
    exact Int.mod_modEq _ _
  have hcong_iff : ∀ q ∈ Qcompat, ∀ v : ℕ,
      ((x + F * v : ℕ) : ℤ) ≡ a q [ZMOD (q : ℤ)] ↔ (v + c) % qRed q = sh q % qRed q := by
    intro q hq v
    have hgd := (Finset.mem_filter.mp hq).2
    have hqp := hqRed_props q hq
    have hq1 := (hQg_sub q (Finset.mem_filter.mp hq).1).1
    set g := Nat.gcd q F
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left F hq1
    have hgq : g * qRed q = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q F)
    have hgF : g * (F / g) = F := Nat.mul_div_cancel' (Nat.gcd_dvd_right q F)
    have hbez : ((F / g : ℕ) : ℤ) * Nat.gcdA (F / g) (qRed q) ≡ 1 [ZMOD (qRed q : ℤ)] := by
      have hb := Nat.gcd_eq_gcd_ab (F / g) (qRed q)
      rw [hqp.2.2.2.2.1.gcd_eq_one, Nat.cast_one] at hb
      rw [Int.modEq_iff_dvd]; exact ⟨Nat.gcdB (F / g) (qRed q), by linarith⟩
    have hstep1 : ((x + F * v : ℕ) : ℤ) ≡ a q [ZMOD (q : ℤ)] ↔
        ((F / g : ℕ) : ℤ) * (v : ℤ) ≡ (a q - (x : ℤ)) / (g : ℤ) [ZMOD (qRed q : ℤ)] := by
      have hlhs : a q - ((x + F * v : ℕ) : ℤ) = (g : ℤ) * ((a q - (x : ℤ)) / (g : ℤ) - ((F / g : ℕ) : ℤ) * (v : ℤ)) := by
        rw [mul_sub, Int.mul_ediv_cancel' hgd, ← mul_assoc, ← Nat.cast_mul, hgF, Nat.cast_add, Nat.cast_mul]; ring
      have hqg_z : (q : ℤ) = (g : ℤ) * (qRed q : ℤ) := by exact_mod_cast hgq.symm
      rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, hlhs, hqg_z]
      exact mul_dvd_mul_iff_left (by exact_mod_cast hg_pos.ne')
    have hstep2 : ((F / g : ℕ) : ℤ) * (v : ℤ) ≡ (a q - (x : ℤ)) / (g : ℤ) [ZMOD (qRed q : ℤ)] ↔
        (v : ℤ) ≡ aRed q [ZMOD (qRed q : ℤ)] := by
      constructor
      · intro hm
        have h1 := hm.mul_left (Nat.gcdA (F / g) (qRed q))
        have h2 : Nat.gcdA (F / g) (qRed q) * (((F / g : ℕ) : ℤ) * (v : ℤ)) =
            (((F / g : ℕ) : ℤ) * Nat.gcdA (F / g) (qRed q)) * (v : ℤ) := by ring
        rw [h2] at h1
        have h3 := (hbez.mul_right (v : ℤ)).symm.trans h1
        simpa [one_mul, aRed, g, qRed] using h3
      · intro hm
        have h1 := hm.mul_left ((F / g : ℕ) : ℤ)
        dsimp only [aRed] at h1
        rw [← mul_assoc] at h1
        have h2 := h1.trans (hbez.mul_right ((a q - (x : ℤ)) / (g : ℤ)))
        simpa only [one_mul] using h2
    rw [hstep1, hstep2]
    constructor
    · intro hm
      have h1 : ((v + c : ℕ) : ℤ) ≡ (sh q : ℤ) [ZMOD (qRed q : ℤ)] := by
        push_cast; exact (hm.add_right (c : ℤ)).trans hqp.2.2.2.2.2.symm
      exact_mod_cast h1
    · intro hm
      have h1 : ((v : ℤ) + (c : ℤ)) ≡ aRed q + (c : ℤ) [ZMOD (qRed q : ℤ)] :=
        (show ((v : ℤ) + (c : ℤ)) ≡ (sh q : ℤ) [ZMOD (qRed q : ℤ)] by exact_mod_cast (show v + c ≡ sh q [MOD qRed q] from hm)).trans
          hqp.2.2.2.2.2
      exact Int.ModEq.add_right_cancel' (c : ℤ) h1
  -- Step 3: Split `qRed q` into ordinary factor `ordM q` and exceptional unit tuple `tupOf q`
  let ordP : ℕ → Finset ℕ := fun q => (qRed q).primeFactors.filter (fun p => p ^ (qRed q).factorization p ∣ sh q)
  let excP : ℕ → Finset ℕ := fun q => (qRed q).primeFactors.filter (fun p => ¬ p ^ (qRed q).factorization p ∣ sh q)
  let ordM : ℕ → ℕ := fun q => ∏ p ∈ ordP q, p ^ (qRed q).factorization p
  let mkEntry : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ := fun q p =>
    let s := (qRed q).factorization p
    let t := sh q % p ^ s
    let r := t.factorization p
    (p, r, s - r, t / p ^ r)
  let tupOf : ℕ → UnitTuple := fun q => ⟨(excP q).image (mkEntry q)⟩
  -- Key property: `excP q ⊆ exceptionalPrimes h q (a q)`
  have hexc_sub : ∀ q ∈ Qcompat, excP q ⊆ exceptionalPrimes h q (a q) := by
    intro q hq p hp
    rcases Finset.mem_filter.mp hp with ⟨hpf, hndvd⟩
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hqp := hqRed_props q hq
    have hq1 := (hQg_sub q (Finset.mem_filter.mp hq).1).1
    have hqX := (hQg_sub q (Finset.mem_filter.mp hq).1).2.1
    have hp_dvd_qr := Nat.dvd_of_mem_primeFactors hpf
    have hp_dvd_q : p ∣ q := hp_dvd_qr.trans hqp.2.2.2.1
    have hp_pf_q : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hp_dvd_q, by omega⟩
    have hpS : p ∈ S := Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hq1 hp_dvd_q).trans hqX, hpr⟩
    refine Finset.mem_filter.mpr ⟨hp_pf_q, fun hord => hndvd ?_⟩
    set g := Nat.gcd q F
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left F hq1
    set s := (qRed q).factorization p
    set fp := F.factorization p
    set gp := g.factorization p
    have hs_pos : 1 ≤ s := hpr.factorization_pos_of_dvd (by omega) hp_dvd_qr
    have hgq : g * qRed q = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q F)
    have hq_fac : q.factorization p = gp + s := by
      rw [← hgq, Nat.factorization_mul hg_pos.ne' (by omega), add_apply]
    have hgp_eq : gp = min (q.factorization p) fp := by
      dsimp [gp, fp, g]; rw [Nat.factorization_gcd (by omega) (by omega), Finsupp.inf_apply]
    have hgp_fp : gp = fp := by omega
    have hq_fac' : q.factorization p = fp + s := by omega
    have hs_le_Ep : s ≤ Ep p := by
      have := (factorization_lt_self (p := p) hqp.1).le.trans hqp.2.2.1
      dsimp [Ep]; omega
    have hrep_compat : h.rep (p ^ (Ep p + fp)) ≡ h.rep (p ^ (fp + s)) [ZMOD ((p ^ (fp + s) : ℕ) : ℤ)] :=
      h.compat _ _ (Nat.one_le_pow _ _ hpr.pos) (Nat.one_le_pow _ _ hpr.pos)
        (pow_dvd_pow p (by omega : fp + s ≤ Ep p + fp))
    have ha_rep : a q ≡ h.rep (p ^ (Ep p + fp)) [ZMOD ((p ^ (fp + s) : ℕ) : ℤ)] := by
      rw [hq_fac'] at hord; exact hord.trans hrep_compat.symm
    have hpfp_dvd_g : p ^ fp ∣ g := by rw [← hgp_fp]; exact Nat.ordProj_dvd g p
    have hx_dvd : ((p ^ fp : ℕ) : ℤ) ∣ h.rep (p ^ (Ep p + fp)) - (x : ℤ) := by
      have h1 : (x : ℤ) ≡ a q [ZMOD ((p ^ fp : ℕ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr ((Int.ofNat_dvd.mpr hpfp_dvd_g).trans (Finset.mem_filter.mp hq).2)
      have h2 := h1.trans (ha_rep.of_dvd (Int.ofNat_dvd.mpr (pow_dvd_pow p (by omega : fp ≤ fp + s))))
      exact Int.modEq_iff_dvd.mp h2
    -- In first branch of `hloc p`, `x + F * (-c) ≡ a q [ZMOD p^{fp + s}]`
    have hF_fac : p ^ fp * (F / p ^ fp) = F := Nat.mul_div_cancel' (Nat.ordProj_dvd F p)
    have hF'_cop : Nat.Coprime (F / p ^ fp) (p ^ Ep p) := by
      refine ((Nat.Prime.coprime_iff_not_dvd hpr).mpr fun hd => ?_).symm.pow_right _
      have hdv : p ^ (fp + 1) ∣ F := by
        rw [pow_succ, ← hF_fac]; exact Nat.mul_dvd_mul_left _ hd
      have := (hpr.pow_dvd_iff_le_factorization (by omega : F ≠ 0)).mp hdv
      omega
    have hbezF : ((F / p ^ fp : ℕ) : ℤ) * Nat.gcdA (F / p ^ fp) (p ^ Ep p) ≡ 1 [ZMOD ((p ^ Ep p : ℕ) : ℤ)] := by
      have hb := Nat.gcd_eq_gcd_ab (F / p ^ fp) (p ^ Ep p)
      rw [hF'_cop.gcd_eq_one, Nat.cast_one] at hb
      rw [Int.modEq_iff_dvd]; exact ⟨Nat.gcdB (F / p ^ fp) (p ^ Ep p), by linarith⟩
    have hhloc_cong : (x : ℤ) + (F : ℤ) * hloc p ≡ h.rep (p ^ (Ep p + fp)) [ZMOD ((p ^ (Ep p + fp) : ℕ) : ℤ)] := by
      have hhl : hloc p = Nat.gcdA (F / p ^ fp) (p ^ Ep p) *
          ((h.rep (p ^ (Ep p + fp)) - (x : ℤ)) / ((p ^ fp : ℕ) : ℤ)) := by
        dsimp only [hloc]; exact ite_eq_left_of_eq_true _ _ (eq_true hx_dvd)
      rw [hhl, Int.modEq_iff_dvd]
      rcases Int.modEq_iff_dvd.mp hbezF with ⟨k₁, hk₁⟩
      set M0 : ℤ := (h.rep (p ^ (Ep p + fp)) - (x : ℤ)) / ((p ^ fp : ℕ) : ℤ)
      have hcancel : ((p ^ fp : ℕ) : ℤ) * M0 = h.rep (p ^ (Ep p + fp)) - (x : ℤ) := Int.mul_ediv_cancel' hx_dvd
      have hF_z : (F : ℤ) = ((p ^ fp : ℕ) : ℤ) * ((F / p ^ fp : ℕ) : ℤ) := by exact_mod_cast hF_fac.symm
      have hP_z : ((p ^ (Ep p + fp) : ℕ) : ℤ) = ((p ^ Ep p : ℕ) : ℤ) * ((p ^ fp : ℕ) : ℤ) := by
        rw [pow_add, Nat.cast_mul]
      refine ⟨k₁ * M0, ?_⟩
      calc h.rep (p ^ (Ep p + fp)) - ((x : ℤ) + (F : ℤ) * (Nat.gcdA (F / p ^ fp) (p ^ Ep p) * M0))
          = (h.rep (p ^ (Ep p + fp)) - (x : ℤ)) - ((p ^ fp : ℕ) : ℤ) * ((F / p ^ fp : ℕ) : ℤ) * (Nat.gcdA (F / p ^ fp) (p ^ Ep p) * M0) := by
              rw [hF_z]; ring
        _ = ((p ^ fp : ℕ) : ℤ) * M0 - ((p ^ fp : ℕ) : ℤ) * ((F / p ^ fp : ℕ) : ℤ) * (Nat.gcdA (F / p ^ fp) (p ^ Ep p) * M0) := by
              rw [hcancel]
        _ = ((p ^ fp : ℕ) : ℤ) * M0 * (1 - ((F / p ^ fp : ℕ) : ℤ) * Nat.gcdA (F / p ^ fp) (p ^ Ep p)) := by ring
        _ = ((p ^ fp : ℕ) : ℤ) * M0 * (((p ^ Ep p : ℕ) : ℤ) * k₁) := by rw [hk₁]
        _ = ((p ^ (Ep p + fp) : ℕ) : ℤ) * (k₁ * M0) := by rw [hP_z]; ring
    have hxc : (x : ℤ) + (F : ℤ) * (-(c : ℤ)) ≡ a q [ZMOD ((p ^ (fp + s) : ℕ) : ℤ)] := by
      have h1 : (F : ℤ) * (-(c : ℤ)) ≡ (F : ℤ) * hloc p [ZMOD ((p ^ (Ep p + fp) : ℕ) : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        rcases Int.modEq_iff_dvd.mp (hc_mod p hpS) with ⟨t, ht⟩
        have hF_z : (F : ℤ) = ((p ^ fp : ℕ) : ℤ) * ((F / p ^ fp : ℕ) : ℤ) := by exact_mod_cast hF_fac.symm
        have hP_z : ((p ^ (Ep p + fp) : ℕ) : ℤ) = ((p ^ Ep p : ℕ) : ℤ) * ((p ^ fp : ℕ) : ℤ) := by
          rw [pow_add, Nat.cast_mul]
        refine ⟨((F / p ^ fp : ℕ) : ℤ) * t, ?_⟩
        calc (F : ℤ) * hloc p - (F : ℤ) * -(c : ℤ)
            = (F : ℤ) * (hloc p - -(c : ℤ)) := by ring
          _ = ((p ^ fp : ℕ) : ℤ) * ((F / p ^ fp : ℕ) : ℤ) * (((p ^ Ep p : ℕ) : ℤ) * t) := by rw [hF_z, ht]
          _ = ((p ^ (Ep p + fp) : ℕ) : ℤ) * (((F / p ^ fp : ℕ) : ℤ) * t) := by rw [hP_z]; ring
      exact ((h1.add_left (x : ℤ)).trans hhloc_cong |>.of_dvd
        (Int.ofNat_dvd.mpr (pow_dvd_pow p (by omega : fp + s ≤ Ep p + fp)))).trans ha_rep.symm
    -- Cancel `p^fp` and divide by `g / p^fp` (coprime to `p`)
    have hg_split : p ^ fp * (g / p ^ fp) = g := Nat.mul_div_cancel' hpfp_dvd_g
    have hg'_cop : Nat.Coprime (g / p ^ fp) (p ^ s) := by
      refine ((Nat.Prime.coprime_iff_not_dvd hpr).mpr fun hd => ?_).symm.pow_right _
      have hdv : p ^ (fp + 1) ∣ g := by rw [pow_succ, ← hg_split]; exact Nat.mul_dvd_mul_left _ hd
      have := (hpr.pow_dvd_iff_le_factorization hg_pos.ne').mp hdv
      omega
    have hgd := (Finset.mem_filter.mp hq).2
    have hgF : g * (F / g) = F := Nat.mul_div_cancel' (Nat.gcd_dvd_right q F)
    have hps_dvd : ((p ^ s : ℕ) : ℤ) ∣ ((a q - (x : ℤ)) / (g : ℤ) - ((F / g : ℕ) : ℤ) * (-(c : ℤ))) := by
      have hd1 := Int.modEq_iff_dvd.mp hxc
      rw [pow_add, Nat.cast_mul] at hd1
      have hlhs : a q - ((x : ℤ) + (F : ℤ) * (-(c : ℤ))) =
          ((p ^ fp : ℕ) : ℤ) * (((g / p ^ fp : ℕ) : ℤ) *
            ((a q - (x : ℤ)) / (g : ℤ) - ((F / g : ℕ) : ℤ) * (-(c : ℤ)))) := by
        rw [← mul_assoc, ← Nat.cast_mul, hg_split, mul_sub, Int.mul_ediv_cancel' hgd,
            ← mul_assoc, ← Nat.cast_mul, hgF]; ring
      rw [hlhs] at hd1
      have hd2 := (mul_dvd_mul_iff_left (by exact_mod_cast (pow_pos hpr.pos fp).ne')).mp hd1
      have hic : IsCoprime ((p ^ s : ℕ) : ℤ) ((g / p ^ fp : ℕ) : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hg'_cop.symm)
      exact hic.dvd_of_dvd_mul_left hd2
    have hbezq : ((F / g : ℕ) : ℤ) * Nat.gcdA (F / g) (qRed q) ≡ 1 [ZMOD ((p ^ s : ℕ) : ℤ)] := by
      have hb := Nat.gcd_eq_gcd_ab (F / g) (qRed q)
      rw [hqp.2.2.2.2.1.gcd_eq_one, Nat.cast_one] at hb
      exact (Int.modEq_iff_dvd.mpr ⟨Nat.gcdB (F / g) (qRed q), by linarith⟩).of_dvd
        (Int.ofNat_dvd.mpr (Nat.ordProj_dvd (qRed q) p))
    have hc_a : -(c : ℤ) ≡ aRed q [ZMOD ((p ^ s : ℕ) : ℤ)] := by
      have h1 := (Int.modEq_iff_dvd.mpr hps_dvd).mul_left (Nat.gcdA (F / g) (qRed q))
      have h2 : Nat.gcdA (F / g) (qRed q) * (((F / g : ℕ) : ℤ) * (-(c : ℤ))) =
          (((F / g : ℕ) : ℤ) * Nat.gcdA (F / g) (qRed q)) * (-(c : ℤ)) := by ring
      rw [h2] at h1
      simpa [one_mul, aRed, g, qRed] using (hbezq.mul_right (-(c : ℤ))).symm.trans h1
    have hsh0 : (sh q : ℤ) ≡ 0 [ZMOD ((p ^ s : ℕ) : ℤ)] := by
      have h1 := hqp.2.2.2.2.2.of_dvd (Int.ofNat_dvd.mpr (Nat.ordProj_dvd (qRed q) p))
      have h2 := h1.trans (hc_a.symm.add_right (c : ℤ))
      simpa using h2
    exact Int.ofNat_dvd.mp (dvd_neg.mp (by simpa using Int.modEq_iff_dvd.mp hsh0))
  -- Validity and field properties of `tupOf q`
  have htup_props : ∀ q ∈ Qcompat,
      IsValidTuple X k (tupOf q) ∧
      (tupOf q).supp = excP q ∧
      ordM q * (tupOf q).ue = qRed q ∧
      Nat.Coprime (ordM q) (tupOf q).ue ∧
      IsSmooth (S \ (tupOf q).supp) (ordM q) ∧
      (∀ p ∈ excP q,
        (tupOf q).rOf p + (tupOf q).dOf p = (qRed q).factorization p ∧
        p ^ (tupOf q).rOf p * (tupOf q).cOf p = sh q % p ^ (qRed q).factorization p) := by
    intro q hq
    have hqp := hqRed_props q hq
    have hqg := (Finset.mem_filter.mp hq).1
    have hq1 := (hQg_sub q hqg).1
    have hqX := (hQg_sub q hqg).2.1
    have hsupp : (tupOf q).supp = excP q := by
      ext p; simp [tupOf, UnitTuple.supp, mkEntry]
    have hinj : ((tupOf q).entries : Set (ℕ × ℕ × ℕ × ℕ)).InjOn Prod.fst := by
      rintro ⟨p₁, r₁, d₁, c₁⟩ h₁ ⟨p₂, r₂, d₂, c₂⟩ h₂ heq
      dsimp only at heq
      rcases Finset.mem_image.mp (Finset.mem_coe.mp h₁) with ⟨a₁, _, ha₁⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp h₂) with ⟨a₂, _, ha₂⟩
      have : p₁ = a₁ := (congrArg Prod.fst ha₁).symm
      have : p₂ = a₂ := (congrArg Prod.fst ha₂).symm
      subst heq; subst ‹p₁ = a₁›; subst ‹p₁ = a₂›; exact ha₁.symm.trans ha₂
    have hval : IsValidTuple X k (tupOf q) := by
      refine ⟨(Finset.card_image_le).trans ((Finset.card_le_card (hexc_sub q hq)).trans (hQg_sub q hqg).2.2.1),
        hinj, fun z hz => ?_⟩
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpf, hndvd⟩
      have hpr := Nat.prime_of_mem_primeFactors hpf
      set s := (qRed q).factorization p
      set t := sh q % p ^ s
      set r := t.factorization p
      have ht_ne : t ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
      have ht_lt : t < p ^ s := Nat.mod_lt _ (pow_pos hpr.pos s)
      have hr_lt : r < s := by
        have := (Nat.le_of_dvd (Nat.pos_of_ne_zero ht_ne) (Nat.ordProj_dvd t p)).trans_lt ht_lt
        exact (Nat.pow_lt_pow_iff_right hpr.one_lt).mp this
      have hpS : p ∈ S := Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd hqp.1 (Nat.dvd_of_mem_primeFactors hpf)).trans hqp.2.2.1, hpr⟩
      have hu_lt : t / p ^ r < p ^ (s - r) := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hpr.pos r), ← pow_add, Nat.sub_add_cancel hr_lt.le]
        exact ht_lt
      have hu_cop : Nat.Coprime (t / p ^ r) p := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpr]
        intro hd
        have hdv : p ^ (r + 1) ∣ t := by
          rw [pow_succ, ← Nat.mul_div_cancel' (Nat.ordProj_dvd t p)]; exact Nat.mul_dvd_mul_left _ hd
        have := (hpr.pow_dvd_iff_le_factorization ht_ne).mp hdv
        omega
      dsimp only [mkEntry]
      refine ⟨hpS, Nat.sub_pos_of_lt hr_lt, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, hu_cop⟩, ?_⟩
      rw [Nat.add_sub_cancel' hr_lt.le]
      by_cases hs1 : s = 1
      · exact Or.inl hs1
      · right
        have hs2 : 2 ≤ s := by
          have := hpr.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpf); omega
        have hq_ge : s ≤ q.factorization p :=
          (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hqp.2.2.2.1 p
        have hp_pf_q : p ∈ q.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpr, (Nat.dvd_of_mem_primeFactors hpf).trans hqp.2.2.2.1, by omega⟩
        have hL4 := (hQg_sub q hqg).2.2.2 p hp_pf_q (by omega)
        calc ((p ^ s : ℕ) : ℝ) ≤ ((p ^ q.factorization p : ℕ) : ℝ) :=
              Nat.cast_le.mpr (Nat.pow_le_pow_right hpr.pos hq_ge)
          _ ≤ (logX X) ^ 4 := hL4
          _ ≤ (logX X) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hfields : ∀ p ∈ excP q,
        (tupOf q).rOf p + (tupOf q).dOf p = (qRed q).factorization p ∧
        p ^ (tupOf q).rOf p * (tupOf q).cOf p = sh q % p ^ (qRed q).factorization p := by
      intro p hp
      have hmem : mkEntry q p ∈ (tupOf q).entries := Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hf := hval.filter_eq_singleton hmem
      have hr : (tupOf q).rOf p = (sh q % p ^ (qRed q).factorization p).factorization p := by
        simp [UnitTuple.rOf, hf]
      have hd : (tupOf q).dOf p = (qRed q).factorization p - (tupOf q).rOf p := by
        simp [UnitTuple.dOf, hf, hr]
      have hcv : (tupOf q).cOf p = (sh q % p ^ (qRed q).factorization p) / p ^ (tupOf q).rOf p := by
        simp [UnitTuple.cOf, hf, hr]
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have ht_ne : sh q % p ^ (qRed q).factorization p ≠ 0 :=
        fun h0 => (Finset.mem_filter.mp hp).2 (Nat.dvd_of_mod_eq_zero h0)
      have ht_lt := Nat.mod_lt (sh q) (pow_pos hpr.pos ((qRed q).factorization p))
      have hr_le : (tupOf q).rOf p ≤ (qRed q).factorization p := by
        rw [hr]; exact ((Nat.pow_lt_pow_iff_right hpr.one_lt).mp
          ((Nat.le_of_dvd (Nat.pos_of_ne_zero ht_ne) (Nat.ordProj_dvd _ p)).trans_lt ht_lt)).le
      refine ⟨by omega, ?_⟩
      rw [hcv, hr]; exact Nat.mul_div_cancel' (Nat.ordProj_dvd _ p)
    have hue_eq : (tupOf q).ue = ∏ p ∈ excP q, p ^ (qRed q).factorization p := by
      unfold UnitTuple.ue UnitTuple.Be UnitTuple.De
      rw [hsupp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => by rw [← pow_add, (hfields p hp).1]
    have hmul_eq : ordM q * (tupOf q).ue = qRed q := by
      rw [hue_eq]; dsimp only [ordM, ordP, excP]
      rw [Finset.prod_filter_mul_prod_filter_not]
      have := Nat.prod_factorization_pow_eq_self (by omega : qRed q ≠ 0)
      rwa [Finsupp.prod, Nat.support_factorization] at this
    have hcop_ou : Nat.Coprime (ordM q) (tupOf q).ue := by
      rw [hue_eq]; dsimp only [ordM]
      refine coprime_prod_right fun p₂ h₂ => (coprime_prod_right fun p₁ h₁ => ?_).symm
      have hne : p₂ ≠ p₁ := fun heq =>
        (Finset.mem_filter.mp h₂).2 (heq ▸ (Finset.mem_filter.mp h₁).2)
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h₂).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h₁).1)).mpr hne).pow _ _
    have hord_sm : IsSmooth (S \ (tupOf q).supp) (ordM q) := by
      rw [hsupp]
      refine isSmooth_mono ?_ (isSmooth_prod_pow (fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) (qRed q).factorization)
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpf, hdv⟩
      exact Finset.mem_sdiff.mpr
        ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hqp.1 (Nat.dvd_of_mem_primeFactors hpf)).trans hqp.2.2.1,
          Nat.prime_of_mem_primeFactors hpf⟩, fun he => (Finset.mem_filter.mp he).2 hdv⟩
    exact ⟨hval, hsupp, hmul_eq, hcop_ou, hord_sm, hfields⟩
  -- Step 4: Define the valid test family `b`
  let b : UnitTuple → ℕ → Bool := fun e T =>
    decide (∃ q ∈ Qcompat, tupOf q = e ∧ ordM q ∣ T)
  have hb_valid : IsValidTest X k b := by
    constructor
    · intro e _ m₁ m₂ _ _ h12 hb1
      simp only [b, decide_eq_true_eq] at hb1 ⊢
      rcases hb1 with ⟨q, hq, hte, hd⟩; exact ⟨q, hq, hte, hd.trans h12⟩
    · intro e he m hm
      have hSp : ∀ p ∈ S \ e.supp, Nat.Prime p := fun p hp => hS p (Finset.mem_sdiff.mp hp).1
      simp only [b]; congr 1; apply propext
      refine exists_congr fun q => and_congr_right fun hq => and_congr_right fun hte => ?_
      have hsm := (htup_props q hq).2.2.2.2.1
      rw [hte] at hsm
      exact (dvd_restrictSmooth_iff hSp hsm hm).symm
  -- Step 5: Delayed hit on `n = x + F * v` implies `hitsCond2 X k (2 * F) c b v`
  have hhit : ∀ n : ℕ, F ≤ n → n ≤ X → n % F = x → n ∈ delayedHit (Qgood : Set ℕ) a →
      hitsCond2 X k (2 * F) c b (n / F) := by
    intro n hFn hnX hnx ⟨_, q, hqg_c, hqn, hm⟩
    have hqg : q ∈ Qgood := hqg_c
    have hqc : q ∈ Qcompat := by
      refine Finset.mem_filter.mpr ⟨hqg, ?_⟩
      have h1 : (n : ℤ) ≡ (x : ℤ) [ZMOD (F : ℤ)] := by exact_mod_cast (show n ≡ x [MOD F] by rw [Nat.ModEq, hnx, Nat.mod_eq_of_lt hx])
      exact Int.modEq_iff_dvd.mp ((h1.symm.of_dvd (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right q F))).trans
        (hm.of_dvd (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left q F))))
    have htp := htup_props q hqc
    have hqp := hqRed_props q hqc
    have hv1 : 1 ≤ n / F := (Nat.le_div_iff_mul_le hF).mpr (by omega)
    have hn_eq : x + F * (n / F) = n := by rw [← hnx, add_comm, Nat.div_add_mod]
    have hmod_qr : (n / F + c) % qRed q = sh q % qRed q := (hcong_iff q hqc (n / F)).mp (hn_eq.symm ▸ hm)
    refine ⟨hv1, (Nat.div_le_self _ _).trans hnX, tupOf q, mem_validTuples_iff.mpr htp.1, ordM q,
      isSmooth_mono Finset.sdiff_subset htp.2.2.2.2.1, htp.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · refine nat_prod_dvd_of_coprime ?_ fun p hp => ?_
      · intro p₁ h₁ p₂ h₂ hne
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h₁).1)
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h₂).1)).mpr hne).pow _ _
      · have hdv_qr := Nat.ordProj_dvd (qRed q) p
        have h1 : (n / F + c) % p ^ (qRed q).factorization p = sh q % p ^ (qRed q).factorization p := by
          rw [← Nat.mod_mod_of_dvd _ hdv_qr, hmod_qr, Nat.mod_mod_of_dvd _ hdv_qr]
        exact Nat.dvd_of_mod_eq_zero (h1.trans (Nat.mod_eq_zero_of_dvd (Finset.mem_filter.mp hp).2))
    · rw [htp.2.2.1]
      have hn_lt : n ≤ 2 * F * (n / F) := by
        have : F * 1 ≤ F * (n / F) := Nat.mul_le_mul_left F hv1
        nlinarith [hn_eq]
      exact hqp.2.1.trans (hqn.trans hn_lt)
    · simp only [b, decide_eq_true_eq]; exact ⟨q, hqc, rfl, dvd_rfl⟩
    · intro p hp
      have hpe : p ∈ excP q := htp.2.1 ▸ hp
      have hfl := htp.2.2.2.2.2 p hpe
      rw [hfl.1, hfl.2]
      have hdv_qr := Nat.ordProj_dvd (qRed q) p
      rw [← Nat.mod_mod_of_dvd _ hdv_qr, hmod_qr, Nat.mod_mod_of_dvd _ hdv_qr]
  -- Step 6: Bound `expF X k b` via `expF_le_two_pow_mul_exact` + `jointExp_le_periodicDensity`
  let Ry : ℕ → Prop := fun y => ∃ q ∈ Qcompat, y % qRed q = sh q % qRed q
  have hPR : ∀ y T ξ, IsSmooth S T → (∀ p ∈ S, ξ p ∈ unitSet p (D p)) →
      (∀ p ∈ S, localEq p X (D p) y (T.factorization p) (ξ p)) →
      fExactFun X k b T ξ → Ry y := by
    intro y T ξ _ hξ hloc ⟨e, he_mem, hTfac, hbe, hum⟩
    have he := mem_validTuples_iff.mp he_mem
    simp only [b, decide_eq_true_eq] at hbe
    rcases hbe with ⟨q, hqc, rfl, hord_dvd⟩
    have htp := htup_props q hqc
    have hqp := hqRed_props q hqc
    refine ⟨q, hqc, nat_modEq_of_prime_pow hqp.1 fun p hpf => ?_⟩
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hpS : p ∈ S := Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd hqp.1 (Nat.dvd_of_mem_primeFactors hpf)).trans hqp.2.2.1, hpr⟩
    set s := (qRed q).factorization p
    have hs_lt : s < X := (factorization_lt_self (p := p) hqp.1).trans_le hqp.2.2.1
    by_cases hdv_sh : p ^ s ∣ sh q
    · have hp_ord : p ∈ ordP q := Finset.mem_filter.mpr ⟨hpf, hdv_sh⟩
      have hs_le_T : s ≤ T.factorization p :=
        (hpr.pow_dvd_iff_le_factorization ‹IsSmooth S T›.1.ne').mp
          ((Finset.dvd_prod_of_mem (fun r => r ^ (qRed q).factorization r) hp_ord).trans hord_dvd)
      have hloc_p := hloc p hpS
      unfold localEq at hloc_p
      have hps_y : p ^ s ∣ y := by
        split_ifs at hloc_p with hlt
        · exact (pow_dvd_pow p hs_le_T).trans (pow_dvd_of_mod_eq_mul hloc_p)
        · exact (pow_dvd_pow p hs_lt.le).trans hloc_p
      rw [Nat.mod_eq_zero_of_dvd hps_y, Nat.mod_eq_zero_of_dvd hdv_sh]
    · have hp_exc : p ∈ excP q := Finset.mem_filter.mpr ⟨hpf, hdv_sh⟩
      have hp_supp : p ∈ (tupOf q).supp := htp.2.1 ▸ hp_exc
      have hfl := htp.2.2.2.2.2 p hp_exc
      have hTr : T.factorization p = (tupOf q).rOf p := hTfac p hp_supp
      have hr_lt : (tupOf q).rOf p < X := by omega
      have hloc_p := hloc p hpS
      simp only [localEq, hTr, hr_lt, ↓reduceIte] at hloc_p
      have hd_le : (tupOf q).dOf p ≤ D p := he.dOf_le_precMax hp_supp (by linarith)
      have hps_dvd : p ^ s ∣ p ^ ((tupOf q).rOf p + D p) := pow_dvd_pow p (by omega)
      dsimp only [s] at hps_dvd ⊢
      rw [← hfl.2, ← Nat.mod_mod_of_dvd y hps_dvd, hloc_p, ← hfl.1, pow_add,
          Nat.mul_mod_mul_left, hum p hp_supp]
  have hper_Ry : IsPeriodic MX {y | Ry y} := by
    intro y₁ y₂ hy
    refine exists_congr fun q => and_congr_right fun hq => ?_
    have hqp := hqRed_props q hq
    have hdv_MX : qRed q ∣ MX := by
      rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
      intro p
      by_cases hp : p ∈ (qRed q).primeFactors
      · have hpr := Nat.prime_of_mem_primeFactors hp
        have hpS : p ∈ S := Nat.mem_primesLE.mpr
          ⟨(Nat.le_of_dvd hqp.1 (Nat.dvd_of_mem_primeFactors hp)).trans hqp.2.2.1, hpr⟩
        rw [show MX.factorization p = Ep p by dsimp [MX]; rw [factorization_prod_pow hS]; simp [hpS]]
        have := (factorization_lt_self (p := p) hqp.1).le.trans hqp.2.2.1
        dsimp [Ep]; omega
      · by_cases hpr : Nat.Prime p
        · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hp (Nat.mem_primeFactors.mpr ⟨hpr, hd, by omega⟩))]
          exact Nat.zero_le _
        · rw [Nat.factorization_eq_zero_of_not_prime _ hpr]; exact Nat.zero_le _
    rw [← Nat.mod_mod_of_dvd y₁ hdv_MX, ← Nat.mod_mod_of_dvd y₂ hdv_MX, hy]
  have hcard_shift : ((Finset.range MX).filter Ry).card =
      ((Finset.range MX).filter (fun v => x + F * v ∈ fullCong Qgood a)).card := by
    have h0 : ((Finset.range MX).filter Ry).card = ((Finset.Icc (c - 1 + 1) (c - 1 + MX)).filter Ry).card := by
      have hsb := card_filter_shift_block hMX_pos hper_Ry (c - 1)
      convert hsb.symm
    rw [h0]
    symm
    refine Finset.card_bij (fun v _ => v + c) ?_ ?_ ?_
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvr, ⟨q, hqg, hm⟩⟩
      have hqc : q ∈ Qcompat := Finset.mem_filter.mpr ⟨hqg, by
        have h1 : ((x + F * v : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD (F : ℤ)] := by
          rw [Int.modEq_iff_dvd]; exact ⟨-(v : ℤ), by push_cast; ring⟩
        exact Int.modEq_iff_dvd.mp ((h1.symm.of_dvd (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right q F))).trans
          (hm.of_dvd (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left q F))))⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hvr; omega⟩,
        ⟨q, hqc, (hcong_iff q hqc v).mp hm⟩⟩
    · intro v₁ _ v₂ _ heq; omega
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyI, ⟨q, hqc, hmy⟩⟩
      have hy1 := (Finset.mem_Icc.mp hyI).1
      have hy2 := (Finset.mem_Icc.mp hyI).2
      refine ⟨y - c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ⟨q, (Finset.mem_filter.mp hqc).1, (hcong_iff q hqc (y - c)).mpr (by rwa [Nat.sub_add_cancel (by omega)])⟩⟩,
        by omega⟩
  refine ⟨c, b, hc1, hb_valid, hhit, ?_⟩
  refine (expF_le_two_pow_mul_exact hb_valid).trans (mul_le_mul_right ?_ _)
  refine (jointExp_le_periodicDensity hS X D (fun p _ => precMax_pos X p)
    (fExactFun X k b) Ry hPR).trans (le_of_eq ?_)
  rw [periodicDensityOf,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast hMX_pos),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  congr 1; norm_cast
  convert hcard_shift

/-! ### 6. Vanishing-tail theorem for a single system `(Q, a)` -/

/-- The delayed tail mass `logMass X (delayedHit (truncQ Q X) a \ fullCong (truncQ Q Y) a)`
vanishes as `Y → ∞` followed by `X → ∞` whenever every `q ∈ Q` has at most `k` exceptional primes
relative to a fixed profinite center `h ∈ Ẑ`. -/
theorem single_system_vanishing_tail {Q : Set ℕ} {a : ℕ → ℤ} {h : ProfiniteInt} {k : ℕ}
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hExc : HasAtMostKExceptions Q a h k) :
    ∀ δ : ℝ, 0 < δ → ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      logMass X (delayedHit ((truncQ Q X : Finset ℕ) : Set ℕ) a \ fullCong (truncQ Q Y) a) ≤ δ := by
  intro δ hδ
  obtain ⟨β, hβ_pos, hβ_spec⟩ := mainInd_all k (δ / 4) (by linarith)
  let η : ℝ := (δ / 12) * (β / (2 : ℝ) ^ k)
  have hη_pos : 0 < η := by positivity
  obtain ⟨Y₀, hY₀⟩ := (Metric.tendsto_atTop.mp (tendsto_prefixHaar Q a)) η hη_pos
  refine ⟨max 2 Y₀, fun Y hY => ?_⟩
  let Q₀ := truncQ Q Y
  have hQ₀ : ∀ r ∈ Q₀, 1 ≤ r := fun r hr => (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
  let F := Q₀.lcm id
  have hF1 : 1 ≤ F := lcm_id_pos hQ₀
  obtain ⟨X_ind, hX_ind⟩ := hβ_spec (2 * F) (by omega)
  let Lmin : ℝ := max 2 (max (160 / δ) (4 * (F : ℝ) / δ))
  obtain ⟨X_log, hX_log⟩ := exists_large_X_log_ge Lmin
  refine ⟨max (max Y 2) (max X_ind X_log), fun X hX => ?_⟩
  have hYX : Y ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : 2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXind : X_ind ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hLmin : Lmin ≤ logX X := hX_log X ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hL2 : 2 ≤ logX X := (le_max_left _ _).trans hLmin
  have hLpos : 0 < logX X := by linarith
  have hF_err : (F : ℝ) / logX X ≤ δ / 4 := by
    have hge : 4 * (F : ℝ) / δ ≤ logX X := (le_max_right _ _).trans ((le_max_right _ _).trans hLmin)
    rw [div_le_iff₀ hLpos]; linarith [(div_le_iff₀ hδ).mp hge]
  have hbad_err : 40 / logX X ≤ δ / 4 := by
    have hge : 160 / δ ≤ logX X := (le_max_left _ _).trans ((le_max_right _ _).trans hLmin)
    rw [div_le_iff₀ hLpos]; linarith [(div_le_iff₀ hδ).mp hge]
  let QX := truncQ Q X
  let Qgood := QX.filter (fun q => ∀ p ∈ q.primeFactors, 2 ≤ q.factorization p →
    ((p ^ q.factorization p : ℕ) : ℝ) ≤ (logX X) ^ 4)
  let Qbad := QX.filter (fun q => ¬ ∀ p ∈ q.primeFactors, 2 ≤ q.factorization p →
    ((p ^ q.factorization p : ℕ) : ℝ) ≤ (logX X) ^ 4)
  have hQ₀_sub_QX : Q₀ ⊆ QX := fun q hq => by
    rcases Finset.mem_filter.mp hq with ⟨hI, hqQ⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2.trans hYX⟩, hqQ⟩
  have hQX1 : ∀ q ∈ QX, 1 ≤ q := fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hQg_sub : ∀ q ∈ Qgood, 1 ≤ q ∧ q ≤ X ∧ (exceptionalPrimes h q (a q)).card ≤ k ∧
      ∀ p ∈ q.primeFactors, 2 ≤ q.factorization p → ((p ^ q.factorization p : ℕ) : ℝ) ≤ (logX X) ^ 4 := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqx, hgd⟩
    rcases Finset.mem_filter.mp hqx with ⟨hI, hqQ⟩
    exact ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2, hExc q hqQ, hgd⟩
  have hQb_sub : ∀ q ∈ Qbad, 1 ≤ q ∧ q ≤ X ∧
      ∃ p ∈ q.primeFactors, 2 ≤ q.factorization p ∧ (logX X) ^ 4 < ((p ^ q.factorization p : ℕ) : ℝ) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqx, hnb⟩
    rcases Finset.mem_filter.mp hqx with ⟨hI, _⟩
    push Not at hnb
    exact ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2, hnb⟩
  -- Uncovered residues `x ∈ range F`
  let Ures := (Finset.range F).filter (fun x => x ∉ fullCong Q₀ a)
  let MX : ℕ := ∏ p ∈ Nat.primesLE X, p ^ (X + precMax X p)
  have hS : ∀ p ∈ Nat.primesLE X, Nat.Prime p := fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hMX_pos : 1 ≤ MX := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
  let px : ℕ → ℝ := fun x => periodicDensityOf MX {v : ℕ | x + F * v ∈ fullCong Qgood a}
  -- Average of `px` over `Ures` is `≤ tailHaar QX Q₀ a ≤ η`
  have hper_Q₀ : IsPeriodic F (fullCong Q₀ a) := isPeriodic_fullCong fun r hr => Finset.dvd_lcm hr
  have havg_px : (∑ x ∈ Ures, px x) ≤ (F : ℝ) * η := by
    have hsum_eq : (∑ x ∈ Ures, px x) = (F : ℝ) * periodicDensityOf (F * MX) (fullCong Qgood a \ fullCong Q₀ a) := by
      have hcards : (∑ x ∈ Ures, ((Finset.range MX).filter (fun v => v ∈ {v | x + F * v ∈ fullCong Qgood a})).card) =
          ((Finset.range (F * MX)).filter (fun n => n ∈ fullCong Qgood a \ fullCong Q₀ a)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun (xv : Σ _ : ℕ, ℕ) _ => xv.1 + F * xv.2) ?_ ?_ ?_
        · rintro ⟨x, v⟩ hxv
          simp only [Finset.mem_sigma, Ures, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq] at hxv
          rcases hxv with ⟨⟨hx, hx0⟩, hv, hvg⟩
          dsimp only
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hvg, fun h0 => hx0 ?_⟩
          · have : F * (v + 1) ≤ F * MX := Nat.mul_le_mul_left F hv
            rw [mul_add, mul_one] at this; omega
          · exact (hper_Q₀ (x + F * v) x (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx])).mp h0
        · rintro ⟨x₁, v₁⟩ h₁ ⟨x₂, v₂⟩ h₂ heq
          dsimp only at heq
          have hx1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).1).1
          have hx2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).1).1
          have hxm : x₁ = x₂ := by
            have := congrArg (· % F) heq
            rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hx2] at this
          subst hxm
          exact Sigma.ext rfl (heq_of_eq (Nat.eq_of_mul_eq_mul_left hF1 (Nat.add_left_cancel heq)))
        · intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hnr, hng, hn0⟩
          have hlt := Nat.mod_lt n hF1
          have hdv : n / F < MX := (Nat.div_lt_iff_lt_mul hF1).mpr (mul_comm F MX ▸ Finset.mem_range.mp hnr)
          have hrec : n % F + F * (n / F) = n := by rw [add_comm, Nat.div_add_mod]
          refine ⟨⟨n % F, n / F⟩, ?_, hrec⟩
          simp only [Finset.mem_sigma, Ures, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq, hrec]
          exact ⟨⟨hlt, fun h => hn0 ((hper_Q₀ n (n % F) (Nat.mod_mod n F).symm).mpr h)⟩, hdv, hng⟩
      unfold px periodicDensityOf
      rw [← Finset.sum_div, ← Nat.cast_sum, Nat.cast_mul, ← mul_div_assoc,
          mul_div_mul_left _ _ (by exact_mod_cast (by omega : F ≠ 0)), hcards]
      convert rfl
    have hq_dvd_MX : ∀ q ∈ Qgood, q ∣ F * MX := fun q hq => by
      have hq1 := (hQg_sub q hq).1; have hqX := (hQg_sub q hq).2.1
      refine dvd_trans ?_ (dvd_mul_left MX F)
      rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
      intro p
      by_cases hp : p ∈ q.primeFactors
      · have hpr := Nat.prime_of_mem_primeFactors hp
        have hpS : p ∈ Nat.primesLE X := Nat.mem_primesLE.mpr
          ⟨(Nat.le_of_dvd hq1 (Nat.dvd_of_mem_primeFactors hp)).trans hqX, hpr⟩
        rw [show MX.factorization p = X + precMax X p by dsimp [MX]; rw [factorization_prod_pow hS]; simp [hpS]]
        have := (factorization_lt_self (p := p) hq1).le.trans hqX; omega
      · by_cases hpr : Nat.Prime p
        · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hp (Nat.mem_primeFactors.mpr ⟨hpr, hd, by omega⟩))]
          exact Nat.zero_le _
        · rw [Nat.factorization_eq_zero_of_not_prime _ hpr]; exact Nat.zero_le _
    have hmono : periodicDensityOf (F * MX) (fullCong Qgood a \ fullCong Q₀ a) ≤ tailHaar QX Q₀ a := by
      unfold tailHaar
      rw [Finset.union_eq_left.mpr hQ₀_sub_QX]
      refine periodicDensityOf_mono (Nat.mul_pos hF1 hMX_pos) (lcm_id_pos hQX1)
        (isPeriodic_sdiff (isPeriodic_fullCong hq_dvd_MX)
          (isPeriodic_fullCong fun r hr => (Finset.dvd_lcm hr).trans (dvd_mul_right F MX)))
        (isPeriodic_sdiff (isPeriodic_fullCong fun q hq => Finset.dvd_lcm hq)
          (isPeriodic_fullCong fun r hr => Finset.dvd_lcm (hQ₀_sub_QX hr)))
        fun n ⟨⟨q, hqg, hm⟩, hn0⟩ => ⟨⟨q, (Finset.mem_filter.mp hqg).1, hm⟩, hn0⟩
    have htail_le : tailHaar QX Q₀ a ≤ η := by
      rw [tailHaar_eq_sub hQX1 hQ₀_sub_QX]
      have hQX_le : prefixHaar QX a ≤ haarMeasure Q a :=
        le_ciSup (f := fun N => prefixHaar (truncQ Q N) a)
          ⟨1, by rintro _ ⟨N, rfl⟩; exact prefixHaar_le_one _ _⟩ X
      have hclose := (abs_lt.mp (Real.dist_eq _ _ ▸ hY₀ Y ((le_max_right 2 Y₀).trans hY))).1
      linarith
    rw [hsum_eq]; exact mul_le_mul_of_nonneg_left (hmono.trans htail_le) (Nat.cast_nonneg _)
  -- Per-residue contribution bound
  let badRes := Ures.filter (fun x => β / (2 : ℝ) ^ k < px x)
  have hbad_card : (badRes.card : ℝ) ≤ (F : ℝ) * (δ / 12) := by
    have hthr : 0 < β / (2 : ℝ) ^ k := by positivity
    have h1 : (badRes.card : ℝ) * (β / (2 : ℝ) ^ k) ≤ ∑ x ∈ Ures, px x := by
      calc (badRes.card : ℝ) * (β / (2 : ℝ) ^ k)
          = ∑ _x ∈ badRes, (β / (2 : ℝ) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ badRes, px x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.le
        _ ≤ ∑ x ∈ Ures, px x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun x _ _ => periodicDensityOf_nonneg _ _
    have h2 : (badRes.card : ℝ) * (β / (2 : ℝ) ^ k) ≤ ((F : ℝ) * (δ / 12)) * (β / (2 : ℝ) ^ k) := by
      dsimp [η] at havg_px; linarith
    exact le_of_mul_le_mul_right h2 hthr
  have hres_bound : ∀ x ∈ Ures,
      nuX X (fun n => F ≤ n ∧ n % F = x ∧ n ∈ delayedHit (Qgood : Set ℕ) a) ≤
        (if x ∈ badRes then (3 : ℝ≥0∞) else ENNReal.ofReal (δ / 4)) / (F : ℝ≥0∞) := by
    intro x hxU
    have hx := Finset.mem_range.mp (Finset.mem_filter.mp hxU).1
    obtain ⟨c, b, hc1, hb_val, hhit, hexp⟩ :=
      residue_shift_setup (by omega) hL2 hF1 hx hQg_sub
    have hshift_nu : nuX X (fun n => F ≤ n ∧ n % F = x ∧ n ∈ delayedHit (Qgood : Set ℕ) a) ≤
        nuX X (hitsCond2 X k (2 * F) c b) / (F : ℝ≥0∞) := by
      rw [nuX_eq_sum_ite, nuX_eq_sum_ite, ennreal_sum_div]
      let A := (Finset.Icc 1 X).filter (fun n => F ≤ n ∧ n % F = x ∧ n ∈ delayedHit (Qgood : Set ℕ) a)
      let B := (Finset.Icc 1 X).filter (hitsCond2 X k (2 * F) c b)
      have hinj : Set.InjOn (fun n => n / F) A := by
        intro n₁ h₁ n₂ h₂ hdiv
        dsimp only at hdiv
        rw [← Nat.div_add_mod n₁ F, ← Nat.div_add_mod n₂ F, hdiv,
            (Finset.mem_filter.mp h₁).2.2.1, (Finset.mem_filter.mp h₂).2.2.1]
      have hsub : A.image (fun n => n / F) ⊆ B := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨n, hn, rfl⟩
        rcases Finset.mem_filter.mp hn with ⟨hnI, hFn, hnx, hhd⟩
        have hh := hhit n hFn (Finset.mem_Icc.mp hnI).2 hnx hhd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hh.1, hh.2.1⟩, hh⟩
      calc ∑ n ∈ A, ENNReal.ofReal ((n : ℝ) * Real.log (X : ℝ))⁻¹
          ≤ ∑ n ∈ A, ENNReal.ofReal (((n / F : ℕ) : ℝ) * Real.log (X : ℝ))⁻¹ / (F : ℝ≥0∞) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hFn := (Finset.mem_filter.mp hn).2.1
            have hv1 : 1 ≤ n / F := (Nat.le_div_iff_mul_le hF1).mpr (by omega)
            rw [← ENNReal.ofReal_natCast F, ← ENNReal.ofReal_div_of_pos (by exact_mod_cast hF1)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_eq_mul_inv, ← mul_inv]
            refine inv_anti₀ (mul_pos (mul_pos (by exact_mod_cast hv1) hLpos) (by exact_mod_cast hF1)) ?_
            have hmul : (n / F) * F ≤ n := by rw [mul_comm]; exact Nat.mul_div_le n F
            have hmulr : ((n / F : ℕ) : ℝ) * (F : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmul
            change ((n / F : ℕ) : ℝ) * logX X * (F : ℝ) ≤ (n : ℝ) * logX X
            nlinarith
        _ = ∑ v ∈ A.image (fun n => n / F), ENNReal.ofReal ((v : ℝ) * Real.log (X : ℝ))⁻¹ / (F : ℝ≥0∞) :=
            (Finset.sum_image (f := fun v : ℕ => ENNReal.ofReal ((v : ℝ) * Real.log (X : ℝ))⁻¹ / (F : ℝ≥0∞)) hinj).symm
        _ ≤ ∑ v ∈ B, ENNReal.ofReal ((v : ℝ) * Real.log (X : ℝ))⁻¹ / (F : ℝ≥0∞) :=
            Finset.sum_le_sum_of_subset hsub
    refine hshift_nu.trans (ENNReal.div_le_div_right ?_ _)
    split_ifs with hxb
    · exact nuX_le_three hX2 _
    · have hpx_le : px x ≤ β / (2 : ℝ) ^ k := by
        by_contra hgt; push Not at hgt
        exact hxb (Finset.mem_filter.mpr ⟨hxU, hgt⟩)
      have hexp_le : expF X k b ≤ ENNReal.ofReal β := by
        refine hexp.trans ?_
        rw [show (2 : ℝ≥0∞) ^ k = ENNReal.ofReal ((2 : ℝ) ^ k) by simp,
            ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (2 : ℝ) ^ k * px x ≤ (2 : ℝ) ^ k * (β / (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hpx_le (by positivity)
          _ = β := by field_simp
      exact hX_ind X hXind c b hc1 hb_val hexp_le
  -- Combine all three pieces: `n < F`, `Qbad`, and `Ures`
  have hmain_nu : nuX X (fun n => n ∈ delayedHit (QX : Set ℕ) a \ fullCong Q₀ a) ≤ ENNReal.ofReal δ := by
    have hcov : nuX X (fun n => n ∈ delayedHit (QX : Set ℕ) a \ fullCong Q₀ a) ≤
        nuX X (fun n => n < F) + nuX X (fun n => n ∈ delayedHit (Qbad : Set ℕ) a) +
        nuX X (fun n => ∃ x ∈ Ures, F ≤ n ∧ n % F = x ∧ n ∈ delayedHit (Qgood : Set ℕ) a) := by
      refine (nuX_mono (E₂ := fun n => (n < F ∨ n ∈ delayedHit (Qbad : Set ℕ) a) ∨
        ∃ x ∈ Ures, F ≤ n ∧ n % F = x ∧ n ∈ delayedHit (Qgood : Set ℕ) a) fun n hn1 _ ⟨⟨_, q, hqx, hqn, hm⟩, hn0⟩ => ?_).trans
          ((nuX_or_le _ _).trans (add_le_add_left (nuX_or_le _ _) _))
      by_cases hnF : n < F
      · exact Or.inl (Or.inl hnF)
      · by_cases hqg : q ∈ Qgood
        · refine Or.inr ⟨n % F, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hF1),
            fun h => hn0 ((hper_Q₀ n (n % F) (Nat.mod_mod n F).symm).mpr h)⟩,
            by omega, rfl, ⟨hn1, q, hqg, hqn, hm⟩⟩
        · have hqb : q ∈ Qbad := by
            simp only [Qgood, Qbad, Finset.mem_filter] at hqg ⊢
            exact ⟨hqx, fun h => hqg ⟨hqx, h⟩⟩
          exact Or.inl (Or.inr ⟨hn1, q, hqb, hqn, hm⟩)
    have hsmall_nu : nuX X (fun n => n < F) ≤ ENNReal.ofReal (δ / 4) := by
      refine (nuX_le_card_mul (w := ENNReal.ofReal (logX X)⁻¹) fun n hn1 _ _ => ?_).trans ?_
      · refine ENNReal.ofReal_le_ofReal (inv_anti₀ hLpos ?_)
        have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        change logX X ≤ (n : ℝ) * logX X; nlinarith
      · have hcard : ((Finset.Icc 1 X).filter (fun n => n < F)).card ≤ F :=
          (Finset.card_le_card fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2).trans (by simp)
        calc (((Finset.Icc 1 X).filter (fun n => n < F)).card : ℝ≥0∞) * ENNReal.ofReal (logX X)⁻¹
            ≤ (F : ℝ≥0∞) * ENNReal.ofReal (logX X)⁻¹ := mul_le_mul_left (Nat.cast_le.mpr hcard) _
          _ = ENNReal.ofReal ((F : ℝ) / logX X) := by
              rw [← ENNReal.ofReal_natCast F, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), div_eq_mul_inv]
          _ ≤ ENNReal.ofReal (δ / 4) := ENNReal.ofReal_le_ofReal hF_err
    have hbad_nu : nuX X (fun n => n ∈ delayedHit (Qbad : Set ℕ) a) ≤ ENNReal.ofReal (δ / 4) :=
      (nuX_bad_prime_pow_le hL2 Qbad a hQb_sub).trans (ENNReal.ofReal_le_ofReal hbad_err)
    have hgood_nu : nuX X (fun n => ∃ x ∈ Ures, F ≤ n ∧ n % F = x ∧ n ∈ delayedHit (Qgood : Set ℕ) a) ≤
        ENNReal.ofReal (δ / 2) := by
      calc _ ≤ ∑ x ∈ Ures, nuX X (fun n => F ≤ n ∧ n % F = x ∧ n ∈ delayedHit (Qgood : Set ℕ) a) :=
            nuX_exists_le Ures _
        _ ≤ ∑ x ∈ Ures, (if x ∈ badRes then (3 : ℝ≥0∞) else ENNReal.ofReal (δ / 4)) / (F : ℝ≥0∞) :=
            Finset.sum_le_sum hres_bound
        _ = (∑ x ∈ Ures, if x ∈ badRes then (3 : ℝ≥0∞) else ENNReal.ofReal (δ / 4)) / (F : ℝ≥0∞) :=
            (ennreal_sum_div _ _ _).symm
        _ ≤ (∑ x ∈ Ures, ((if x ∈ badRes then (3 : ℝ≥0∞) else 0) + ENNReal.ofReal (δ / 4))) / (F : ℝ≥0∞) :=
            ENNReal.div_le_div_right (Finset.sum_le_sum fun x _ => by split_ifs <;> simp) _
        _ ≤ ENNReal.ofReal (δ / 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                show (∑ x ∈ Ures, if x ∈ badRes then (3 : ℝ≥0∞) else 0) = (badRes.card : ℝ≥0∞) * 3 by
                  rw [← Finset.sum_filter, show Ures.filter (fun x => x ∈ badRes) = badRes by
                    ext x; simp [badRes], Finset.sum_const, nsmul_eq_mul]]
            have hU_le : Ures.card ≤ F := (Finset.card_filter_le _ _).trans (by simp)
            calc ((badRes.card : ℝ≥0∞) * 3 + (Ures.card : ℝ≥0∞) * ENNReal.ofReal (δ / 4)) / (F : ℝ≥0∞)
                ≤ ((badRes.card : ℝ≥0∞) * 3 + (F : ℝ≥0∞) * ENNReal.ofReal (δ / 4)) / (F : ℝ≥0∞) :=
                  ENNReal.div_le_div_right (add_le_add_right (mul_le_mul_left (Nat.cast_le.mpr hU_le) _) _) _
              _ = ENNReal.ofReal (((badRes.card : ℝ) * 3 + (F : ℝ) * (δ / 4)) / (F : ℝ)) := by
                  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
                      ← ENNReal.ofReal_natCast badRes.card, ← ENNReal.ofReal_natCast F,
                      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
                      ← ENNReal.ofReal_add (by positivity) (by positivity),
                      ← ENNReal.ofReal_div_of_pos (by exact_mod_cast hF1)]
              _ ≤ ENNReal.ofReal (δ / 2) := by
                  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by exact_mod_cast hF1)).mpr ?_)
                  linarith
    calc _ ≤ ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 2) :=
          hcov.trans (add_le_add (add_le_add hsmall_nu hbad_nu) hgood_nu)
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith),
              ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1; ring
  rw [logMass_eq_nuX_toReal hX2]
  exact ENNReal.toReal_le_of_le_ofReal hδ.le hmain_nu

/-! ### 7. Main theorems and `k = 0` corollaries -/

/-- Main theorem of `25/9sdnbe` (finite union, distinct centers and exception bounds):
the logarithmic density of `⋃_i B_i` equals `μ(⋃_i U_i)`. -/
theorem finite_union_log_density {m : ℕ} (Qs : Fin m → Set ℕ) (as : Fin m → ℕ → ℤ)
    (hs : Fin m → ProfiniteInt) (ks : Fin m → ℕ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q)
    (hExc : ∀ i, HasAtMostKExceptions (Qs i) (as i) (hs i) (ks i)) :
    Tendsto (fun X => logMass X (unionDelayedHit Qs as)) atTop
      (nhds (unionHaarMeasure Qs as)) :=
  union_log_density_of_vanishing_tails Qs as hQ fun i =>
    single_system_vanishing_tail (hQ i) (hExc i)

/-- Main theorem of `25/9sdnbe` (finite union, survivor set):
the logarithmic density of `(⋃_i B_i)ᶜ` equals `1 - μ(⋃_i U_i)`. -/
theorem finite_union_survivor_log_density {m : ℕ} (Qs : Fin m → Set ℕ) (as : Fin m → ℕ → ℤ)
    (hs : Fin m → ProfiniteInt) (ks : Fin m → ℕ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q)
    (hExc : ∀ i, HasAtMostKExceptions (Qs i) (as i) (hs i) (ks i)) :
    Tendsto (fun X => logMass X (unionDelayedHit Qs as)ᶜ) atTop
      (nhds (1 - unionHaarMeasure Qs as)) :=
  union_survivor_of_log_density Qs as (finite_union_log_density Qs as hs ks hQ hExc)

/-- Main theorem of `25/9sdnbe` (finite union, lower natural density):
`liminf_{X → ∞} d_X(⋃_i B_i) = μ(⋃_i U_i)`. -/
theorem finite_union_lower_nat_density {m : ℕ} (Qs : Fin m → Set ℕ) (as : Fin m → ℕ → ℤ)
    (hs : Fin m → ProfiniteInt) (ks : Fin m → ℕ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q)
    (hExc : ∀ i, HasAtMostKExceptions (Qs i) (as i) (hs i) (ks i)) :
    liminf (fun X => natMass X (unionDelayedHit Qs as)) atTop =
      unionHaarMeasure Qs as :=
  union_lower_nat_of_log_density Qs as (finite_union_log_density Qs as hs ks hQ hExc)

/-- Main theorem of `25/9sdnbe` (single profinite center `h`, at most `k` exceptions per modulus):
the logarithmic density of `B` equals `μ(U)`. -/
theorem single_center_log_density (Q : Set ℕ) (a : ℕ → ℤ) (h : ProfiniteInt) (k : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hExc : HasAtMostKExceptions Q a h k) :
    Tendsto (fun X => logMass X (delayedHit Q a)) atTop (nhds (haarMeasure Q a)) := by
  rw [single_eq_union_delayed, single_eq_union_haar]
  exact finite_union_log_density (fun _ : Fin 1 => Q) (fun _ => a) (fun _ => h) (fun _ => k)
    (fun _ => hQ) (fun _ => hExc)

/-- Main theorem of `25/9sdnbe` (single center, survivor set):
the logarithmic density of `Bᶜ` equals `1 - μ(U)`. -/
theorem single_center_survivor_log_density (Q : Set ℕ) (a : ℕ → ℤ) (h : ProfiniteInt) (k : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hExc : HasAtMostKExceptions Q a h k) :
    Tendsto (fun X => logMass X (delayedHit Q a)ᶜ) atTop (nhds (1 - haarMeasure Q a)) := by
  rw [single_eq_union_delayed, single_eq_union_haar]
  exact finite_union_survivor_log_density (fun _ : Fin 1 => Q) (fun _ => a) (fun _ => h) (fun _ => k)
    (fun _ => hQ) (fun _ => hExc)

/-- Main theorem of `25/9sdnbe` (single center, lower natural density):
`liminf_{X → ∞} d_X(B) = μ(U)`. -/
theorem single_center_lower_nat_density (Q : Set ℕ) (a : ℕ → ℤ) (h : ProfiniteInt) (k : ℕ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hExc : HasAtMostKExceptions Q a h k) :
    liminf (fun X => natMass X (delayedHit Q a)) atTop = haarMeasure Q a := by
  rw [single_eq_union_delayed, single_eq_union_haar]
  exact finite_union_lower_nat_density (fun _ : Fin 1 => Q) (fun _ => a) (fun _ => h) (fun _ => k)
    (fun _ => hQ) (fun _ => hExc)

/-- Corollary (`k = 0`, recovering the finite-union main theorem of `25/4g4rzh`):
logarithmic density for a finite union of pairwise-compatible systems. -/
theorem compatible_finite_union_log_density (m : ℕ) (Qs : Fin m → Set ℕ) (as : Fin m → ℕ → ℤ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q) (hcompat : ∀ i, IsCompatible (Qs i) (as i)) :
    Tendsto (fun X => logMass X (unionDelayedHit Qs as)) atTop
      (nhds (unionHaarMeasure Qs as)) := by
  choose hs hhs using fun i => compatible_exists_profiniteCenter (hcompat i)
  exact finite_union_log_density Qs as hs (fun _ => 0) hQ hhs

/-- Corollary (`k = 0`, survivor set): logarithmic density of `(⋃_i B_i)ᶜ` equals `1 - μ(⋃_i U_i)`. -/
theorem compatible_finite_union_survivor_log_density (m : ℕ) (Qs : Fin m → Set ℕ) (as : Fin m → ℕ → ℤ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q) (hcompat : ∀ i, IsCompatible (Qs i) (as i)) :
    Tendsto (fun X => logMass X (unionDelayedHit Qs as)ᶜ) atTop
      (nhds (1 - unionHaarMeasure Qs as)) :=
  union_survivor_of_log_density Qs as (compatible_finite_union_log_density m Qs as hQ hcompat)

/-- Corollary (`k = 0`, lower natural density): `liminf d_X(⋃_i B_i) = μ(⋃_i U_i)`. -/
theorem compatible_finite_union_lower_nat_density (m : ℕ) (Qs : Fin m → Set ℕ) (as : Fin m → ℕ → ℤ)
    (hQ : ∀ i, ∀ q ∈ Qs i, 1 ≤ q) (hcompat : ∀ i, IsCompatible (Qs i) (as i)) :
    liminf (fun X => natMass X (unionDelayedHit Qs as)) atTop =
      unionHaarMeasure Qs as :=
  union_lower_nat_of_log_density Qs as (compatible_finite_union_log_density m Qs as hQ hcompat)

/-- Corollary (`k = 0`, single compatible system): logarithmic density equals `μ(U)`. -/
theorem compatible_single_center_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hcompat : IsCompatible Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)) atTop (nhds (haarMeasure Q a)) := by
  obtain ⟨h, hh⟩ := compatible_exists_profiniteCenter hcompat
  exact single_center_log_density Q a h 0 hQ hh

/-- Corollary (`k = 0`, single compatible system, survivors): logarithmic density equals `1 - μ(U)`. -/
theorem compatible_single_center_survivor_log_density (Q : Set ℕ) (a : ℕ → ℤ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hcompat : IsCompatible Q a) :
    Tendsto (fun X => logMass X (delayedHit Q a)ᶜ) atTop (nhds (1 - haarMeasure Q a)) := by
  obtain ⟨h, hh⟩ := compatible_exists_profiniteCenter hcompat
  exact single_center_survivor_log_density Q a h 0 hQ hh

/-- Corollary (`k = 0`, single compatible system, lower natural density): `liminf d_X(B) = μ(U)`. -/
theorem compatible_single_center_lower_nat_density (Q : Set ℕ) (a : ℕ → ℤ)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (hcompat : IsCompatible Q a) :
    liminf (fun X => natMass X (delayedHit Q a)) atTop = haarMeasure Q a := by
  obtain ⟨h, hh⟩ := compatible_exists_profiniteCenter hcompat
  exact single_center_lower_nat_density Q a h 0 hQ hh

end Erdos25SdnbeMain
