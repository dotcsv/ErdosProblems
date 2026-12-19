/-
Copyright 2026 Formalization of Erdős Problem 25 Submission 9sdnbe (Subset Selberg Sieve).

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
public import Erdos25Sdnbe.Geo
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Finset.Powerset

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subset Selberg Sieve and Prime-Power Tail (Sections 1 & 3 of `25/9sdnbe`)

Proves unconditionally:
1. `subset_selberg_sieve_Ico`: for `Z ≥ 2`, any finite set of primes `P ⊆ [2, Z]`, any
   forbidden residue `forb : ℕ → ℤ` per prime, and any integer interval `[a, a + H)` of
   length `H ≥ Z ^ B0Const` (`B0Const = 100`), the number of integers avoiding `forb p (mod p)`
   for all `p ∈ P` is at most `3 * H / eulerProdOf P`.
   (Includes Gap 1 fix: explicit `2 ≤ Z` and trivial `P = ∅` case.)
2. `subset_selberg_sieve_prog`: linear-progression corollary for `a₀ + step * s` when
   `Nat.Coprime step p` for all `p ∈ P`.
3. `prime_power_tail_le`: elementary tail bound for prime powers `p ^ a > M` with `a ≥ 2`,
   used in Section 1 to discard moduli divisible by a prime power `> L ^ 4`.
4. Elementary `eulerProdOf` and `Nat.totient` identities for prime-power products.
-/

@[expose] public section

open scoped BigOperators ArithmeticFunction.Moebius Classical
open Finset Erdos25Arith Erdos25Geo

namespace Erdos25SdnbeSieve

/-- Absolute sieve exponent `B₀ = 100` (exceeding `4 * 20 + 10` with room for `Z_Z`). -/
def B0Const : ℕ := 100

/-- Absolute window exponent `B₁ = 640` (exceeding `6 * B₀ + 20 = 620`). -/
def B1Const : ℕ := 640

/-- Euler product `∏_{p ∈ P} (1 - 1/p)⁻¹` over an arbitrary finite set of primes `P`. -/
noncomputable def eulerProdOf (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹

lemma eulerProdOf_empty : eulerProdOf ∅ = 1 := by simp [eulerProdOf]

lemma eulerProdOf_primesLE (N : ℕ) : eulerProdOf (Nat.primesLE N) = eulerProd N := rfl

lemma one_sub_inv_pos {p : ℕ} (hp : 2 ≤ p) : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  linarith

lemma inv_one_sub_inv_ge_one {p : ℕ} (hp : 2 ≤ p) : (1 : ℝ) ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hpos := one_sub_inv_pos hp
  have hle : 1 - (p : ℝ)⁻¹ ≤ 1 := by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)]
  exact one_le_inv₀ hpos |>.mpr hle

lemma inv_one_sub_inv_le_two {p : ℕ} (hp : 2 ≤ p) : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h1 : (1 : ℝ) / 2 ≤ 1 - (p : ℝ)⁻¹ := by linarith
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

lemma eulerProdOf_pos {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) : 0 < eulerProdOf P :=
  Finset.prod_pos fun p hp => inv_pos.mpr (one_sub_inv_pos (hP p hp).two_le)


private lemma real_prod_le_prod {α : Type*} {s : Finset α} {f g : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma real_one_le_prod {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  simpa using real_prod_le_prod (s := s) (f := fun _ => (1 : ℝ)) (g := f) (fun _ _ => zero_le_one) hf

lemma eulerProdOf_ge_one {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) : 1 ≤ eulerProdOf P :=
  real_one_le_prod fun p hp => inv_one_sub_inv_ge_one (hP p hp).two_le

lemma eulerProdOf_le_two_pow {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    eulerProdOf P ≤ (2 : ℝ) ^ P.card := by
  calc eulerProdOf P ≤ ∏ _p ∈ P, (2 : ℝ) :=
        real_prod_le_prod (fun p hp => (inv_pos.mpr (one_sub_inv_pos (hP p hp).two_le)).le) (fun p hp => inv_one_sub_inv_le_two (hP p hp).two_le)
    _ = (2 : ℝ) ^ P.card := by simp

lemma eulerProdOf_mono {P Q : Finset ℕ} (hPQ : P ⊆ Q) (hQ : ∀ p ∈ Q, Nat.Prime p) :
    eulerProdOf P ≤ eulerProdOf Q := by
  unfold eulerProdOf
  rw [← Finset.prod_sdiff hPQ]
  exact le_mul_of_one_le_left (eulerProdOf_pos fun p hp => hQ p (hPQ hp)).le
    (real_one_le_prod fun p hp => inv_one_sub_inv_ge_one (hQ p (Finset.mem_sdiff.mp hp).1).two_le)

lemma eulerProdOf_union {P Q : Finset ℕ} (hPQ : Disjoint P Q) :
    eulerProdOf (P ∪ Q) = eulerProdOf P * eulerProdOf Q :=
  Finset.prod_union hPQ

lemma eulerProdOf_sdiff {P Q : Finset ℕ} (hQP : Q ⊆ P) (hQ : ∀ p ∈ Q, Nat.Prime p) :
    eulerProdOf (P \ Q) = eulerProdOf P / eulerProdOf Q := by
  have h := Finset.prod_sdiff hQP (f := fun p : ℕ => (1 - (p : ℝ)⁻¹)⁻¹)
  change eulerProdOf (P \ Q) * eulerProdOf Q = eulerProdOf P at h
  exact eq_div_of_mul_eq (eulerProdOf_pos hQ).ne' h

lemma eulerProdOf_sdiff_ge {P E : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    eulerProdOf P / (2 : ℝ) ^ E.card ≤ eulerProdOf (P \ E) := by
  have heq : P \ E = P \ (P ∩ E) := by ext p; simp
  rw [heq, eulerProdOf_sdiff Finset.inter_subset_left (fun p hp => hP p (Finset.mem_inter.mp hp).1)]
  have h1 : eulerProdOf (P ∩ E) ≤ (2 : ℝ) ^ (P ∩ E).card :=
    eulerProdOf_le_two_pow fun p hp => hP p (Finset.mem_inter.mp hp).1
  have h2 : (2 : ℝ) ^ (P ∩ E).card ≤ (2 : ℝ) ^ E.card :=
    pow_le_pow_right₀ (by norm_num) (Finset.card_le_card Finset.inter_subset_right)
  exact div_le_div_of_nonneg_left (eulerProdOf_pos hP).le
    (eulerProdOf_pos fun p hp => hP p (Finset.mem_inter.mp hp).1) (h1.trans h2)

lemma eulerProdOf_eq_prod_one_add {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    eulerProdOf P = ∏ p ∈ P, (1 + ((p : ℝ) - 1)⁻¹) := by
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  have hne : (p : ℝ) ≠ 0 := by linarith
  have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [show 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) by field_simp [hne], inv_div]
  apply (div_eq_iff hne1).mpr; rw [add_mul, one_mul, inv_mul_cancel₀ hne1]; ring

private lemma coprime_finset_prod_right {a : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ x ∈ S, Nat.Coprime a (f x)) : Nat.Coprime a (∏ x ∈ S, f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.prod_insert hxt]
    exact (h x (Finset.mem_insert_self x t)).mul_right (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

/-- `Nat.totient` of a product of prime powers with positive exponents. -/
lemma totient_prod_prime_pow {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (e : ℕ → ℕ) (he : ∀ p ∈ S, 1 ≤ e p) :
    Nat.totient (∏ p ∈ S, p ^ e p) = ∏ p ∈ S, (p - 1) * p ^ (e p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    have hp := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ T, q ^ e q) := by
      refine coprime_finset_prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hpT (h ▸ hq)
      exact ((Nat.coprime_primes hp (hT q hq)).mpr hne).pow (e p) (e q)
    rw [Finset.prod_insert hpT, Finset.prod_insert hpT, Nat.totient_mul hcop,
      Nat.totient_prime_pow hp (he p (Finset.mem_insert_self p T)),
      ih hT (fun q hq => he q (Finset.mem_insert_of_mem hq)), mul_comm (p ^ (e p - 1))]

/-- Exact identity `M⁻¹ * eulerProdOf S = (Nat.totient M)⁻¹` for `M = ∏_{p ∈ S} p^{e p}` (`e p ≥ 1`). -/
lemma inv_prod_mul_eulerProdOf {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (e : ℕ → ℕ) (he : ∀ p ∈ S, 1 ≤ e p) :
    ((∏ p ∈ S, p ^ e p : ℕ) : ℝ)⁻¹ * eulerProdOf S =
      (Nat.totient (∏ p ∈ S, p ^ e p) : ℝ)⁻¹ := by
  rw [totient_prod_prime_pow hS e he]
  unfold eulerProdOf
  push_cast
  rw [← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := hS p hp
  have hep := he p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
  have hpow : (p : ℝ) ^ e p = (p : ℝ) ^ (e p - 1) * (p : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hep]
  have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hpr.one_le, Nat.cast_one]
  rw [hsub, hpow]
  have hp1_ne : (p : ℝ) ^ (e p - 1) ≠ 0 := by positivity
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have h1s_ne : 1 - (p : ℝ)⁻¹ ≠ 0 := (one_sub_inv_pos hpr.two_le).ne'
  field_simp

/-- Product of distinct primes is squarefree. -/
lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    have hp := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpT, Nat.squarefree_mul_iff]
    refine ⟨?_, hp.squarefree, ih hT⟩
    refine coprime_finset_prod_right fun q hq =>
      (Nat.coprime_primes hp (hT q hq)).mpr (fun h => hpT (h ▸ hq))

lemma prime_dvd_prod_primes_iff {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {p : ℕ}
    (hp : Nat.Prime p) : p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert q T hqT ih =>
    rw [Finset.prod_insert hqT, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (hS q (Finset.mem_insert_self q T)),
      ih (fun r hr => hS r (Finset.mem_insert_of_mem hr)), Finset.mem_insert]

lemma prod_primes_injOn {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (P.powerset : Set (Finset ℕ)) := by
  intro A hA B hB hab
  rw [Finset.mem_coe, Finset.mem_powerset] at hA hB
  ext p
  by_cases hp : Nat.Prime p
  · rw [← prime_dvd_prod_primes_iff (fun q hq => hP q (hA hq)) hp,
      ← prime_dvd_prod_primes_iff (fun q hq => hP q (hB hq)) hp]
    exact by dsimp only at hab; rw [hab]
  · exact iff_of_false (fun h => hp (hP p (hA h))) (fun h => hp (hP p (hB h)))

lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  have h := totient_prod_prime_pow hS (fun _ => 1) (fun _ _ => le_rfl)
  simpa using h

lemma sum_powerset_prod_totient {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    ∑ S ∈ P.powerset, (Nat.totient (∏ p ∈ S, p) : ℝ)⁻¹ = eulerProdOf P := by
  rw [eulerProdOf_eq_prod_one_add hP, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSp : ∀ p ∈ S, Nat.Prime p := fun p hp => hP p (Finset.mem_powerset.mp hS hp)
  rw [totient_prod_primes hSp, Nat.cast_prod, Finset.prod_inv_distrib]
  exact congrArg Inv.inv (Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (hSp p hp).one_le, Nat.cast_one])

lemma sum_powerset_prod_totient_mul_log {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    ∑ S ∈ P.powerset, (Nat.totient (∏ p ∈ S, p) : ℝ)⁻¹ * ∑ p ∈ S, Real.log (p : ℝ) =
      eulerProdOf P * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) := by
  let w : ℕ → ℝ := fun p => ((p : ℝ) - 1)⁻¹
  have hwt : ∀ S ∈ P.powerset, (Nat.totient (∏ p ∈ S, p) : ℝ)⁻¹ = ∏ p ∈ S, w p := by
    intro S hS
    have hSp : ∀ p ∈ S, Nat.Prime p := fun p hp => hP p (Finset.mem_powerset.mp hS hp)
    rw [totient_prod_primes hSp, Nat.cast_prod, Finset.prod_inv_distrib]; congr 1
    exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (hSp p hp).one_le, Nat.cast_one]
  calc ∑ S ∈ P.powerset, (Nat.totient (∏ p ∈ S, p) : ℝ)⁻¹ * ∑ p ∈ S, Real.log (p : ℝ)
      = ∑ S ∈ P.powerset, ∑ p ∈ P, if p ∈ S then (∏ q ∈ S, w q) * Real.log (p : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [hwt S hS, Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p; simp only [Finset.mem_filter]
        exact ⟨fun hp => ⟨Finset.mem_powerset.mp hS hp, hp⟩, fun h => h.2⟩
    _ = ∑ p ∈ P, Real.log (p : ℝ) * ∑ S ∈ P.powerset.filter (p ∈ ·), ∏ q ∈ S, w q := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
    _ = ∑ p ∈ P, Real.log (p : ℝ) * (w p * ∏ q ∈ P.erase p, (1 + w q)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        congr 1
        rw [Finset.prod_one_add, Finset.mul_sum]
        refine Finset.sum_bij (fun S _ => S.erase p) ?_ ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_powerset]
          rw [Finset.mem_filter, Finset.mem_powerset] at hS
          exact Finset.erase_subset_erase p hS.1
        · intro S₁ hS₁ S₂ hS₂ heq
          rw [Finset.mem_filter] at hS₁ hS₂
          rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
        · intro T hT
          rw [Finset.mem_powerset] at hT
          have hpT : p ∉ T := fun h => (Finset.notMem_erase p P) (hT h)
          refine ⟨insert p T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
            Finset.mem_insert_self p T⟩, Finset.erase_insert hpT⟩
          exact Finset.insert_subset hp (hT.trans (Finset.erase_subset p P))
        · intro S hS
          rw [Finset.mem_filter] at hS
          exact (Finset.mul_prod_erase S w hS.2).symm
    _ = eulerProdOf P * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum, eulerProdOf_eq_prod_one_add hP]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
        have hmul := (Finset.mul_prod_erase P (fun q => 1 + w q) hp).symm
        rw [hmul]
        have hrel : w p = (1 + w p) * (p : ℝ)⁻¹ := by
          dsimp [w]; have hne : (p : ℝ) ≠ 0 := by linarith
          have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
          apply mul_right_cancel₀ hne; rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
          apply mul_right_cancel₀ hne1
          rw [mul_right_comm, inv_mul_cancel₀ hne1, one_mul, add_mul, one_mul, inv_mul_cancel₀ hne1]; ring
        rw [div_eq_mul_inv]; nth_rw 1 [hrel]; ring

private lemma sum_moebius_dvd_of_sf {r s : ℕ} (hs : Squarefree s) (hrs : r ∣ s) :
    ∑ d ∈ s.divisors with r ∣ d, (μ d : ℝ) = if r = s then (μ r : ℝ) else 0 := by
  rcases hrs with ⟨m, rfl⟩
  have hrm_ne : r * m ≠ 0 := hs.ne_zero
  have hr_ne : r ≠ 0 := left_ne_zero_of_mul hrm_ne
  have hm_ne : m ≠ 0 := right_ne_zero_of_mul hrm_ne
  have hcop : Nat.Coprime r m := (Nat.squarefree_mul_iff.mp hs).1
  have hbij : ∑ d ∈ (r * m).divisors with r ∣ d, (μ d : ℝ) = ∑ k ∈ m.divisors, (μ (r * k) : ℝ) := by
    refine Finset.sum_bij (fun d _ => d / r) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd.2 with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hr_ne), Nat.mem_divisors]
      exact ⟨(Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hr_ne)).mp hd.1.1, hm_ne⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_filter] at hd₁ hd₂
      rw [← Nat.mul_div_cancel' hd₁.2, ← Nat.mul_div_cancel' hd₂.2, heq]
    · intro k hk
      rw [Nat.mem_divisors] at hk
      refine ⟨r * k, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left r hk.1, hrm_ne⟩, dvd_mul_right r k⟩,
        Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hr_ne)⟩
    · intro d hd; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2]
  rw [hbij]
  have hfac : ∑ k ∈ m.divisors, (μ (r * k) : ℝ) = (μ r : ℝ) * ∑ k ∈ m.divisors, (μ k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hk))
  rw [hfac]
  have hzeta : (∑ k ∈ m.divisors, (μ k : ℤ)) = if m = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
    have hsum : ∑ x ∈ m.divisorsAntidiagonal, μ x.1 * (ArithmeticFunction.zeta x.2 : ℤ) =
        ∑ k ∈ m.divisors, μ k := by
      rw [← Nat.sum_divisorsAntidiagonal (fun x _ => μ x)]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx2 : x.2 ≠ 0 := fun h0 => (Nat.mem_divisorsAntidiagonal.mp hx).2
        (by rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, h0, mul_zero])
      simp [ArithmeticFunction.zeta_apply_ne hx2]
    exact hsum.symm.trans h
  have hzetar : (∑ k ∈ m.divisors, (μ k : ℝ)) = if m = 1 then 1 else 0 := by
    simpa using congrArg (Int.cast (R := ℝ)) hzeta
  rw [hzetar]
  by_cases hm1 : m = 1
  · subst hm1; simp
  · have hne : r ≠ r * m := fun h => hm1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr_ne) (by simpa using h)).symm
    simp [hm1, hne]

/-- Lower bound `G₀ ≥ eulerProdOf P / 2` for `P ⊆ [2, Z]` (`Z ≥ 2`) and `W = Z ^ 20`. -/
lemma subset_selberg_G0_ge {Z : ℕ} (hZ : 2 ≤ Z) {P : Finset ℕ} (hP : P ⊆ Nat.primesLE Z) :
    eulerProdOf P / 2 ≤
      ∑ r ∈ (P.powerset.filter (fun S => ∏ p ∈ S, p ≤ Z ^ 20)).image (fun S => ∏ p ∈ S, p),
        (Nat.totient r : ℝ)⁻¹ := by
  have hPp : ∀ p ∈ P, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp (hP hp)).2
  rw [Finset.sum_image ((prod_primes_injOn hPp).mono (Finset.filter_subset _ _))]
  have hlog2_lo : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hlogZ_lo : (1 : ℝ) / 2 ≤ Real.log (Z : ℝ) := hlog2_lo.trans (Real.log_le_log (by norm_num) hZr)
  have hlogZ_pos : 0 < Real.log (Z : ℝ) := by linarith
  have hmert : ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ 9 * Real.log (Z : ℝ) := by
    have h1 : ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤
        ∑ p ∈ Nat.primesLE Z, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
      refine (Finset.sum_le_sum fun p hp => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hP fun p hp _ => ?_)
      · have hpr : (2 : ℝ) ≤ p := by exact_mod_cast (hPp p hp).two_le
        exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by linarith) (by linarith)
      · have hpr : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
        exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    have h2 := sum_primes_log_div_sub_one_le Z (by omega)
    have hlog4 : Real.log 4 ≤ 3 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith
    nlinarith
  let f : Finset ℕ → ℝ := fun S => (Nat.totient (∏ p ∈ S, p) : ℝ)⁻¹
  have hf_nn : ∀ S, 0 ≤ f S := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have htail : (20 * Real.log (Z : ℝ)) * ∑ S ∈ P.powerset.filter (fun S => ¬ ∏ p ∈ S, p ≤ Z ^ 20), f S ≤
      (9 * Real.log (Z : ℝ)) * eulerProdOf P := by
    rw [Finset.mul_sum]
    calc ∑ S ∈ P.powerset.filter (fun S => ¬ ∏ p ∈ S, p ≤ Z ^ 20), 20 * Real.log (Z : ℝ) * f S
        ≤ ∑ S ∈ P.powerset.filter (fun S => ¬ ∏ p ∈ S, p ≤ Z ^ 20), f S * ∑ p ∈ S, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun S hS => ?_
          rw [Finset.mem_filter, Finset.mem_powerset, not_le] at hS
          rw [mul_comm (f S)]
          refine mul_le_mul_of_nonneg_right ?_ (hf_nn S)
          have hlog_eq : ∑ p ∈ S, Real.log (p : ℝ) = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
            rw [Nat.cast_prod, Real.log_prod]
            intro p hp; exact Nat.cast_ne_zero.mpr (hPp p (hS.1 hp)).ne_zero
          rw [hlog_eq]
          have hgt : ((Z : ℝ) ^ 20) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by exact_mod_cast hS.2.le
          have := Real.log_le_log (by positivity) hgt
          rw [Real.log_pow, Nat.cast_ofNat] at this; linarith
      _ ≤ ∑ S ∈ P.powerset, f S * ∑ p ∈ S, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S hS _ => ?_
          refine mul_nonneg (hf_nn S) (Finset.sum_nonneg fun p hp => ?_)
          exact Real.log_nonneg (by exact_mod_cast (hPp p (Finset.mem_powerset.mp hS hp)).one_le)
      _ = eulerProdOf P * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) := sum_powerset_prod_totient_mul_log hPp
      _ ≤ (9 * Real.log (Z : ℝ)) * eulerProdOf P := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hmert (eulerProdOf_pos hPp).le
  have htail_half : ∑ S ∈ P.powerset.filter (fun S => ¬ ∏ p ∈ S, p ≤ Z ^ 20), f S ≤ eulerProdOf P / 2 := by
    have he := (eulerProdOf_pos hPp).le
    nlinarith
  have hsplit := Finset.sum_filter_add_sum_filter_not P.powerset (fun S => ∏ p ∈ S, p ≤ Z ^ 20) f
  rw [show ∑ S ∈ P.powerset, f S = eulerProdOf P from sum_powerset_prod_totient hPp] at hsplit
  linarith

/-- Core subset Selberg sieve avoiding `0 (mod p)` for all `p ∈ P ⊆ [2, Z]` (`Z ≥ 2`). -/
lemma subset_selberg_sieve_zero_Ico (a : ℤ) (H Z : ℕ) (hZ : 2 ≤ Z)
    {P : Finset ℕ} (hP : P ⊆ Nat.primesLE Z) :
    (((Finset.Ico a (a + (H : ℤ))).filter (fun n => ∀ p ∈ P, ¬ (p : ℤ) ∣ n)).card : ℝ) ≤
      2 * (H : ℝ) / eulerProdOf P + ((Z ^ 20 : ℕ) : ℝ) ^ 4 := by
  have hPp : ∀ p ∈ P, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp (hP hp)).2
  let W : ℕ := Z ^ 20
  have hW1 : 1 ≤ W := Nat.one_le_pow 20 Z (by omega)
  let D : Finset ℕ := (Finset.Icc 1 W).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, p ∈ P)
  have hD_eq : D = (P.powerset.filter (fun S => ∏ p ∈ S, p ≤ W)).image (fun S => ∏ p ∈ S, p) := by
    ext d
    simp only [D, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hd1, hdW⟩, hsf, hpf⟩
      refine ⟨d.primeFactors, ⟨hpf, ?_⟩, ?_⟩
      · rwa [Nat.prod_primeFactors_of_squarefree hsf]
      · exact Nat.prod_primeFactors_of_squarefree hsf
    · rintro ⟨S, ⟨hSP, hSW⟩, rfl⟩
      have hSp : ∀ p ∈ S, Nat.Prime p := fun p hp => hPp p (hSP hp)
      have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hSp p hp).pos
      refine ⟨⟨hpos, hSW⟩, squarefree_prod_primes hSp, fun p hp => ?_⟩
      have hpr := Nat.prime_of_mem_primeFactors hp
      exact hSP ((prime_dvd_prod_primes_iff hSp hpr).mp (Nat.dvd_of_mem_primeFactors hp))
  have hD_sub : ∀ {d s}, s ∈ D → d ∣ s → d ∈ D := by
    intro d s hs hds
    simp only [D, Finset.mem_filter, Finset.mem_Icc] at hs ⊢
    refine ⟨⟨Nat.pos_of_dvd_of_pos hds hs.1.1, (Nat.le_of_dvd hs.1.1 hds).trans hs.1.2⟩,
      hs.2.1.squarefree_of_dvd hds, fun p hp => hs.2.2 p ?_⟩
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans hds, by omega⟩
  have h1D : 1 ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hW1⟩, squarefree_one, by simp⟩
  let G : ℝ := ∑ r ∈ D, (Nat.totient r : ℝ)⁻¹
  have hG_ge : eulerProdOf P / 2 ≤ G := by dsimp [G]; rw [hD_eq]; exact subset_selberg_G0_ge hZ hP
  have hG_pos : 0 < G := lt_of_lt_of_le (half_pos (eulerProdOf_pos hPp)) hG_ge
  have hphi_pos : ∀ r ∈ D, (0 : ℝ) < (Nat.totient r : ℝ) := fun r hr =>
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1)
  let lam : ℕ → ℝ := fun d =>
    (d : ℝ) * (μ d : ℝ) * (∑ s ∈ D with d ∣ s, (Nat.totient s : ℝ)⁻¹) / G
  have hlam1 : lam 1 = 1 := by
    simp only [lam, Nat.cast_one, ArithmeticFunction.moebius_apply_one, Int.cast_one, mul_one,
      one_mul, one_dvd, Finset.filter_true]
    exact div_self hG_pos.ne'
  have hlam_abs : ∀ d ∈ D, |lam d| ≤ (d : ℝ) := by
    intro d _
    simp only [lam]
    have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    have hsum_nn : 0 ≤ ∑ s ∈ D with d ∣ s, (Nat.totient s : ℝ)⁻¹ :=
      Finset.sum_nonneg fun s hs => (inv_pos.mpr (hphi_pos s (Finset.mem_filter.mp hs).1)).le
    have hsum_le : ∑ s ∈ D with d ∣ s, (Nat.totient s : ℝ)⁻¹ ≤ G :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ D)
        (fun s hs _ => (inv_pos.mpr (hphi_pos s hs)).le)
    rw [abs_div, abs_of_pos hG_pos, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d),
      abs_of_nonneg hsum_nn, div_le_iff₀ hG_pos]
    calc (d : ℝ) * |(μ d : ℝ)| * ∑ s ∈ D with d ∣ s, (Nat.totient s : ℝ)⁻¹
        ≤ (d : ℝ) * 1 * G := mul_le_mul (mul_le_mul_of_nonneg_left hmu (Nat.cast_nonneg d))
          hsum_le hsum_nn (by positivity)
      _ = (d : ℝ) * G := by ring
  have hinv : ∀ r ∈ D, ∑ d ∈ D with r ∣ d, lam d / (d : ℝ) = (μ r : ℝ) / ((Nat.totient r : ℝ) * G) := by
    intro r hr
    have h1 : ∑ d ∈ D with r ∣ d, lam d / (d : ℝ) =
        G⁻¹ * ∑ d ∈ D with r ∣ d, ∑ s ∈ D with d ∣ s, (μ d : ℝ) * (Nat.totient s : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) :=
        Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
      rw [← Finset.mul_sum]; simp only [lam]; field_simp [hd_pos.ne', hG_pos.ne']
    rw [h1]
    have hswap' : ∑ d ∈ D with r ∣ d, ∑ s ∈ D with d ∣ s, (μ d : ℝ) * (Nat.totient s : ℝ)⁻¹ =
        ∑ s ∈ D, (Nat.totient s : ℝ)⁻¹ * (∑ d ∈ D, if r ∣ d ∧ d ∣ s then (μ d : ℝ) else 0) := by
      calc _ = ∑ d ∈ D, ∑ s ∈ D, if r ∣ d ∧ d ∣ s then (μ d : ℝ) * (Nat.totient s : ℝ)⁻¹ else 0 := by
              simp_rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun d _ => by by_cases hrd : r ∣ d <;> simp [hrd]
        _ = ∑ s ∈ D, ∑ d ∈ D, if r ∣ d ∧ d ∣ s then (μ d : ℝ) * (Nat.totient s : ℝ)⁻¹ else 0 := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [hswap']
    have hterm : ∀ s ∈ D, (∑ d ∈ D, if r ∣ d ∧ d ∣ s then (μ d : ℝ) else 0) =
        if r = s then (μ r : ℝ) else 0 := by
      intro s hs
      have hsf := (Finset.mem_filter.mp hs).2.1
      by_cases hrs : r ∣ s
      · rw [← sum_moebius_dvd_of_sf hsf hrs, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨fun ⟨_, hrd, hds⟩ => ⟨⟨hds, hsf.ne_zero⟩, hrd⟩,
          fun ⟨⟨hds, _⟩, hrd⟩ => ⟨hD_sub hs hds, hrd, hds⟩⟩
      · have hne : r ≠ s := fun h => hrs (h ▸ dvd_rfl)
        rw [ite_eq_right hne]
        exact Finset.sum_eq_zero fun d _ => ite_eq_right fun ⟨hrd, hds⟩ => hrs (hrd.trans hds)
    rw [Finset.sum_congr rfl (fun s hs => by rw [hterm s hs])]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq D r, ite_eq_left hr]; ring
  have hpt : (((Finset.Ico a (a + (H : ℤ))).filter (fun n => ∀ p ∈ P, ¬ (p : ℤ) ∣ n)).card : ℝ) ≤
      ∑ n ∈ Finset.Ico a (a + (H : ℤ)), (∑ d ∈ D.filter (fun d : ℕ => (d : ℤ) ∣ n), lam d) ^ 2 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hrn : ∀ p ∈ P, ¬ (p : ℤ) ∣ n
    · rw [ite_eq_left hrn, Nat.cast_one]
      have hfilt : D.filter (fun d : ℕ => (d : ℤ) ∣ n) = {1} := by
        ext d; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hdD, hdn⟩
          by_contra hdne
          rcases Nat.exists_prime_and_dvd hdne with ⟨p, hp, hpd⟩
          have hd_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdD).1).1
          have hpP := (Finset.mem_filter.mp hdD).2.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
          exact hrn p hpP ((Int.ofNat_dvd.mpr hpd).trans hdn)
        · rintro rfl; exact ⟨h1D, by simp⟩
      rw [hfilt, Finset.sum_singleton, hlam1]; norm_num
    · rw [ite_eq_right hrn, Nat.cast_zero]; exact sq_nonneg _
  have hexp : ∑ n ∈ Finset.Ico a (a + (H : ℤ)), (∑ d ∈ D.filter (fun d : ℕ => (d : ℤ) ∣ n), lam d) ^ 2 =
      ∑ d ∈ D, ∑ e ∈ D, lam d * lam e *
        (((Finset.Ico a (a + (H : ℤ))).filter (fun n => ((d.lcm e : ℕ) : ℤ) ∣ n)).card : ℝ) := by
    calc _ = ∑ n ∈ Finset.Ico a (a + (H : ℤ)),
            ∑ d ∈ D, ∑ e ∈ D, if (d : ℤ) ∣ n ∧ (e : ℤ) ∣ n then lam d * lam e else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [sq, Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by
            by_cases hd : (d : ℤ) ∣ n <;> by_cases he : (e : ℤ) ∣ n <;> simp [hd, he, mul_comm]
      _ = ∑ d ∈ D, ∑ n ∈ Finset.Ico a (a + (H : ℤ)),
            ∑ e ∈ D, if (d : ℤ) ∣ n ∧ (e : ℤ) ∣ n then lam d * lam e else 0 := Finset.sum_comm
      _ = ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ Finset.Ico a (a + (H : ℤ)),
            if (d : ℤ) ∣ n ∧ (e : ℤ) ∣ n then lam d * lam e else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have : (Ico a (a + (H : ℤ))).filter (fun n => (d : ℤ) ∣ n ∧ (e : ℤ) ∣ n) = (Ico a (a + (H : ℤ))).filter (fun n => ((d.lcm e : ℕ) : ℤ) ∣ n) := by ext n; simp only [Finset.mem_filter, Int.ofNat_dvd_left, Nat.lcm_dvd_iff]
          rw [this]
  have hmain_err : ∑ d ∈ D, ∑ e ∈ D, lam d * lam e *
        (((Finset.Ico a (a + (H : ℤ))).filter (fun n => ((d.lcm e : ℕ) : ℤ) ∣ n)).card : ℝ) ≤
      (H : ℝ) * (∑ d ∈ D, ∑ e ∈ D, lam d * lam e / (d.lcm e : ℝ)) +
        ∑ d ∈ D, ∑ e ∈ D, |lam d| * |lam e| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have hd_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have he_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
    have hrem := abs_card_multiples_Ico_sub_le_one a H (d.lcm e)
      (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega : d ≠ 0) (by omega : e ≠ 0)))
    set cc : ℝ := (((Finset.Ico a (a + (H : ℤ))).filter (fun n => ((d.lcm e : ℕ) : ℤ) ∣ n)).card : ℝ)
    have hdiff : lam d * lam e * cc - (H : ℝ) * (lam d * lam e / (d.lcm e : ℝ)) =
        lam d * lam e * (cc - (H : ℝ) / (d.lcm e : ℝ)) := by ring
    have hbd : lam d * lam e * (cc - (H : ℝ) / (d.lcm e : ℝ)) ≤ |lam d| * |lam e| := by
      calc _ ≤ |lam d * lam e * (cc - (H : ℝ) / (d.lcm e : ℝ))| := le_abs_self _
        _ = |lam d| * |lam e| * |cc - (H : ℝ) / (d.lcm e : ℝ)| := by rw [abs_mul, abs_mul]
        _ ≤ |lam d| * |lam e| * 1 := mul_le_mul_of_nonneg_left hrem (by positivity)
        _ = |lam d| * |lam e| := mul_one _
    linarith
  have hdiag : ∑ d ∈ D, ∑ e ∈ D, lam d * lam e / (d.lcm e : ℝ) = G⁻¹ := by
    have h1 : ∀ d ∈ D, ∀ e ∈ D, lam d * lam e / (d.lcm e : ℝ) =
        (lam d / (d : ℝ)) * (lam e / (e : ℝ)) * ∑ r ∈ D, if r ∣ d ∧ r ∣ e then (Nat.totient r : ℝ) else 0 := by
      intro d hd e he
      have hd_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have he_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      have htot : (∑ r ∈ D, if r ∣ d ∧ r ∣ e then (Nat.totient r : ℝ) else 0) = (d.gcd e : ℝ) := by
        rw [← Finset.sum_filter]
        have heq : D.filter (fun r => r ∣ d ∧ r ∣ e) = (d.gcd e).divisors := by
          ext r; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
          exact ⟨fun ⟨_, hrd, hre⟩ => ⟨⟨hrd, hre⟩, Nat.gcd_ne_zero_left (by omega : d ≠ 0)⟩,
            fun ⟨⟨hrd, hre⟩, _⟩ => ⟨hD_sub hd hrd, hrd, hre⟩⟩
        rw [heq]; exact_mod_cast Nat.sum_totient (d.gcd e)
      rw [htot]
      have hgl : (d.gcd e : ℝ) * (d.lcm e : ℝ) = (d : ℝ) * (e : ℝ) := by exact_mod_cast Nat.gcd_mul_lcm d e
      have hL_ne : (d.lcm e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero (by omega : d ≠ 0) (by omega : e ≠ 0))
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : d ≠ 0)
      have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : e ≠ 0)
      field_simp [hL_ne, hd_ne, he_ne]
      linear_combination -(lam d * lam e) * hgl
    calc _ = ∑ d ∈ D, ∑ e ∈ D, ∑ r ∈ D,
            if r ∣ d ∧ r ∣ e then (Nat.totient r : ℝ) * (lam d / (d : ℝ)) * (lam e / (e : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
          rw [h1 d hd e he, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      _ = ∑ d ∈ D, ∑ r ∈ D, ∑ e ∈ D,
            if r ∣ d ∧ r ∣ e then (Nat.totient r : ℝ) * (lam d / (d : ℝ)) * (lam e / (e : ℝ)) else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r ∈ D, ∑ d ∈ D, ∑ e ∈ D,
            if r ∣ d ∧ r ∣ e then (Nat.totient r : ℝ) * (lam d / (d : ℝ)) * (lam e / (e : ℝ)) else 0 :=
          Finset.sum_comm
      _ = ∑ r ∈ D, (Nat.totient r : ℝ) * (∑ d ∈ D with r ∣ d, lam d / (d : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sq, Finset.sum_filter (s := D), Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          by_cases hrd : r ∣ d
          · simp only [hrd, true_and, ↓reduceIte, Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
          · simp [hrd]
      _ = ∑ r ∈ D, (Nat.totient r : ℝ)⁻¹ * (G ^ 2)⁻¹ := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [hinv r hr]
          have hsf := (Finset.mem_filter.mp hr).2.1
          have hmu2 : (μ r : ℝ) ^ 2 = 1 := by
            have : (μ r : ℤ) ^ 2 = 1 := by
              exact ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
            exact_mod_cast this
          have hpr := (hphi_pos r hr).ne'
          rw [div_pow, hmu2, mul_pow, one_div, mul_inv]
          field_simp [hpr, hG_pos.ne']
      _ = G⁻¹ := by rw [← Finset.sum_mul]; change G * (G ^ 2)⁻¹ = G⁻¹; field_simp [hG_pos.ne']
  have herr : ∑ d ∈ D, ∑ e ∈ D, |lam d| * |lam e| ≤ (W : ℝ) ^ 4 := by
    have hsum_d : ∑ d ∈ D, |lam d| ≤ (W : ℝ) ^ 2 := by
      calc ∑ d ∈ D, |lam d| ≤ ∑ d ∈ Finset.Icc 1 W, (d : ℝ) :=
            (Finset.sum_le_sum hlam_abs).trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _))
        _ ≤ ∑ _d ∈ Finset.Icc 1 W, (W : ℝ) :=
            Finset.sum_le_sum fun d hd => Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2
        _ = (W : ℝ) ^ 2 := by simp [sq]
    calc ∑ d ∈ D, ∑ e ∈ D, |lam d| * |lam e| = (∑ d ∈ D, |lam d|) * (∑ e ∈ D, |lam e|) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
      _ ≤ (W : ℝ) ^ 2 * (W : ℝ) ^ 2 := mul_le_mul hsum_d hsum_d
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = (W : ℝ) ^ 4 := by ring
  have hmain_bd : (H : ℝ) * G⁻¹ ≤ 2 * (H : ℝ) / eulerProdOf P := by
    rw [show 2 * (H : ℝ) / eulerProdOf P = (H : ℝ) * (2 * (eulerProdOf P)⁻¹) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg H)
    calc G⁻¹ ≤ (eulerProdOf P / 2)⁻¹ := inv_anti₀ (half_pos (eulerProdOf_pos hPp)) hG_ge
      _ = 2 * (eulerProdOf P)⁻¹ := by rw [inv_div]; ring
  rw [hdiag] at hmain_err
  dsimp only [W] at herr
  linarith

/-- Subset Selberg sieve avoiding one arbitrary residue `forb p (mod p)` per `p ∈ P ⊆ [2, Z]`
for `Z ≥ 2` and `H ≥ Z ^ B0Const`. -/
theorem subset_selberg_sieve_Ico (a : ℤ) (H Z : ℕ) (hZ : 2 ≤ Z)
    {P : Finset ℕ} (hP : P ⊆ Nat.primesLE Z) (forb : ℕ → ℤ)
    (hH : Z ^ B0Const ≤ H) :
    (((Finset.Ico a (a + (H : ℤ))).filter
        (fun n => ∀ p ∈ P, ¬ (n ≡ forb p [ZMOD (p : ℤ)]))).card : ℝ) ≤
      3 * (H : ℝ) / eulerProdOf P := by
  have hPp : ∀ p ∈ P, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp (hP hp)).2
  by_cases hPe : P = ∅
  · subst hPe
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, filter_true, Int.card_Ico,
      add_sub_cancel_left, Int.toNat_natCast, eulerProdOf_empty, div_one]
    linarith [Nat.cast_nonneg (α := ℝ) H]
  obtain ⟨r₀, _, hr₀⟩ := exists_neg_crt P (fun p hp => (hPp p hp).one_le) forb (fun p hp q hq => by
    by_cases hpq : p = q
    · subst hpq; rfl
    · rw [(Nat.coprime_primes (hPp p hp) (hPp q hq)).mpr hpq]; simp [Int.modEq_one])
  have hcard_eq : ((Finset.Ico a (a + (H : ℤ))).filter
        (fun n => ∀ p ∈ P, ¬ (n ≡ forb p [ZMOD (p : ℤ)]))).card =
      ((Finset.Ico (a + (r₀ : ℤ)) (a + (r₀ : ℤ) + (H : ℤ))).filter
        (fun n => ∀ p ∈ P, ¬ (p : ℤ) ∣ n)).card := by
    refine Finset.card_bij (fun n _ => n + (r₀ : ℤ)) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
      refine ⟨by omega, fun p hp hpd => hn.2 p hp ?_⟩
      have h1 : n ≡ -(r₀ : ℤ) [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr (by
        rw [show -(r₀ : ℤ) - n = -(n + (r₀ : ℤ)) by ring]; exact hpd.neg_right)
      exact h1.trans (hr₀ p hp)
    · intro n₁ _ n₂ _ h; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Ico] at hm
      refine ⟨m - (r₀ : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), fun p hp hmod =>
        hm.2 p hp ?_⟩, by omega⟩
      have h1 : m - (r₀ : ℤ) ≡ -(r₀ : ℤ) [ZMOD (p : ℤ)] := hmod.trans (hr₀ p hp).symm
      rw [Int.modEq_iff_dvd] at h1
      have h2 : -(r₀ : ℤ) - (m - (r₀ : ℤ)) = -m := by ring
      rw [h2] at h1; exact Int.dvd_neg.mp h1
  rw [hcard_eq]
  have hsieve := subset_selberg_sieve_zero_Ico (a + (r₀ : ℤ)) H Z hZ hP
  have hep_le : eulerProdOf P ≤ 12288 * (Z : ℝ) := by
    have h1 := eulerProdOf_mono hP (fun p hp => (Nat.mem_primesLE.mp hp).2)
    rw [eulerProdOf_primesLE] at h1
    have h2 := (eulerProd_bounds Z hZ).2
    have hC : Real.exp (6 * Real.log 4) = 4096 := by
      rw [show 6 * Real.log 4 = Real.log ((4 : ℝ) ^ 6) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by norm_num)]
      norm_num
    have hlog : Real.log (Z : ℝ) ≤ (Z : ℝ) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hZ1 : (1 : ℝ) ≤ Z := by exact_mod_cast (by omega : 1 ≤ Z)
    rw [hC] at h2; nlinarith
  have herr_le : ((Z ^ 20 : ℕ) : ℝ) ^ 4 ≤ (H : ℝ) / eulerProdOf P := by
    rw [le_div_iff₀ (eulerProdOf_pos hPp)]
    have h12288 : (12288 : ℝ) ≤ (Z : ℝ) ^ 19 := by
      calc (12288 : ℝ) ≤ (2 : ℝ) ^ 19 := by norm_num
        _ ≤ (Z : ℝ) ^ 19 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hZ) 19
    have hHr : (Z : ℝ) ^ 100 ≤ (H : ℝ) := by exact_mod_cast hH
    calc ((Z ^ 20 : ℕ) : ℝ) ^ 4 * eulerProdOf P
        ≤ (Z : ℝ) ^ 80 * (12288 * (Z : ℝ)) := by
          push_cast; rw [← pow_mul]
          exact mul_le_mul_of_nonneg_left hep_le (by positivity)
      _ ≤ (Z : ℝ) ^ 80 * ((Z : ℝ) ^ 19 * (Z : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h12288 (by positivity)) (by positivity)
      _ = (Z : ℝ) ^ 100 := by ring
      _ ≤ (H : ℝ) := hHr
  have : 2 * (H : ℝ) / eulerProdOf P + (H : ℝ) / eulerProdOf P = 3 * (H : ℝ) / eulerProdOf P := by ring
  linarith

/-- Linear-progression corollary: for `a₀ + step * s` with `Nat.Coprime step p` for all `p ∈ P`,
the number of `s ∈ [0, H)` with `∀ p ∈ P, ¬ p ∣ a₀ + step * s` is at most `3 * H / eulerProdOf P`. -/
theorem subset_selberg_sieve_range_prog (a₀ step H Z : ℕ) (hZ : 2 ≤ Z)
    {P : Finset ℕ} (hP : P ⊆ Nat.primesLE Z)
    (hcop : ∀ p ∈ P, Nat.Coprime step p)
    (hH : Z ^ B0Const ≤ H) :
    (((Finset.range H).filter (fun s => ∀ p ∈ P, ¬ p ∣ a₀ + step * s)).card : ℝ) ≤
      3 * (H : ℝ) / eulerProdOf P := by
  let forb : ℕ → ℤ := fun p => -((a₀ : ℤ) * (Nat.gcdA step p))
  have hcard : ((Finset.range H).filter (fun s => ∀ p ∈ P, ¬ p ∣ a₀ + step * s)).card ≤
      ((Finset.Ico (0 : ℤ) (0 + (H : ℤ))).filter
        (fun n => ∀ p ∈ P, ¬ (n ≡ forb p [ZMOD (p : ℤ)]))).card := by
    refine Finset.card_le_card_of_injOn (fun s : ℕ => (s : ℤ)) ?_ (fun _ _ _ _ h => Int.ofNat.inj h)
    intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hs ⊢
    refine ⟨⟨by omega, by omega⟩, fun p hp hmod => hs.2 p hp ?_⟩
    have hmul : (step : ℤ) * (s : ℤ) ≡ (step : ℤ) * forb p [ZMOD (p : ℤ)] := hmod.mul_left _
    have hbez : (step : ℤ) * Nat.gcdA step p + (p : ℤ) * Nat.gcdB step p = 1 := by
      have := Nat.gcd_eq_gcd_ab step p; rw [hcop p hp, Nat.cast_one] at this; linarith
    have hstep_inv : (step : ℤ) * Nat.gcdA step p ≡ 1 [ZMOD (p : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨Nat.gcdB step p, by linarith⟩
    have hf : (step : ℤ) * forb p ≡ -(a₀ : ℤ) [ZMOD (p : ℤ)] := by
      dsimp [forb]
      rw [show (step : ℤ) * -((a₀ : ℤ) * Nat.gcdA step p) = -(a₀ : ℤ) * ((step : ℤ) * Nat.gcdA step p) by ring]
      simpa using hstep_inv.mul_left (-(a₀ : ℤ))
    have hsum : ((a₀ + step * s : ℕ) : ℤ) ≡ 0 [ZMOD (p : ℤ)] := by
      push_cast
      have := (hmul.trans hf).add_left (a₀ : ℤ)
      simpa using this
    exact Int.ofNat_dvd.mp (Int.modEq_zero_iff_dvd.mp hsum)
  exact (Nat.cast_le.mpr hcard).trans (subset_selberg_sieve_Ico 0 H Z hZ hP forb hH)

/-- Simple upper bound on a nonempty subset of a progression in `[A, B)` of step `q ≥ 1`. -/
lemma card_prog_Ico_le {S : Finset ℕ} {q A B : ℕ} (_hq : 0 < q)
    (hAB : ∀ n ∈ S, A ≤ n ∧ n < B)
    (hstep : ∀ n₁ ∈ S, ∀ n₂ ∈ S, n₁ ≤ n₂ → q ∣ n₂ - n₁) :
    S.card ≤ (B - A) / q + 1 := by
  by_cases hS : S.Nonempty
  · let n₀ := S.min' hS
    have hn₀ : n₀ ∈ S := Finset.min'_mem S hS
    have hle : ∀ n ∈ S, n₀ ≤ n := fun n hn => Finset.min'_le S n hn
    have hsub : S.image (fun n => (n - n₀) / q) ⊆ Finset.range ((B - A) / q + 1) := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨n, hn, rfl⟩
      rw [Finset.mem_range]
      have h1 := hAB n hn
      have h2 := hAB n₀ hn₀
      have : n - n₀ ≤ B - A := by omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right this)
    calc S.card = (S.image (fun n => (n - n₀) / q)).card := by
          symm; refine Finset.card_image_of_injOn fun n₁ hn₁ n₂ hn₂ heq => ?_
          have h1 := Nat.mul_div_cancel' (hstep n₀ hn₀ n₁ hn₁ (hle n₁ hn₁))
          have h2 := Nat.mul_div_cancel' (hstep n₀ hn₀ n₂ hn₂ (hle n₂ hn₂))
          have h12 : n₁ - n₀ = n₂ - n₀ := by rw [← h1, ← h2, heq]
          have := hle n₁ hn₁; have := hle n₂ hn₂; omega
      _ ≤ (B - A) / q + 1 := by simpa using Finset.card_le_card hsub
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

/-- Elementary telescoping sum `∑_{k ∈ Icc a b} 1 / k^2 ≤ 2 / a` for `a ≥ 1`. -/
lemma sum_inv_sq_le_two_div {a b : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc a b, ((k : ℝ) ^ 2)⁻¹ ≤ 2 / (a : ℝ) := by
  by_cases hab : a ≤ b
  · have hsplit : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hrest : ∑ k ∈ Finset.Icc (a + 1) b, ((k : ℝ) ^ 2)⁻¹ ≤ (a : ℝ)⁻¹ := by
      calc ∑ k ∈ Finset.Icc (a + 1) b, ((k : ℝ) ^ 2)⁻¹
          ≤ ∑ k ∈ Finset.Icc (a + 1) b, (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 := (Finset.mem_Icc.mp hk).1
            have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
            have hkm_pos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
            have hkm_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            rw [hkm_eq] at hkm_pos ⊢
            field_simp; nlinarith
        _ = ∑ j ∈ Finset.range (b - a), (((a + j : ℕ) : ℝ)⁻¹ - ((a + (j + 1) : ℕ) : ℝ)⁻¹) := by
            refine Finset.sum_bij (fun k _ => k - (a + 1)) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hk; omega
            · intro k₁ hk₁ k₂ hk₂ h; have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨a + 1 + j, Finset.mem_Icc.mpr (by omega), by omega⟩
            · intro k hk; have := Finset.mem_Icc.mp hk
              congr 3 <;> omega
        _ = (a : ℝ)⁻¹ - ((a + (b - a) : ℕ) : ℝ)⁻¹ := by
            simpa using Finset.sum_range_sub' (fun j => ((a + j : ℕ) : ℝ)⁻¹) (b - a)
        _ ≤ (a : ℝ)⁻¹ := by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (a + (b - a)))]
    have ha_ge : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have ha_sq : ((a : ℝ) ^ 2)⁻¹ ≤ (a : ℝ)⁻¹ := inv_anti₀ (by linarith) (by nlinarith)
    linarith [div_eq_mul_inv (2 : ℝ) (a : ℝ)]
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]; positivity

/-- Geometric tail `∑_{e ∈ Icc e₀ E} (p : ℝ)⁻¹ ^ e ≤ 2 * (p : ℝ)⁻¹ ^ e₀` for `p ≥ 2`. -/
lemma sum_inv_pow_Icc_le {p e₀ E : ℕ} (hp : 2 ≤ p) :
    ∑ e ∈ Finset.Icc e₀ E, ((p : ℝ) ^ e)⁻¹ ≤ 2 * ((p : ℝ) ^ e₀)⁻¹ := by
  by_cases h : e₀ ≤ E
  · have hsum : ∑ e ∈ Finset.Icc e₀ E, ((p : ℝ) ^ e)⁻¹ =
        ((p : ℝ) ^ e₀)⁻¹ * ∑ j ∈ Finset.range (E - e₀ + 1), ((p : ℝ)⁻¹) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun e _ => e - e₀) ?_ ?_ ?_ ?_
      · intro e he; rw [Finset.mem_range]; have := Finset.mem_Icc.mp he; omega
      · intro e₁ h₁ e₂ h₂ heq; have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨e₀ + j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro e he; have := (Finset.mem_Icc.mp he).1
        rw [← inv_pow, ← inv_pow, ← pow_add, Nat.add_sub_cancel' this]
    rw [hsum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    rw [geom_sum_eq hlt.ne]
    have hnum : (p : ℝ)⁻¹ ^ (E - e₀ + 1) - 1 ≥ -1 := by linarith [pow_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)) (E - e₀ + 1)]
    have hden : (p : ℝ)⁻¹ - 1 ≤ -(1 / 2 : ℝ) := by
      have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
    rw [div_le_iff_of_neg (by linarith)]; linarith
  · rw [Finset.Icc_eq_empty h, Finset.sum_empty]; positivity

/-- Elementary prime-power reciprocal tail: for `X ≥ 1` and real `M ≥ 1`,
`∑_{p ∈ Icc 2 X} ∑_{a ∈ Icc 2 X, M < p^a} p^{-a} ≤ 6 / M`. Wait: bound with `S = ⌊√M⌋₊`:
gives `≤ 6 * (M⁻¹ * √M + (√M)⁻¹) = 6 / √M` (in particular for `M = L^4`, `≤ 6 / L^2`). -/
theorem prime_power_tail_le (X : ℕ) {L : ℝ} (hL : 2 ≤ L) :
    ∑ p ∈ Nat.primesLE X,
      ∑ a ∈ (Finset.Icc 2 X).filter (fun a => L ^ 4 < ((p ^ a : ℕ) : ℝ)), ((p ^ a : ℕ) : ℝ)⁻¹ ≤
      10 / L ^ 2 := by
  let S : ℕ := ⌊L ^ 2⌋₊
  have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
  have hS1 : 1 ≤ S := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ L ^ 2 by rw [Nat.cast_one]; linarith)
  have hSr_le : (S : ℝ) ≤ L ^ 2 := Nat.floor_le (by linarith)
  have hSr_gt : L ^ 2 / 2 ≤ (S : ℝ) := by
    have := Nat.lt_floor_add_one (L ^ 2)
    have : (S : ℝ) = (⌊L ^ 2⌋₊ : ℝ) := rfl
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE X) (fun p => p ≤ S)]
  have hpart1 : ∑ p ∈ (Nat.primesLE X).filter (fun p => p ≤ S),
      ∑ a ∈ (Finset.Icc 2 X).filter (fun a => L ^ 4 < ((p ^ a : ℕ) : ℝ)), ((p ^ a : ℕ) : ℝ)⁻¹ ≤
      2 / L ^ 2 := by
    calc _ ≤ ∑ _p ∈ (Nat.primesLE X).filter (fun p => p ≤ S), 2 / L ^ 4 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
          set T := (Finset.Icc 2 X).filter (fun a => L ^ 4 < ((p ^ a : ℕ) : ℝ))
          by_cases hT : T.Nonempty
          · let a₀ := T.min' hT
            have ha₀ := Finset.mem_filter.mp (Finset.min'_mem T hT)
            have hsub : T ⊆ Finset.Icc a₀ X := fun a ha =>
              Finset.mem_Icc.mpr ⟨Finset.min'_le T a ha, (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2⟩
            calc ∑ a ∈ T, ((p ^ a : ℕ) : ℝ)⁻¹
                ≤ ∑ a ∈ Finset.Icc a₀ X, ((p : ℝ) ^ a)⁻¹ := by
                  simpa using Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
              _ ≤ 2 * ((p : ℝ) ^ a₀)⁻¹ := sum_inv_pow_Icc_le hpr.two_le
              _ ≤ 2 / L ^ 4 := by
                  rw [div_eq_mul_inv]
                  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by norm_num)
                  exact_mod_cast ha₀.2.le
          · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty]; positivity
      _ ≤ (S : ℝ) * (2 / L ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsub : (Nat.primesLE X).filter (fun p => p ≤ S) ⊆ Finset.Icc 1 S := fun p hp =>
            Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.one_le,
              (Finset.mem_filter.mp hp).2⟩
          exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      _ ≤ L ^ 2 * (2 / L ^ 4) := mul_le_mul_of_nonneg_right hSr_le (by positivity)
      _ = 2 / L ^ 2 := by field_simp
  have hpart2 : ∑ p ∈ (Nat.primesLE X).filter (fun p => ¬ p ≤ S),
      ∑ a ∈ (Finset.Icc 2 X).filter (fun a => L ^ 4 < ((p ^ a : ℕ) : ℝ)), ((p ^ a : ℕ) : ℝ)⁻¹ ≤
      8 / L ^ 2 := by
    calc _ ≤ ∑ p ∈ (Nat.primesLE X).filter (fun p => ¬ p ≤ S), 2 * ((p : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
          calc _ ≤ ∑ a ∈ Finset.Icc 2 X, ((p : ℝ) ^ a)⁻¹ := by
                simpa using Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => by positivity)
            _ ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := sum_inv_pow_Icc_le hpr.two_le
      _ ≤ 2 * ∑ p ∈ Finset.Icc (S + 1) X, ((p : ℝ) ^ 2)⁻¹ := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) (by norm_num)
          intro p hp
          have h1 := Finset.mem_filter.mp hp
          have h2 := Nat.mem_primesLE.mp h1.1
          exact Finset.mem_Icc.mpr ⟨by omega, h2.1⟩
      _ ≤ 2 * (2 / ((S + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two_div (by omega)) (by norm_num)
      _ ≤ 8 / L ^ 2 := by
          have hS_pos : (0 : ℝ) < ((S + 1 : ℕ) : ℝ) := by positivity
          have hge : L ^ 2 / 2 ≤ ((S + 1 : ℕ) : ℝ) := by push_cast; linarith
          rw [show 2 * (2 / ((S + 1 : ℕ) : ℝ)) = 4 / ((S + 1 : ℕ) : ℝ) by ring]
          rw [div_le_div_iff₀ hS_pos (by positivity : (0 : ℝ) < L ^ 2)]
          nlinarith
  convert add_le_add hpart1 hpart2 using 1
  ring

end Erdos25SdnbeSieve
