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

public import Erdos25Agxd3y.Mertens
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Residue Selberg Sieve and Randomized Sieve (Section 2 & Section 6)

Implements the self-contained Selberg upper-bound sieve from Section 2 of `25/agxd3y`
(forbidding at most `b` residue classes per prime `p ≤ z` with `< p` forbidden):
1. `selberg_multi_sieve`: for every `b ≥ 1`, there exist `Cs > 0` and `B0 : ℕ` (`2 ≤ B0`)
   such that for all `z ≥ 2`, `a : ℤ`, `H : ℕ` with `z^B0 ≤ H`, the number of integers in
   `[a, a + H)` avoiding `F p` mod `p` for all primes `p ≤ z` is at most
   `Cs * H * ∏_{p ≤ z} (1 - |F p| / p)`.
2. `selberg_multi_sieve_ap`: same restricted to an arithmetic progression `n ≡ r₀ [ZMOD step]`
   (requiring `F p = ∅` whenever `p ∣ step` and `(H : ℝ) / step ≥ z^B0`).
3. `selberg_randomized_sieve_ap`: averages `selberg_multi_sieve_ap` over independent random
   subsets `R ⊆ L` (each `p ∈ L` included with probability `q p ∈ [0, 1]`), giving the exact
   multiplicative bound used in both sieves of Section 6 (`b = 33` and `b = 32`).
-/

@[expose] public section

open scoped BigOperators Classical
open Finset Erdos25Arith Erdos25Agxd3y.Mertens

namespace Erdos25Agxd3y.Sieve

/-- Predicate: integer `n` hits some residue class in `F p` modulo `p`. -/
def hitsClass (F : ℕ → Finset ℤ) (p : ℕ) (n : ℤ) : Prop :=
  ∃ r ∈ F p, n ≡ r [ZMOD (p : ℤ)]

/-- Pairwise distinctness of a finite residue set modulo `p`. -/
def IsDistinctMod (p : ℕ) (s : Finset ℤ) : Prop :=
  ∀ r₁ ∈ s, ∀ r₂ ∈ s, r₁ ≡ r₂ [ZMOD (p : ℤ)] → r₁ = r₂

/-- Count of integers in `[a, a + H)` hitting `F p` for every prime `p ∈ d`. -/
lemma abs_card_hits_sub_le (a : ℤ) (H : ℕ) (d : Finset ℕ) (hd : ∀ p ∈ d, Nat.Prime p)
    (F : ℕ → Finset ℤ) (hdist : ∀ p ∈ d, IsDistinctMod p (F p)) :
    |(((Ico a (a + (H : ℤ))).filter (fun n => ∀ p ∈ d, hitsClass F p n)).card : ℝ) -
      (H : ℝ) * ∏ p ∈ d, ((F p).card : ℝ) / (p : ℝ)| ≤ ∏ p ∈ d, ((F p).card : ℝ) := by
  let M : ℕ := ∏ p ∈ d, p
  have hM_pos : 0 < M := prod_primes_pos d hd
  let Tuples := d.pi (fun p => F p)
  -- For each tuple r ∈ Tuples, pick a CRT representative x_r : ℤ
  have hcrt : ∀ r ∈ Tuples, ∃ x : ℤ, ∀ (p : ℕ) (hp : p ∈ d), x ≡ r p hp [ZMOD (p : ℤ)] := by
    intro r _
    rcases exists_int_modEq_primes d hd (fun p => if hp : p ∈ d then r p hp else 0) with ⟨x, hx⟩
    exact ⟨x, fun p hp => by simpa [hp] using hx p hp⟩
  let rep : (∀ p ∈ d, ℤ) → ℤ := fun r =>
    if hr : r ∈ Tuples then Classical.choose (hcrt r hr) else 0
  have hrep : ∀ r (hr : r ∈ Tuples) p (hp : p ∈ d), rep r ≡ r p hp [ZMOD (p : ℤ)] := fun r hr => by
    simp only [rep, dif_pos hr]; exact Classical.choose_spec (hcrt r hr)
  -- Partition the target set by tuple r ∈ Tuples
  let slice : (∀ p ∈ d, ℤ) → Finset ℤ := fun r =>
    (Ico a (a + (H : ℤ))).filter (fun n => n ≡ rep r [ZMOD (M : ℤ)])
  have hpart : (Ico a (a + (H : ℤ))).filter (fun n => ∀ p ∈ d, hitsClass F p n) =
      Tuples.biUnion slice := by
    ext n
    simp only [mem_filter, mem_biUnion, slice, Tuples, Finset.mem_pi]
    constructor
    · rintro ⟨hnI, hhits⟩
      let r : ∀ p ∈ d, ℤ := fun p hp => Classical.choose (hhits p hp)
      have hr : r ∈ Tuples := Finset.mem_pi.mpr fun p hp => (Classical.choose_spec (hhits p hp)).1
      refine ⟨r, Finset.mem_pi.mp hr, hnI, ?_⟩
      exact (int_modEq_prod_primes hd).mpr fun p hp =>
        (Classical.choose_spec (hhits p hp)).2.trans (hrep r hr p hp).symm
    · rintro ⟨r, hr, hnI, hmod⟩
      refine ⟨hnI, fun p hp => ⟨r p hp, hr p hp, ?_⟩⟩
      exact ((int_modEq_prod_primes hd).mp hmod p hp).trans (hrep r (Finset.mem_pi.mpr hr) p hp)
  have hdisj : Set.PairwiseDisjoint (Tuples : Set (∀ p ∈ d, ℤ)) slice := by
    intro r₁ hr₁ r₂ hr₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    have hm1 := (mem_filter.mp hn₁).2
    have hm2 := (mem_filter.mp hn₂).2
    have heq : rep r₁ ≡ rep r₂ [ZMOD (M : ℤ)] := hm1.symm.trans hm2
    apply hne
    funext p hp
    have hmp : r₁ p hp ≡ r₂ p hp [ZMOD (p : ℤ)] :=
      (hrep r₁ hr₁ p hp).symm.trans (((int_modEq_prod_primes hd).mp heq p hp).trans (hrep r₂ hr₂ p hp))
    exact hdist p hp _ (Finset.mem_pi.mp hr₁ p hp) _ (Finset.mem_pi.mp hr₂ p hp) hmp
  have hcard : (((Ico a (a + (H : ℤ))).filter (fun n => ∀ p ∈ d, hitsClass F p n)).card : ℝ) =
      ∑ r ∈ Tuples, ((slice r).card : ℝ) := by
    rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hTcard : (Tuples.card : ℝ) = ∏ p ∈ d, ((F p).card : ℝ) := by
    simp only [Tuples, Finset.card_pi, Nat.cast_prod]
  have hmain : (H : ℝ) * ∏ p ∈ d, ((F p).card : ℝ) / (p : ℝ) =
      ∑ _r ∈ Tuples, (H : ℝ) / (M : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hTcard, Finset.prod_div_distrib]
    simp only [M, Nat.cast_prod]; ring
  rw [hcard, hmain, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ Tuples, (((slice r).card : ℝ) - (H : ℝ) / (M : ℝ))|
      ≤ ∑ r ∈ Tuples, |((slice r).card : ℝ) - (H : ℝ) / (M : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Tuples, (1 : ℝ) := Finset.sum_le_sum fun r _ => abs_card_ap_Ico_sub_le_one a (rep r) H M hM_pos
    _ = ∏ p ∈ d, ((F p).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hTcard]

/-- Boolean Möbius inversion on `Finset`: `∑_{r ⊆ d ⊆ s} (-1)^|d| = if r = s then (-1)^|r| else 0`. -/
private lemma sum_neg_one_pow_between {r s : Finset ℕ} :
    (∑ d ∈ s.powerset.filter (fun d => r ⊆ d), (-1 : ℝ) ^ d.card) =
      if r = s then (-1 : ℝ) ^ r.card else 0 := by
  by_cases hrs : r ⊆ s
  · have hbij : ∑ d ∈ s.powerset.filter (fun d => r ⊆ d), (-1 : ℝ) ^ d.card =
        ∑ t ∈ (s \ r).powerset, (-1 : ℝ) ^ (r.card + t.card) := by
      refine Finset.sum_bij (fun d _ => d \ r) ?_ ?_ ?_ ?_
      · intro d hd
        rw [mem_powerset]
        exact Finset.sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hd).1) Subset.rfl
      · intro d₁ hd₁ d₂ hd₂ h
        have hr1 := (mem_filter.mp hd₁).2
        have hr2 := (mem_filter.mp hd₂).2
        rw [← Finset.union_sdiff_of_subset hr1, ← Finset.union_sdiff_of_subset hr2, h]
      · intro t ht
        have hts := mem_powerset.mp ht
        refine ⟨r ∪ t, mem_filter.mpr ⟨mem_powerset.mpr (Finset.union_subset hrs (hts.trans sdiff_subset)),
          subset_union_left⟩, ?_⟩
        ext x; simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨(hxr | hxt), hnxr⟩; exact absurd hxr hnxr; exact hxt
        · intro hxt; exact ⟨Or.inr hxt, (mem_sdiff.mp (hts hxt)).2⟩
      · intro d hd
        congr 1
        have hr1 := (mem_filter.mp hd).2
        have := Finset.card_sdiff_add_card_eq_card hr1
        omega
    rw [hbij]
    have hfac : ∑ t ∈ (s \ r).powerset, (-1 : ℝ) ^ (r.card + t.card) =
        (-1 : ℝ) ^ r.card * ∑ t ∈ (s \ r).powerset, ∏ _p ∈ t, (-1 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by rw [pow_add, Finset.prod_const]
    rw [hfac, ← Finset.prod_one_add]
    by_cases heq : r = s
    · subst heq; simp
    · rw [if_neg heq]
      have hne : (s \ r).Nonempty := Finset.sdiff_nonempty.mpr (fun h => heq (Subset.antisymm hrs h))
      rcases hne with ⟨x, hx⟩
      have h0 : ∏ _p ∈ s \ r, (1 + (-1 : ℝ)) = 0 :=
        Finset.prod_eq_zero hx (by norm_num)
      rw [h0, mul_zero]
  · have hne : r ≠ s := fun h => hrs h.le
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun d hd => ?_
    exact absurd ((mem_filter.mp hd).2.trans (mem_powerset.mp (mem_filter.mp hd).1)) hrs

/-- First-moment identity for multiplicative weights on `P.powerset`:
`∑_{l ⊆ P} (∏_{p ∈ l} h p) * (∑_{p ∈ l} f p) = (∏_{p ∈ P} (1 + h p)) * ∑_{p ∈ P} (h p / (1 + h p)) * f p`. -/
lemma sum_powerset_prod_mul_sum (P : Finset ℕ) (h f : ℕ → ℝ) (hh : ∀ p ∈ P, 1 + h p ≠ 0) :
    ∑ l ∈ P.powerset, (∏ p ∈ l, h p) * (∑ p ∈ l, f p) =
      (∏ p ∈ P, (1 + h p)) * ∑ p ∈ P, (h p / (1 + h p)) * f p := by
  have hswap : ∑ l ∈ P.powerset, (∏ p ∈ l, h p) * (∑ p ∈ l, f p) =
      ∑ p ∈ P, f p * ∑ l ∈ P.powerset.filter (fun l => p ∈ l), ∏ q ∈ l, h q := by
    calc ∑ l ∈ P.powerset, (∏ p ∈ l, h p) * (∑ p ∈ l, f p)
        = ∑ l ∈ P.powerset, ∑ p ∈ P, if p ∈ l then f p * ∏ q ∈ l, h q else 0 := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hfeq : P.filter (fun p => p ∈ l) = l := by
            ext p; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_powerset.mp hl h, h⟩⟩
          rw [hfeq]
          exact Finset.sum_congr rfl fun p _ => mul_comm _ _
      _ = ∑ p ∈ P, ∑ l ∈ P.powerset, if p ∈ l then f p * ∏ q ∈ l, h q else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_filter, ← Finset.mul_sum]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hbij : ∑ l ∈ P.powerset.filter (fun l => p ∈ l), ∏ q ∈ l, h q =
      h p * ∑ t ∈ (P.erase p).powerset, ∏ q ∈ t, h q := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun l _ => l.erase p) ?_ ?_ ?_ ?_
    · intro l hl; rw [mem_powerset]
      exact Finset.erase_subset_erase p (mem_powerset.mp (mem_filter.mp hl).1)
    · intro l₁ hl₁ l₂ hl₂ heq
      rw [← Finset.insert_erase (mem_filter.mp hl₁).2, ← Finset.insert_erase (mem_filter.mp hl₂).2, heq]
    · intro t ht
      refine ⟨insert p t, mem_filter.mpr ⟨mem_powerset.mpr
        (Finset.insert_subset hp ((mem_powerset.mp ht).trans (erase_subset _ _))), mem_insert_self _ _⟩,
        Finset.erase_insert (fun hpt => (mem_erase.mp (mem_powerset.mp ht hpt)).1 rfl)⟩
    · intro l hl
      rw [Finset.mul_prod_erase l h (mem_filter.mp hl).2]
  rw [hbij, ← Finset.prod_one_add]
  have hpe := Finset.mul_prod_erase P (fun q => 1 + h q) hp
  rw [← hpe]
  field_simp [hh p hp]

/-- Helper: finite-set powerset subset of `Nat.primesLE z` with product `≤ W`. -/
noncomputable def truncPowerset (P : Finset ℕ) (W : ℝ) : Finset (Finset ℕ) :=
  P.powerset.filter (fun s => (∏ p ∈ s, (p : ℝ)) ≤ W)

set_option maxHeartbeats 800000 in
/-- Multi-residue Selberg upper-bound sieve (Section 2 of `25/agxd3y`).
Constants `Cs > 0` and `B0 : ℕ` (`2 ≤ B0`) depend only on `b`. -/
theorem selberg_multi_sieve (b : ℕ) (hb : 1 ≤ b) :
    ∃ (Cs : ℝ) (B0 : ℕ), 0 < Cs ∧ 2 ≤ B0 ∧
      ∀ (z H : ℕ) (a : ℤ) (F : ℕ → Finset ℤ),
        2 ≤ z → (z : ℝ) ^ B0 ≤ (H : ℝ) →
        (∀ p ∈ Nat.primesLE z, IsDistinctMod p (F p) ∧ (F p).card ≤ b ∧ (F p).card < p) →
        (((Ico a (a + (H : ℤ))).filter (fun n => ∀ p ∈ Nat.primesLE z, ¬ hitsClass F p n)).card : ℝ) ≤
          Cs * (H : ℝ) * ∏ p ∈ Nat.primesLE z, (1 - ((F p).card : ℝ) / (p : ℝ)) := by
  -- Choose A := 8 * b (so Markov retains half of 1/V₀) and B0 := 6 * A + 2 * b + 10
  let A : ℕ := 10 * b
  let B0 : ℕ := 6 * A + 2 * b + 4
  let Csmall : ℝ := ∏ p ∈ Nat.primesLE (2 * b), (p : ℝ)
  have hCsmall_pos : 0 < Csmall := Finset.prod_pos fun p hp => Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos
  let Cs : ℝ := 4 + 2 * Csmall * (3 * cMert3) ^ (2 * b)
  refine ⟨Cs, B0, by have := cMert3_pos; positivity, by omega, ?_⟩
  intro z H a F hz hH hF
  have hz_r : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith)
  have hlogz_ge : (1 : ℝ) / 2 ≤ Real.log (z : ℝ) := half_le_log_two.trans (Real.log_le_log (by norm_num) hz_r)
  let P : Finset ℕ := (Nat.primesLE z).filter (fun p => (F p).Nonempty)
  let g : ℕ → ℝ := fun p => ((F p).card : ℝ) / (p : ℝ)
  let h : ℕ → ℝ := fun p => g p / (1 - g p)
  have hP_prime : ∀ p ∈ P, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hg_pos : ∀ p ∈ P, 0 < g p := fun p hp => by
    have hne := (mem_filter.mp hp).2
    exact div_pos (Nat.cast_pos.mpr hne.card_pos) (Nat.cast_pos.mpr (hP_prime p hp).pos)
  have hg_lt1 : ∀ p ∈ P, g p < 1 := fun p hp => by
    have hlt := (hF p (mem_filter.mp hp).1).2.2
    exact (div_lt_one (Nat.cast_pos.mpr (hP_prime p hp).pos)).mpr (by exact_mod_cast hlt)
  have hh_pos : ∀ p ∈ P, 0 < h p := fun p hp => div_pos (hg_pos p hp) (by linarith [hg_lt1 p hp])
  have h1addh : ∀ p ∈ P, 1 + h p = (1 - g p)⁻¹ := fun p hp => by
    dsimp [h]; have hne : 1 - g p ≠ 0 := by linarith [hg_lt1 p hp]
    field_simp [hne]; ring
  let V0 : ℝ := ∏ p ∈ Nat.primesLE z, (1 - g p)
  have hV0_eq : V0 = ∏ p ∈ P, (1 - g p) := by
    dsimp [V0, P]
    symm
    refine Finset.prod_subset (filter_subset _ _) fun p hp hnp => ?_
    have hempty : ¬ (F p).Nonempty := fun hne => hnp (mem_filter.mpr ⟨hp, hne⟩)
    dsimp [g]; rw [Finset.not_nonempty_iff_eq_empty.mp hempty]; simp
  have hV0_pos : 0 < V0 := by
    rw [hV0_eq]; exact Finset.prod_pos fun p hp => by linarith [hg_lt1 p hp]
  -- W = z^A
  let W : ℝ := (z : ℝ) ^ A
  have hW_ge1 : 1 ≤ W := one_le_pow₀ (by linarith)
  let S : Finset (Finset ℕ) := truncPowerset P W
  let G : Finset ℕ → ℝ := fun d => ∏ p ∈ d, g p
  let Hf : Finset ℕ → ℝ := fun d => ∏ p ∈ d, h p
  let J0 : ℝ := ∑ l ∈ S, Hf l
  have hG_pos : ∀ d ∈ S, 0 < G d := fun d hd =>
    Finset.prod_pos fun p hp => hg_pos p (mem_powerset.mp (mem_filter.mp hd).1 hp)
  have hH_pos : ∀ d ∈ S, 0 < Hf d := fun d hd =>
    Finset.prod_pos fun p hp => hh_pos p (mem_powerset.mp (mem_filter.mp hd).1 hp)
  have hemptyS : (∅ : Finset ℕ) ∈ S := mem_filter.mpr ⟨empty_mem_powerset _, by simpa using hW_ge1⟩
  have hJ0_pos : 0 < J0 := lt_of_lt_of_le (by simp [Hf])
    (Finset.single_le_sum (fun l hl => (hH_pos l hl).le) hemptyS)
  -- Selberg weights lam d for d ∈ S
  let lam : Finset ℕ → ℝ := fun d =>
    (-1 : ℝ) ^ d.card / (G d * J0) * ∑ l ∈ S.filter (fun l => d ⊆ l), Hf l
  have hlam_empty : lam ∅ = 1 := by
    have hfilt : S.filter (fun l => (∅ : Finset ℕ) ⊆ l) = S := by ext l; simp
    simp only [lam, hfilt, card_empty, pow_zero, Hf, G, prod_empty, one_mul]
    exact one_div_mul_cancel hJ0_pos.ne'
  have hlam_abs : ∀ d ∈ S, |lam d| ≤ 1 / G d := by
    intro d hd
    have hsum_nn : 0 ≤ ∑ l ∈ S.filter (fun l => d ⊆ l), Hf l :=
      Finset.sum_nonneg fun l hl => (hH_pos l (mem_filter.mp hl).1).le
    have hsum_le : ∑ l ∈ S.filter (fun l => d ⊆ l), Hf l ≤ J0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun l hl _ => (hH_pos l hl).le
    simp only [lam, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (mul_pos (hG_pos d hd) hJ0_pos), abs_of_nonneg hsum_nn]
    rw [one_div_mul_eq_div, div_le_div_iff₀ (mul_pos (hG_pos d hd) hJ0_pos) (hG_pos d hd)]
    nlinarith [hG_pos d hd]
  -- Inversion identity: ∑_{d ∈ S, r ⊆ d} lam d * G d = (-1)^|r| * Hf r / J0
  have hinv : ∀ r ∈ S, ∑ d ∈ S.filter (fun d => r ⊆ d), lam d * G d =
      (-1 : ℝ) ^ r.card * Hf r / J0 := by
    intro r hr
    have h1 : ∑ d ∈ S.filter (fun d => r ⊆ d), lam d * G d =
        J0⁻¹ * ∑ d ∈ S.filter (fun d => r ⊆ d), ∑ l ∈ S.filter (fun l => d ⊆ l), (-1 : ℝ) ^ d.card * Hf l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [← Finset.mul_sum]
      simp only [lam]
      field_simp [(hG_pos d (mem_filter.mp hd).1).ne', hJ0_pos.ne']
    rw [h1]
    have hswap : ∑ d ∈ S.filter (fun d => r ⊆ d), ∑ l ∈ S.filter (fun l => d ⊆ l), (-1 : ℝ) ^ d.card * Hf l =
        ∑ l ∈ S, Hf l * ∑ d ∈ l.powerset.filter (fun d => r ⊆ d), (-1 : ℝ) ^ d.card := by
      calc _ = ∑ d ∈ S, ∑ l ∈ S, if r ⊆ d ∧ d ⊆ l then (-1 : ℝ) ^ d.card * Hf l else 0 := by
            simp_rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ => by by_cases h' : r ⊆ d <;> simp [h']
        _ = ∑ l ∈ S, ∑ d ∈ S, if r ⊆ d ∧ d ⊆ l then (-1 : ℝ) ^ d.card * Hf l else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun l hl => ?_
            rw [Finset.mul_sum, ← Finset.sum_filter]
            have hfeq : S.filter (fun d => r ⊆ d ∧ d ⊆ l) = l.powerset.filter (fun d => r ⊆ d) := by
              ext d; simp only [mem_filter, mem_powerset, S, truncPowerset]
              have hlP := mem_powerset.mp (mem_filter.mp hl).1
              have hlW := (mem_filter.mp hl).2
              constructor
              · rintro ⟨_, hrd, hdl⟩; exact ⟨hdl, hrd⟩
              · rintro ⟨hdl, hrd⟩
                refine ⟨⟨hdl.trans hlP, ?_⟩, hrd, hdl⟩
                exact (prod_le_prod_subset_real hdl (fun p hp => by
                  exact_mod_cast (hP_prime p (hlP hp)).one_le)).trans hlW
            rw [hfeq]
            exact Finset.sum_congr rfl fun d _ => mul_comm _ _
    rw [hswap]
    simp_rw [sum_neg_one_pow_between, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq S r, if_pos hr]
    ring
  -- Pointwise majorant
  have hpt : (((Ico a (a + (H : ℤ))).filter (fun n => ∀ p ∈ Nat.primesLE z, ¬ hitsClass F p n)).card : ℝ) ≤
      ∑ n ∈ Ico a (a + (H : ℤ)), (∑ d ∈ S.filter (fun d => ∀ p ∈ d, hitsClass F p n), lam d) ^ 2 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    split_ifs with havoid
    · have hfilt : S.filter (fun d => ∀ p ∈ d, hitsClass F p n) = {∅} := by
        ext d; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hdS, hhd⟩
          by_contra hne
          rcases Finset.ne_empty_iff_nonempty.mp hne with ⟨p, hpd⟩
          exact havoid p (mem_filter.mp (mem_powerset.mp (mem_filter.mp hdS).1 hpd)).1 (hhd p hpd)
        · rintro rfl; exact ⟨hemptyS, by simp⟩
      rw [hfilt, Finset.sum_singleton, hlam_empty]; norm_num
    · exact by push_cast; exact sq_nonneg _
  -- Expand square and apply abs_card_hits_sub_le
  have hexp : ∑ n ∈ Ico a (a + (H : ℤ)), (∑ d ∈ S.filter (fun d => ∀ p ∈ d, hitsClass F p n), lam d) ^ 2 =
      ∑ d ∈ S, ∑ e ∈ S, lam d * lam e *
        (((Ico a (a + (H : ℤ))).filter (fun n => ∀ p ∈ d ∪ e, hitsClass F p n)).card : ℝ) := by
    calc _ = ∑ n ∈ Ico a (a + (H : ℤ)), ∑ d ∈ S, ∑ e ∈ S,
          if (∀ p ∈ d ∪ e, hitsClass F p n) then lam d * lam e else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [sq, Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [mem_union, or_imp, forall_and]
          split_ifs with h1 h2 h3 <;> simp_all [mul_zero, zero_mul]
      _ = ∑ d ∈ S, ∑ n ∈ Ico a (a + (H : ℤ)), ∑ e ∈ S,
          if (∀ p ∈ d ∪ e, hitsClass F p n) then lam d * lam e else 0 := Finset.sum_comm
      _ = ∑ d ∈ S, ∑ e ∈ S, ∑ n ∈ Ico a (a + (H : ℤ)),
          if (∀ p ∈ d ∪ e, hitsClass F p n) then lam d * lam e else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hdiag : ∑ d ∈ S, ∑ e ∈ S, lam d * lam e * G (d ∪ e) = 1 / J0 := by
    have hgu : ∀ d ∈ S, ∀ e ∈ S, G (d ∪ e) = G d * G e * ∑ l ∈ (d ∩ e).powerset, (Hf l)⁻¹ := by
      intro d hd e he
      have hdP := mem_powerset.mp (mem_filter.mp hd).1
      have heP := mem_powerset.mp (mem_filter.mp he).1
      have hui : G (d ∪ e) * G (d ∩ e) = G d * G e := Finset.prod_union_inter
      have hgie_pos : 0 < G (d ∩ e) :=
        Finset.prod_pos fun p hp => hg_pos p (hdP (mem_inter.mp hp).1)
      have hinv_g : (G (d ∩ e))⁻¹ = ∑ l ∈ (d ∩ e).powerset, (Hf l)⁻¹ := by
        have h1 : ∑ l ∈ (d ∩ e).powerset, (Hf l)⁻¹ = ∏ p ∈ d ∩ e, (1 + (h p)⁻¹) := by
          rw [Finset.prod_one_add]
          exact Finset.sum_congr rfl fun l _ => (Finset.prod_inv_distrib h).symm
        rw [h1, show (G (d ∩ e))⁻¹ = ∏ p ∈ d ∩ e, (g p)⁻¹ from (Finset.prod_inv_distrib g).symm]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpP := hdP (mem_inter.mp hp).1
        dsimp [h]
        field_simp [(hg_pos p hpP).ne', (show 1 - g p ≠ 0 by linarith [hg_lt1 p hpP])]; ring
      rw [← hinv_g, eq_mul_inv_iff_mul_eq₀ hgie_pos.ne']
      exact hui
    calc ∑ d ∈ S, ∑ e ∈ S, lam d * lam e * G (d ∪ e)
        = ∑ d ∈ S, ∑ e ∈ S, ∑ l ∈ S,
            if l ⊆ d ∧ l ⊆ e then (Hf l)⁻¹ * (lam d * G d) * (lam e * G e) else 0 := by
          refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
          rw [hgu d hd e he, Finset.mul_sum, ← Finset.sum_filter]
          have hfeq : S.filter (fun l => l ⊆ d ∧ l ⊆ e) = (d ∩ e).powerset := by
            ext l; simp only [mem_filter, mem_powerset, subset_inter_iff, S, truncPowerset]
            have hdP := mem_powerset.mp (mem_filter.mp hd).1
            have hdW := (mem_filter.mp hd).2
            constructor
            · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              exact ⟨⟨h1.trans hdP, (prod_le_prod_subset_real h1 (fun p hp => by
                exact_mod_cast (hP_prime p (hdP hp)).one_le)).trans hdW⟩, h1, h2⟩
          rw [hfeq, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l ∈ S, (Hf l)⁻¹ * (∑ d ∈ S.filter (fun d => l ⊆ d), lam d * G d) ^ 2 := by
          trans ∑ l ∈ S, ∑ d ∈ S, ∑ e ∈ S,
              if l ⊆ d ∧ l ⊆ e then (Hf l)⁻¹ * (lam d * G d) * (lam e * G e) else 0
          · exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
          · refine Finset.sum_congr rfl fun l _ => ?_
            rw [sq, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases h1 : l ⊆ d <;> by_cases h2 : l ⊆ e <;> simp [h1, h2] <;> ring
      _ = ∑ l ∈ S, Hf l / J0 ^ 2 := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [hinv l hl, div_pow, mul_pow, ← pow_mul, mul_comm l.card 2, pow_mul,
            show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
          field_simp [(hH_pos l hl).ne', hJ0_pos.ne']
      _ = 1 / J0 := by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]; field_simp [hJ0_pos.ne']; rfl
  -- Error bound: ∑_{d, e ∈ S} |lam d| |lam e| ∏_{p ∈ d ∪ e} |F p| ≤ W^6
  have herr : ∑ d ∈ S, ∑ e ∈ S, |lam d| * |lam e| * ∏ p ∈ d ∪ e, ((F p).card : ℝ) ≤ W ^ 6 := by
    have hterm : ∀ d ∈ S, ∀ e ∈ S,
        |lam d| * |lam e| * ∏ p ∈ d ∪ e, ((F p).card : ℝ) ≤ (∏ p ∈ d, (p : ℝ)) * (∏ p ∈ e, (p : ℝ)) := by
      intro d hd e he
      have hdP := mem_powerset.mp (mem_filter.mp hd).1
      have heP := mem_powerset.mp (mem_filter.mp he).1
      have hgu : (∏ p ∈ d ∪ e, ((F p).card : ℝ)) ≤ (∏ p ∈ d, ((F p).card : ℝ)) * (∏ p ∈ e, ((F p).card : ℝ)) := by
        have h1 : ∏ p ∈ d ∪ e, ((F p).card : ℝ) ≤ (∏ p ∈ d ∪ e, ((F p).card : ℝ)) *
            ∏ p ∈ d ∩ e, ((F p).card : ℝ) := by
          refine le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) ?_
          exact one_le_prod_real fun p hp => by
            exact_mod_cast (mem_filter.mp (hdP (mem_inter.mp hp).1)).2.card_pos
        exact h1.trans_eq Finset.prod_union_inter
      have hGeq : ∀ s ∈ S, (1 / G s) * ∏ p ∈ s, ((F p).card : ℝ) = ∏ p ∈ s, (p : ℝ) := fun s hs => by
        have hsP := mem_powerset.mp (mem_filter.mp hs).1
        have hne : ∏ p ∈ s, ((F p).card : ℝ) ≠ 0 :=
          (Finset.prod_pos fun p hp => Nat.cast_pos.mpr (mem_filter.mp (hsP hp)).2.card_pos).ne'
        have hpne : ∏ p ∈ s, (p : ℝ) ≠ 0 :=
          (Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hP_prime p (hsP hp)).pos).ne'
        simp only [G, g, Finset.prod_div_distrib]
        field_simp [hne, hpne]
      calc |lam d| * |lam e| * ∏ p ∈ d ∪ e, ((F p).card : ℝ)
          ≤ (1 / G d) * (1 / G e) * ((∏ p ∈ d, ((F p).card : ℝ)) * (∏ p ∈ e, ((F p).card : ℝ))) :=
            mul_le_mul (mul_le_mul (hlam_abs d hd) (hlam_abs e he) (abs_nonneg _) (by positivity))
              hgu (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
        _ = ((1 / G d) * ∏ p ∈ d, ((F p).card : ℝ)) * ((1 / G e) * ∏ p ∈ e, ((F p).card : ℝ)) := by ring
        _ = (∏ p ∈ d, (p : ℝ)) * (∏ p ∈ e, (p : ℝ)) := by rw [hGeq d hd, hGeq e he]
    have hsum1 : ∑ d ∈ S, ∏ p ∈ d, (p : ℝ) ≤ W ^ 3 := by
      -- Map d ↦ ∏ p ∈ d, p into Icc 1 (Nat.floor W), injective because d are primes!
      have hinj : Set.InjOn (fun d : Finset ℕ => ∏ p ∈ d, p) (S : Set (Finset ℕ)) := by
        intro d₁ hd₁ d₂ hd₂ heq
        have h1 := primeFactors_prod_primes d₁ (fun p hp => hP_prime p (mem_powerset.mp (mem_filter.mp hd₁).1 hp))
        have h2 := primeFactors_prod_primes d₂ (fun p hp => hP_prime p (mem_powerset.mp (mem_filter.mp hd₂).1 hp))
        have heq' : ∏ p ∈ d₁, p = ∏ p ∈ d₂, p := heq
        rw [← h1, ← h2, heq']
      have hcardS : (S.card : ℝ) ≤ W := by
        have himg : S.image (fun d => ∏ p ∈ d, p) ⊆ Icc 1 (Nat.floor W) := by
          intro m hm
          rcases mem_image.mp hm with ⟨d, hd, rfl⟩
          refine mem_Icc.mpr ⟨prod_primes_pos d (fun p hp => hP_prime p (mem_powerset.mp (mem_filter.mp hd).1 hp)),
            Nat.le_floor ?_⟩
          simpa [Nat.cast_prod] using (mem_filter.mp hd).2
        calc (S.card : ℝ) = ((S.image (fun d => ∏ p ∈ d, p)).card : ℝ) := by
              rw [Finset.card_image_of_injOn hinj]
          _ ≤ ((Icc 1 (Nat.floor W)).card : ℝ) := by exact_mod_cast Finset.card_le_card himg
          _ ≤ (Nat.floor W : ℝ) := by simp
          _ ≤ W := Nat.floor_le (by linarith)
      calc ∑ d ∈ S, ∏ p ∈ d, (p : ℝ) ≤ ∑ _d ∈ S, W := Finset.sum_le_sum fun d hd => (mem_filter.mp hd).2
        _ = (S.card : ℝ) * W := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ W * W := mul_le_mul_of_nonneg_right hcardS (by linarith)
        _ ≤ W ^ 3 := by nlinarith
    calc ∑ d ∈ S, ∑ e ∈ S, |lam d| * |lam e| * ∏ p ∈ d ∪ e, ((F p).card : ℝ)
        ≤ ∑ d ∈ S, ∑ e ∈ S, (∏ p ∈ d, (p : ℝ)) * (∏ p ∈ e, (p : ℝ)) :=
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => hterm d hd e he
      _ = (∑ d ∈ S, ∏ p ∈ d, (p : ℝ)) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
      _ ≤ (W ^ 3) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hsum1 2
      _ = W ^ 6 := by ring
  -- Combine into card ≤ H / J0 + W^6
  have hcomb : (((Ico a (a + (H : ℤ))).filter (fun n => ∀ p ∈ Nat.primesLE z, ¬ hitsClass F p n)).card : ℝ) ≤
      (H : ℝ) / J0 + W ^ 6 := by
    refine hpt.trans ?_
    rw [hexp]
    have hsplit : ∑ d ∈ S, ∑ e ∈ S, lam d * lam e *
          (((Ico a (a + (H : ℤ))).filter (fun n => ∀ p ∈ d ∪ e, hitsClass F p n)).card : ℝ) -
        ∑ d ∈ S, ∑ e ∈ S, lam d * lam e * ((H : ℝ) * G (d ∪ e)) ≤ W ^ 6 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_le_sum fun d hd => ?_).trans herr
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun e he => ?_
      rw [← mul_sub]
      have hdeP : ∀ p ∈ d ∪ e, Nat.Prime p := fun p hp => by
        rcases mem_union.mp hp with h' | h'
        · exact hP_prime p (mem_powerset.mp (mem_filter.mp hd).1 h')
        · exact hP_prime p (mem_powerset.mp (mem_filter.mp he).1 h')
      have hded : ∀ p ∈ d ∪ e, IsDistinctMod p (F p) := fun p hp => by
        rcases mem_union.mp hp with h' | h'
        · exact (hF p (mem_filter.mp (mem_powerset.mp (mem_filter.mp hd).1 h')).1).1
        · exact (hF p (mem_filter.mp (mem_powerset.mp (mem_filter.mp he).1 h')).1).1
      have habs := abs_card_hits_sub_le a H (d ∪ e) hdeP F hded
      calc lam d * lam e * _ ≤ |lam d * lam e| * |_| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ |lam d| * |lam e| * ∏ p ∈ d ∪ e, ((F p).card : ℝ) := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left habs (by positivity)
    have hpull : ∑ d ∈ S, ∑ e ∈ S, lam d * lam e * ((H : ℝ) * G (d ∪ e)) = (H : ℝ) / J0 := by
      have : ∑ d ∈ S, ∑ e ∈ S, lam d * lam e * ((H : ℝ) * G (d ∪ e)) =
          (H : ℝ) * ∑ d ∈ S, ∑ e ∈ S, lam d * lam e * G (d ∪ e) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
      rw [this, hdiag, mul_one_div]
    linarith
  -- Lower bound J0 ≥ 1 / (2 * V0) via Markov on ∑_{l ⊆ P} Hf l = 1 / V0
  have hJ0_ge : 1 / (2 * V0) ≤ J0 := by
    have htot : ∑ l ∈ P.powerset, Hf l = V0⁻¹ := by
      change ∑ l ∈ P.powerset, ∏ p ∈ l, h p = V0⁻¹
      rw [← Finset.prod_one_add, hV0_eq, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl h1addh
    have hmean : ∑ l ∈ P.powerset, Hf l * (∑ p ∈ l, Real.log (p : ℝ)) ≤
        V0⁻¹ * (5 * (b : ℝ) * Real.log (z : ℝ)) := by
      rw [sum_powerset_prod_mul_sum P h (fun p => Real.log (p : ℝ))
        (fun p hp => by rw [h1addh p hp]; exact inv_ne_zero (by linarith [hg_lt1 p hp]))]
      have hp1 : ∏ p ∈ P, (1 + h p) = V0⁻¹ := by
        rw [hV0_eq, ← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl h1addh
      rw [hp1]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hV0_pos.le)
      have hterm : ∑ p ∈ P, (h p / (1 + h p)) * Real.log (p : ℝ) ≤
          (b : ℝ) * ∑ p ∈ Nat.primesLE z, Real.log (p : ℝ) / (p : ℝ) := by
        calc ∑ p ∈ P, (h p / (1 + h p)) * Real.log (p : ℝ)
            = ∑ p ∈ P, g p * Real.log (p : ℝ) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [h1addh p hp]; dsimp [h]
              field_simp [(show 1 - g p ≠ 0 by linarith [hg_lt1 p hp])]
          _ ≤ ∑ p ∈ P, (b : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hkb : ((F p).card : ℝ) ≤ (b : ℝ) := by exact_mod_cast (hF p (mem_filter.mp hp).1).2.1
              have hpp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP_prime p hp).pos
              have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hP_prime p hp).one_le)
              dsimp [g]; rw [mul_div_assoc', div_mul_eq_mul_div]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkb hlp) hpp.le
          _ ≤ ∑ p ∈ Nat.primesLE z, (b : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _ => by
                have := Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
                positivity)
          _ = (b : ℝ) * ∑ p ∈ Nat.primesLE z, Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      refine hterm.trans ?_
      have hm1 := (mertens1_bounds z (by omega)).2
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [log_two_le_one]
      have hbr : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      nlinarith
    have htail : ∑ l ∈ P.powerset.filter (fun l : Finset ℕ => ¬ (∏ p ∈ l, (p : ℝ)) ≤ W), Hf l ≤ V0⁻¹ / 2 := by
      have hmark : (Real.log W) * ∑ l ∈ P.powerset.filter (fun l : Finset ℕ => ¬ (∏ p ∈ l, (p : ℝ)) ≤ W), Hf l ≤
          ∑ l ∈ P.powerset, Hf l * (∑ p ∈ l, Real.log (p : ℝ)) := by
        rw [Finset.mul_sum]
        calc _ ≤ ∑ l ∈ P.powerset.filter (fun l : Finset ℕ => ¬ (∏ p ∈ l, (p : ℝ)) ≤ W),
                Hf l * (∑ p ∈ l, Real.log (p : ℝ)) := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hgt : W < ∏ p ∈ l, (p : ℝ) := not_le.mp (mem_filter.mp hl).2
              have hlpos : 0 ≤ Hf l := Finset.prod_nonneg fun p hp =>
                (hh_pos p (mem_powerset.mp (mem_filter.mp hl).1 hp)).le
              have hlogp : Real.log (∏ p ∈ l, (p : ℝ)) = ∑ p ∈ l, Real.log (p : ℝ) :=
                Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (hP_prime p (mem_powerset.mp (mem_filter.mp hl).1 hp)).ne_zero
              rw [← hlogp, mul_comm]
              exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hgt.le) hlpos
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun l hl _ =>
              mul_nonneg (Finset.prod_nonneg fun p hp => (hh_pos p (mem_powerset.mp hl hp)).le)
                (Finset.sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (hP_prime p (mem_powerset.mp hl hp)).one_le))
      have hlogW : Real.log W = (10 * (b : ℝ)) * Real.log (z : ℝ) := by
        simp only [W, A, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      have hlogW_pos : 0 < Real.log W := by rw [hlogW]; positivity
      rw [hlogW] at hmark
      nlinarith
    have hsplit : J0 + ∑ l ∈ P.powerset.filter (fun l : Finset ℕ => ¬ (∏ p ∈ l, (p : ℝ)) ≤ W), Hf l =
        ∑ l ∈ P.powerset, Hf l := Finset.sum_filter_add_sum_filter_not _ _ _
    rw [one_div, mul_inv]
    linarith
  -- Lower bound V0 ≥ (Csmall * (3 * cMert3)^(2b) * z^(2b))⁻¹
  have hV0_ge : (Csmall * (3 * cMert3) ^ (2 * b) * (z : ℝ) ^ (2 * b))⁻¹ ≤ V0 := by
    have hsplit : V0 = (∏ p ∈ (Nat.primesLE z).filter (fun p => p ≤ 2 * b), (1 - g p)) *
        (∏ p ∈ (Nat.primesLE z).filter (fun p => ¬ p ≤ 2 * b), (1 - g p)) :=
      (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    have h1 : Csmall⁻¹ ≤ ∏ p ∈ (Nat.primesLE z).filter (fun p => p ≤ 2 * b), (1 - g p) := by
      have hsub : (Nat.primesLE z).filter (fun p => p ≤ 2 * b) ⊆ Nat.primesLE (2 * b) := fun p hp =>
        Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2, (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩
      calc Csmall⁻¹ = ∏ p ∈ Nat.primesLE (2 * b), (p : ℝ)⁻¹ := (Finset.prod_inv_distrib _).symm
        _ ≤ ∏ p ∈ (Nat.primesLE z).filter (fun p => p ≤ 2 * b), (p : ℝ)⁻¹ := by
            rw [← inv_le_inv₀
              (Finset.prod_pos fun p hp => inv_pos.mpr (Nat.cast_pos.mpr (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos))
              (Finset.prod_pos fun p hp => inv_pos.mpr (Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos))]
            simp only [← Finset.prod_inv_distrib, inv_inv]
            exact prod_le_prod_subset_real hsub fun p hp => by
              exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
        _ ≤ _ := prod_le_prod_real (fun _ _ => by positivity) fun p hp => by
            have hlt := (hF p (mem_filter.mp hp).1).2.2
            have hpp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos
            dsimp [g]
            have hle : ((F p).card : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hlt
            rw [inv_eq_one_div, le_sub_iff_add_le, ← add_div]
            exact (div_le_one hpp).mpr (by linarith)
    have h2 : ((3 * cMert3) ^ (2 * b) * (z : ℝ) ^ (2 * b))⁻¹ ≤
        ∏ p ∈ (Nat.primesLE z).filter (fun p => ¬ p ≤ 2 * b), (1 - g p) := by
      calc ((3 * cMert3) ^ (2 * b) * (z : ℝ) ^ (2 * b))⁻¹
          ≤ (eulerProd z)⁻¹ ^ (2 * b) := by
            have he := (eulerProd_bounds z hz).2
            have hlz : 1 + Real.log (z : ℝ) ≤ 3 * (z : ℝ) := by
              linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < z by linarith)]
            have he' : eulerProd z ≤ cMert3 * (1 + Real.log (z : ℝ)) := he
            have he2 : eulerProd z ≤ 3 * cMert3 * (z : ℝ) := by nlinarith [cMert3_pos]
            rw [inv_pow, inv_le_inv₀ (by have := cMert3_pos; positivity) (pow_pos (eulerProd_pos z) (2 * b))]
            calc (eulerProd z) ^ (2 * b) ≤ (3 * cMert3 * (z : ℝ)) ^ (2 * b) :=
                  pow_le_pow_left₀ (eulerProd_pos z).le he2 (2 * b)
              _ = (3 * cMert3) ^ (2 * b) * (z : ℝ) ^ (2 * b) := mul_pow _ _ _
        _ = ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹) ^ (2 * b) := by
            rw [Finset.prod_pow]; congr 1
            unfold eulerProd; rw [← Finset.prod_inv_distrib]
            exact Finset.prod_congr rfl fun p _ => inv_inv _
        _ ≤ ∏ p ∈ (Nat.primesLE z).filter (fun p => ¬ p ≤ 2 * b), (1 - (p : ℝ)⁻¹) ^ (2 * b) := by
            rw [← inv_le_inv₀
              (Finset.prod_pos fun p hp => pow_pos (by
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
                linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)]) _)
              (Finset.prod_pos fun p hp => pow_pos (by
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
                linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)]) _)]
            simp only [← Finset.prod_inv_distrib]
            refine prod_le_prod_subset_real (filter_subset _ _) fun p hp => ?_
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
            have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
            rw [← inv_pow]
            exact one_le_pow₀ ((one_le_inv₀ (by linarith)).mpr (by linarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)]))
        _ ≤ _ := by
            refine prod_le_prod_real (fun p hp => pow_nonneg (by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
              linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)]) _) fun p hp => ?_
            have hpgt : 2 * b < p := not_le.mp (mem_filter.mp hp).2
            have hpp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos
            have hkb : ((F p).card : ℝ) ≤ (b : ℝ) := by exact_mod_cast (hF p (mem_filter.mp hp).1).2.1
            have hgp : g p ≤ (b : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hkb hpp.le
            have hx_le : (b : ℝ) / (p : ℝ) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hpp (by norm_num)]
              exact_mod_cast show b * 2 ≤ 1 * p by omega
            -- (1 - 1/p)^(2b) ≤ exp(-2b/p) ≤ 1 - b/p ≤ 1 - g p
            have hstep1 : (1 - (p : ℝ)⁻¹) ^ (2 * b) ≤ Real.exp (-(2 * (b : ℝ) / (p : ℝ))) := by
              calc (1 - (p : ℝ)⁻¹) ^ (2 * b)
                  ≤ (Real.exp (-(p : ℝ)⁻¹)) ^ (2 * b) := pow_le_pow_left₀ (by
                    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
                    linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)]) (one_sub_le_exp_neg _) _
                _ = Real.exp (((2 * b : ℕ) : ℝ) * -(p : ℝ)⁻¹) := (Real.exp_natCast_mul _ _).symm
                _ = Real.exp (-(2 * (b : ℝ) / (p : ℝ))) := by push_cast; ring_nf
            have hstep2 : Real.exp (-(2 * (b : ℝ) / (p : ℝ))) ≤ 1 - (b : ℝ) / (p : ℝ) := by
              -- Equivalent to exp(2x) ≥ 1/(1-x), i.e., 1 + 2x ≥ 1/(1-x) for 0 ≤ x ≤ 1/2: (1+2x)(1-x) = 1 + x - 2x^2 ≥ 1!
              have ht := Real.add_one_le_exp (2 * (b : ℝ) / (p : ℝ))
              rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
              have hprod : 1 ≤ (1 - (b : ℝ) / (p : ℝ)) * (1 + 2 * (b : ℝ) / (p : ℝ)) := by
                have hx0 : 0 ≤ (b : ℝ) / (p : ℝ) := by positivity
                have hid : (1 - (b : ℝ) / (p : ℝ)) * (1 + 2 * (b : ℝ) / (p : ℝ)) - 1 = ((b : ℝ) / (p : ℝ)) * (1 - 2 * ((b : ℝ) / (p : ℝ))) := by ring
                have hnn : 0 ≤ ((b : ℝ) / (p : ℝ)) * (1 - 2 * ((b : ℝ) / (p : ℝ))) := mul_nonneg hx0 (by linarith)
                linarith
              nlinarith
            linarith
    rw [hsplit]
    calc (Csmall * (3 * cMert3) ^ (2 * b) * (z : ℝ) ^ (2 * b))⁻¹
        = Csmall⁻¹ * ((3 * cMert3) ^ (2 * b) * (z : ℝ) ^ (2 * b))⁻¹ := by ring
      _ ≤ _ := mul_le_mul h1 h2 (by have := cMert3_pos; positivity) (Finset.prod_nonneg fun p hp => by
          have hlt := (hF p (mem_filter.mp hp).1).2.2
          have hpp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos
          dsimp [g]; exact sub_nonneg.mpr ((div_le_one hpp).mpr (by exact_mod_cast hlt.le)))
  -- Absorb W^6 ≤ Cs' * H * V0
  have h1 : (H : ℝ) / J0 ≤ 2 * (H : ℝ) * V0 := by
    rw [div_le_iff₀ hJ0_pos]
    have := mul_le_mul_of_nonneg_left hJ0_ge (by positivity : (0 : ℝ) ≤ 2 * (H : ℝ) * V0)
    field_simp [hV0_pos.ne'] at this
    linarith
  have h2 : W ^ 6 ≤ 2 * Csmall * (3 * cMert3) ^ (2 * b) * (H : ℝ) * V0 := by
    have hzb : (W ^ 6) * (z : ℝ) ^ (2 * b) ≤ (H : ℝ) := by
      calc W ^ 6 * (z : ℝ) ^ (2 * b) = (z : ℝ) ^ (6 * A + 2 * b) := by simp only [W, ← pow_mul, ← pow_add]; ring
        _ ≤ (z : ℝ) ^ B0 := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ (H : ℝ) := hH
    have hcpos : 0 < Csmall * (3 * cMert3) ^ (2 * b) * (z : ℝ) ^ (2 * b) := by have := cMert3_pos; positivity
    have hv := mul_le_mul_of_nonneg_left hV0_ge hcpos.le
    rw [mul_inv_cancel₀ hcpos.ne'] at hv
    have hm := mul_le_mul_of_nonneg_left hzb (show 0 ≤ Csmall * (3 * cMert3) ^ (2 * b) * V0 by have := cMert3_pos; positivity)
    have hW := mul_le_mul_of_nonneg_left hv (show 0 ≤ W ^ 6 by positivity)
    nlinarith [show 0 ≤ Csmall * (3 * cMert3) ^ (2 * b) * (H : ℝ) * V0 by have := cMert3_pos; positivity]
  change _ ≤ Cs * (H : ℝ) * V0
  have hHV : 0 ≤ (H : ℝ) * V0 := by positivity
  dsimp [Cs]
  nlinarith

/-- Randomized multi-residue Selberg sieve on an arithmetic progression `n ≡ r₀ [ZMOD step]`
in `[a, a + H)`. -/
theorem selberg_randomized_sieve_ap (b : ℕ) (hb : 1 ≤ b) :
    ∃ (Cs : ℝ) (B0 : ℕ), 0 < Cs ∧ 2 ≤ B0 ∧
      ∀ (z H step : ℕ) (a r₀ : ℤ) (F₀ F₁ : ℕ → Finset ℤ) (L : Finset ℕ) (q : ℕ → ℝ),
        2 ≤ z → 1 ≤ step → (step : ℝ) * (z : ℝ) ^ B0 ≤ (H : ℝ) →
        L ⊆ Nat.primesLE z →
        (∀ p ∈ L, 0 ≤ q p ∧ q p ≤ 1) →
        (∀ p ∈ Nat.primesLE z, p ∣ step → F₀ p = ∅ ∧ (p ∈ L → F₁ p = ∅)) →
        (∀ p ∈ Nat.primesLE z, IsDistinctMod p (F₀ p) ∧ (F₀ p).card ≤ b ∧ (F₀ p).card < p) →
        (∀ p ∈ L, IsDistinctMod p (F₀ p ∪ F₁ p) ∧ Disjoint (F₀ p) (F₁ p) ∧
          (F₀ p).card + (F₁ p).card ≤ b ∧ (F₀ p).card + (F₁ p).card < p) →
        (∑ n ∈ (Ico a (a + (H : ℤ))).filter (fun n => n ≡ r₀ [ZMOD (step : ℤ)] ∧
            ∀ p ∈ Nat.primesLE z, ¬ hitsClass F₀ p n),
          ∏ p ∈ L.filter (fun p => hitsClass F₁ p n), (1 - q p)) ≤
          Cs * ((H : ℝ) / (step : ℝ)) *
            (∏ p ∈ Nat.primesLE z, (1 - ((F₀ p).card : ℝ) / (p : ℝ))) *
            (∏ p ∈ L, (1 - q p * ((F₁ p).card : ℝ) / ((p : ℝ) - ((F₀ p).card : ℝ)))) := by
  rcases selberg_multi_sieve b hb with ⟨Cs, B0, hCs, hB0, hsieve⟩
  refine ⟨2 * Cs, B0, by linarith, hB0, ?_⟩
  intro z H step a r₀ F₀ F₁ L q hz hstep hH hL hq hcop hF₀ hF₁
  have hst_pos : (0 : ℤ) < (step : ℤ) := Nat.cast_pos.mpr hstep
  have hst_r : (0 : ℝ) < (step : ℝ) := Nat.cast_pos.mpr hstep
  -- Shift r₀ so that a ≤ r₀' < a + step
  let off : ℤ := (r₀ - a) % (step : ℤ)
  have hoff0 : 0 ≤ off := Int.emod_nonneg _ hst_pos.ne'
  have hoff1 : off < (step : ℤ) := Int.emod_lt_of_pos _ hst_pos
  let r₀' : ℤ := a + off
  have hr₀' : r₀' ≡ r₀ [ZMOD (step : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have h1 : off ≡ r₀ - a [ZMOD (step : ℤ)] := Int.mod_modEq _ _
    rcases Int.modEq_iff_dvd.mp h1 with ⟨k, hk⟩
    exact ⟨k, by dsimp [r₀']; linarith⟩
  -- Number of steps M_step = ((H - 1 - off) / step + 1) when off < H; simpler: M = H / step + 1
  -- Wait: r₀' + step * m ∈ [a, a + H) implies 0 ≤ m < H / step + 1!
  let M : ℕ := H / step + 1
  have hM_ge : (z : ℝ) ^ B0 ≤ (M : ℝ) := by
    have hlt : (H : ℝ) < (step : ℝ) * (M : ℝ) := by
      have hdiv := Nat.div_add_mod H step
      have hmod := Nat.mod_lt H hstep
      have h1 : (H : ℝ) = (step : ℝ) * ((H / step : ℕ) : ℝ) + ((H % step : ℕ) : ℝ) := by exact_mod_cast hdiv.symm
      have h2 : ((H % step : ℕ) : ℝ) < (step : ℝ) := by exact_mod_cast hmod
      have h3 : (M : ℝ) = ((H / step : ℕ) : ℝ) + 1 := by exact_mod_cast rfl
      nlinarith
    nlinarith
  have hM_le : (M : ℝ) ≤ 2 * ((H : ℝ) / (step : ℝ)) := by
    have hz1 : (1 : ℝ) ≤ (z : ℝ) ^ B0 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ z))
    have hdiv : ((H / step : ℕ) : ℝ) ≤ (H : ℝ) / (step : ℝ) := Nat.cast_div_le
    have h3 : (M : ℝ) = ((H / step : ℕ) : ℝ) + 1 := by exact_mod_cast rfl
    have hge1 : 1 ≤ (H : ℝ) / (step : ℝ) := (one_le_div hst_r).mpr (by nlinarith)
    linarith
  -- Step 1: deterministic sieve on the AP for any R ⊆ L
  have hdet : ∀ R ∈ L.powerset,
      (((Ico (0 : ℤ) (M : ℤ)).filter (fun m =>
          (∀ p ∈ Nat.primesLE z, ¬ hitsClass F₀ p (r₀' + (step : ℤ) * m)) ∧
          (∀ p ∈ R, ¬ hitsClass F₁ p (r₀' + (step : ℤ) * m)))).card : ℝ) ≤
        Cs * (M : ℝ) * ∏ p ∈ Nat.primesLE z,
          (1 - (((if p ∈ R then F₀ p ∪ F₁ p else F₀ p).card : ℝ) / (p : ℝ))) := by
    intro R hR
    have hRL : R ⊆ L := mem_powerset.mp hR
    -- Pull back each residue class through m ↦ r₀' + step * m
    let origF : ℕ → Finset ℤ := fun p => if p ∈ R then F₀ p ∪ F₁ p else F₀ p
    let invStep : ℕ → ℤ := fun p =>
      if h : Nat.Prime p ∧ ¬ p ∣ step then
        ((Classical.choose (exists_mod_inv h.1.one_le (h.1.coprime_iff_not_dvd.mpr h.2).symm) : ℕ) : ℤ)
      else 0
    have hinvStep : ∀ p, Nat.Prime p → ¬ p ∣ step → (step : ℤ) * invStep p ≡ 1 [ZMOD (p : ℤ)] := by
      intro p hp hnd
      have hh : Nat.Prime p ∧ ¬ p ∣ step := ⟨hp, hnd⟩
      dsimp only [invStep]; rw [dif_pos hh]
      exact (Classical.choose_spec (exists_mod_inv hp.one_le (hp.coprime_iff_not_dvd.mpr hnd).symm)).2
    let pullF : ℕ → Finset ℤ := fun p =>
      if h : Nat.Prime p ∧ ¬ p ∣ step then
        (origF p).image (fun r => (r - r₀') * invStep p)
      else ∅
    have hpull_ok : ∀ p ∈ Nat.primesLE z,
        IsDistinctMod p (pullF p) ∧ (pullF p).card = (origF p).card ∧
        (∀ m : ℤ, hitsClass pullF p m ↔ hitsClass origF p (r₀' + (step : ℤ) * m)) := by
      intro p hp
      have hpr := (Nat.mem_primesLE.mp hp).2
      have hdist_o : IsDistinctMod p (origF p) := by
        dsimp [origF]; split_ifs with hpR
        · exact (hF₁ p (hRL hpR)).1
        · exact (hF₀ p hp).1
      by_cases hnd : p ∣ step
      · have hempty : origF p = ∅ := by
          dsimp [origF]; rcases hcop p hp hnd with ⟨h0, h1⟩
          split_ifs with hpR
          · rw [h0, h1 (hRL hpR), union_empty]
          · exact h0
        simp only [pullF, dif_neg (show ¬ (Nat.Prime p ∧ ¬ p ∣ step) from fun h => h.2 hnd),
          hempty, card_empty, hitsClass, notMem_empty, false_and, exists_false, IsDistinctMod,
          IsEmpty.forall_iff, implies_true, and_self]
      · have hu := hinvStep p hpr hnd
        have hhp : Nat.Prime p ∧ ¬ p ∣ step := ⟨hpr, hnd⟩
        have hpeq : pullF p = (origF p).image (fun r => (r - r₀') * invStep p) := by dsimp only [pullF]; rw [dif_pos hhp]
        have hinj : ∀ r₁ ∈ origF p, ∀ r₂ ∈ origF p,
            (r₁ - r₀') * invStep p ≡ (r₂ - r₀') * invStep p [ZMOD (p : ℤ)] → r₁ = r₂ := by
          intro r₁ hr₁ r₂ hr₂ hmod
          have hm := (hmod.mul_left (step : ℤ))
          have hs1 : (step : ℤ) * ((r₁ - r₀') * invStep p) ≡ r₁ - r₀' [ZMOD (p : ℤ)] := by
            have := hu.mul_left (r₁ - r₀')
            simpa [mul_assoc, mul_left_comm, mul_comm] using this
          have hs2 : (step : ℤ) * ((r₂ - r₀') * invStep p) ≡ r₂ - r₀' [ZMOD (p : ℤ)] := by
            have := hu.mul_left (r₂ - r₀')
            simpa [mul_assoc, mul_left_comm, mul_comm] using this
          have hd : r₁ - r₀' ≡ r₂ - r₀' [ZMOD (p : ℤ)] := hs1.symm.trans (hm.trans hs2)
          exact hdist_o r₁ hr₁ r₂ hr₂ (by simpa using hd.add_right r₀')
        refine ⟨?_, ?_, ?_⟩
        · intro x₁ hx₁ x₂ hx₂ hmod
          rw [hpeq] at hx₁ hx₂
          rcases mem_image.mp hx₁ with ⟨r₁, hr₁, rfl⟩
          rcases mem_image.mp hx₂ with ⟨r₂, hr₂, rfl⟩
          rw [hinj r₁ hr₁ r₂ hr₂ hmod]
        · rw [hpeq]
          exact Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ heq => by
            have heq' : (r₁ - r₀') * invStep p = (r₂ - r₀') * invStep p := heq
            exact hinj r₁ hr₁ r₂ hr₂ (heq' ▸ Int.ModEq.rfl)
        · intro m
          simp only [hitsClass, hpeq, mem_image, exists_exists_and_eq_and]
          refine exists_congr fun r => and_congr_right fun _ => ⟨fun hm => ?_, fun hm => ?_⟩
          · have h1 := hm.mul_left (step : ℤ)
            have h2 : (step : ℤ) * ((r - r₀') * invStep p) ≡ r - r₀' [ZMOD (p : ℤ)] := by
              simpa [mul_assoc, mul_left_comm, mul_comm] using hu.mul_left (r - r₀')
            simpa [add_sub_cancel] using (h1.trans h2).add_left r₀'
          · have h1 : (step : ℤ) * m ≡ r - r₀' [ZMOD (p : ℤ)] := by
              simpa [add_sub_cancel_left] using hm.sub_right r₀'
            have h2 := h1.mul_right (invStep p)
            have h3 : (step : ℤ) * m * invStep p ≡ m [ZMOD (p : ℤ)] := by
              simpa [mul_assoc, mul_left_comm, mul_comm] using hu.mul_right m
            exact h3.symm.trans h2
    have hcard_eq : (Ico (0 : ℤ) (M : ℤ)).filter (fun m =>
          (∀ p ∈ Nat.primesLE z, ¬ hitsClass F₀ p (r₀' + (step : ℤ) * m)) ∧
          (∀ p ∈ R, ¬ hitsClass F₁ p (r₀' + (step : ℤ) * m))) =
        (Ico (0 : ℤ) (0 + (M : ℤ))).filter (fun m => ∀ p ∈ Nat.primesLE z, ¬ hitsClass pullF p m) := by
      ext m; simp only [zero_add, mem_filter]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨h0, h1⟩ p hp hhit
        rw [(hpull_ok p hp).2.2] at hhit
        unfold hitsClass at hhit
        dsimp only [origF] at hhit
        split_ifs at hhit with hpR
        · rcases hhit with ⟨r, hr, hmod⟩
          rcases mem_union.mp hr with hr0 | hr1
          · exact h0 p hp ⟨r, hr0, hmod⟩
          · exact h1 p hpR ⟨r, hr1, hmod⟩
        · exact h0 p hp hhit
      · intro hav
        refine ⟨fun p hp hhit => hav p hp ((hpull_ok p hp).2.2 m |>.mpr ?_),
          fun p hpR hhit => hav p (hL (hRL hpR)) ((hpull_ok p (hL (hRL hpR))).2.2 m |>.mpr ?_)⟩
        · unfold hitsClass; dsimp only [origF]; split_ifs with hpR
          · rcases hhit with ⟨r, hr, hmod⟩; exact ⟨r, mem_union_left _ hr, hmod⟩
          · exact hhit
        · unfold hitsClass; dsimp only [origF]; rw [if_pos hpR]
          rcases hhit with ⟨r, hr, hmod⟩; exact ⟨r, mem_union_right _ hr, hmod⟩
    rw [hcard_eq]
    have hres := hsieve z M 0 pullF hz hM_ge fun p hp => by
      rcases hpull_ok p hp with ⟨hd, hc, _⟩
      refine ⟨hd, ?_, ?_⟩ <;> rw [hc] <;> dsimp [origF] <;> split_ifs with hpR
      · rw [Finset.card_union_of_disjoint (hF₁ p (hRL hpR)).2.1]; exact (hF₁ p (hRL hpR)).2.2.1
      · exact (hF₀ p hp).2.1
      · rw [Finset.card_union_of_disjoint (hF₁ p (hRL hpR)).2.1]; exact (hF₁ p (hRL hpR)).2.2.2
      · exact (hF₀ p hp).2.2
    refine hres.trans_eq ?_
    congr 1; refine Finset.prod_congr rfl fun p hp => by rw [(hpull_ok p hp).2.1]
  -- Step 2: expand ∏_{p ∈ L, hits F₁} (1 - q p) via powerset of L and map n ↦ (n - r₀') / step
  let W : Finset ℤ := (Ico a (a + (H : ℤ))).filter (fun n => n ≡ r₀ [ZMOD (step : ℤ)] ∧
    ∀ p ∈ Nat.primesLE z, ¬ hitsClass F₀ p n)
  let prob : Finset ℕ → ℝ := fun R => (∏ p ∈ R, q p) * (∏ p ∈ L \ R, (1 - q p))
  have hprob_nn : ∀ R ∈ L.powerset, 0 ≤ prob R := fun R hR =>
    mul_nonneg (Finset.prod_nonneg fun p hp => (hq p (mem_powerset.mp hR hp)).1)
      (Finset.prod_nonneg fun p hp => by linarith [(hq p (mem_sdiff.mp hp).1).2])
  have hident : ∀ n : ℤ, (∏ p ∈ L.filter (fun p => hitsClass F₁ p n), (1 - q p)) =
      ∑ R ∈ L.powerset, if (∀ p ∈ R, ¬ hitsClass F₁ p n) then prob R else 0 := by
    intro n
    let f : ℕ → ℝ := fun p => if hitsClass F₁ p n then 0 else q p
    let g : ℕ → ℝ := fun p => 1 - q p
    have h1 : ∏ p ∈ L, (f p + g p) = ∑ R ∈ L.powerset, (∏ p ∈ R, f p) * (∏ p ∈ L \ R, g p) :=
      Finset.prod_add f g L
    have hlhs : ∏ p ∈ L, (f p + g p) = ∏ p ∈ L.filter (fun p => hitsClass F₁ p n), (1 - q p) := by
      symm
      calc _ = ∏ p ∈ L.filter (fun p => hitsClass F₁ p n), (f p + g p) :=
            Finset.prod_congr rfl fun p hp => by simp [f, g, (mem_filter.mp hp).2]
        _ = ∏ p ∈ L, (f p + g p) := Finset.prod_subset (filter_subset _ _) fun p hp hnp => by
            have hnh : ¬ hitsClass F₁ p n := fun h => hnp (mem_filter.mpr ⟨hp, h⟩)
            simp [f, g, hnh]
    rw [← hlhs, h1]
    refine Finset.sum_congr rfl fun R _ => ?_
    split_ifs with hav
    · congr 1; exact Finset.prod_congr rfl fun p hp => by simp [f, hav p hp]
    · push Not at hav; rcases hav with ⟨p, hpR, hhit⟩
      rw [Finset.prod_eq_zero hpR (by simp [f, hhit]), zero_mul]
  have hmap_card : ∀ R ∈ L.powerset,
      ((W.filter (fun n => ∀ p ∈ R, ¬ hitsClass F₁ p n)).card : ℝ) ≤
        (((Ico (0 : ℤ) (M : ℤ)).filter (fun m =>
          (∀ p ∈ Nat.primesLE z, ¬ hitsClass F₀ p (r₀' + (step : ℤ) * m)) ∧
          (∀ p ∈ R, ¬ hitsClass F₁ p (r₀' + (step : ℤ) * m)))).card : ℝ) := by
    intro R _
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun n => (n - r₀') / (step : ℤ)) (fun n hn => ?_) (fun n₁ hn₁ n₂ hn₂ heq => ?_))
    · simp only [mem_coe, mem_filter, W, mem_Ico] at hn ⊢
      rcases hn with ⟨⟨⟨han, hnH⟩, hmod, h0⟩, h1⟩
      have hdvd : (step : ℤ) ∣ n - r₀' := Int.modEq_iff_dvd.mp (hr₀'.trans hmod.symm)
      have hmul : (step : ℤ) * ((n - r₀') / (step : ℤ)) = n - r₀' := Int.mul_ediv_cancel' hdvd
      have hnr : r₀' + (step : ℤ) * ((n - r₀') / (step : ℤ)) = n := by linarith
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · nlinarith [show a ≤ r₀' by dsimp [r₀']; linarith, show r₀' < a + (step : ℤ) by dsimp [r₀']; linarith]
      · have hdiv : ((H : ℤ)) < (step : ℤ) * (M : ℤ) := by
          have := Nat.div_add_mod H step; have := Nat.mod_lt H hstep
          have : (M : ℤ) = (H / step : ℕ) + 1 := by exact_mod_cast rfl
          nlinarith [show (H : ℤ) = (step : ℤ) * (H / step : ℕ) + (H % step : ℕ) by exact_mod_cast (Nat.div_add_mod H step).symm,
            show ((H % step : ℕ) : ℤ) < (step : ℤ) by exact_mod_cast Nat.mod_lt H hstep]
        nlinarith [show a ≤ r₀' by dsimp [r₀']; linarith]
      · rwa [hnr]
      · rwa [hnr]
    · simp only [mem_coe, mem_filter, W] at hn₁ hn₂
      have h1 := Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp (hr₀'.trans hn₁.1.2.1.symm))
      have h2 := Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp (hr₀'.trans hn₂.1.2.1.symm))
      have heq' : (n₁ - r₀') / (step : ℤ) = (n₂ - r₀') / (step : ℤ) := heq
      rw [heq'] at h1; linarith
  -- Sum over n ∈ W, swap with R ∈ L.powerset, apply hdet, and re-sum
  calc ∑ n ∈ W, ∏ p ∈ L.filter (fun p => hitsClass F₁ p n), (1 - q p)
      = ∑ n ∈ W, ∑ R ∈ L.powerset, if (∀ p ∈ R, ¬ hitsClass F₁ p n) then prob R else 0 :=
        Finset.sum_congr rfl fun n _ => hident n
    _ = ∑ R ∈ L.powerset, prob R * ((W.filter (fun n => ∀ p ∈ R, ¬ hitsClass F₁ p n)).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun R _ => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ R ∈ L.powerset, prob R * (Cs * (M : ℝ) *
          (∏ p ∈ Nat.primesLE z, (1 - ((F₀ p).card : ℝ) / (p : ℝ))) *
          ∏ p ∈ R, (1 - ((F₁ p).card : ℝ) / ((p : ℝ) - ((F₀ p).card : ℝ)))) := by
        refine Finset.sum_le_sum fun R hR => mul_le_mul_of_nonneg_left ((hmap_card R hR).trans ((hdet R hR).trans_eq ?_)) (hprob_nn R hR)
        rw [mul_assoc (Cs * (M : ℝ))]
        congr 1
        have hRL := (mem_powerset.mp hR).trans hL
        have hprod_eq : ∏ p ∈ Nat.primesLE z, (1 - ((if p ∈ R then F₀ p ∪ F₁ p else F₀ p).card : ℝ) / (p : ℝ)) =
            (∏ p ∈ Nat.primesLE z, (1 - ((F₀ p).card : ℝ) / (p : ℝ))) *
            ∏ p ∈ Nat.primesLE z, (if p ∈ R then 1 - ((F₁ p).card : ℝ) / ((p : ℝ) - ((F₀ p).card : ℝ)) else 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p hp => ?_
          split_ifs with hpR
          · rw [Finset.card_union_of_disjoint (hF₁ p (mem_powerset.mp hR hpR)).2.1, Nat.cast_add]
            have hpp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos
            have hlt : ((F₀ p).card : ℝ) < (p : ℝ) := by exact_mod_cast (hF₀ p hp).2.2
            field_simp [hpp.ne', (show (p : ℝ) - ((F₀ p).card : ℝ) ≠ 0 by linarith)]; ring
          · ring
        rw [hprod_eq, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hRL]
    _ = Cs * (M : ℝ) * (∏ p ∈ Nat.primesLE z, (1 - ((F₀ p).card : ℝ) / (p : ℝ))) *
          ∏ p ∈ L, (q p * (1 - ((F₁ p).card : ℝ) / ((p : ℝ) - ((F₀ p).card : ℝ))) + (1 - q p)) := by
        rw [Finset.prod_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun R _ => ?_
        dsimp [prob]; rw [Finset.prod_mul_distrib]; ring
    _ ≤ 2 * Cs * ((H : ℝ) / (step : ℝ)) * (∏ p ∈ Nat.primesLE z, (1 - ((F₀ p).card : ℝ) / (p : ℝ))) *
          ∏ p ∈ L, (1 - q p * ((F₁ p).card : ℝ) / ((p : ℝ) - ((F₀ p).card : ℝ))) := by
        have hpeq : ∀ p ∈ L, q p * (1 - ((F₁ p).card : ℝ) / ((p : ℝ) - ((F₀ p).card : ℝ))) + (1 - q p) =
            1 - q p * ((F₁ p).card : ℝ) / ((p : ℝ) - ((F₀ p).card : ℝ)) := fun p _ => by ring
        rw [Finset.prod_congr rfl hpeq]
        have hp0_nn : 0 ≤ ∏ p ∈ Nat.primesLE z, (1 - ((F₀ p).card : ℝ) / (p : ℝ)) :=
          Finset.prod_nonneg fun p hp => sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos)).mpr (by exact_mod_cast (hF₀ p hp).2.2.le))
        have hp1_nn : 0 ≤ ∏ p ∈ L, (1 - q p * ((F₁ p).card : ℝ) / ((p : ℝ) - ((F₀ p).card : ℝ))) :=
          Finset.prod_nonneg fun p hp => by
            have hlt : ((F₀ p).card : ℝ) + ((F₁ p).card : ℝ) < (p : ℝ) := by exact_mod_cast (hF₁ p hp).2.2.2
            have hden : 0 < (p : ℝ) - ((F₀ p).card : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (F₁ p).card]
            have hfrac : ((F₁ p).card : ℝ) / ((p : ℝ) - ((F₀ p).card : ℝ)) ≤ 1 := (div_le_one hden).mpr (by linarith)
            have hq1 := (hq p hp).2
            rw [mul_div_assoc]
            nlinarith [(hq p hp).1, div_nonneg (Nat.cast_nonneg (α := ℝ) (F₁ p).card) hden.le]
        have hm : Cs * (M : ℝ) ≤ 2 * Cs * ((H : ℝ) / (step : ℝ)) := by nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hp0_nn) hp1_nn

/-- Deterministic multi-residue Selberg sieve on an arithmetic progression `n ≡ r₀ [ZMOD step]`. -/
theorem selberg_multi_sieve_ap (b : ℕ) (hb : 1 ≤ b) :
    ∃ (Cs : ℝ) (B0 : ℕ), 0 < Cs ∧ 2 ≤ B0 ∧
      ∀ (z H step : ℕ) (a r₀ : ℤ) (F : ℕ → Finset ℤ),
        2 ≤ z → 1 ≤ step → (step : ℝ) * (z : ℝ) ^ B0 ≤ (H : ℝ) →
        (∀ p ∈ Nat.primesLE z, p ∣ step → F p = ∅) →
        (∀ p ∈ Nat.primesLE z, IsDistinctMod p (F p) ∧ (F p).card ≤ b ∧ (F p).card < p) →
        (((Ico a (a + (H : ℤ))).filter (fun n => n ≡ r₀ [ZMOD (step : ℤ)] ∧
            ∀ p ∈ Nat.primesLE z, ¬ hitsClass F p n)).card : ℝ) ≤
          Cs * ((H : ℝ) / (step : ℝ)) *
            ∏ p ∈ Nat.primesLE z, (1 - ((F p).card : ℝ) / (p : ℝ)) := by
  rcases selberg_randomized_sieve_ap b hb with ⟨Cs, B0, hCs, hB0, hrand⟩
  refine ⟨Cs, B0, hCs, hB0, fun z H step a r₀ F hz hstep hH hcop hF => ?_⟩
  simpa using hrand z H step a r₀ F (fun _ => ∅) ∅ (fun _ => 0) hz hstep hH (empty_subset _)
    (by simp) (fun p hp hd => ⟨hcop p hp hd, by simp⟩) hF (by simp)

end Erdos25Agxd3y.Sieve
