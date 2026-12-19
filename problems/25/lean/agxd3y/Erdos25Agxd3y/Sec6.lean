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

public import Erdos25Agxd3y.Sec2
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

/-!
# Section 6: Varying-Prime High Moment Bound `(5)`

This module formalizes Section 6 of `25/agxd3y`, proving the `b = 32` moment
estimate `(5)`:
$$
\sum_{\substack{W \le x < 2W \\ J_z(x) = 1}} G(x)^{32}
  \ll \frac{W K^{32}}{\log z} (1 + T)^{33}
      \exp\!\bigl(-(0.99 - 1.2 \log 2) \cdot 32 S\bigr),
$$
via the two randomized Selberg sieves (`selberg_randomized_sieve_ap` with
`b = 33, q = 1/2` over `x` and `b = 32, q = 49/100` over `c`).
-/

@[expose] public section

open scoped BigOperators Classical
open Finset Erdos25Arith Erdos25Agxd3y.Mertens Erdos25Agxd3y.Sieve Erdos25Agxd3y.Sec2

namespace Erdos25Agxd3y.Sec6

/-! ### 1. Sieve constants and modular helpers -/

/-- Randomized Selberg sieve constant for `b = 33` (used in the `x`-sieve). -/
noncomputable def Cs33 : ℝ := Classical.choose (selberg_randomized_sieve_ap 33 (by omega))
/-- Randomized Selberg sieve exponent for `b = 33`. -/
noncomputable def B0_33 : ℕ :=
  Classical.choose (Classical.choose_spec (selberg_randomized_sieve_ap 33 (by omega)))

lemma Cs33_B0_33_spec :
    0 < Cs33 ∧ 2 ≤ B0_33 ∧
      ∀ (z H step : ℕ) (a r₀ : ℤ) (F₀ F₁ : ℕ → Finset ℤ) (L : Finset ℕ) (q : ℕ → ℝ),
        2 ≤ z → 1 ≤ step → (step : ℝ) * (z : ℝ) ^ B0_33 ≤ (H : ℝ) →
        L ⊆ Nat.primesLE z →
        (∀ p ∈ L, 0 ≤ q p ∧ q p ≤ 1) →
        (∀ p ∈ Nat.primesLE z, p ∣ step → F₀ p = ∅ ∧ (p ∈ L → F₁ p = ∅)) →
        (∀ p ∈ Nat.primesLE z, IsDistinctMod p (F₀ p) ∧ (F₀ p).card ≤ 33 ∧ (F₀ p).card < p) →
        (∀ p ∈ L, IsDistinctMod p (F₀ p ∪ F₁ p) ∧ Disjoint (F₀ p) (F₁ p) ∧
          (F₀ p).card + (F₁ p).card ≤ 33 ∧ (F₀ p).card + (F₁ p).card < p) →
        (∑ n ∈ (Ico a (a + (H : ℤ))).filter (fun n => n ≡ r₀ [ZMOD (step : ℤ)] ∧
            ∀ p ∈ Nat.primesLE z, ¬ hitsClass F₀ p n),
          ∏ p ∈ L.filter (fun p => hitsClass F₁ p n), (1 - q p)) ≤
          Cs33 * ((H : ℝ) / (step : ℝ)) *
            (∏ p ∈ Nat.primesLE z, (1 - ((F₀ p).card : ℝ) / (p : ℝ))) *
            (∏ p ∈ L, (1 - q p * ((F₁ p).card : ℝ) / ((p : ℝ) - ((F₀ p).card : ℝ)))) :=
  Classical.choose_spec (Classical.choose_spec (selberg_randomized_sieve_ap 33 (by omega)))

/-- Randomized Selberg sieve constant for `b = 32` (used in the `c`-sieve). -/
noncomputable def Cs32 : ℝ := Classical.choose (selberg_randomized_sieve_ap 32 (by omega))
/-- Randomized Selberg sieve exponent for `b = 32`. -/
noncomputable def B0_32 : ℕ :=
  Classical.choose (Classical.choose_spec (selberg_randomized_sieve_ap 32 (by omega)))

lemma Cs32_B0_32_spec :
    0 < Cs32 ∧ 2 ≤ B0_32 ∧
      ∀ (z H step : ℕ) (a r₀ : ℤ) (F₀ F₁ : ℕ → Finset ℤ) (L : Finset ℕ) (q : ℕ → ℝ),
        2 ≤ z → 1 ≤ step → (step : ℝ) * (z : ℝ) ^ B0_32 ≤ (H : ℝ) →
        L ⊆ Nat.primesLE z →
        (∀ p ∈ L, 0 ≤ q p ∧ q p ≤ 1) →
        (∀ p ∈ Nat.primesLE z, p ∣ step → F₀ p = ∅ ∧ (p ∈ L → F₁ p = ∅)) →
        (∀ p ∈ Nat.primesLE z, IsDistinctMod p (F₀ p) ∧ (F₀ p).card ≤ 32 ∧ (F₀ p).card < p) →
        (∀ p ∈ L, IsDistinctMod p (F₀ p ∪ F₁ p) ∧ Disjoint (F₀ p) (F₁ p) ∧
          (F₀ p).card + (F₁ p).card ≤ 32 ∧ (F₀ p).card + (F₁ p).card < p) →
        (∑ n ∈ (Ico a (a + (H : ℤ))).filter (fun n => n ≡ r₀ [ZMOD (step : ℤ)] ∧
            ∀ p ∈ Nat.primesLE z, ¬ hitsClass F₀ p n),
          ∏ p ∈ L.filter (fun p => hitsClass F₁ p n), (1 - q p)) ≤
          Cs32 * ((H : ℝ) / (step : ℝ)) *
            (∏ p ∈ Nat.primesLE z, (1 - ((F₀ p).card : ℝ) / (p : ℝ))) *
            (∏ p ∈ L, (1 - q p * ((F₁ p).card : ℝ) / ((p : ℝ) - ((F₀ p).card : ℝ)))) :=
  Classical.choose_spec (Classical.choose_spec (selberg_randomized_sieve_ap 32 (by omega)))

/-- Combined exponent threshold for both Section 6 sieves. -/
noncomputable def B6 : ℕ := 32 + max B0_33 B0_32

lemma B6_ge_34 : 34 ≤ B6 := by
  have := Cs33_B0_33_spec.2.1; unfold B6; omega

lemma int_modEq_mul_of_coprime {x y : ℤ} {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (h1 : x ≡ y [ZMOD (m₁ : ℤ)]) (h2 : x ≡ y [ZMOD (m₂ : ℤ)]) :
    x ≡ y [ZMOD ((m₁ * m₂ : ℕ) : ℤ)] := by
  rw [Nat.cast_mul, Int.modEq_iff_dvd]
  exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
    (Int.modEq_iff_dvd.mp h1) (Int.modEq_iff_dvd.mp h2)

lemma int_modEq_cancel_left_of_coprime {a x y : ℤ} {m : ℕ} (hcop : IsCoprime a (m : ℤ))
    (h : a * x ≡ a * y [ZMOD (m : ℤ)]) : x ≡ y [ZMOD (m : ℤ)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  rw [← mul_sub] at h
  exact hcop.symm.dvd_of_dvd_mul_left h

lemma isCoprime_of_pm_one {e : ℤ} (he : e = 1 ∨ e = -1) (m : ℕ) : IsCoprime e (m : ℤ) := by
  rcases he with rfl | rfl
  · exact isCoprime_one_left
  · exact ⟨-1, 0, by norm_num⟩

lemma not_dvd_pm_one {e : ℤ} (he : e = 1 ∨ e = -1) {p : ℕ} (hp : 2 ≤ p) :
    ¬ (p : ℤ) ∣ e := by
  intro hd
  have h1 : (p : ℤ) ∣ 1 := by rcases he with rfl | rfl; exact hd; exact dvd_neg.mp hd
  have h1' : p ∣ 1 := by exact_mod_cast h1
  have := Nat.le_of_dvd (by omega) h1'
  omega

/-- Pick `c ∈ [1, B]` with `A * x * c ≡ e (mod B)` when `gcd(A * x, B) = 1` and `B ≥ 1`. -/
noncomputable def cOf (A B x : ℕ) (e : ℤ) : ℕ :=
  if h : 1 ≤ B ∧ Nat.Coprime (A * x) B then
    let u := Classical.choose (exists_mod_inv h.1 h.2)
    let r := ((e * (u : ℤ)) % (B : ℤ)).toNat
    if r = 0 then B else r
  else 1

lemma cOf_spec {A B x : ℕ} (hB : 1 ≤ B) (hcop : Nat.Coprime (A * x) B) (e : ℤ) :
    1 ≤ cOf A B x e ∧ cOf A B x e ≤ B ∧
      ((A * x : ℕ) : ℤ) * (cOf A B x e : ℤ) ≡ e [ZMOD (B : ℤ)] := by
  have hcond : 1 ≤ B ∧ Nat.Coprime (A * x) B := ⟨hB, hcop⟩
  have hc_eq : cOf A B x e =
      let u := Classical.choose (exists_mod_inv hB hcop)
      let r := ((e * (u : ℤ)) % (B : ℤ)).toNat
      if r = 0 then B else r := by
    unfold cOf; split_ifs; rfl
  rw [hc_eq]; dsimp only
  set u := Classical.choose (exists_mod_inv hB hcop)
  have hu : ((A * x : ℕ) : ℤ) * (u : ℤ) ≡ 1 [ZMOD (B : ℤ)] :=
    (Classical.choose_spec (exists_mod_inv hB hcop)).2
  have hBp : (0 : ℤ) < (B : ℤ) := Nat.cast_pos.mpr hB
  set m := (e * (u : ℤ)) % (B : ℤ)
  have hm0 : 0 ≤ m := Int.emod_nonneg _ hBp.ne'
  have hmB : m < (B : ℤ) := Int.emod_lt_of_pos _ hBp
  set r := m.toNat
  have hrc : (r : ℤ) = m := Int.toNat_of_nonneg hm0
  have hrlt : r < B := by omega
  have hmod_r : (if r = 0 then B else r : ℕ) ≡ m [ZMOD (B : ℤ)] := by
    split_ifs with hr0
    · rw [hr0, Nat.cast_zero] at hrc
      rw [← hrc, Int.modEq_iff_dvd]; simp
    · rw [hrc]
  refine ⟨by split_ifs with hr0 <;> omega, by split_ifs with hr0 <;> omega, ?_⟩
  have h1 : ((if r = 0 then B else r : ℕ) : ℤ) ≡ e * (u : ℤ) [ZMOD (B : ℤ)] :=
    hmod_r.trans (Int.mod_modEq _ _)
  calc ((A * x : ℕ) : ℤ) * ((if r = 0 then B else r : ℕ) : ℤ)
      ≡ ((A * x : ℕ) : ℤ) * (e * (u : ℤ)) [ZMOD (B : ℤ)] := h1.mul_left _
    _ = e * (((A * x : ℕ) : ℤ) * (u : ℤ)) := by ring
    _ ≡ e * 1 [ZMOD (B : ℤ)] := hu.mul_left _
    _ = e := mul_one e

lemma cOf_unique {A B x c : ℕ} (hcop : Nat.Coprime (A * x) B) (e : ℤ)
    (hc1 : 1 ≤ c) (hcB : c ≤ B) (hmod : ((A * x : ℕ) : ℤ) * (c : ℤ) ≡ e [ZMOD (B : ℤ)]) :
    cOf A B x e = c := by
  have hB : 1 ≤ B := hc1.trans hcB
  obtain ⟨h1, h2, hm⟩ := cOf_spec hB hcop e
  have heq : (cOf A B x e : ℤ) ≡ (c : ℤ) [ZMOD (B : ℤ)] :=
    int_modEq_cancel_left_of_coprime (Nat.isCoprime_iff_coprime.mpr hcop) (hm.trans hmod.symm)
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 0 < (k : ℤ) := by nlinarith
    have : 1 ≤ k := by omega
    nlinarith
  · have : (k : ℤ) < 0 := by nlinarith
    have : k ≤ -1 := by omega
    nlinarith

lemma coprime_c_of_eq {A B x c : ℕ} (hB : 1 ≤ B) (hcopA : Nat.Coprime A B)
    (hcopx : Nat.Coprime x B) {e : ℤ} (he : e = 1 ∨ e = -1) (hc : c = cOf A B x e) :
    Nat.Coprime c B := by
  obtain ⟨_, _, hm⟩ := cOf_spec hB (hcopA.mul_left hcopx) e
  rw [← hc] at hm
  rw [← Nat.isCoprime_iff_coprime]
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm
  rcases he with rfl | rfl
  · exact ⟨((A * x : ℕ) : ℤ), k, by linarith⟩
  · exact ⟨-((A * x : ℕ) : ℤ), -k, by linarith⟩

/-- `x` is free of prime factors `≤ z`. -/
def isZFree (z : ℝ) (x : ℕ) : Prop :=
  ∀ p ∈ Nat.primesLE (Nat.floor z), ¬ p ∣ x

/-- Sign `e = 1 - 2a` for a digit `a : Bool`. -/
def eOf (a : Bool) : ℤ := if a then -1 else 1

/-- Natural digit `0` or `1` for `a : Bool`. -/
def aNat (a : Bool) : ℕ := if a then 1 else 0

lemma eOf_pm_one (a : Bool) : eOf a = 1 ∨ eOf a = -1 := by cases a <;> simp [eOf]

/-- `D_h = c + B * h`. -/
def Dof (c B h : ℕ) : ℕ := c + B * h

/-- `L_h = (A * x * D_h - e) / B` as a natural number. -/
def Lof (A B x c h : ℕ) (e : ℤ) : ℕ :=
  (((A : ℤ) * (x : ℤ) * (Dof c B h : ℤ) - e) / (B : ℤ)).toNat

lemma B_mul_Lof_eq {A B x h : ℕ} {e : ℤ} (hB : 1 ≤ B) (hA : 1 ≤ A) (hx : 2 ≤ x)
    (hcop : Nat.Coprime (A * x) B) (he : e = 1 ∨ e = -1) :
    (B : ℤ) * (Lof A B x (cOf A B x e) h e : ℤ) =
      (A : ℤ) * (x : ℤ) * (Dof (cOf A B x e) B h : ℤ) - e := by
  obtain ⟨hc1, _, hmod⟩ := cOf_spec hB hcop e
  have hD1 : 1 ≤ Dof (cOf A B x e) B h := by dsimp [Dof]; omega
  have hnum_pos : 0 ≤ (A : ℤ) * (x : ℤ) * (Dof (cOf A B x e) B h : ℤ) - e := by
    have hax : 2 ≤ A * x := by nlinarith only [hA, hx]
    have h2 : 2 ≤ A * x * Dof (cOf A B x e) B h := by nlinarith only [hax, hD1]
    have h2z : (2 : ℤ) ≤ (A : ℤ) * (x : ℤ) * (Dof (cOf A B x e) B h : ℤ) := by exact_mod_cast h2
    rcases he with rfl | rfl <;> omega
  have hdvd : (B : ℤ) ∣ (A : ℤ) * (x : ℤ) * (Dof (cOf A B x e) B h : ℤ) - e := by
    have h1 : (A : ℤ) * (x : ℤ) * (Dof (cOf A B x e) B h : ℤ) ≡
        ((A * x : ℕ) : ℤ) * (cOf A B x e : ℤ) [ZMOD (B : ℤ)] := by
      dsimp [Dof]; rw [Int.modEq_iff_dvd]
      exact ⟨-(A : ℤ) * (x : ℤ) * (h : ℤ), by ring⟩
    exact Int.modEq_iff_dvd.mp (h1.trans hmod).symm
  dsimp [Lof]
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnum_pos (by omega))]
  exact Int.mul_ediv_cancel' hdvd

lemma Lof_pos {A B x h : ℕ} {e : ℤ} (hB : 1 ≤ B) (hA : 1 ≤ A) (hx : 2 ≤ x)
    (hcop : Nat.Coprime (A * x) B) (he : e = 1 ∨ e = -1) :
    1 ≤ Lof A B x (cOf A B x e) h e := by
  have heq := B_mul_Lof_eq (h := h) hB hA hx hcop he
  obtain ⟨hc1, _, _⟩ := cOf_spec hB hcop e
  have hD1 : 1 ≤ Dof (cOf A B x e) B h := by dsimp [Dof]; omega
  have hax : 2 ≤ A * x := by nlinarith only [hA, hx]
  have h2 : 2 ≤ A * x * Dof (cOf A B x e) B h := by nlinarith only [hax, hD1]
  have h2z : (2 : ℤ) ≤ (A : ℤ) * (x : ℤ) * (Dof (cOf A B x e) B h : ℤ) := by exact_mod_cast h2
  have hpos : (0 : ℤ) < (B : ℤ) * (Lof A B x (cOf A B x e) h e : ℤ) := by
    rw [heq]; rcases he with rfl | rfl <;> omega
  have hBz : (1 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
  nlinarith only [hpos, hBz]

/-- The inner sum for a single prime `p` in `G(x)`. -/
noncomputable def gPrime (A B : ℕ) (e : ℤ) (R0 z N S : ℝ) (x p : ℕ) : ℝ :=
  let c := cOf A B x e
  ∑ h ∈ Icc (p - 1) (Nat.floor ((p : ℝ) * N)),
    if p ∣ Dof c B h * Lof A B x c h e ∧
        (((Dof c B h * Lof A B x c h e).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S
    then (h : ℝ)⁻¹ else 0

/-- The function `G(x)` of Section 6 (zero when `¬ Coprime x B`). -/
noncomputable def Gfun (A B : ℕ) (e : ℤ) (P1 P2 R0 z N S : ℝ) (E_set : Finset ℕ) (x : ℕ) : ℝ :=
  if Nat.Coprime x B then ∑ p ∈ primesIoc P1 P2 \ E_set, gPrime A B e R0 z N S x p else 0

lemma Gfun_nonneg (A B : ℕ) (e : ℤ) (P1 P2 R0 z N S : ℝ) (E_set : Finset ℕ) (x : ℕ) :
    0 ≤ Gfun A B e P1 P2 R0 z N S E_set x := by
  unfold Gfun gPrime
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  · exact le_rfl

lemma gPrime_nonneg (A B : ℕ) (e : ℤ) (R0 z N S : ℝ) (x p : ℕ) :
    0 ≤ gPrime A B e R0 z N S x p :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-! ### 2. Generic `piFinset` non-injective projection bound -/

private lemma sum_piFinset_const {n : ℕ} {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin n => s), ∏ i : Fin n, f (t i) = (∑ x ∈ s, f x) ^ n := by
  rw [← Finset.prod_univ_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma sum_piFinset_eq_pair {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (proj : α → β) (f : α → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∑ t ∈ (Fintype.piFinset (fun _ : Fin n => s)).filter (fun t => proj (t i) = proj (t j)),
        ∏ k : Fin n, f (t k) =
      (∑ x ∈ s, ∑ y ∈ s, if proj x = proj y then f x * f y else 0) * (∑ x ∈ s, f x) ^ (n - 2) := by
  have hn2 : 2 ≤ n := by
    have h1 : 1 < (Finset.univ : Finset (Fin n)).card :=
      Finset.one_lt_card.mpr ⟨i, mem_univ _, j, mem_univ _, hij⟩
    have h2 : 1 < n := by simpa using h1
    omega
  let rest : Finset (Fin n) := (univ.erase i).erase j
  have hrest_card : rest.card = n - 2 := by
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
    rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega
  let R := Fintype.piFinset (fun _ : rest => s)
  let dom := (s ×ˢ s) ×ˢ R
  let toT : (α × α) × (rest → α) → (Fin n → α) := fun z k =>
    if hk1 : k = i then z.1.1
    else if hk2 : k = j then z.1.2
    else z.2 ⟨k, mem_erase.mpr ⟨hk2, mem_erase.mpr ⟨hk1, mem_univ _⟩⟩⟩
  have hsum_R : ∑ r ∈ R, ∏ k : rest, f (r k) = (∑ x ∈ s, f x) ^ (n - 2) := by
    rw [← Finset.prod_univ_sum, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hrest_card]
  have hbij : ∑ t ∈ Fintype.piFinset (fun _ : Fin n => s),
        (if proj (t i) = proj (t j) then ∏ k : Fin n, f (t k) else 0) =
      ∑ z ∈ dom, (if proj z.1.1 = proj z.1.2 then f z.1.1 * f z.1.2 * ∏ k : rest, f (z.2 k) else 0) := by
    symm
    refine Finset.sum_bij (fun z _ => toT z) ?_ ?_ ?_ ?_
    · rintro ⟨⟨x, y⟩, r⟩ hz
      simp only [dom, R, mem_product, Fintype.mem_piFinset] at hz
      rw [Fintype.mem_piFinset]; intro k; dsimp only [toT]; split_ifs
      · exact hz.1.1
      · exact hz.1.2
      · exact hz.2 _
    · rintro ⟨⟨x1, y1⟩, r1⟩ _ ⟨⟨x2, y2⟩, r2⟩ _ heq
      have hx : x1 = x2 := by simpa [toT] using congrFun heq i
      have hy : y1 = y2 := by simpa [toT, hij.symm] using congrFun heq j
      have hr : r1 = r2 := by
        funext ⟨k, hk⟩
        have hkj : k ≠ j := (mem_erase.mp hk).1
        have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
        simpa [toT, hki, hkj] using congrFun heq k
      simp [hx, hy, hr]
    · intro t ht
      rw [Fintype.mem_piFinset] at ht
      refine ⟨((t i, t j), fun k => t k.1), ?_, ?_⟩
      · simp only [dom, R, mem_product, Fintype.mem_piFinset]
        exact ⟨⟨ht i, ht j⟩, fun k => ht k.1⟩
      · funext k; dsimp only [toT]; split_ifs with h1 h2
        · exact h1 ▸ rfl
        · exact h2 ▸ rfl
        · rfl
    · rintro ⟨⟨x, y⟩, r⟩ _
      have hi_eq : toT ((x, y), r) i = x := by simp [toT]
      have hj_eq : toT ((x, y), r) j = y := by simp [toT, hij.symm]
      rw [hi_eq, hj_eq]
      split_ifs
      · have hu : (univ : Finset (Fin n)) = insert i (insert j rest) := by
          ext k; simp only [mem_univ, mem_insert, rest, mem_erase]; tauto
        have hi_not : i ∉ insert j rest := by simp [hij, rest]
        have hj_not : j ∉ rest := by simp [rest]
        conv_rhs => rw [hu, Finset.prod_insert hi_not, Finset.prod_insert hj_not]
        rw [hi_eq, hj_eq, mul_assoc]
        congr 2
        rw [← Finset.prod_coe_sort rest]
        refine Finset.prod_congr rfl fun ⟨k, hk⟩ _ => ?_
        have hkj : k ≠ j := (mem_erase.mp hk).1
        have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
        simp [toT, hki, hkj]
      · rfl
  rw [Finset.sum_filter, hbij, Finset.sum_product, Finset.sum_product]
  simp_rw [show ∀ x y : α, ∑ r ∈ R,
      (if proj x = proj y then f x * f y * ∏ k : rest, f (r k) else 0) =
      (if proj x = proj y then f x * f y else 0) * ∑ r ∈ R, ∏ k : rest, f (r k) by
    intro x y; split_ifs; rw [Finset.mul_sum]; simp]
  simp_rw [← Finset.sum_mul, hsum_R]

lemma sum_noninj_proj_piFinset_le {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (proj : α → β) (f : α → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∑ t ∈ (Fintype.piFinset (fun _ : Fin n => s)).filter (fun t => ¬ Function.Injective (proj ∘ t)),
        ∏ i : Fin n, f (t i) ≤
      ((n : ℝ) ^ 2) * (∑ x ∈ s, ∑ y ∈ s, if proj x = proj y then f x * f y else 0) *
        (∑ x ∈ s, f x) ^ (n - 2) := by
  let S := Fintype.piFinset (fun _ : Fin n => s)
  let pairs := ((univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n))).filter (fun ij => ij.1 ≠ ij.2)
  let g : (Fin n → α) → ℝ := fun t => if t ∈ S then ∏ i : Fin n, f (t i) else 0
  have hg_nn : ∀ t, 0 ≤ g t := fun t => by
    dsimp [g]; split_ifs with ht
    · exact Finset.prod_nonneg fun i _ => hf _ (Fintype.mem_piFinset.mp ht i)
    · exact le_rfl
  have hsub : S.filter (fun t => ¬ Function.Injective (proj ∘ t)) ⊆
      pairs.biUnion (fun ij => S.filter (fun t => proj (t ij.1) = proj (t ij.2))) := by
    intro t ht; rcases mem_filter.mp ht with ⟨htS, hni⟩
    unfold Function.Injective at hni; push Not at hni
    rcases hni with ⟨i, j, heq, hne⟩
    exact mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hne⟩,
      mem_filter.mpr ⟨htS, heq⟩⟩
  have hpc : (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : pairs.card ≤ n * n := (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast (by simpa [sq] using this)
  have hterm_nn : 0 ≤ (∑ x ∈ s, ∑ y ∈ s, if proj x = proj y then f x * f y else 0) *
      (∑ x ∈ s, f x) ^ (n - 2) :=
    mul_nonneg (Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy => by
      split_ifs; exact mul_nonneg (hf x hx) (hf y hy); exact le_rfl)
      (pow_nonneg (Finset.sum_nonneg hf) _)
  calc ∑ t ∈ S.filter (fun t => ¬ Function.Injective (proj ∘ t)), ∏ i : Fin n, f (t i)
      = ∑ t ∈ S.filter (fun t => ¬ Function.Injective (proj ∘ t)), g t :=
        Finset.sum_congr rfl fun t ht => by simp [g, (mem_filter.mp ht).1]
    _ ≤ ∑ t ∈ pairs.biUnion (fun ij => S.filter (fun t => proj (t ij.1) = proj (t ij.2))), g t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hg_nn t
    _ ≤ ∑ ij ∈ pairs, ∑ t ∈ S.filter (fun t => proj (t ij.1) = proj (t ij.2)), g t :=
        sum_biUnion_le_of_nonneg hg_nn
    _ = ∑ ij ∈ pairs, ∑ t ∈ S.filter (fun t => proj (t ij.1) = proj (t ij.2)), ∏ i : Fin n, f (t i) :=
        Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl fun t ht => by simp [g, (mem_filter.mp ht).1]
    _ = ∑ _ij ∈ pairs, (∑ x ∈ s, ∑ y ∈ s, if proj x = proj y then f x * f y else 0) *
          (∑ x ∈ s, f x) ^ (n - 2) :=
        Finset.sum_congr rfl fun ij hij => sum_piFinset_eq_pair s proj f (mem_filter.mp hij).2
    _ = (pairs.card : ℝ) * ((∑ x ∈ s, ∑ y ∈ s, if proj x = proj y then f x * f y else 0) *
          (∑ x ∈ s, f x) ^ (n - 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hpc hterm_nn

/-! ### 3. Prime-sum and repeated-`p` / repeated-`h` bounds -/

private lemma sum_inv_Icc_pred_le {p : ℕ} (hp : 2 ≤ p) {N : ℝ} (hN : 1 ≤ N) :
    ∑ h ∈ Icc (p - 1) (Nat.floor ((p : ℝ) * N)), (h : ℝ)⁻¹ ≤ 3 * (1 + Real.log N) := by
  have hln : 0 ≤ Real.log N := Real.log_nonneg hN
  have hsub : Icc (p - 1) (Nat.floor ((p : ℝ) * N)) ⊆ {p - 1} ∪ Icc p (Nat.floor ((p : ℝ) * N)) := by
    intro h hh; simp only [mem_Icc, mem_union, mem_singleton] at hh ⊢; omega
  have h1 : (((p - 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ p - 1))
  have h2 : ∑ h ∈ Icc p (Nat.floor ((p : ℝ) * N)), (h : ℝ)⁻¹ ≤ 2 + Real.log N := by
    by_cases hle : p ≤ Nat.floor ((p : ℝ) * N)
    · refine (sum_inv_Icc_le (by omega) hle).trans ?_
      have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ p))
      have hdiv : ((Nat.floor ((p : ℝ) * N) : ℝ) / (p : ℝ)) ≤ N := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
        exact (Nat.floor_le (by positivity)).trans (by rw [mul_comm])
      have hpos : 0 < (Nat.floor ((p : ℝ) * N) : ℝ) / (p : ℝ) := by
        apply div_pos <;> exact Nat.cast_pos.mpr (by omega)
      linarith [Real.log_le_log hpos hdiv]
    · simp [Icc_eq_empty hle]; linarith
  calc ∑ h ∈ Icc (p - 1) (Nat.floor ((p : ℝ) * N)), (h : ℝ)⁻¹
      ≤ ∑ h ∈ {p - 1} ∪ Icc p (Nat.floor ((p : ℝ) * N)), (h : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ h ∈ {p - 1}, (h : ℝ)⁻¹ + ∑ h ∈ Icc p (Nat.floor ((p : ℝ) * N)), (h : ℝ)⁻¹ :=
        sum_union_le_of_nonneg fun _ _ => by positivity
    _ ≤ 1 + (2 + Real.log N) := by simp only [sum_singleton]; linarith
    _ ≤ 3 * (1 + Real.log N) := by linarith

private lemma sum_inv_ap_Icc_pred_le {p : ℕ} (hp : 2 ≤ p) {N : ℝ} (hN : 1 ≤ N) (r : ℤ) :
    ∑ h ∈ (Icc (p - 1) (Nat.floor ((p : ℝ) * N))).filter (fun h : ℕ => (h : ℤ) ≡ r [ZMOD (p : ℤ)]),
        (h : ℝ)⁻¹ ≤ (6 / (p : ℝ)) * (1 + Real.log N) := by
  have hln : 0 ≤ Real.log N := Real.log_nonneg hN
  have hpp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : (Icc (p - 1) (Nat.floor ((p : ℝ) * N))).filter (fun h : ℕ => (h : ℤ) ≡ r [ZMOD (p : ℤ)]) ⊆
      {p - 1} ∪ (Icc p (Nat.floor ((p : ℝ) * N))).filter (fun h : ℕ => (h : ℤ) ≡ r [ZMOD (p : ℤ)]) := by
    intro h hh; simp only [mem_filter, mem_Icc, mem_union, mem_singleton] at hh ⊢
    rcases eq_or_lt_of_le hh.1.1 with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨by omega, hh.1.2⟩, hh.2⟩
  have h1 : (((p - 1 : ℕ) : ℝ))⁻¹ ≤ 2 / (p : ℝ) := by
    rw [div_eq_mul_inv, inv_le_comm₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]
    have hp1 : 1 ≤ p := by omega
    have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [this]; field_simp [hpp.ne']; linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp]
  have h2 : ∑ h ∈ (Icc p (Nat.floor ((p : ℝ) * N))).filter (fun h : ℕ => (h : ℤ) ≡ r [ZMOD (p : ℤ)]),
        (h : ℝ)⁻¹ ≤ (4 / (p : ℝ)) * (1 + Real.log N) := by
    refine (sum_inv_ap_Icc_le hp le_rfl r).trans ?_
    have hq : ((Nat.floor ((p : ℝ) * N) / p + 1 : ℕ) : ℝ) ≤ 2 * N := by
      have hdiv : ((Nat.floor ((p : ℝ) * N) / p : ℕ) : ℝ) ≤ N := by
        have : (p * (Nat.floor ((p : ℝ) * N) / p) : ℕ) ≤ Nat.floor ((p : ℝ) * N) :=
          Nat.mul_div_le _ _
        have hr : (p : ℝ) * ((Nat.floor ((p : ℝ) * N) / p : ℕ) : ℝ) ≤ (p : ℝ) * N :=
          (by exact_mod_cast this : _ ≤ (Nat.floor ((p : ℝ) * N) : ℝ)).trans (Nat.floor_le (by positivity))
        nlinarith
      push_cast; linarith
    have hlog : Real.log (((Nat.floor ((p : ℝ) * N) / p + 1 : ℕ) : ℝ)) ≤ 1 + Real.log N := by
      refine (Real.log_le_log (by positivity) hq).trans ?_
      rw [Real.log_mul (by norm_num) (by linarith)]; linarith [log_two_le_one]
    have h12 : 1 + Real.log (((Nat.floor ((p : ℝ) * N) / p + 1 : ℕ) : ℝ)) ≤ 2 * (1 + Real.log N) := by
      linarith only [hlog, hln]
    have hm := mul_le_mul_of_nonneg_left h12 (show 0 ≤ 2 / (p : ℝ) by positivity)
    calc (2 / (p : ℝ)) * (1 + Real.log (((Nat.floor ((p : ℝ) * N) / p + 1 : ℕ) : ℝ)))
        ≤ (2 / (p : ℝ)) * (2 * (1 + Real.log N)) := hm
      _ = (4 / (p : ℝ)) * (1 + Real.log N) := by ring
  calc _ ≤ ∑ h ∈ {p - 1}, (h : ℝ)⁻¹ +
          ∑ h ∈ (Icc p (Nat.floor ((p : ℝ) * N))).filter (fun h : ℕ => (h : ℤ) ≡ r [ZMOD (p : ℤ)]),
            (h : ℝ)⁻¹ :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (sum_union_le_of_nonneg fun _ _ => by positivity)
    _ ≤ 2 / (p : ℝ) + (4 / (p : ℝ)) * (1 + Real.log N) := by simp only [sum_singleton]; linarith
    _ ≤ (6 / (p : ℝ)) * (1 + Real.log N) := by
        have hnn : 0 ≤ (2 / (p : ℝ)) * Real.log N := by positivity
        linarith only [hnn, show (6 / (p : ℝ)) * (1 + Real.log N) = 2 / (p : ℝ) + (4 / (p : ℝ)) * (1 + Real.log N) + (2 / (p : ℝ)) * Real.log N by ring]

private lemma gPrime_le {A B x p : ℕ} {e : ℤ} {R0 z N S : ℝ}
    (hB : 1 ≤ B) (hA : 1 ≤ A) (hx : 2 ≤ x) (hcop : Nat.Coprime (A * x) B)
    (he : e = 1 ∨ e = -1) (hN : 1 ≤ N) (hpr : Nat.Prime p)
    (hpA : ¬ p ∣ A) (hpB : ¬ p ∣ B) (hpx : ¬ p ∣ x) :
    gPrime A B e R0 z N S x p ≤ (12 / (p : ℝ)) * (1 + Real.log N) := by
  have hcopB : Nat.Coprime B p := (hpr.coprime_iff_not_dvd.mpr hpB).symm
  have hcopAB : Nat.Coprime (A * x * B) p :=
    ((hpr.coprime_iff_not_dvd.mpr hpA).symm.mul_left
      (hpr.coprime_iff_not_dvd.mpr hpx).symm).mul_left hcopB
  obtain ⟨uB, _, huB⟩ := exists_mod_inv hpr.one_le hcopB
  obtain ⟨uA, _, huA⟩ := exists_mod_inv hpr.one_le hcopAB
  set c := cOf A B x e
  let r1 : ℤ := -(c : ℤ) * (uB : ℤ)
  let r2 : ℤ := (e - (A : ℤ) * (x : ℤ) * (c : ℤ)) * (uA : ℤ)
  let I := Icc (p - 1) (Nat.floor ((p : ℝ) * N))
  have hcov : ∀ h ∈ I, p ∣ Dof c B h * Lof A B x c h e →
      (h : ℤ) ≡ r1 [ZMOD (p : ℤ)] ∨ (h : ℤ) ≡ r2 [ZMOD (p : ℤ)] := by
    intro h _ hdvd
    rcases hpr.dvd_mul.mp hdvd with hD | hL
    · left
      have h1 : (c : ℤ) + (B : ℤ) * (h : ℤ) ≡ 0 [ZMOD (p : ℤ)] := by
        exact_mod_cast Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hD)
      have h2 : (B : ℤ) * (h : ℤ) ≡ -(c : ℤ) [ZMOD (p : ℤ)] := by
        rw [Int.modEq_iff_dvd] at h1 ⊢; convert h1 using 1; ring
      calc (h : ℤ) = ((B : ℤ) * (h : ℤ)) * (uB : ℤ) - (h : ℤ) * ((B : ℤ) * (uB : ℤ) - 1) := by ring
        _ ≡ (-(c : ℤ)) * (uB : ℤ) - (h : ℤ) * (1 - 1) [ZMOD (p : ℤ)] :=
            (h2.mul_right _).sub ((huB.sub_right 1).mul_left _)
        _ = r1 := by ring
    · right
      have hBL : (B : ℤ) * (Lof A B x c h e : ℤ) = (A : ℤ) * (x : ℤ) * (Dof c B h : ℤ) - e :=
        B_mul_Lof_eq hB hA hx hcop he
      have h1 : (p : ℤ) ∣ (A : ℤ) * (x : ℤ) * ((c : ℤ) + (B : ℤ) * (h : ℤ)) - e := by
        have := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hL) (B : ℤ)
        rw [hBL] at this; exact_mod_cast this
      have h2 : ((A * x * B : ℕ) : ℤ) * (h : ℤ) ≡ e - (A : ℤ) * (x : ℤ) * (c : ℤ) [ZMOD (p : ℤ)] := by
        rw [Int.modEq_iff_dvd]; push_cast
        have := dvd_neg.mpr h1; convert this using 1; ring
      calc (h : ℤ) = (((A * x * B : ℕ) : ℤ) * (h : ℤ)) * (uA : ℤ) -
              (h : ℤ) * (((A * x * B : ℕ) : ℤ) * (uA : ℤ) - 1) := by ring
        _ ≡ (e - (A : ℤ) * (x : ℤ) * (c : ℤ)) * (uA : ℤ) - (h : ℤ) * (1 - 1) [ZMOD (p : ℤ)] :=
            (h2.mul_right _).sub ((huA.sub_right 1).mul_left _)
        _ = r2 := by ring
  unfold gPrime; dsimp only
  have hle : ∑ h ∈ I,
      (if p ∣ Dof c B h * Lof A B x c h e ∧
          (((Dof c B h * Lof A B x c h e).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S
       then (h : ℝ)⁻¹ else 0) ≤
      ∑ h ∈ I.filter (fun h : ℕ => (h : ℤ) ≡ r1 [ZMOD (p : ℤ)]) ∪
            I.filter (fun h : ℕ => (h : ℤ) ≡ r2 [ZMOD (p : ℤ)]), (h : ℝ)⁻¹ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) (fun _ _ _ => by positivity)
    rcases mem_filter.mp hh with ⟨hI, hdvd, _⟩
    rw [mem_union, mem_filter, mem_filter]
    rcases hcov h hI hdvd with h1 | h2
    · exact Or.inl ⟨hI, h1⟩
    · exact Or.inr ⟨hI, h2⟩
  refine hle.trans ((sum_union_le_of_nonneg fun _ _ => by positivity).trans ?_)
  have s1 := sum_inv_ap_Icc_pred_le hpr.two_le hN r1
  have s2 := sum_inv_ap_Icc_pred_le hpr.two_le hN r2
  linarith only [s1, s2, show (6 / (p : ℝ)) * (1 + Real.log N) + (6 / (p : ℝ)) * (1 + Real.log N) = (12 / (p : ℝ)) * (1 + Real.log N) by ring]

/-! ### 4. Single distinct-`(p, h)` tuple bound via the two randomized sieves -/

/-- Exact arithmetic-progression + two-sieve upper bound for a fixed distinct
32-tuple of primes `p` in `P12`, distinct `h` with `p i - 1 ≤ h i ≤ p i * N < R0`,
and partition `S_D : Finset (Fin 32)` (with `p i ∣ D_{h i}` for `i ∈ S_D` and
`p i ∣ L_{h i}` for `i ∉ S_D`). -/
private lemma sec6_distinct_tuple_bound
    {A B W : ℕ} {e : ℤ} {R0 z T S : ℝ} {E_set P12 : Finset ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hcopAB : Nat.Coprime A B) (he : e = 1 ∨ e = -1)
    (hR0 : 2000 ≤ R0) (hR0z : R0 ≤ z) (hT1 : 1 ≤ T) (hS0 : 0 ≤ S) (h2T : 2 * T ≤ R0)
    (hE_pr : ∀ q ∈ E_set, Nat.Prime q ∧ (q : ℝ) ≤ z)
    (hE_card : (E_set.card : ℝ) ≤ 2 * T)
    (hAB_free : ∀ q ∈ Nat.primesLE (Nat.floor z), q ∣ A * B → q ∈ E_set)
    (hP12_pr : ∀ q ∈ P12, Nat.Prime q ∧ (q : ℝ) < R0 ∧ q ∉ E_set)
    (hS_mert : S ≤ Real.log (Real.log z / Real.log R0))
    (hW_ge : 2 ≤ W)
    (hW_range : (B : ℝ) * z ^ B6 ≤ (W : ℝ))
    (hB_range : z ^ B6 ≤ (B : ℝ))
    (p h : Fin 32 → ℕ)
    (hp_mem : ∀ i, p i ∈ P12) (hp_inj : Function.Injective p)
    (hh_inj : Function.Injective h) (hh_lt : ∀ i, (h i : ℝ) < R0)
    (S_D : Finset (Fin 32)) :
    let L_set := primesIoc R0 z \ E_set
    (∑ x ∈ (Ico W (W + W)).filter (fun x => isZFree z x ∧ Nat.Coprime x B ∧
        ∀ i : Fin 32,
          (if i ∈ S_D then p i ∣ Dof (cOf A B x e) B (h i)
           else p i ∣ Lof A B x (cOf A B x e) (h i) e)),
      ((1 / 2 : ℝ)) ^ ((L_set.filter (fun l =>
        ∃ i : Fin 32, l ∣ Dof (cOf A B x e) B (h i) * Lof A B x (cOf A B x e) (h i) e)).card)) ≤
      (Cs33 * Cs32 * (3 * Real.exp 1 * cMert3 * 37) *
        Real.exp (32 * (cMert2 + 1))) *
        ((W : ℝ) / Real.log z) * (1 + T) *
        (∏ i : Fin 32, (p i : ℝ)⁻¹) *
        Real.exp (-(99 / 100 : ℝ) * 32 * S) := by
  intro L_set
  have hz_ge2 : (2 : ℝ) ≤ z := by linarith
  have hzf2 : 2 ≤ Nat.floor z := Nat.le_floor (by norm_cast)
  have hzf_le : (Nat.floor z : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hR0_pos : 0 < R0 := by linarith
  have hp_not_AB : ∀ i, ¬ p i ∣ A * B := fun i hd => by
    have ⟨hpr, hlt, hne⟩ := hP12_pr (p i) (hp_mem i)
    exact hne (hAB_free (p i) (Nat.mem_primesLE.mpr ⟨Nat.le_floor (by linarith), hpr⟩) hd)
  have hp_not_A : ∀ i, ¬ p i ∣ A := fun i hd => hp_not_AB i (dvd_mul_of_dvd_left hd B)
  have hp_not_B : ∀ i, ¬ p i ∣ B := fun i hd => hp_not_AB i (dvd_mul_of_dvd_right hd A)
  -- Prime sum over L_set
  have hL_sub : L_set ⊆ Nat.primesLE (Nat.floor z) := by
    intro l hl; rcases mem_primesIoc.mp (mem_sdiff.mp hl).1 with ⟨hpr, _, hlz⟩
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hlz, hpr⟩
  have hL_not_AB : ∀ l ∈ L_set, ¬ l ∣ A * B := fun l hl hd =>
    (mem_sdiff.mp hl).2 (hAB_free l (hL_sub hl) hd)
  have hL_sum : S - (cMert2 + 1) ≤ ∑ l ∈ L_set, (l : ℝ)⁻¹ := by
    have h1 := (sum_inv_primes_Ioc_bounds (by linarith : (2 : ℝ) ≤ R0) hR0z).1
    have hcov : primesIoc R0 z ⊆ L_set ∪ (primesIoc R0 z ∩ E_set) := by
      intro l hl; simp only [L_set, mem_union, mem_sdiff, mem_inter]; tauto
    have h2 : ∑ l ∈ primesIoc R0 z, (l : ℝ)⁻¹ ≤
        ∑ l ∈ L_set, (l : ℝ)⁻¹ + ∑ l ∈ primesIoc R0 z ∩ E_set, (l : ℝ)⁻¹ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity).trans
        (sum_union_le_of_nonneg fun _ _ => by positivity)
    have h3 : ∑ l ∈ primesIoc R0 z ∩ E_set, (l : ℝ)⁻¹ ≤ 1 := by
      calc ∑ l ∈ primesIoc R0 z ∩ E_set, (l : ℝ)⁻¹
          ≤ ∑ _l ∈ primesIoc R0 z ∩ E_set, R0⁻¹ :=
            Finset.sum_le_sum fun l hl =>
              inv_anti₀ hR0_pos (mem_primesIoc.mp (mem_inter.mp hl).1).2.1.le
        _ = ((primesIoc R0 z ∩ E_set).card : ℝ) * R0⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (E_set.card : ℝ) * R0⁻¹ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card inter_subset_right) (by positivity)
        _ ≤ R0 * R0⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 1 := mul_inv_cancel₀ hR0_pos.ne'
    linarith
  -- Q_D and Q_L as sets of primes
  let S_L : Finset (Fin 32) := univ \ S_D
  let PD : Finset ℕ := S_D.image p
  let PL : Finset ℕ := S_L.image p
  let QD : ℕ := ∏ q ∈ PD, q
  let QL : ℕ := ∏ q ∈ PL, q
  have hPD_pr : ∀ q ∈ PD, Nat.Prime q := by
    rintro _ hq; rcases mem_image.mp hq with ⟨i, _, rfl⟩; exact (hP12_pr _ (hp_mem i)).1
  have hPL_pr : ∀ q ∈ PL, Nat.Prime q := by
    rintro _ hq; rcases mem_image.mp hq with ⟨i, _, rfl⟩; exact (hP12_pr _ (hp_mem i)).1
  have hQD_pos : 1 ≤ QD := prod_primes_pos PD hPD_pr
  have hQL_pos : 1 ≤ QL := prod_primes_pos PL hPL_pr
  have hQD_le : (QD : ℝ) ≤ z ^ 32 := by
    dsimp [QD]; push_cast
    calc ∏ q ∈ PD, (q : ℝ) ≤ ∏ _q ∈ PD, z := prod_le_prod_real (fun _ _ => by positivity)
            (fun q hq => by
              rcases mem_image.mp hq with ⟨i, _, rfl⟩
              linarith [(hP12_pr _ (hp_mem i)).2.1])
      _ = z ^ PD.card := by rw [Finset.prod_const]
      _ ≤ z ^ 32 := pow_le_pow_right₀ (by linarith) ((Finset.card_image_le).trans ((Finset.card_le_univ _).trans_eq (by simp)))
  have hQL_le : (QL : ℝ) ≤ z ^ 32 := by
    dsimp [QL]; push_cast
    calc ∏ q ∈ PL, (q : ℝ) ≤ ∏ _q ∈ PL, z := prod_le_prod_real (fun _ _ => by positivity)
            (fun q hq => by
              rcases mem_image.mp hq with ⟨i, _, rfl⟩
              linarith [(hP12_pr _ (hp_mem i)).2.1])
      _ = z ^ PL.card := by rw [Finset.prod_const]
      _ ≤ z ^ 32 := pow_le_pow_right₀ (by linarith) ((Finset.card_image_le).trans ((Finset.card_le_univ _).trans_eq (by simp)))
  have hQDQL : (QD : ℝ) * (QL : ℝ) = ∏ i : Fin 32, (p i : ℝ) := by
    have hdisj : Disjoint PD PL := Finset.disjoint_left.mpr fun q h1 h2 => by
      rcases mem_image.mp h1 with ⟨i, hi, rfl⟩; rcases mem_image.mp h2 with ⟨j, hj, hij⟩
      exact (mem_sdiff.mp hj).2 (hp_inj hij.symm ▸ hi)
    have hun : PD ∪ PL = univ.image p := by
      rw [← Finset.image_union, show S_D ∪ S_L = univ by ext i; simp [S_L]]
    dsimp [QD, QL]; rw [← Nat.cast_mul, ← Finset.prod_union hdisj, hun,
      Finset.prod_image (fun i _ j _ h => hp_inj h)]; push_cast; rfl
  have hcop_B_QL : Nat.Coprime B QL :=
    (coprime_prod_primes_iff hPL_pr).mpr fun q hq => by
      rcases mem_image.mp hq with ⟨i, _, rfl⟩; exact hp_not_B i
  -- Solve c ≡ -B * h i [ZMOD p i] for i ∈ S_D
  obtain ⟨rD, hrD⟩ := exists_int_modEq_primes PD hPD_pr (fun q =>
    if hq : ∃ i, p i = q then -(B : ℤ) * (h (Classical.choose hq) : ℤ) else 0)
  have hrD_i : ∀ i ∈ S_D, rD ≡ -(B : ℤ) * (h i : ℤ) [ZMOD (p i : ℤ)] := fun i hi => by
    have h1 := hrD (p i) (mem_image_of_mem p hi)
    have hex : ∃ j, p j = p i := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte] at h1
    rwa [hp_inj (Classical.choose_spec hex)] at h1
  -- Partition x by c = cOf A B x e ∈ Icc 1 B
  let Xgood := (Ico W (W + W)).filter (fun x => isZFree z x ∧ Nat.Coprime x B ∧
    ∀ i : Fin 32,
      (if i ∈ S_D then p i ∣ Dof (cOf A B x e) B (h i)
       else p i ∣ Lof A B x (cOf A B x e) (h i) e))
  let Cgood := (Icc 1 B).filter (fun c : ℕ => (c : ℤ) ≡ rD [ZMOD (QD : ℤ)])
  let XofC : ℕ → Finset ℕ := fun c => Xgood.filter (fun x => cOf A B x e = c)
  have hpart : Xgood ⊆ Cgood.biUnion XofC := by
    intro x hx; rcases mem_filter.mp hx with ⟨_, _, hcopx, hdiv⟩
    obtain ⟨hc1, hcB, _⟩ := cOf_spec hB (hcopAB.mul_left hcopx) e
    refine mem_biUnion.mpr ⟨cOf A B x e, mem_filter.mpr ⟨mem_Icc.mpr ⟨hc1, hcB⟩, ?_⟩,
      mem_filter.mpr ⟨hx, rfl⟩⟩
    rw [int_modEq_prod_primes hPD_pr]; intro q hq
    rcases mem_image.mp hq with ⟨i, hi, rfl⟩
    have hd := hdiv i; simp only [hi, ↓reduceIte] at hd
    have h1 : (cOf A B x e : ℤ) ≡ -(B : ℤ) * (h i : ℤ) [ZMOD (p i : ℤ)] := by
      have := Int.natCast_dvd_natCast.mpr hd
      dsimp [Dof] at this; push_cast at this; rw [Int.modEq_iff_dvd]
      convert dvd_neg.mpr this using 1; ring
    exact h1.trans (hrD_i i hi).symm
  -- Inner x-sieve bound for each fixed c ∈ Cgood
  have hx_sieve : ∀ c ∈ Cgood,
      let Dset := L_set.filter (fun l => ∃ i : Fin 32, l ∣ Dof c B (h i))
      ∑ x ∈ XofC c,
          ((1 / 2 : ℝ)) ^ ((L_set.filter (fun l =>
            ∃ i : Fin 32, l ∣ Dof c B (h i) * Lof A B x c (h i) e)).card) ≤
        (Cs33 * (3 * Real.exp 1 * cMert3 * 37) * Real.exp (16 * (cMert2 + 1))) *
          ((W : ℝ) / ((B : ℝ) * (QL : ℝ) * Real.log z)) * (1 + T) *
          Real.exp (-16 * S) * ((51 / 100 : ℝ)) ^ Dset.card := by
    intro c hcC Dset
    by_cases hne : (XofC c).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      rcases mem_filter.mp hx0 with ⟨hx0g, hx0c⟩
      rcases mem_filter.mp hx0g with ⟨hx0I, hx0z, hx0B, hx0div⟩
      have hx0_ge2 : 2 ≤ x0 := le_trans hW_ge (mem_Ico.mp hx0I).1
      -- Fix x mod B via A * c * x ≡ e [ZMOD B]
      have hcopcB : Nat.Coprime c B := coprime_c_of_eq hB hcopAB hx0B he hx0c.symm
      obtain ⟨uAc, _, huAc⟩ := exists_mod_inv hB (hcopAB.mul_left hcopcB)
      let rB : ℤ := e * (uAc : ℤ)
      -- For each i ∈ S_L, p i ∤ Dof c B (h i) (using x0!)
      have hp_not_D : ∀ i ∈ S_L, ¬ p i ∣ Dof c B (h i) := by
        intro i hi hpd
        have h1 := hx0div i
        have hiD : i ∉ S_D := (mem_sdiff.mp hi).2
        simp only [hiD, ↓reduceIte, hx0c] at h1
        have hBL := B_mul_Lof_eq hB hA hx0_ge2 (hcopAB.mul_left hx0B) he (h := h i)
        rw [hx0c] at hBL
        have hd1 : (p i : ℤ) ∣ (B : ℤ) * (Lof A B x0 c (h i) e : ℤ) :=
          dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h1) _
        have hd2 : (p i : ℤ) ∣ (A : ℤ) * (x0 : ℤ) * (Dof c B (h i) : ℤ) :=
          dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpd) _
        rw [hBL] at hd1
        exact not_dvd_pm_one he (hP12_pr _ (hp_mem i)).1.two_le (by convert dvd_sub hd2 hd1 using 1; ring)
      -- Solve x ≡ e * (A * D_{h i})^{-1} [ZMOD p i] for i ∈ S_L
      obtain ⟨rL, hrL⟩ := exists_int_modEq_primes PL hPL_pr (fun q =>
        if hq : ∃ i ∈ S_L, p i = q then
          let i := Classical.choose hq
          let hi := Classical.choose_spec hq
          let hpr := (hP12_pr _ (hp_mem i)).1
          let hcopAD : Nat.Coprime (A * Dof c B (h i)) (p i) :=
            (hpr.coprime_iff_not_dvd.mpr (hp_not_A i)).symm.mul_left
              (hpr.coprime_iff_not_dvd.mpr (hp_not_D i hi.1)).symm
          e * ((Classical.choose (exists_mod_inv hpr.one_le hcopAD) : ℕ) : ℤ)
        else 0)
      have hrL_x : ∀ x ∈ XofC c, (x : ℤ) ≡ rL [ZMOD (QL : ℤ)] := by
        intro x hx; rcases mem_filter.mp hx with ⟨hxg, hxc⟩
        rcases mem_filter.mp hxg with ⟨hxI, _, hxB, hxdiv⟩
        rw [int_modEq_prod_primes hPL_pr]; intro q hq
        rcases mem_image.mp hq with ⟨i, hi, rfl⟩
        have h1 := hrL (p i) (mem_image_of_mem p hi)
        have hex : ∃ j ∈ S_L, p j = p i := ⟨i, hi, rfl⟩
        simp only [hex, ↓reduceDIte] at h1
        have hj : Classical.choose hex = i := hp_inj (Classical.choose_spec hex).2
        have hpr := (hP12_pr _ (hp_mem i)).1
        have hcopAD : Nat.Coprime (A * Dof c B (h i)) (p i) :=
          (hpr.coprime_iff_not_dvd.mpr (hp_not_A i)).symm.mul_left
            (hpr.coprime_iff_not_dvd.mpr (hp_not_D i hi)).symm
        let uAD : ℕ := Classical.choose (exists_mod_inv (hP12_pr _ (hp_mem (Classical.choose hex))).1.one_le
          (((hP12_pr _ (hp_mem (Classical.choose hex))).1.coprime_iff_not_dvd.mpr (hp_not_A (Classical.choose hex))).symm.mul_left
            ((hP12_pr _ (hp_mem (Classical.choose hex))).1.coprime_iff_not_dvd.mpr (hp_not_D (Classical.choose hex) (Classical.choose_spec hex).1)).symm))
        have huAD_j := (Classical.choose_spec (exists_mod_inv (hP12_pr _ (hp_mem (Classical.choose hex))).1.one_le
          (((hP12_pr _ (hp_mem (Classical.choose hex))).1.coprime_iff_not_dvd.mpr (hp_not_A (Classical.choose hex))).symm.mul_left
            ((hP12_pr _ (hp_mem (Classical.choose hex))).1.coprime_iff_not_dvd.mpr (hp_not_D (Classical.choose hex) (Classical.choose_spec hex).1)).symm))).2
        have huAD : ((A * Dof c B (h i) : ℕ) : ℤ) * (uAD : ℤ) ≡ 1 [ZMOD (p i : ℤ)] :=
          (show ∀ a₁ a₂ m₁ m₂ (v : ℤ), a₁ = a₂ → m₁ = m₂ → a₁ * v ≡ 1 [ZMOD m₁] → a₂ * v ≡ 1 [ZMOD m₂] from
            fun _ _ _ _ _ ha hm he => ha ▸ hm ▸ he) _ _ _ _ _ (by rw [hj]) (by rw [hj]) huAD_j
        have hd := hxdiv i; simp only [(mem_sdiff.mp hi).2, ↓reduceIte, hxc] at hd
        have hBL := B_mul_Lof_eq hB hA (le_trans hW_ge (mem_Ico.mp hxI).1) (hcopAB.mul_left hxB) he (h := h i)
        rw [hxc] at hBL
        have hm : ((A * Dof c B (h i) : ℕ) : ℤ) * (x : ℤ) ≡ e [ZMOD (p i : ℤ)] := by
          have := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd) (B : ℤ)
          rw [hBL] at this; rw [Int.modEq_iff_dvd]; push_cast
          convert dvd_neg.mpr this using 1; ring
        have hm2 : (x : ℤ) ≡ e * (uAD : ℤ) [ZMOD (p i : ℤ)] :=
          int_modEq_cancel_left_of_coprime (Nat.isCoprime_iff_coprime.mpr hcopAD)
            (hm.trans (by
              calc e = e * 1 := (mul_one e).symm
                _ ≡ e * (((A * Dof c B (h i) : ℕ) : ℤ) * (uAD : ℤ)) [ZMOD (p i : ℤ)] :=
                    huAD.symm.mul_left e
                _ = ((A * Dof c B (h i) : ℕ) : ℤ) * (e * (uAD : ℤ)) := by ring))
        exact hm2.trans h1.symm
      obtain ⟨r₀, hr₀B, hr₀L⟩ := exists_int_modEq_pair hcop_B_QL rB rL
      let step := B * QL
      have hstep_pos : 1 ≤ step := Nat.mul_pos hB hQL_pos
      let F₀ : ℕ → Finset ℤ := fun l => if l ∣ step then ∅ else {0}
      let L' : Finset ℕ := L_set \ Dset
      let resOf : ℕ → Fin 32 → ℤ := fun l i =>
        if hl : l ∈ L' then
          let hpr := (mem_primesIoc.mp (mem_sdiff.mp (mem_sdiff.mp hl).1).1).1
          let hcopAD : Nat.Coprime (A * Dof c B (h i)) l :=
            (hpr.coprime_iff_not_dvd.mpr fun hd =>
              hL_not_AB l (mem_sdiff.mp hl).1 (dvd_mul_of_dvd_left hd B)).symm.mul_left
            (hpr.coprime_iff_not_dvd.mpr fun hd =>
              (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨(mem_sdiff.mp hl).1, ⟨i, hd⟩⟩)).symm
          e * ((Classical.choose (exists_mod_inv hpr.one_le hcopAD) : ℕ) : ℤ)
        else 0
      let F₁ : ℕ → Finset ℤ := fun l => if l ∈ L' then univ.image (resOf l) else ∅
      have hres_spec : ∀ l (hl : l ∈ L') (i : Fin 32),
          ((A * Dof c B (h i) : ℕ) : ℤ) * resOf l i ≡ e [ZMOD (l : ℤ)] := by
        intro l hl i
        dsimp only [resOf]; simp only [hl, ↓reduceDIte]
        set hpr := (mem_primesIoc.mp (mem_sdiff.mp (mem_sdiff.mp hl).1).1).1
        set hcopAD : Nat.Coprime (A * Dof c B (h i)) l :=
          (hpr.coprime_iff_not_dvd.mpr fun hd =>
            hL_not_AB l (mem_sdiff.mp hl).1 (dvd_mul_of_dvd_left hd B)).symm.mul_left
          (hpr.coprime_iff_not_dvd.mpr fun hd =>
            (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨(mem_sdiff.mp hl).1, ⟨i, hd⟩⟩)).symm
        set u := Classical.choose (exists_mod_inv hpr.one_le hcopAD)
        have hu : ((A * Dof c B (h i) : ℕ) : ℤ) * (u : ℤ) ≡ 1 [ZMOD (l : ℤ)] :=
          (Classical.choose_spec (exists_mod_inv hpr.one_le hcopAD)).2
        calc ((A * Dof c B (h i) : ℕ) : ℤ) * (e * (u : ℤ))
            = e * (((A * Dof c B (h i) : ℕ) : ℤ) * (u : ℤ)) := by ring
          _ ≡ e * 1 [ZMOD (l : ℤ)] := hu.mul_left e
          _ = e := mul_one e
      have hres_ne : ∀ l ∈ L', ∀ i j : Fin 32, i ≠ j → ¬ resOf l i ≡ resOf l j [ZMOD (l : ℤ)] := by
        intro l hl i j hij hm
        have ⟨hpr, hlR0, _⟩ := mem_primesIoc.mp (mem_sdiff.mp (mem_sdiff.mp hl).1).1
        have hA_cop : IsCoprime (A : ℤ) (l : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr (hpr.coprime_iff_not_dvd.mpr fun hd =>
            hL_not_AB l (mem_sdiff.mp hl).1 (dvd_mul_of_dvd_left hd B)).symm
        have hB_cop : IsCoprime (B : ℤ) (l : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr (hpr.coprime_iff_not_dvd.mpr fun hd =>
            hL_not_AB l (mem_sdiff.mp hl).1 (dvd_mul_of_dvd_right hd A)).symm
        have hD_eq : (Dof c B (h j) : ℤ) ≡ (Dof c B (h i) : ℤ) [ZMOD (l : ℤ)] := by
          refine int_modEq_cancel_left_of_coprime (isCoprime_of_pm_one he l) ?_
          have h1 := hres_spec l hl i; have h2 := hres_spec l hl j
          calc e * (Dof c B (h j) : ℤ)
              ≡ (((A * Dof c B (h i) : ℕ) : ℤ) * resOf l i) * (Dof c B (h j) : ℤ) [ZMOD (l : ℤ)] :=
                h1.symm.mul_right _
            _ = (((A * Dof c B (h j) : ℕ) : ℤ) * resOf l i) * (Dof c B (h i) : ℤ) := by push_cast; ring
            _ ≡ (((A * Dof c B (h j) : ℕ) : ℤ) * resOf l j) * (Dof c B (h i) : ℤ) [ZMOD (l : ℤ)] :=
                (hm.mul_left _).mul_right _
            _ ≡ e * (Dof c B (h i) : ℤ) [ZMOD (l : ℤ)] := h2.mul_right _
        have hBh : (B : ℤ) * (h j : ℤ) ≡ (B : ℤ) * (h i : ℤ) [ZMOD (l : ℤ)] := by
          dsimp [Dof] at hD_eq; push_cast at hD_eq
          rw [Int.modEq_iff_dvd] at hD_eq ⊢; convert hD_eq using 1; ring
        have hh : (h j : ℤ) ≡ (h i : ℤ) [ZMOD (l : ℤ)] := int_modEq_cancel_left_of_coprime hB_cop hBh
        have hli : h i < l := by exact_mod_cast (hh_lt i).trans hlR0
        have hlj : h j < l := by exact_mod_cast (hh_lt j).trans hlR0
        rw [Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
            Int.emod_eq_of_lt (by omega) (by omega)] at hh
        exact hij (hh_inj (by omega)).symm
      have hres_nz : ∀ l ∈ L', ∀ i : Fin 32, ¬ resOf l i ≡ 0 [ZMOD (l : ℤ)] := by
        intro l hl i hm
        have hpr := (mem_primesIoc.mp (mem_sdiff.mp (mem_sdiff.mp hl).1).1).1
        have h1 := ((hm.symm.mul_left ((A * Dof c B (h i) : ℕ) : ℤ)).trans (hres_spec l hl i))
        rw [mul_zero] at h1
        exact not_dvd_pm_one he hpr.two_le (Int.modEq_iff_dvd.mp h1 |> fun d => by simpa using d)
      have hL'_not_step : ∀ l ∈ L', ¬ l ∣ step := by
        intro l hl hd
        have ⟨hpr, hlR0, _⟩ := mem_primesIoc.mp (mem_sdiff.mp (mem_sdiff.mp hl).1).1
        rcases hpr.dvd_mul.mp hd with hB' | hQL'
        · exact hL_not_AB l (mem_sdiff.mp hl).1 (dvd_mul_of_dvd_right hB' A)
        · rcases mem_image.mp ((prime_dvd_prod_primes hPL_pr hpr).mp hQL') with ⟨i, _, rfl⟩
          linarith [(hP12_pr _ (hp_mem i)).2.1]
      have hF1_card : ∀ l ∈ L', (F₁ l).card = 32 := by
        intro l hl; dsimp only [F₁]; simp only [hl, ↓reduceIte]
        rw [Finset.card_image_of_injective _ (fun i j hij => by
          by_contra hne; exact hres_ne l hl i j hne (hij ▸ Int.ModEq.rfl))]
        simp
      have hs := Cs33_B0_33_spec.2.2 (Nat.floor z) W step (W : ℤ) r₀ F₀ F₁ L' (fun _ => (1 / 2 : ℝ))
        hzf2 hstep_pos
        (by
          have h1 : (step : ℝ) * (Nat.floor z : ℝ) ^ B0_33 ≤ (B : ℝ) * z ^ B6 := by
            dsimp [step]; rw [Nat.cast_mul]
            calc (B : ℝ) * (QL : ℝ) * (Nat.floor z : ℝ) ^ B0_33
                ≤ (B : ℝ) * z ^ 32 * z ^ B0_33 := by
                  gcongr
              _ = (B : ℝ) * z ^ (32 + B0_33) := by rw [mul_assoc, pow_add]
              _ ≤ (B : ℝ) * z ^ B6 := by
                  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) ?_) (by positivity)
                  unfold B6; omega
          exact h1.trans hW_range)
        (sdiff_subset.trans hL_sub)
        (fun _ _ => by norm_num)
        (fun l _ hls => ⟨by simp [F₀, hls], fun hl => absurd hls (hL'_not_step l hl)⟩)
        (fun l hl => by
          have hpr := (Nat.mem_primesLE.mp hl).2
          dsimp [F₀]; split_ifs
          · exact ⟨fun _ h => by simp at h, by simp, hpr.pos⟩
          · exact ⟨fun _ ha _ hb => by simp at ha hb; simp [ha, hb], by simp, hpr.one_lt⟩)
        (fun l hl => by
          have ⟨hpr, hlR0, _⟩ := mem_primesIoc.mp (mem_sdiff.mp (mem_sdiff.mp hl).1).1
          have hF0e : F₀ l = {0} := by simp [F₀, hL'_not_step l hl]
          have hdisj : Disjoint (F₀ l) (F₁ l) := by
            rw [hF0e, Finset.disjoint_singleton_left]; dsimp [F₁]; simp only [hl, ↓reduceIte, mem_image]
            rintro ⟨i, _, hi⟩; exact hres_nz l hl i (hi ▸ Int.ModEq.rfl)
          refine ⟨?_, hdisj, by rw [hF0e, card_singleton, hF1_card l hl],
            by rw [hF0e, card_singleton, hF1_card l hl]; exact_mod_cast (by linarith : (33 : ℝ) < l)⟩
          intro a ha b hb hne
          rw [hF0e, mem_union, mem_singleton] at ha hb
          dsimp [F₁] at ha hb; simp only [hl, ↓reduceIte, mem_image] at ha hb
          rcases ha with rfl | ⟨i, _, rfl⟩ <;> rcases hb with rfl | ⟨j, _, rfl⟩
          · rfl
          · exact absurd hne.symm (hres_nz l hl j)
          · exact absurd hne (hres_nz l hl i)
          · by_contra hneq; exact hres_ne l hl i j (fun hij => hneq (hij ▸ rfl)) hne)
      -- Relate LHS sum over XofC c to sieve sum
      let Sx := (Ico (W : ℤ) ((W : ℤ) + (W : ℤ))).filter (fun n => n ≡ r₀ [ZMOD (step : ℤ)] ∧
        ∀ l ∈ Nat.primesLE (Nat.floor z), ¬ hitsClass F₀ l n)
      have hmap_le : ∑ x ∈ XofC c,
          ((1 / 2 : ℝ)) ^ ((L_set.filter (fun l =>
            ∃ i : Fin 32, l ∣ Dof c B (h i) * Lof A B x c (h i) e)).card) ≤
          ((1 / 2 : ℝ)) ^ Dset.card * ∑ n ∈ Sx,
            ∏ l ∈ L'.filter (fun l => hitsClass F₁ l n), (1 - (1 / 2 : ℝ)) := by
        have himg : ∑ x ∈ XofC c,
            ((1 / 2 : ℝ)) ^ ((L_set.filter (fun l =>
              ∃ i : Fin 32, l ∣ Dof c B (h i) * Lof A B x c (h i) e)).card) =
            ∑ n ∈ (XofC c).image (fun x : ℕ => (x : ℤ)),
              ((1 / 2 : ℝ)) ^ ((L_set.filter (fun l =>
                ∃ i : Fin 32, l ∣ Dof c B (h i) * Lof A B n.toNat c (h i) e)).card) :=
          (Finset.sum_image (f := fun n : ℤ => ((1 / 2 : ℝ)) ^ ((L_set.filter (fun l =>
            ∃ i : Fin 32, l ∣ Dof c B (h i) * Lof A B n.toNat c (h i) e)).card))
            (fun _ _ _ _ h => Int.ofNat.inj h)).symm
        rw [Finset.mul_sum, himg]
        have hsub_img : (XofC c).image (fun x : ℕ => (x : ℤ)) ⊆ Sx := by
          intro n hn; rcases mem_image.mp hn with ⟨x, hx, rfl⟩
          rcases mem_filter.mp hx with ⟨hxg, hxc⟩
          rcases mem_filter.mp hxg with ⟨hxI, hxz, hxB, _⟩
          rcases mem_Ico.mp hxI with ⟨h1, h2⟩
          refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
          · have hmB : (x : ℤ) ≡ rB [ZMOD (B : ℤ)] := by
              obtain ⟨_, _, hmc⟩ := cOf_spec hB (hcopAB.mul_left hxB) e
              rw [hxc] at hmc
              refine int_modEq_cancel_left_of_coprime
                (Nat.isCoprime_iff_coprime.mpr (hcopAB.mul_left hcopcB)) ?_
              calc ((A * c : ℕ) : ℤ) * (x : ℤ) = ((A * x : ℕ) : ℤ) * (c : ℤ) := by push_cast; ring
                _ ≡ e [ZMOD (B : ℤ)] := hmc
                _ = e * 1 := (mul_one e).symm
                _ ≡ e * (((A * c : ℕ) : ℤ) * (uAc : ℤ)) [ZMOD (B : ℤ)] := huAc.symm.mul_left e
                _ = ((A * c : ℕ) : ℤ) * rB := by dsimp [rB]; ring
            exact int_modEq_mul_of_coprime hcop_B_QL (hmB.trans hr₀B.symm) ((hrL_x x hx).trans hr₀L.symm)
          · rintro l hl ⟨rv, hrv, hmr⟩
            dsimp [F₀] at hrv; split_ifs at hrv
            · simp at hrv
            · simp only [mem_singleton] at hrv; subst hrv
              exact hxz l hl (by exact_mod_cast Int.modEq_zero_iff_dvd.mp hmr)
        refine (Finset.sum_le_sum fun n hn => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_img
            (fun _ _ _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by norm_num)))
        rcases mem_image.mp hn with ⟨x, hx, rfl⟩
        rcases mem_filter.mp hx with ⟨hxg, hxc⟩
        rcases mem_filter.mp hxg with ⟨hxI, _, hxB, _⟩
        have hsplit : L_set.filter (fun l =>
            ∃ i : Fin 32, l ∣ Dof c B (h i) * Lof A B x c (h i) e) =
            Dset ∪ L'.filter (fun l => hitsClass F₁ l (x : ℤ)) := by
          ext l; simp only [Dset, L', mem_filter, mem_union, mem_sdiff]
          constructor
          · rintro ⟨hl, i, hdi⟩
            by_cases hD : ∃ j : Fin 32, l ∣ Dof c B (h j)
            · exact Or.inl ⟨hl, hD⟩
            · refine Or.inr ⟨⟨hl, fun h => hD h.2⟩, resOf l i, ?_, ?_⟩
              · have hlL' : l ∈ L' := mem_sdiff.mpr ⟨hl, fun h => hD (mem_filter.mp h).2⟩
                dsimp [F₁]; simp only [hlL', ↓reduceIte, mem_image]; exact ⟨i, mem_univ _, rfl⟩
              · have hpr := (mem_primesIoc.mp (mem_sdiff.mp hl).1).1
                have hLi : l ∣ Lof A B x c (h i) e := (hpr.dvd_mul.mp hdi).resolve_left (fun hd => hD ⟨i, hd⟩)
                have hBL := B_mul_Lof_eq hB hA (le_trans hW_ge (mem_Ico.mp hxI).1) (hcopAB.mul_left hxB) he (h := h i)
                rw [hxc] at hBL
                have hlL' : l ∈ L' := mem_sdiff.mpr ⟨hl, fun h => hD (mem_filter.mp h).2⟩
                have hcopAD : Nat.Coprime (A * Dof c B (h i)) l :=
                  (hpr.coprime_iff_not_dvd.mpr fun hd => hL_not_AB l hl (dvd_mul_of_dvd_left hd B)).symm.mul_left
                  (hpr.coprime_iff_not_dvd.mpr fun hd => hD ⟨i, hd⟩).symm
                refine int_modEq_cancel_left_of_coprime (Nat.isCoprime_iff_coprime.mpr hcopAD) ?_
                have hxm : ((A * Dof c B (h i) : ℕ) : ℤ) * (x : ℤ) ≡ e [ZMOD (l : ℤ)] := by
                  have := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hLi) (B : ℤ)
                  rw [hBL] at this; rw [Int.modEq_iff_dvd]; push_cast
                  convert dvd_neg.mpr this using 1; ring
                exact hxm.trans (hres_spec l hlL' i).symm
          · rintro (⟨hl, i, hdi⟩ | ⟨⟨hl, hnD⟩, rv, hrv, hmr⟩)
            · exact ⟨hl, i, dvd_mul_of_dvd_left hdi _⟩
            · have hlL' : l ∈ L' := mem_sdiff.mpr ⟨hl, fun h => hnD (mem_filter.mp h)⟩
              dsimp [F₁] at hrv; simp only [hlL', ↓reduceIte, mem_image] at hrv
              rcases hrv with ⟨i, _, rfl⟩
              have hpr := (mem_primesIoc.mp (mem_sdiff.mp hl).1).1
              have hBL := B_mul_Lof_eq hB hA (le_trans hW_ge (mem_Ico.mp hxI).1) (hcopAB.mul_left hxB) he (h := h i)
              rw [hxc] at hBL
              have hd : (l : ℤ) ∣ (B : ℤ) * (Lof A B x c (h i) e : ℤ) := by
                rw [hBL]
                have := (hmr.mul_left ((A * Dof c B (h i) : ℕ) : ℤ)).trans (hres_spec l hlL' i)
                have := Int.modEq_iff_dvd.mp this; push_cast at this
                convert dvd_neg.mpr this using 1; ring
              have hcopBl : IsCoprime (B : ℤ) (l : ℤ) :=
                Nat.isCoprime_iff_coprime.mpr (hpr.coprime_iff_not_dvd.mpr fun h =>
                  hL_not_AB l hl (dvd_mul_of_dvd_right h A)).symm
              exact ⟨hl, i, dvd_mul_of_dvd_right (by exact_mod_cast hcopBl.symm.dvd_of_dvd_mul_left hd) _⟩
        have hdisj_DL : Disjoint Dset (L'.filter (fun l => hitsClass F₁ l (x : ℤ))) :=
          Finset.disjoint_left.mpr fun l h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 h1
        rw [Int.toNat_natCast, hsplit, Finset.card_union_of_disjoint hdisj_DL, pow_add,
          Finset.prod_const, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      -- Bound the zero-restriction product
      have hzero_prod : ∏ l ∈ Nat.primesLE (Nat.floor z), (1 - ((F₀ l).card : ℝ) / (l : ℝ)) ≤
          (3 * Real.exp 1 * cMert3 * 37) * (1 + T) / Real.log z := by
        let skip := (Nat.primesLE (Nat.floor z)).filter (fun l => l ∣ step)
        have hskip_sub : skip ⊆ E_set ∪ PL := by
          intro l hl; rcases mem_filter.mp hl with ⟨hlz, hls⟩
          have hpr := (Nat.mem_primesLE.mp hlz).2
          rcases hpr.dvd_mul.mp hls with hBl | hQLl
          · exact mem_union_left _ (hAB_free l hlz (dvd_mul_of_dvd_right hBl A))
          · exact mem_union_right _ ((prime_dvd_prod_primes hPL_pr hpr).mp hQLl)
        have hskip_card : skip.card ≤ Nat.floor (2 * T) + 32 := by
          refine (Finset.card_le_card hskip_sub).trans ((Finset.card_union_le _ _).trans ?_)
          exact Nat.add_le_add (Nat.le_floor hE_card) ((Finset.card_image_le).trans ((Finset.card_le_univ _).trans (by simp)))
        have hinv_skip := prod_one_sub_inv_inv_le_of_card skip
          (fun l hl => (Nat.mem_primesLE.mp (mem_filter.mp hl).1).2) hskip_card
        have hlog_bd : 1 + Real.log (((Nat.floor (2 * T) + 32 + 2 : ℕ) : ℝ)) ≤ 37 * (1 + T) := by
          have hle : ((Nat.floor (2 * T) + 32 + 2 : ℕ) : ℝ) ≤ 36 * (1 + T) := by
            push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ 2 * T)]
          have := Real.log_le_sub_one_of_pos (show 0 < ((Nat.floor (2 * T) + 32 + 2 : ℕ) : ℝ) by positivity)
          linarith
        have hprod_eq : (∏ l ∈ Nat.primesLE (Nat.floor z), (1 - ((F₀ l).card : ℝ) / (l : ℝ))) =
            (eulerProd (Nat.floor z))⁻¹ * ∏ l ∈ skip, (1 - (l : ℝ)⁻¹)⁻¹ := by
          have hpe : (eulerProd (Nat.floor z))⁻¹ = ∏ l ∈ Nat.primesLE (Nat.floor z), (1 - (l : ℝ)⁻¹) := by
            unfold eulerProd; simp_rw [Finset.prod_inv_distrib, inv_inv]
          have hc1 : (∏ l ∈ skip, (1 - (l : ℝ)⁻¹)) * (∏ l ∈ skip, (1 - (l : ℝ)⁻¹)⁻¹) = 1 := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_eq_one fun l hl => mul_inv_cancel₀ ?_
            have hp2 : (2 : ℝ) ≤ l := by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hl).1).2.two_le
            linarith [show (l : ℝ)⁻¹ ≤ 1 / 2 by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith]
          have hc2 : ∏ l ∈ Nat.primesLE (Nat.floor z), (1 - ((F₀ l).card : ℝ) / (l : ℝ)) =
              ∏ l ∈ (Nat.primesLE (Nat.floor z)).filter (fun l => ¬ l ∣ step), (1 - (l : ℝ)⁻¹) := by
            rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesLE (Nat.floor z)) (fun l => l ∣ step)]
            have hz1 : ∏ l ∈ skip, (1 - ((F₀ l).card : ℝ) / (l : ℝ)) = 1 :=
              Finset.prod_eq_one fun l hl => by simp [F₀, (mem_filter.mp hl).2]
            rw [hz1, one_mul]
            refine Finset.prod_congr rfl fun l hl => by
              simp [F₀, (mem_filter.mp hl).2, one_div]
          rw [hc2, hpe, ← Finset.prod_filter_mul_prod_filter_not (Nat.primesLE (Nat.floor z)) (fun l => l ∣ step)]
          calc ∏ l ∈ (Nat.primesLE (Nat.floor z)).filter (fun l => ¬ l ∣ step), (1 - (l : ℝ)⁻¹)
              = 1 * ∏ l ∈ (Nat.primesLE (Nat.floor z)).filter (fun l => ¬ l ∣ step), (1 - (l : ℝ)⁻¹) := (one_mul _).symm
            _ = ((∏ l ∈ skip, (1 - (l : ℝ)⁻¹)) * ∏ l ∈ skip, (1 - (l : ℝ)⁻¹)⁻¹) *
                  ∏ l ∈ (Nat.primesLE (Nat.floor z)).filter (fun l => ¬ l ∣ step), (1 - (l : ℝ)⁻¹) := by rw [hc1]
            _ = _ := by dsimp only [skip]; ring
        rw [hprod_eq]
        have heul := (eulerProd_floor_bounds hz_ge2).1
        have heinv : (eulerProd (Nat.floor z))⁻¹ ≤ (Real.log z)⁻¹ := inv_anti₀ hlogz_pos heul
        calc (eulerProd (Nat.floor z))⁻¹ * ∏ l ∈ skip, (1 - (l : ℝ)⁻¹)⁻¹
            ≤ (Real.log z)⁻¹ * (3 * Real.exp 1 * cMert3 * 37 * (1 + T)) :=
              mul_le_mul heinv (hinv_skip.trans (by
                have hc : 0 ≤ 3 * Real.exp 1 * cMert3 := by have := cMert3_pos; positivity
                linarith [mul_le_mul_of_nonneg_left hlog_bd hc]))
                (Finset.prod_nonneg fun l hl => inv_nonneg.mpr (by
                  have hp2 : (2 : ℝ) ≤ l := by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hl).1).2.two_le
                  linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ l)]))
                (by positivity)
          _ = _ := by ring
      -- Bound the L' relative product times (1/2)^|Dset|
      have hrel_prod : ((1 / 2 : ℝ)) ^ Dset.card *
          ∏ l ∈ L', (1 - (1 / 2 : ℝ) * ((F₁ l).card : ℝ) / ((l : ℝ) - ((F₀ l).card : ℝ))) ≤
          Real.exp (16 * (cMert2 + 1)) * Real.exp (-16 * S) * ((51 / 100 : ℝ)) ^ Dset.card := by
        have h1 : ∏ l ∈ L', (1 - (1 / 2 : ℝ) * ((F₁ l).card : ℝ) / ((l : ℝ) - ((F₀ l).card : ℝ))) ≤
            ∏ l ∈ L', Real.exp (-16 * (l : ℝ)⁻¹) := by
          refine prod_le_prod_real (fun l hl => ?_) (fun l hl => ?_)
          · have hlR0 := (mem_primesIoc.mp (mem_sdiff.mp (mem_sdiff.mp hl).1).1).2.1
            rw [hF1_card l hl, show F₀ l = {0} by simp [F₀, hL'_not_step l hl], card_singleton]
            push_cast; rw [sub_nonneg, div_le_one (by linarith)]; linarith
          · have hlR0 := (mem_primesIoc.mp (mem_sdiff.mp (mem_sdiff.mp hl).1).1).2.1
            rw [hF1_card l hl, show F₀ l = {0} by simp [F₀, hL'_not_step l hl], card_singleton]
            push_cast
            rw [show (-16 : ℝ) * (l : ℝ)⁻¹ = -(16 * (l : ℝ)⁻¹) by ring]
            refine le_trans ?_ (one_sub_le_exp_neg (16 * (l : ℝ)⁻¹))
            have : (16 : ℝ) / (l : ℝ) ≤ 16 / ((l : ℝ) - 1) :=
              div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
            linarith [show (1 / 2 : ℝ) * 32 / ((l : ℝ) - 1) = 16 / ((l : ℝ) - 1) by ring,
              show 16 * (l : ℝ)⁻¹ = 16 / (l : ℝ) by ring]
        have h2 : ((1 / 2 : ℝ)) ^ Dset.card ≤
            ((51 / 100 : ℝ)) ^ Dset.card * ∏ l ∈ Dset, Real.exp (-16 * (l : ℝ)⁻¹) := by
          rw [← Finset.prod_const (1 / 2 : ℝ), ← Finset.prod_const (51 / 100 : ℝ),
            ← Finset.prod_mul_distrib]
          refine prod_le_prod_real (fun _ _ => by norm_num) fun l hl => ?_
          have hlR0 := (mem_primesIoc.mp (mem_sdiff.mp (mem_filter.mp hl).1).1).2.1
          have hexp : Real.exp (16 * (l : ℝ)⁻¹) ≤ 51 / 50 := by
            have ht0 : 0 ≤ 16 * (l : ℝ)⁻¹ := by positivity
            have ht1 : 16 * (l : ℝ)⁻¹ ≤ 1 / 100 := by
              rw [show 16 * (l : ℝ)⁻¹ = 16 / (l : ℝ) by ring, div_le_iff₀ (by linarith)]; linarith
            linarith [exp_sub_one_le_two_mul ht0 (by linarith)]
          rw [show (-16 : ℝ) * (l : ℝ)⁻¹ = -(16 * (l : ℝ)⁻¹) by ring, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; linarith
        have h3 : (∏ l ∈ Dset, Real.exp (-16 * (l : ℝ)⁻¹)) * (∏ l ∈ L', Real.exp (-16 * (l : ℝ)⁻¹)) =
            Real.exp (-16 * ∑ l ∈ L_set, (l : ℝ)⁻¹) := by
          rw [← Finset.prod_union disjoint_sdiff_self_right,
            show Dset ∪ L' = L_set by exact Finset.union_sdiff_of_subset (filter_subset _ _),
            ← Real.exp_sum, ← Finset.mul_sum]
        calc _ ≤ (((51 / 100 : ℝ)) ^ Dset.card * ∏ l ∈ Dset, Real.exp (-16 * (l : ℝ)⁻¹)) *
                ∏ l ∈ L', Real.exp (-16 * (l : ℝ)⁻¹) :=
              mul_le_mul h2 h1 (Finset.prod_nonneg fun l hl => by
                have hlR0 := (mem_primesIoc.mp (mem_sdiff.mp (mem_sdiff.mp hl).1).1).2.1
                rw [hF1_card l hl, show F₀ l = {0} by simp [F₀, hL'_not_step l hl], card_singleton]
                push_cast; rw [sub_nonneg, div_le_one (by linarith)]; linarith) (by positivity)
          _ = Real.exp (-16 * ∑ l ∈ L_set, (l : ℝ)⁻¹) * ((51 / 100 : ℝ)) ^ Dset.card := by
              rw [mul_assoc, h3, mul_comm]
          _ ≤ Real.exp (16 * (cMert2 + 1) + (-16 * S)) * ((51 / 100 : ℝ)) ^ Dset.card :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
          _ = _ := by rw [Real.exp_add]
      -- Combine hs, hzero_prod, hrel_prod
      have hcomb := (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ((1 / 2 : ℝ)) ^ Dset.card))
      refine hmap_le.trans (hcomb.trans ?_)
      have hzp_nn : 0 ≤ ∏ l ∈ Nat.primesLE (Nat.floor z), (1 - ((F₀ l).card : ℝ) / (l : ℝ)) :=
        Finset.prod_nonneg fun l hl => by
          have hp2 : (2 : ℝ) ≤ l := by exact_mod_cast (Nat.mem_primesLE.mp hl).2.two_le
          dsimp [F₀]; split_ifs
          · simp
          · simp only [card_singleton, Nat.cast_one, one_div]
            linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ l)]
      have hCs33 := Cs33_B0_33_spec.1.le
      calc ((1 / 2 : ℝ)) ^ Dset.card * (Cs33 * ((W : ℝ) / (step : ℝ)) *
              (∏ l ∈ Nat.primesLE (Nat.floor z), (1 - ((F₀ l).card : ℝ) / (l : ℝ))) *
              (∏ l ∈ L', (1 - (1 / 2 : ℝ) * ((F₁ l).card : ℝ) / ((l : ℝ) - ((F₀ l).card : ℝ)))))
          = (Cs33 * ((W : ℝ) / (step : ℝ))) *
              (∏ l ∈ Nat.primesLE (Nat.floor z), (1 - ((F₀ l).card : ℝ) / (l : ℝ))) *
              (((1 / 2 : ℝ)) ^ Dset.card *
                ∏ l ∈ L', (1 - (1 / 2 : ℝ) * ((F₁ l).card : ℝ) / ((l : ℝ) - ((F₀ l).card : ℝ)))) := by ring
        _ ≤ (Cs33 * ((W : ℝ) / (step : ℝ))) *
              ((3 * Real.exp 1 * cMert3 * 37) * (1 + T) / Real.log z) *
              (Real.exp (16 * (cMert2 + 1)) * Real.exp (-16 * S) * ((51 / 100 : ℝ)) ^ Dset.card) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hzero_prod (by positivity)) hrel_prod
              (mul_nonneg (by positivity) (Finset.prod_nonneg fun l hl => by
                have hlR0 := (mem_primesIoc.mp (mem_sdiff.mp (mem_sdiff.mp hl).1).1).2.1
                rw [hF1_card l hl, show F₀ l = {0} by simp [F₀, hL'_not_step l hl], card_singleton]
                push_cast; rw [sub_nonneg, div_le_one (by linarith)]; linarith))
              (by have := cMert3_pos; positivity)
        _ = _ := by dsimp [step]; rw [Nat.cast_mul]; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      have := Cs33_B0_33_spec.1; have := cMert3_pos; positivity
  -- Outer c-sieve bound for ∑_{c ∈ Cgood} (51/100)^|Dset(c)|
  have hc_sieve : ∑ c ∈ Cgood,
      ((51 / 100 : ℝ)) ^ ((L_set.filter (fun l => ∃ i : Fin 32, l ∣ Dof c B (h i))).card) ≤
      Cs32 * ((B : ℝ) / (QD : ℝ)) * Real.exp (32 * (49 / 100 : ℝ) * (cMert2 + 1)) *
        Real.exp (-(49 / 100 : ℝ) * 32 * S) := by
    let F1c : ℕ → Finset ℤ := fun l => if l ∈ L_set then univ.image (fun i => -(B : ℤ) * (h i : ℤ)) else ∅
    have hF1c_dist : ∀ l ∈ L_set, ∀ i j : Fin 32, i ≠ j →
        ¬ -(B : ℤ) * (h i : ℤ) ≡ -(B : ℤ) * (h j : ℤ) [ZMOD (l : ℤ)] := by
      intro l hl i j hij hm
      have ⟨hpr, hlR0, _⟩ := mem_primesIoc.mp (mem_sdiff.mp hl).1
      have hB_cop : IsCoprime (B : ℤ) (l : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (hpr.coprime_iff_not_dvd.mpr fun hd =>
          hL_not_AB l hl (dvd_mul_of_dvd_right hd A)).symm
      have hh : (h i : ℤ) ≡ (h j : ℤ) [ZMOD (l : ℤ)] := by
        refine int_modEq_cancel_left_of_coprime hB_cop ?_
        rw [Int.modEq_iff_dvd] at hm ⊢; convert dvd_neg.mpr hm using 1; ring
      have hli : h i < l := by exact_mod_cast (hh_lt i).trans hlR0
      have hlj : h j < l := by exact_mod_cast (hh_lt j).trans hlR0
      rw [Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
          Int.emod_eq_of_lt (by omega) (by omega)] at hh
      exact hij (hh_inj (by omega))
    have hF1c_card : ∀ l ∈ L_set, (F1c l).card = 32 := by
      intro l hl; dsimp [F1c]; simp only [hl, ↓reduceIte]
      rw [Finset.card_image_of_injective _ (fun i j hij => by
        by_contra hne; exact hF1c_dist l hl i j hne (hij ▸ Int.ModEq.rfl))]
      simp
    have hL_not_QD : ∀ l ∈ L_set, ¬ l ∣ QD := by
      intro l hl hd
      have ⟨hpr, hlR0, _⟩ := mem_primesIoc.mp (mem_sdiff.mp hl).1
      rcases mem_image.mp ((prime_dvd_prod_primes hPD_pr hpr).mp hd) with ⟨i, _, rfl⟩
      linarith [(hP12_pr _ (hp_mem i)).2.1]
    have hs := Cs32_B0_32_spec.2.2 (Nat.floor z) B QD (1 : ℤ) rD (fun _ => ∅) F1c L_set
      (fun _ => (49 / 100 : ℝ)) hzf2 hQD_pos
      (by
        calc (QD : ℝ) * (Nat.floor z : ℝ) ^ B0_32
            ≤ z ^ 32 * z ^ B0_32 := by gcongr
          _ = z ^ (32 + B0_32) := (pow_add _ _ _).symm
          _ ≤ z ^ B6 := pow_le_pow_right₀ (by linarith) (by unfold B6; omega)
          _ ≤ (B : ℝ) := hB_range)
      hL_sub (fun _ _ => by norm_num)
      (fun l _ hld => ⟨rfl, fun hl => absurd hld (hL_not_QD l hl)⟩)
      (fun l hl => ⟨fun _ h => by simp at h, by simp, (Nat.mem_primesLE.mp hl).2.pos⟩)
      (fun l hl => by
        have ⟨_, hlR0, _⟩ := mem_primesIoc.mp (mem_sdiff.mp hl).1
        refine ⟨?_, disjoint_empty_left _, by simp [hF1c_card l hl],
          by simp [hF1c_card l hl]; exact_mod_cast (by linarith : (32 : ℝ) < l)⟩
        intro a ha b hb hne
        simp only [empty_union, F1c, hl, ↓reduceIte, mem_image] at ha hb
        rcases ha with ⟨i, _, rfl⟩; rcases hb with ⟨j, _, rfl⟩
        by_contra hneq; exact hF1c_dist l hl i j (fun hij => hneq (hij ▸ rfl)) hne)
    have hmap : ∑ c ∈ Cgood,
        ((51 / 100 : ℝ)) ^ ((L_set.filter (fun l => ∃ i : Fin 32, l ∣ Dof c B (h i))).card) ≤
        ∑ n ∈ (Ico (1 : ℤ) (1 + (B : ℤ))).filter (fun n => n ≡ rD [ZMOD (QD : ℤ)] ∧
            ∀ p ∈ Nat.primesLE (Nat.floor z), ¬ hitsClass (fun _ => ∅) p n),
          ∏ l ∈ L_set.filter (fun l => hitsClass F1c l n), (1 - (49 / 100 : ℝ)) := by
      have himg : ∑ c ∈ Cgood,
          ((51 / 100 : ℝ)) ^ ((L_set.filter (fun l => ∃ i : Fin 32, l ∣ Dof c B (h i))).card) =
          ∑ n ∈ Cgood.image (fun c : ℕ => (c : ℤ)),
            ((51 / 100 : ℝ)) ^ ((L_set.filter (fun l =>
              ∃ i : Fin 32, l ∣ Dof n.toNat B (h i))).card) :=
        (Finset.sum_image (f := fun n : ℤ => ((51 / 100 : ℝ)) ^ ((L_set.filter (fun l =>
          ∃ i : Fin 32, l ∣ Dof n.toNat B (h i))).card))
          (fun _ _ _ _ h => Int.ofNat.inj h)).symm
      rw [himg]
      have hsub : Cgood.image (fun c : ℕ => (c : ℤ)) ⊆ (Ico (1 : ℤ) (1 + (B : ℤ))).filter (fun n => n ≡ rD [ZMOD (QD : ℤ)] ∧ ∀ p ∈ Nat.primesLE (Nat.floor z), ¬ hitsClass (fun _ => ∅) p n) := by
        intro n hn; rcases mem_image.mp hn with ⟨c, hc, rfl⟩
        rcases mem_filter.mp hc with ⟨hcI, hcm⟩; rcases mem_Icc.mp hcI with ⟨h1, h2⟩
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hcm,
          fun _ _ ⟨_, hr, _⟩ => by simp at hr⟩
      refine (Finset.sum_le_sum fun n hn => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by norm_num)
      rcases mem_image.mp hn with ⟨c, _, rfl⟩
      rw [Int.toNat_natCast, Finset.prod_const, show (1 : ℝ) - 49 / 100 = 51 / 100 by norm_num]
      refine le_of_eq (congrArg _ (congrArg Finset.card (Finset.ext fun l => ?_)))
      simp only [mem_filter]; refine and_congr_right fun hl => ?_
      simp only [hitsClass, F1c, hl, ↓reduceIte, mem_image, mem_univ, true_and]
      refine (exists_congr fun i => ?_).trans
        ⟨fun ⟨i, hr⟩ => ⟨_, ⟨i, rfl⟩, hr⟩, fun ⟨_, ⟨i, rfl⟩, hr⟩ => ⟨i, hr⟩⟩
      dsimp [Dof]; rw [Int.modEq_iff_dvd, ← Int.natCast_dvd_natCast]; push_cast
      exact ⟨fun hd => by convert dvd_neg.mpr hd using 1; ring,
             fun hd => by convert dvd_neg.mpr hd using 1; ring⟩
    refine hmap.trans (hs.trans ?_)
    have hz1 : ∏ l ∈ Nat.primesLE (Nat.floor z), (1 - (((∅ : Finset ℤ).card : ℝ) / (l : ℝ))) = 1 := by simp
    rw [hz1, mul_one]
    have hrel : ∏ l ∈ L_set, (1 - (49 / 100 : ℝ) * ((F1c l).card : ℝ) / ((l : ℝ) - 0)) ≤
        Real.exp (32 * (49 / 100 : ℝ) * (cMert2 + 1)) * Real.exp (-(49 / 100 : ℝ) * 32 * S) := by
      calc ∏ l ∈ L_set, (1 - (49 / 100 : ℝ) * ((F1c l).card : ℝ) / ((l : ℝ) - 0))
          ≤ ∏ l ∈ L_set, Real.exp (-(49 / 100 : ℝ) * 32 * (l : ℝ)⁻¹) :=
            prod_le_prod_real (fun l hl => by
              have hlR0 := (mem_primesIoc.mp (mem_sdiff.mp hl).1).2.1
              rw [hF1c_card l hl, sub_zero, sub_nonneg, div_le_one (by linarith)]; norm_num; linarith)
              (fun l hl => by
                rw [hF1c_card l hl, sub_zero]
                calc 1 - (49 / 100 : ℝ) * ((32 : ℕ) : ℝ) / (l : ℝ)
                    = 1 - ((49 / 100 : ℝ) * 32 * (l : ℝ)⁻¹) := by push_cast; ring
                  _ ≤ Real.exp (-((49 / 100 : ℝ) * 32 * (l : ℝ)⁻¹)) := one_sub_le_exp_neg _
                  _ = Real.exp (-(49 / 100 : ℝ) * 32 * (l : ℝ)⁻¹) := by congr 1; ring)
        _ = Real.exp (-(49 / 100 : ℝ) * 32 * ∑ l ∈ L_set, (l : ℝ)⁻¹) := by
            rw [← Real.exp_sum, ← Finset.mul_sum]
        _ ≤ Real.exp (32 * (49 / 100 : ℝ) * (cMert2 + 1) + -(49 / 100 : ℝ) * 32 * S) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = _ := Real.exp_add _ _
    simp only [card_empty, Nat.cast_zero]
    rw [mul_assoc (Cs32 * ((B : ℝ) / (QD : ℝ)))]
    exact mul_le_mul_of_nonneg_left hrel (mul_nonneg Cs32_B0_32_spec.1.le (by positivity))
  -- Combine inner and outer sums
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQD_ne : (QD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQL_ne : (QL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp_c : Real.exp (16 * (cMert2 + 1)) * Real.exp (32 * (49 / 100 : ℝ) * (cMert2 + 1)) ≤
      Real.exp (32 * (cMert2 + 1)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [cMert2_pos])
  calc ∑ x ∈ Xgood, ((1 / 2 : ℝ)) ^ ((L_set.filter (fun l =>
          ∃ i : Fin 32, l ∣ Dof (cOf A B x e) B (h i) * Lof A B x (cOf A B x e) (h i) e)).card)
      ≤ ∑ c ∈ Cgood, ∑ x ∈ XofC c, ((1 / 2 : ℝ)) ^ ((L_set.filter (fun l =>
          ∃ i : Fin 32, l ∣ Dof (cOf A B x e) B (h i) * Lof A B x (cOf A B x e) (h i) e)).card) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hpart fun _ _ _ => by positivity).trans
          (sum_biUnion_le_of_nonneg fun _ => by positivity)
    _ = ∑ c ∈ Cgood, ∑ x ∈ XofC c, ((1 / 2 : ℝ)) ^ ((L_set.filter (fun l =>
          ∃ i : Fin 32, l ∣ Dof c B (h i) * Lof A B x c (h i) e)).card) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x hx => by
          rw [(mem_filter.mp hx).2]
    _ ≤ ∑ c ∈ Cgood, (Cs33 * (3 * Real.exp 1 * cMert3 * 37) * Real.exp (16 * (cMert2 + 1))) *
          ((W : ℝ) / ((B : ℝ) * (QL : ℝ) * Real.log z)) * (1 + T) *
          Real.exp (-16 * S) *
          ((51 / 100 : ℝ)) ^ ((L_set.filter (fun l => ∃ i : Fin 32, l ∣ Dof c B (h i))).card) :=
        Finset.sum_le_sum hx_sieve
    _ = (Cs33 * (3 * Real.exp 1 * cMert3 * 37) * Real.exp (16 * (cMert2 + 1))) *
          ((W : ℝ) / ((B : ℝ) * (QL : ℝ) * Real.log z)) * (1 + T) * Real.exp (-16 * S) *
          ∑ c ∈ Cgood, ((51 / 100 : ℝ)) ^ ((L_set.filter (fun l => ∃ i : Fin 32, l ∣ Dof c B (h i))).card) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (Cs33 * (3 * Real.exp 1 * cMert3 * 37) * Real.exp (16 * (cMert2 + 1))) *
          ((W : ℝ) / ((B : ℝ) * (QL : ℝ) * Real.log z)) * (1 + T) * Real.exp (-16 * S) *
          (Cs32 * ((B : ℝ) / (QD : ℝ)) * Real.exp (32 * (49 / 100 : ℝ) * (cMert2 + 1)) *
            Real.exp (-(49 / 100 : ℝ) * 32 * S)) :=
        mul_le_mul_of_nonneg_left hc_sieve (by have := Cs33_B0_33_spec.1; have := cMert3_pos; positivity)
    _ = (Cs33 * Cs32 * (3 * Real.exp 1 * cMert3 * 37)) *
          (Real.exp (16 * (cMert2 + 1)) * Real.exp (32 * (49 / 100 : ℝ) * (cMert2 + 1))) *
          ((W : ℝ) / Real.log z) * (1 + T) * ((QD : ℝ) * (QL : ℝ))⁻¹ *
          (Real.exp (-16 * S) * Real.exp (-(49 / 100 : ℝ) * 32 * S)) := by
        field_simp [hB_ne, hQD_ne, hQL_ne, hlogz_pos.ne']
    _ ≤ _ := by
        have hs_exp : Real.exp (-16 * S) * Real.exp (-(49 / 100 : ℝ) * 32 * S) =
            Real.exp (-(99 / 100 : ℝ) * 32 * S) := by rw [← Real.exp_add]; congr 1; ring
        rw [hQDQL, Finset.prod_inv_distrib, hs_exp]
        have h1 := Cs33_B0_33_spec.1
        have h2 := Cs32_B0_32_spec.1
        have h3 := cMert3_pos
        gcongr

/-! ### 5. Repeated-`h` count bound for distinct `p` -/

private lemma card_x_for_tuple_le
    {A B W : ℕ} {e : ℤ} {R0 z : ℝ} {E_set P12 : Finset ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hcopAB : Nat.Coprime A B) (he : e = 1 ∨ e = -1)
    (hR0z : R0 ≤ z) (hR0 : 2000 ≤ R0)
    (hAB_free : ∀ q ∈ Nat.primesLE (Nat.floor z), q ∣ A * B → q ∈ E_set)
    (hP12_pr : ∀ q ∈ P12, Nat.Prime q ∧ (q : ℝ) < R0 ∧ q ∉ E_set)
    (hW_ge : 2 ≤ W) (hW_range : (B : ℝ) * z ^ B6 ≤ (W : ℝ)) (hB_range : z ^ B6 ≤ (B : ℝ))
    (p h : Fin 32 → ℕ) (hp_mem : ∀ i, p i ∈ P12) (hp_inj : Function.Injective p)
    (S_D : Finset (Fin 32)) :
    (((Ico W (W + W)).filter (fun x => Nat.Coprime x B ∧
        ∀ i : Fin 32,
          (if i ∈ S_D then p i ∣ Dof (cOf A B x e) B (h i)
           else p i ∣ Lof A B x (cOf A B x e) (h i) e))).card : ℝ) ≤
      4 * (W : ℝ) * ∏ i : Fin 32, (p i : ℝ)⁻¹ := by
  have hp_not_AB : ∀ i, ¬ p i ∣ A * B := fun i hd => by
    have ⟨hpr, hlt, hne⟩ := hP12_pr (p i) (hp_mem i)
    exact hne (hAB_free (p i) (Nat.mem_primesLE.mpr ⟨Nat.le_floor (by linarith), hpr⟩) hd)
  let S_L := univ \ S_D
  let PD := S_D.image p
  let PL := S_L.image p
  let QD := ∏ q ∈ PD, q
  let QL := ∏ q ∈ PL, q
  have hPD_pr : ∀ q ∈ PD, Nat.Prime q := by
    rintro _ hq; rcases mem_image.mp hq with ⟨i, _, rfl⟩; exact (hP12_pr _ (hp_mem i)).1
  have hPL_pr : ∀ q ∈ PL, Nat.Prime q := by
    rintro _ hq; rcases mem_image.mp hq with ⟨i, _, rfl⟩; exact (hP12_pr _ (hp_mem i)).1
  have hQD_pos : 1 ≤ QD := prod_primes_pos PD hPD_pr
  have hQL_pos : 1 ≤ QL := prod_primes_pos PL hPL_pr
  have hQD_le_B : (QD : ℝ) ≤ (B : ℝ) := by
    have hz1 : (1 : ℝ) ≤ z := by linarith
    refine le_trans ?_ hB_range
    dsimp [QD]; push_cast
    have hcard : PD.card ≤ B6 :=
      Finset.card_image_le.trans ((Finset.card_le_univ _).trans (by have := B6_ge_34; simp; omega))
    calc ∏ q ∈ PD, (q : ℝ) ≤ ∏ _q ∈ PD, z :=
          prod_le_prod_real (fun _ _ => by positivity) (fun q hq => by
            rcases mem_image.mp hq with ⟨i, _, rfl⟩; linarith [(hP12_pr _ (hp_mem i)).2.1])
      _ = z ^ PD.card := Finset.prod_const z
      _ ≤ z ^ B6 := pow_le_pow_right₀ hz1 hcard
  have hBQL_le_W : (B : ℝ) * (QL : ℝ) ≤ (W : ℝ) := by
    have hz1 : (1 : ℝ) ≤ z := by linarith
    refine le_trans ?_ hW_range
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    dsimp [QL]; push_cast
    have hcard : PL.card ≤ B6 :=
      Finset.card_image_le.trans ((Finset.card_le_univ _).trans (by have := B6_ge_34; simp; omega))
    calc ∏ q ∈ PL, (q : ℝ) ≤ ∏ _q ∈ PL, z :=
          prod_le_prod_real (fun _ _ => by positivity) (fun q hq => by
            rcases mem_image.mp hq with ⟨i, _, rfl⟩; linarith [(hP12_pr _ (hp_mem i)).2.1])
      _ = z ^ PL.card := Finset.prod_const z
      _ ≤ z ^ B6 := pow_le_pow_right₀ hz1 hcard
  have hQDQL : (QD : ℝ) * (QL : ℝ) = ∏ i : Fin 32, (p i : ℝ) := by
    have hdisj : Disjoint PD PL := Finset.disjoint_left.mpr fun q h1 h2 => by
      rcases mem_image.mp h1 with ⟨i, hi, rfl⟩; rcases mem_image.mp h2 with ⟨j, hj, hij⟩
      exact (mem_sdiff.mp hj).2 (hp_inj hij.symm ▸ hi)
    have hun : PD ∪ PL = univ.image p := by
      rw [← Finset.image_union, show S_D ∪ S_L = univ by ext i; simp [S_L]]
    dsimp [QD, QL]; rw [← Nat.cast_mul, ← Finset.prod_union hdisj, hun,
      Finset.prod_image (fun i _ j _ h => hp_inj h)]; push_cast; rfl
  obtain ⟨rD, hrD⟩ := exists_int_modEq_primes PD hPD_pr (fun q =>
    if hq : ∃ i, p i = q then -(B : ℤ) * (h (Classical.choose hq) : ℤ) else 0)
  have hcop_B_QL : Nat.Coprime B QL :=
    (coprime_prod_primes_iff hPL_pr).mpr fun q hq => by
      rcases mem_image.mp hq with ⟨i, _, rfl⟩; exact fun hd => hp_not_AB i (dvd_mul_of_dvd_right hd A)
  let Xgood := (Ico W (W + W)).filter (fun x => Nat.Coprime x B ∧
    ∀ i : Fin 32,
      (if i ∈ S_D then p i ∣ Dof (cOf A B x e) B (h i)
       else p i ∣ Lof A B x (cOf A B x e) (h i) e))
  let Cgood := (Ico 1 (1 + B)).filter (fun c : ℕ => (c : ℤ) ≡ rD [ZMOD (QD : ℤ)])
  let XofC : ℕ → Finset ℕ := fun c => Xgood.filter (fun x => cOf A B x e = c)
  have hpart : Xgood ⊆ Cgood.biUnion XofC := by
    intro x hx; rcases mem_filter.mp hx with ⟨_, hcopx, hdiv⟩
    obtain ⟨hc1, hcB, _⟩ := cOf_spec hB (hcopAB.mul_left hcopx) e
    refine mem_biUnion.mpr ⟨cOf A B x e, mem_filter.mpr ⟨mem_Ico.mpr ⟨hc1, by omega⟩, ?_⟩,
      mem_filter.mpr ⟨hx, rfl⟩⟩
    rw [int_modEq_prod_primes hPD_pr]; intro q hq
    rcases mem_image.mp hq with ⟨i, hi, rfl⟩
    have hd := hdiv i; simp only [hi, ↓reduceIte] at hd
    have h1 := hrD (p i) (mem_image_of_mem p hi)
    have hex : ∃ j, p j = p i := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte] at h1
    rw [hp_inj (Classical.choose_spec hex)] at h1
    refine (Int.modEq_iff_dvd.mpr ?_).trans h1.symm
    have := Int.natCast_dvd_natCast.mpr hd; dsimp [Dof] at this
    convert dvd_neg.mpr this using 1; ring
  have hx_c : ∀ c ∈ Cgood, ((XofC c).card : ℝ) ≤ 2 * (W : ℝ) / ((B : ℝ) * (QL : ℝ)) := by
    intro c _
    by_cases hne : (XofC c).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      rcases mem_filter.mp hx0 with ⟨hx0g, hx0c⟩
      rcases mem_filter.mp hx0g with ⟨hx0I, hx0B, hx0div⟩
      have hcopcB : Nat.Coprime c B := coprime_c_of_eq hB hcopAB hx0B he hx0c.symm
      obtain ⟨uAc, _, huAc⟩ := exists_mod_inv hB (hcopAB.mul_left hcopcB)
      have hp_not_D : ∀ i ∈ S_L, ¬ p i ∣ Dof c B (h i) := by
        intro i hi hpd
        have h1 := hx0div i; simp only [(mem_sdiff.mp hi).2, ↓reduceIte, hx0c] at h1
        have hBL := B_mul_Lof_eq hB hA (le_trans hW_ge (mem_Ico.mp hx0I).1) (hcopAB.mul_left hx0B) he (h := h i)
        rw [hx0c] at hBL
        exact not_dvd_pm_one he (hP12_pr _ (hp_mem i)).1.two_le (by
          have hd1 := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h1) (B : ℤ)
          rw [hBL] at hd1
          have hd2 := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpd) ((A : ℤ) * (x0 : ℤ))
          convert dvd_sub hd2 hd1 using 1; ring)
      obtain ⟨rL, hrL⟩ := exists_int_modEq_primes PL hPL_pr (fun q =>
        if hq : ∃ i ∈ S_L, p i = q then
          let i := Classical.choose hq
          let hpr := (hP12_pr _ (hp_mem i)).1
          let hcopAD : Nat.Coprime (A * Dof c B (h i)) (p i) :=
            (hpr.coprime_iff_not_dvd.mpr fun hd => hp_not_AB i (dvd_mul_of_dvd_left hd B)).symm.mul_left
              (hpr.coprime_iff_not_dvd.mpr (hp_not_D i (Classical.choose_spec hq).1)).symm
          e * ((Classical.choose (exists_mod_inv hpr.one_le hcopAD) : ℕ) : ℤ)
        else 0)
      obtain ⟨r₀, hr₀B, hr₀L⟩ := exists_int_modEq_pair hcop_B_QL (e * (uAc : ℤ)) rL
      have hsub : XofC c ⊆ (Ico W (W + W)).filter (fun x : ℕ => (x : ℤ) ≡ r₀ [ZMOD ((B * QL : ℕ) : ℤ)]) := by
        intro x hx; rcases mem_filter.mp hx with ⟨hxg, hxc⟩
        rcases mem_filter.mp hxg with ⟨hxI, hxB, hxdiv⟩
        refine mem_filter.mpr ⟨hxI, int_modEq_mul_of_coprime hcop_B_QL ?_ ?_⟩
        · obtain ⟨_, _, hmc⟩ := cOf_spec hB (hcopAB.mul_left hxB) e; rw [hxc] at hmc
          refine (int_modEq_cancel_left_of_coprime
            (Nat.isCoprime_iff_coprime.mpr (hcopAB.mul_left hcopcB)) ?_).trans hr₀B.symm
          calc ((A * c : ℕ) : ℤ) * (x : ℤ) = ((A * x : ℕ) : ℤ) * (c : ℤ) := by push_cast; ring
            _ ≡ e * 1 [ZMOD (B : ℤ)] := by rwa [mul_one]
            _ ≡ e * (((A * c : ℕ) : ℤ) * (uAc : ℤ)) [ZMOD (B : ℤ)] := huAc.symm.mul_left e
            _ = ((A * c : ℕ) : ℤ) * (e * (uAc : ℤ)) := by ring
        · refine (int_modEq_prod_primes hPL_pr |>.mpr fun q hq => ?_).trans hr₀L.symm
          rcases mem_image.mp hq with ⟨i, hi, rfl⟩
          have h1 := hrL (p i) (mem_image_of_mem p hi)
          have hex : ∃ j ∈ S_L, p j = p i := ⟨i, hi, rfl⟩
          simp only [hex, ↓reduceDIte] at h1
          have hj : Classical.choose hex = i := hp_inj (Classical.choose_spec hex).2
          have hpr := (hP12_pr _ (hp_mem i)).1
          have hcopAD : Nat.Coprime (A * Dof c B (h i)) (p i) :=
            (hpr.coprime_iff_not_dvd.mpr fun hd => hp_not_AB i (dvd_mul_of_dvd_left hd B)).symm.mul_left
              (hpr.coprime_iff_not_dvd.mpr (hp_not_D i hi)).symm
          let uAD : ℕ := Classical.choose (exists_mod_inv (hP12_pr _ (hp_mem (Classical.choose hex))).1.one_le
            (((hP12_pr _ (hp_mem (Classical.choose hex))).1.coprime_iff_not_dvd.mpr
              (fun hd => hp_not_AB (Classical.choose hex) (dvd_mul_of_dvd_left hd B))).symm.mul_left
              ((hP12_pr _ (hp_mem (Classical.choose hex))).1.coprime_iff_not_dvd.mpr
                (hp_not_D (Classical.choose hex) (Classical.choose_spec hex).1)).symm))
          have huAD_j := (Classical.choose_spec (exists_mod_inv (hP12_pr _ (hp_mem (Classical.choose hex))).1.one_le
            (((hP12_pr _ (hp_mem (Classical.choose hex))).1.coprime_iff_not_dvd.mpr
              (fun hd => hp_not_AB (Classical.choose hex) (dvd_mul_of_dvd_left hd B))).symm.mul_left
              ((hP12_pr _ (hp_mem (Classical.choose hex))).1.coprime_iff_not_dvd.mpr
                (hp_not_D (Classical.choose hex) (Classical.choose_spec hex).1)).symm))).2
          have huAD : ((A * Dof c B (h i) : ℕ) : ℤ) * (uAD : ℤ) ≡ 1 [ZMOD (p i : ℤ)] :=
            (show ∀ a₁ a₂ m₁ m₂ (v : ℤ), a₁ = a₂ → m₁ = m₂ → a₁ * v ≡ 1 [ZMOD m₁] → a₂ * v ≡ 1 [ZMOD m₂] from
              fun _ _ _ _ _ ha hm heq => ha ▸ hm ▸ heq) _ _ _ _ _ (by rw [hj]) (by rw [hj]) huAD_j
          have hd := hxdiv i; simp only [(mem_sdiff.mp hi).2, ↓reduceIte, hxc] at hd
          have hBL := B_mul_Lof_eq hB hA (le_trans hW_ge (mem_Ico.mp hxI).1) (hcopAB.mul_left hxB) he (h := h i)
          rw [hxc] at hBL
          refine (int_modEq_cancel_left_of_coprime (Nat.isCoprime_iff_coprime.mpr hcopAD) ?_).trans h1.symm
          have hxm : ((A * Dof c B (h i) : ℕ) : ℤ) * (x : ℤ) ≡ e [ZMOD (p i : ℤ)] := by
            have := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd) (B : ℤ)
            rw [hBL] at this; rw [Int.modEq_iff_dvd]; push_cast
            convert dvd_neg.mpr this using 1; ring
          exact hxm.trans (by
            calc e = e * 1 := (mul_one e).symm
              _ ≡ e * (((A * Dof c B (h i) : ℕ) : ℤ) * (uAD : ℤ)) [ZMOD (p i : ℤ)] := huAD.symm.mul_left e
              _ = _ := by ring)
      have hcard := (show ((XofC c).card : ℝ) ≤ _ from by exact_mod_cast Finset.card_le_card hsub).trans
        (card_ap_Ico_nat_le W W (B * QL) r₀ (Nat.mul_pos hB hQL_pos))
      rw [Nat.cast_mul] at hcard
      have h1 : (1 : ℝ) ≤ (W : ℝ) / ((B : ℝ) * (QL : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith [show (W : ℝ) / ((B : ℝ) * (QL : ℝ)) + (W : ℝ) / ((B : ℝ) * (QL : ℝ)) =
        2 * (W : ℝ) / ((B : ℝ) * (QL : ℝ)) by ring]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]; positivity
  have hc_card : (Cgood.card : ℝ) ≤ 2 * (B : ℝ) / (QD : ℝ) := by
    have h1 := card_ap_Ico_nat_le 1 B QD rD hQD_pos
    have h2 : (1 : ℝ) ≤ (B : ℝ) / (QD : ℝ) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith [show (B : ℝ) / (QD : ℝ) + (B : ℝ) / (QD : ℝ) = 2 * (B : ℝ) / (QD : ℝ) by ring]
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQD_ne : (QD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQL_ne : (QL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (Xgood.card : ℝ)
      ≤ ((Cgood.biUnion XofC).card : ℝ) := by exact_mod_cast Finset.card_le_card hpart
    _ ≤ ∑ c ∈ Cgood, ((XofC c).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ Cgood, 2 * (W : ℝ) / ((B : ℝ) * (QL : ℝ)) := Finset.sum_le_sum hx_c
    _ = (Cgood.card : ℝ) * (2 * (W : ℝ) / ((B : ℝ) * (QL : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (B : ℝ) / (QD : ℝ)) * (2 * (W : ℝ) / ((B : ℝ) * (QL : ℝ))) :=
        mul_le_mul_of_nonneg_right hc_card (by positivity)
    _ = 4 * (W : ℝ) * ((QD : ℝ) * (QL : ℝ))⁻¹ := by field_simp [hB_ne, hQD_ne, hQL_ne]; norm_num
    _ = 4 * (W : ℝ) * ∏ i : Fin 32, (p i : ℝ)⁻¹ := by rw [hQDQL, Finset.prod_inv_distrib]

/-! ### 6. Main Section 6 moment theorem `(5)` -/

set_option maxHeartbeats 800000 in

/-- The `b = 32` moment estimate `(5)` of Section 6 of `25/agxd3y`. -/
theorem sec6_moment_bound :
    ∃ C6 : ℝ, 0 < C6 ∧
      ∀ {A B W : ℕ} {e : ℤ} {w P1 P2 R0 z N S T : ℝ} {E_set : Finset ℕ},
        1 ≤ A → 1 ≤ B → Nat.Coprime A B → (e = 1 ∨ e = -1) →
        2 ≤ w → 4 ≤ P1 → P1 ≤ P2 → P2 * N < R0 → 2000 ≤ R0 → R0 ≤ z →
        1 ≤ N → 0 ≤ S → 1 ≤ T → 2 * T ≤ R0 →
        Real.log z * Real.exp (32 * S) ≤ P1 →
        S ≤ Real.log (Real.log z / Real.log R0) →
        Real.log (Real.log P2 / Real.log P1) ≤ T →
        (∀ q ∈ E_set, Nat.Prime q ∧ (q : ℝ) ≤ z) →
        (E_set.card : ℝ) ≤ 2 * T →
        (∀ q ∈ Nat.primesLE (Nat.floor z), q ∣ A * B → q ∈ E_set) →
        2 ≤ W → (B : ℝ) * z ^ B6 ≤ (W : ℝ) → z ^ B6 ≤ (B : ℝ) →
        ∑ x ∈ (Ico W (W + W)).filter (fun x => isZFree z x),
            Gfun A B e P1 P2 R0 z N S E_set x ^ 32 ≤
          C6 * (W : ℝ) * (1 + Real.log N) ^ 32 / Real.log z *
            (1 + T) ^ 33 * Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) := by
  let cm : ℝ := 1 + cMert2
  let C_p : ℝ := (32 : ℝ) ^ 2 * 1152 * (12 * cm) ^ 30
  let C_h : ℝ := (2 : ℝ) ^ 32 * 4 * (32 : ℝ) ^ 2 * 8 * (3 * cm) ^ 32
  let C_m : ℝ := (2 : ℝ) ^ 32 * (Cs33 * Cs32 * (3 * Real.exp 1 * cMert3 * 37) *
    Real.exp (32 * (cMert2 + 1))) * (3 * cm) ^ 32
  refine ⟨C_p + C_h + C_m + 1, by
    have := Cs33_B0_33_spec.1; have := Cs32_B0_32_spec.1
    have := cMert2_pos; have := cMert3_pos; positivity, ?_⟩
  intro A B W e w P1 P2 R0 z N S T E_set hA hB hcopAB he hw hP1 hP12 hP2N hR0 hR0z
    hN hS0 hT1 h2T hP1_big hS_mert hP12_mert hE_pr hE_card hAB_free hW_ge hW_range hB_range
  let K : ℝ := 1 + Real.log N
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [Real.log_nonneg hN]
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hcm_pos : 0 < cm := by dsimp [cm]; linarith [cMert2_pos]
  let P12 : Finset ℕ := primesIoc P1 P2 \ E_set
  have hP12_pr : ∀ q ∈ P12, Nat.Prime q ∧ (q : ℝ) < R0 ∧ q ∉ E_set := by
    intro q hq; rcases mem_sdiff.mp hq with ⟨hqI, hqE⟩
    rcases mem_primesIoc.mp hqI with ⟨hpr, _, hqP2⟩
    exact ⟨hpr, by nlinarith, hqE⟩
  have hP12_inv : ∑ p ∈ P12, (p : ℝ)⁻¹ ≤ cm * (1 + T) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹)
      (sdiff_subset (s := primesIoc P1 P2) (t := E_set)) (fun _ _ _ => by positivity)
    have h2 := (sum_inv_primes_Ioc_bounds (by linarith : (2 : ℝ) ≤ P1) hP12).2
    dsimp [cm]; nlinarith [cMert2_pos]
  have hP1_inv : P1⁻¹ ≤ (Real.log z)⁻¹ * Real.exp (-32 * S) := by
    rw [show (-32 : ℝ) * S = -(32 * S) by ring, Real.exp_neg, ← mul_inv, inv_le_inv₀ (by linarith only [hP1]) (by positivity)]
    linarith
  have hexp_le : Real.exp (-32 * S) ≤ Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  have hP1_inv' : P1⁻¹ ≤ (Real.log z)⁻¹ * Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) :=
    hP1_inv.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  let Xf := (Ico W (W + W)).filter (fun x => isZFree z x ∧ Nat.Coprime x B)
  have hXf_card : (Xf.card : ℝ) ≤ (W : ℝ) := by
    have : Xf.card ≤ (Ico W (W + W)).card := Finset.card_filter_le _ _
    simp only [Nat.card_Ico, add_tsub_cancel_left] at this; exact_mod_cast this
  have hrewrite : ∑ x ∈ (Ico W (W + W)).filter (fun x => isZFree z x),
      Gfun A B e P1 P2 R0 z N S E_set x ^ 32 =
      ∑ x ∈ Xf, (∑ p ∈ P12, gPrime A B e R0 z N S x p) ^ 32 := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun x => Nat.Coprime x B)]
    have h0 : ∑ x ∈ ((Ico W (W + W)).filter (fun x => isZFree z x)).filter (fun x => ¬ Nat.Coprime x B),
        Gfun A B e P1 P2 R0 z N S E_set x ^ 32 = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [Gfun, (mem_filter.mp hx).2]
    rw [h0, add_zero, Finset.filter_filter]
    refine Finset.sum_congr rfl fun x hx => by simp [Gfun, (mem_filter.mp hx).2.2, P12]
  rw [hrewrite]
  let Pseq := Fintype.piFinset (fun _ : Fin 32 => P12)
  have hsplit_x : ∀ x ∈ Xf, (∑ p ∈ P12, gPrime A B e R0 z N S x p) ^ 32 =
      (∑ p ∈ Pseq.filter (fun p => ¬ Function.Injective p), ∏ i : Fin 32, gPrime A B e R0 z N S x (p i)) +
      (∑ p ∈ Pseq.filter (fun p => Function.Injective p), ∏ i : Fin 32, gPrime A B e R0 z N S x (p i)) := by
    intro x _; rw [← sum_piFinset_const, Finset.sum_filter_not_add_sum_filter]
  rw [Finset.sum_congr rfl hsplit_x, Finset.sum_add_distrib]
  -- Part 1: Repeated primes
  have hpart1 : ∑ x ∈ Xf, ∑ p ∈ Pseq.filter (fun p => ¬ Function.Injective p),
        ∏ i : Fin 32, gPrime A B e R0 z N S x (p i) ≤
      C_p * (W : ℝ) * K ^ 32 / Real.log z * (1 + T) ^ 33 *
        Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) := by
    have hpt : ∀ x ∈ Xf, ∑ p ∈ Pseq.filter (fun p => ¬ Function.Injective p),
        ∏ i : Fin 32, gPrime A B e R0 z N S x (p i) ≤ C_p * K ^ 32 * (1 + T) ^ 30 * P1⁻¹ := by
      intro x hx; rcases mem_filter.mp hx with ⟨hxI, hxz, hxB⟩
      have hx2 : 2 ≤ x := le_trans hW_ge (mem_Ico.mp hxI).1
      have hgb : ∀ p ∈ P12, gPrime A B e R0 z N S x p ≤ (12 * K) * (p : ℝ)⁻¹ := fun p hp => by
        have ⟨hpr, hlt, hne⟩ := hP12_pr p hp
        have hpz : p ∈ Nat.primesLE (Nat.floor z) := Nat.mem_primesLE.mpr ⟨Nat.le_floor (by linarith), hpr⟩
        have h := gPrime_le hB hA hx2 (hcopAB.mul_left hxB) he hN hpr
          (fun hd => hne (hAB_free p hpz (dvd_mul_of_dvd_left hd B)))
          (fun hd => hne (hAB_free p hpz (dvd_mul_of_dvd_right hd A)))
          (hxz p hpz) (R0 := R0) (z := z) (S := S)
        linarith [show 12 / (p : ℝ) * K = 12 * K * (p : ℝ)⁻¹ by ring]
      have hni := sum_noninj_proj_piFinset_le (n := 32) P12 id (gPrime A B e R0 z N S x)
        (fun p _ => gPrime_nonneg _ _ _ _ _ _ _ _ _)
      have hsq : ∑ p ∈ P12, ∑ q ∈ P12, (if id p = id q then gPrime A B e R0 z N S x p * gPrime A B e R0 z N S x q else 0) ≤
          1152 * K ^ 2 * P1⁻¹ := by
        simp only [id_eq, Finset.sum_ite_eq]
        have h1 : ∑ p ∈ P12, (if p ∈ P12 then gPrime A B e R0 z N S x p * gPrime A B e R0 z N S x p else 0) ≤
            144 * K ^ 2 * ∑ p ∈ P12, ((p : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
          simp only [hp, ↓reduceIte]
          have := mul_le_mul (hgb p hp) (hgb p hp) (gPrime_nonneg _ _ _ _ _ _ _ _ _) (by positivity)
          linarith [show 12 * K * (p : ℝ)⁻¹ * (12 * K * (p : ℝ)⁻¹) = 144 * K ^ 2 * ((p : ℝ) ^ 2)⁻¹ by ring]
        have hP12_sub : P12 ⊆ Icc (Nat.floor P1) (Nat.floor P2) := by
          intro p hp; rcases mem_primesIoc.mp (mem_sdiff.mp hp).1 with ⟨_, h1, h2⟩
          exact mem_Icc.mpr ⟨(Nat.floor_lt (by linarith)).mpr h1 |>.le, Nat.le_floor h2⟩
        have h2 : ∑ p ∈ P12, ((p : ℝ) ^ 2)⁻¹ ≤ 8 * P1⁻¹ := by
          have hf2 : 2 ≤ Nat.floor P1 := Nat.le_floor (by norm_num; linarith only [hP1])
          refine (Finset.sum_le_sum_of_subset_of_nonneg hP12_sub fun _ _ _ => by positivity).trans
            ((sum_inv_sq_Icc_le_two_div hf2).trans ?_)
          have hf_ge : P1 / 2 ≤ (Nat.floor P1 : ℝ) := by linarith [Nat.lt_floor_add_one P1]
          rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
          calc (2 : ℝ) ≤ 8 * P1⁻¹ * (P1 / 2) := by field_simp [show P1 ≠ 0 by linarith]; norm_num
            _ ≤ 8 * P1⁻¹ * (Nat.floor P1 : ℝ) := mul_le_mul_of_nonneg_left hf_ge (by positivity)
        nlinarith [sq_nonneg K]
      have hlin : ∑ p ∈ P12, gPrime A B e R0 z N S x p ≤ 12 * cm * K * (1 + T) := by
        calc ∑ p ∈ P12, gPrime A B e R0 z N S x p
            ≤ ∑ p ∈ P12, (12 * K) * (p : ℝ)⁻¹ := Finset.sum_le_sum hgb
          _ = 12 * K * ∑ p ∈ P12, (p : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
          _ ≤ 12 * K * (cm * (1 + T)) := mul_le_mul_of_nonneg_left hP12_inv (by positivity)
          _ = _ := by ring
      calc _ ≤ (32 : ℝ) ^ 2 * (1152 * K ^ 2 * P1⁻¹) * (12 * cm * K * (1 + T)) ^ 30 :=
            hni.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity))
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => gPrime_nonneg _ _ _ _ _ _ _ _ _) hlin 30)
              (pow_nonneg (Finset.sum_nonneg fun _ _ => gPrime_nonneg _ _ _ _ _ _ _ _ _) _) (by positivity))
        _ = C_p * K ^ 32 * (1 + T) ^ 30 * P1⁻¹ := by
          dsimp only [C_p]; generalize (1 + T) = U; generalize K = k; generalize cm = c; ring
    calc _ ≤ ∑ _x ∈ Xf, C_p * K ^ 32 * (1 + T) ^ 30 * P1⁻¹ := Finset.sum_le_sum hpt
      _ = (Xf.card : ℝ) * (C_p * K ^ 32 * (1 + T) ^ 30 * P1⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (W : ℝ) * (C_p * K ^ 32 * (1 + T) ^ 33 * ((Real.log z)⁻¹ *
            Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S))) := by
          refine mul_le_mul hXf_card ?_ (by positivity) (by positivity)
          have hTpow : (1 + T) ^ 30 ≤ (1 + T) ^ 33 := pow_le_pow_right₀ (by linarith) (by omega)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hTpow (by positivity)) hP1_inv' (by positivity) (by positivity)
      _ = _ := by generalize (1 + T) ^ 33 = U; generalize K ^ 32 = k; generalize C_p = cp; ring
  -- Part 2: Distinct primes — swap sum with x and split by S_D and h-injectivity
  let phSet : Finset (ℕ × ℕ) := P12.biUnion (fun p => (Icc (p - 1) (Nat.floor ((p : ℝ) * N))).image (fun h => (p, h)))
  have hph_mem : ∀ ph ∈ phSet, ph.1 ∈ P12 ∧ ph.2 ∈ Icc (ph.1 - 1) (Nat.floor ((ph.1 : ℝ) * N)) := by
    rintro ⟨p, h⟩ hmem; rcases mem_biUnion.mp hmem with ⟨p', hp', h2⟩
    rcases mem_image.mp h2 with ⟨h', hh', heq⟩
    simp only [Prod.mk.injEq] at heq; exact ⟨heq.1 ▸ hp', heq.1 ▸ heq.2 ▸ hh'⟩
  have hph_sum_inv : ∑ ph ∈ phSet, (ph.1 : ℝ)⁻¹ * (ph.2 : ℝ)⁻¹ ≤ 3 * cm * K * (1 + T) := by
    have h1 := sum_biUnion_le_of_nonneg (s := P12)
      (t := fun p => (Icc (p - 1) (Nat.floor ((p : ℝ) * N))).image (fun h => (p, h)))
      (f := fun ph : ℕ × ℕ => (ph.1 : ℝ)⁻¹ * (ph.2 : ℝ)⁻¹) (fun _ => by positivity)
    refine h1.trans ?_
    calc ∑ p ∈ P12, ∑ ph ∈ (Icc (p - 1) (Nat.floor ((p : ℝ) * N))).image (fun h => (p, h)),
            (ph.1 : ℝ)⁻¹ * (ph.2 : ℝ)⁻¹
        = ∑ p ∈ P12, (p : ℝ)⁻¹ * ∑ h ∈ Icc (p - 1) (Nat.floor ((p : ℝ) * N)), (h : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun p _ => by
            rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), Finset.mul_sum]
      _ ≤ ∑ p ∈ P12, (p : ℝ)⁻¹ * (3 * K) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
            (sum_inv_Icc_pred_le (hP12_pr p hp).1.two_le hN) (by positivity)
      _ = (3 * K) * ∑ p ∈ P12, (p : ℝ)⁻¹ := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ (3 * K) * (cm * (1 + T)) := mul_le_mul_of_nonneg_left hP12_inv (by positivity)
      _ = _ := by ring
  let PHseq := Fintype.piFinset (fun _ : Fin 32 => phSet)
  let L_set := primesIoc R0 z \ E_set
  have hdist_p_expand : ∀ x ∈ Xf,
      ∑ p ∈ Pseq.filter (fun p => Function.Injective p), ∏ i : Fin 32, gPrime A B e R0 z N S x (p i) ≤
      ∑ t ∈ PHseq.filter (fun t => Function.Injective (Prod.fst ∘ t)),
        ∑ S_D ∈ (univ : Finset (Fin 32)).powerset,
          (∏ i : Fin 32, ((t i).2 : ℝ)⁻¹) *
          (if (∀ i : Fin 32,
                if i ∈ S_D then (t i).1 ∣ Dof (cOf A B x e) B (t i).2
                else (t i).1 ∣ Lof A B x (cOf A B x e) (t i).2 e) ∧
              ∀ i : Fin 32, (((Dof (cOf A B x e) B (t i).2 *
                Lof A B x (cOf A B x e) (t i).2 e).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S
           then (1 : ℝ) else 0) := by
    intro x _
    -- Rewrite LHS as sum over PHseq with injective fst
    let Iof : ℕ → Finset ℕ := fun p => Icc (p - 1) (Nat.floor ((p : ℝ) * N))
    let term : ℕ → ℕ → ℝ := fun p h =>
      if p ∣ Dof (cOf A B x e) B h * Lof A B x (cOf A B x e) h e ∧
          (((Dof (cOf A B x e) B h * Lof A B x (cOf A B x e) h e).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S
      then (h : ℝ)⁻¹ else 0
    have hlhs : ∑ p ∈ Pseq.filter (fun p => Function.Injective p), ∏ i : Fin 32, gPrime A B e R0 z N S x (p i) =
        ∑ t ∈ PHseq.filter (fun t => Function.Injective (Prod.fst ∘ t)), ∏ i : Fin 32, term (t i).1 (t i).2 := by
      have h1 : ∀ p ∈ Pseq.filter (fun p => Function.Injective p),
          ∏ i : Fin 32, gPrime A B e R0 z N S x (p i) =
          ∑ h ∈ Fintype.piFinset (fun i : Fin 32 => Iof (p i)), ∏ i : Fin 32, term (p i) (h i) :=
        fun p _ => by simp only [gPrime, term, Iof, Finset.prod_univ_sum]
      have hsig : ∑ p ∈ Pseq.filter (fun p => Function.Injective p),
            ∑ h ∈ Fintype.piFinset (fun i : Fin 32 => Iof (p i)), ∏ i : Fin 32, term (p i) (h i) =
          ∑ ph ∈ (Pseq.filter (fun p => Function.Injective p)).sigma
            (fun p => Fintype.piFinset (fun i : Fin 32 => Iof (p i))), ∏ i : Fin 32, term (ph.1 i) (ph.2 i) :=
        (Finset.sum_sigma (Pseq.filter (fun p => Function.Injective p))
          (fun p => Fintype.piFinset (fun i : Fin 32 => Iof (p i)))
          (fun ph => ∏ i : Fin 32, term (ph.1 i) (ph.2 i))).symm
      rw [Finset.sum_congr rfl h1, hsig]
      refine Finset.sum_bij (fun ph _ => fun i => (ph.1 i, ph.2 i)) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨p, h⟩ hmem; simp only [mem_sigma, mem_filter, Pseq, PHseq, Fintype.mem_piFinset] at hmem ⊢
        refine ⟨fun i => mem_biUnion.mpr ⟨p i, hmem.1.1 i, mem_image_of_mem _ (hmem.2 i)⟩, hmem.1.2⟩
      · rintro ⟨p1, h1⟩ _ ⟨p2, h2⟩ _ heq
        have hp : p1 = p2 := funext fun i => congrArg Prod.fst (congrFun heq i)
        subst hp; congr 1; exact funext fun i => congrArg Prod.snd (congrFun heq i)
      · intro t ht; simp only [mem_filter, PHseq, Fintype.mem_piFinset] at ht
        refine ⟨⟨fun i => (t i).1, fun i => (t i).2⟩, ?_, funext fun _ => rfl⟩
        simp only [mem_sigma, mem_filter, Pseq, Fintype.mem_piFinset]
        exact ⟨⟨fun i => (hph_mem _ (ht.1 i)).1, ht.2⟩, fun i => (hph_mem _ (ht.1 i)).2⟩
    rw [hlhs]; refine Finset.sum_le_sum fun t ht => ?_
    have ht_mem := (mem_filter.mp ht).1
    by_cases hall : ∀ i : Fin 32,
        (t i).1 ∣ Dof (cOf A B x e) B (t i).2 * Lof A B x (cOf A B x e) (t i).2 e ∧
        (((Dof (cOf A B x e) B (t i).2 * Lof A B x (cOf A B x e) (t i).2 e).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S
    · have hprod : ∏ i : Fin 32, term (t i).1 (t i).2 = ∏ i : Fin 32, ((t i).2 : ℝ)⁻¹ :=
        Finset.prod_congr rfl fun i _ => by simp [term, hall i]
      rw [hprod]
      let SD0 : Finset (Fin 32) := univ.filter (fun i => (t i).1 ∣ Dof (cOf A B x e) B (t i).2)
      refine Finset.single_le_sum (f := fun S_D => _) (fun _ _ => by split_ifs <;> positivity)
        (mem_powerset.mpr (subset_univ SD0)) |> le_trans ?_
      have hok : (∀ i : Fin 32, if i ∈ SD0 then (t i).1 ∣ Dof (cOf A B x e) B (t i).2
            else (t i).1 ∣ Lof A B x (cOf A B x e) (t i).2 e) ∧
          ∀ i : Fin 32, (((Dof (cOf A B x e) B (t i).2 *
            Lof A B x (cOf A B x e) (t i).2 e).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S :=
        ⟨fun i => by
          by_cases hi : i ∈ SD0
          · simp only [hi, ↓reduceIte]; exact (mem_filter.mp hi).2
          · simp only [hi, ↓reduceIte]
            have hpr := (hP12_pr _ (hph_mem _ (Fintype.mem_piFinset.mp ht_mem i)).1).1
            exact (hpr.dvd_mul.mp (hall i).1).resolve_left fun hd => hi (mem_filter.mpr ⟨mem_univ _, hd⟩),
         fun i => (hall i).2⟩
      simp [hok]
    · push Not at hall; rcases hall with ⟨i0, hi0⟩
      have h0 : ∏ i : Fin 32, term (t i).1 (t i).2 = 0 :=
        Finset.prod_eq_zero (mem_univ i0) (by dsimp [term]; split_ifs with h; exact absurd h.2 (not_le.mpr (hi0 h.1)); rfl)
      rw [h0]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hswap : ∑ x ∈ Xf, ∑ p ∈ Pseq.filter (fun p => Function.Injective p),
        ∏ i : Fin 32, gPrime A B e R0 z N S x (p i) ≤
      ∑ S_D ∈ (univ : Finset (Fin 32)).powerset,
        ∑ t ∈ PHseq.filter (fun t => Function.Injective (Prod.fst ∘ t)),
          (∏ i : Fin 32, ((t i).2 : ℝ)⁻¹) *
          ∑ x ∈ Xf, (if (∀ i : Fin 32,
                if i ∈ S_D then (t i).1 ∣ Dof (cOf A B x e) B (t i).2
                else (t i).1 ∣ Lof A B x (cOf A B x e) (t i).2 e) ∧
              ∀ i : Fin 32, (((Dof (cOf A B x e) B (t i).2 *
                Lof A B x (cOf A B x e) (t i).2 e).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S
           then (1 : ℝ) else 0) := by
    refine (Finset.sum_le_sum hdist_p_expand).trans_eq ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun t _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  -- Bound for each fixed S_D
  have hSD_bd : ∀ S_D ∈ (univ : Finset (Fin 32)).powerset,
      ∑ t ∈ PHseq.filter (fun t => Function.Injective (Prod.fst ∘ t)),
          (∏ i : Fin 32, ((t i).2 : ℝ)⁻¹) *
          ∑ x ∈ Xf, (if (∀ i : Fin 32,
                if i ∈ S_D then (t i).1 ∣ Dof (cOf A B x e) B (t i).2
                else (t i).1 ∣ Lof A B x (cOf A B x e) (t i).2 e) ∧
              ∀ i : Fin 32, (((Dof (cOf A B x e) B (t i).2 *
                Lof A B x (cOf A B x e) (t i).2 e).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S
           then (1 : ℝ) else 0) ≤
      ((C_h + C_m) / (2 : ℝ) ^ 32) * (W : ℝ) * K ^ 32 / Real.log z * (1 + T) ^ 33 *
        Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) := by
    intro S_D _
    rw [← Finset.sum_filter_not_add_sum_filter _ (fun t => Function.Injective (Prod.snd ∘ t))]
    -- Subcase 2a: repeated h
    have hrep_h : ∑ t ∈ (PHseq.filter (fun t => Function.Injective (Prod.fst ∘ t))).filter
          (fun t => ¬ Function.Injective (Prod.snd ∘ t)),
        (∏ i : Fin 32, ((t i).2 : ℝ)⁻¹) *
        ∑ x ∈ Xf, (if (∀ i : Fin 32,
              if i ∈ S_D then (t i).1 ∣ Dof (cOf A B x e) B (t i).2
              else (t i).1 ∣ Lof A B x (cOf A B x e) (t i).2 e) ∧
            ∀ i : Fin 32, (((Dof (cOf A B x e) B (t i).2 *
              Lof A B x (cOf A B x e) (t i).2 e).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S
         then (1 : ℝ) else 0) ≤
        (C_h / (2 : ℝ) ^ 32) * (W : ℝ) * K ^ 32 / Real.log z * (1 + T) ^ 33 *
          Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) := by
      have h1 : ∑ t ∈ (PHseq.filter (fun t => Function.Injective (Prod.fst ∘ t))).filter
            (fun t => ¬ Function.Injective (Prod.snd ∘ t)),
          (∏ i : Fin 32, ((t i).2 : ℝ)⁻¹) *
          ∑ x ∈ Xf, (if (∀ i : Fin 32,
                if i ∈ S_D then (t i).1 ∣ Dof (cOf A B x e) B (t i).2
                else (t i).1 ∣ Lof A B x (cOf A B x e) (t i).2 e) ∧
              ∀ i : Fin 32, (((Dof (cOf A B x e) B (t i).2 *
                Lof A B x (cOf A B x e) (t i).2 e).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S
           then (1 : ℝ) else 0) ≤
          4 * (W : ℝ) * ∑ t ∈ PHseq.filter (fun t => ¬ Function.Injective (Prod.snd ∘ t)),
            ∏ i : Fin 32, ((t i).1 : ℝ)⁻¹ * ((t i).2 : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun t ht => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => by
            simp only [mem_filter] at ht ⊢; exact ⟨ht.1.1, ht.2⟩) (fun _ _ _ => by positivity))
        rcases mem_filter.mp ht with ⟨ht1, _⟩; rcases mem_filter.mp ht1 with ⟨htP, hpinj⟩
        have hxle : ∑ x ∈ Xf, (if (∀ i : Fin 32,
                if i ∈ S_D then (t i).1 ∣ Dof (cOf A B x e) B (t i).2
                else (t i).1 ∣ Lof A B x (cOf A B x e) (t i).2 e) ∧
              ∀ i : Fin 32, (((Dof (cOf A B x e) B (t i).2 *
                Lof A B x (cOf A B x e) (t i).2 e).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S
            then (1 : ℝ) else 0) ≤
            4 * (W : ℝ) * ∏ i : Fin 32, ((t i).1 : ℝ)⁻¹ := by
          rw [Finset.sum_boole]
          refine (show (_ : ℝ) ≤ _ from by
            exact_mod_cast Finset.card_le_card (s := _) (t := (Ico W (W + W)).filter
              (fun x => Nat.Coprime x B ∧ ∀ i : Fin 32,
                if i ∈ S_D then (t i).1 ∣ Dof (cOf A B x e) B (t i).2
                else (t i).1 ∣ Lof A B x (cOf A B x e) (t i).2 e)) (fun x hx => by
              simp only [Xf, mem_filter] at hx ⊢; exact ⟨hx.1.1, hx.1.2.2, hx.2.1⟩)).trans
            (card_x_for_tuple_le hA hB hcopAB he hR0z hR0 hAB_free hP12_pr hW_ge hW_range hB_range
              (fun i => (t i).1) (fun i => (t i).2)
              (fun i => (hph_mem _ (Fintype.mem_piFinset.mp htP i)).1) hpinj S_D)
        have hm := mul_le_mul_of_nonneg_left hxle (Finset.prod_nonneg (s := univ) (f := fun i : Fin 32 => ((t i).2 : ℝ)⁻¹) fun _ _ => by positivity)
        rw [Finset.prod_mul_distrib]; refine hm.trans_eq ?_; ring
      have hni := sum_noninj_proj_piFinset_le (n := 32) phSet Prod.snd
        (fun ph : ℕ × ℕ => (ph.1 : ℝ)⁻¹ * (ph.2 : ℝ)⁻¹) (fun _ _ => by positivity)
      have hdiag : ∑ x ∈ phSet, ∑ y ∈ phSet,
          (if x.2 = y.2 then (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ * ((y.1 : ℝ)⁻¹ * (y.2 : ℝ)⁻¹) else 0) ≤
          8 * P1⁻¹ * (cm * (1 + T)) ^ 2 := by
        let hMin := Nat.floor P1 - 1
        let hMax := Nat.floor (P2 * N)
        have hhMin2 : 2 ≤ hMin := by
          have : 4 ≤ Nat.floor P1 := Nat.le_floor (by norm_num; exact hP1); omega
        have hsq_h : ∑ h ∈ Icc hMin hMax, ((h : ℝ) ^ 2)⁻¹ ≤ 8 * P1⁻¹ := by
          refine (sum_inv_sq_Icc_le_two_div hhMin2).trans ?_
          have hge : P1 / 4 ≤ (hMin : ℝ) := by
            have h1 : P1 < (Nat.floor P1 : ℝ) + 1 := Nat.lt_floor_add_one P1
            have hfp1 : 1 ≤ Nat.floor P1 := by omega
            have h2 : ((Nat.floor P1 - 1 : ℕ) : ℝ) = (Nat.floor P1 : ℝ) - 1 := by
              rw [Nat.cast_sub hfp1, Nat.cast_one]
            dsimp [hMin]; rw [h2]; linarith
          rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
          calc (2 : ℝ) ≤ 8 * P1⁻¹ * (P1 / 4) := by field_simp [show P1 ≠ 0 by linarith]; norm_num
            _ ≤ 8 * P1⁻¹ * (hMin : ℝ) := mul_le_mul_of_nonneg_left hge (by positivity)
        -- Bound by summing over h ∈ Icc hMin hMax and p₁, p₂ ∈ P12
        have hstep : ∑ x ∈ phSet, ∑ y ∈ phSet,
            (if x.2 = y.2 then (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ * ((y.1 : ℝ)⁻¹ * (y.2 : ℝ)⁻¹) else 0) ≤
            ∑ x ∈ P12 ×ˢ Icc hMin hMax, ∑ y ∈ P12 ×ˢ Icc hMin hMax,
              (if x.2 = y.2 then (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ * ((y.1 : ℝ)⁻¹ * (y.2 : ℝ)⁻¹) else 0) := by
          have hps : phSet ⊆ P12 ×ˢ Icc hMin hMax := by
            intro ph hph; obtain ⟨hp, hh⟩ := hph_mem ph hph
            rcases mem_primesIoc.mp (mem_sdiff.mp hp).1 with ⟨_, hp1, hp2⟩
            rcases mem_Icc.mp hh with ⟨hh1, hh2⟩
            have hfl : Nat.floor P1 ≤ ph.1 := (Nat.floor_lt (by linarith)).mpr hp1 |>.le
            have hfh : Nat.floor ((ph.1 : ℝ) * N) ≤ hMax := Nat.floor_mono (by nlinarith)
            exact mem_product.mpr ⟨hp, mem_Icc.mpr ⟨by omega, hh2.trans hfh⟩⟩
          refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg hps
            fun _ _ _ => by split_ifs <;> positivity).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hps fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        refine hstep.trans ?_
        simp_rw [Finset.sum_product]
        have heq : (∑ p₁ ∈ P12, ∑ h₁ ∈ Icc hMin hMax, ∑ p₂ ∈ P12, ∑ h₂ ∈ Icc hMin hMax,
            if h₁ = h₂ then (p₁ : ℝ)⁻¹ * (h₁ : ℝ)⁻¹ * ((p₂ : ℝ)⁻¹ * (h₂ : ℝ)⁻¹) else 0) =
            (∑ h ∈ Icc hMin hMax, ((h : ℝ) ^ 2)⁻¹) * (∑ p ∈ P12, (p : ℝ)⁻¹) ^ 2 := by
          have inner : ∀ p₁ h₁ p₂, (∑ h₂ ∈ Icc hMin hMax,
              if h₁ = h₂ then (p₁ : ℝ)⁻¹ * (h₁ : ℝ)⁻¹ * ((p₂ : ℝ)⁻¹ * (h₂ : ℝ)⁻¹) else 0) =
              if h₁ ∈ Icc hMin hMax then (p₁ : ℝ)⁻¹ * (p₂ : ℝ)⁻¹ * ((h₁ : ℝ) ^ 2)⁻¹ else 0 := by
            intro p₁ h₁ p₂; rw [Finset.sum_ite_eq]; split_ifs; ring; rfl
          simp_rw [inner, sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          refine Finset.sum_congr rfl fun p₂ _ => ?_
          simp [hh₁]; ring
        rw [heq]
        exact mul_le_mul hsq_h (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hP12_inv 2)
          (sq_nonneg _) (by positivity)
      have hKpow : K ^ 30 ≤ K ^ 32 := pow_le_pow_right₀ hK1 (by omega)
      have hTpow : (1 + T) ^ 32 ≤ (1 + T) ^ 33 := pow_le_pow_right₀ (by linarith) (by omega)
      refine h1.trans ((mul_le_mul_of_nonneg_left hni (by positivity)).trans ?_)
      have hmid : (32 : ℝ) ^ 2 *
          (∑ x ∈ phSet, ∑ y ∈ phSet, if x.2 = y.2 then (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ * ((y.1 : ℝ)⁻¹ * (y.2 : ℝ)⁻¹) else 0) *
          (∑ x ∈ phSet, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹) ^ 30 ≤
          (32 : ℝ) ^ 2 * (8 * P1⁻¹ * (cm * (1 + T)) ^ 2) * (3 * cm * K * (1 + T)) ^ 30 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdiag (by positivity))
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hph_sum_inv 30)
          (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) (by positivity)
      calc 4 * (W : ℝ) * _ ≤ 4 * (W : ℝ) * ((32 : ℝ) ^ 2 * (8 * P1⁻¹ * (cm * (1 + T)) ^ 2) *
              (3 * cm * K * (1 + T)) ^ 30) := mul_le_mul_of_nonneg_left hmid (by positivity)
        _ ≤ (4 * (32 : ℝ) ^ 2 * 8 * (3 * cm) ^ 32) * (W : ℝ) * K ^ 32 * (1 + T) ^ 33 * P1⁻¹ := by
            have h9 : (1 : ℝ) ≤ 9 := by norm_num
            have hle : K ^ 30 * (1 + T) ^ 32 ≤ K ^ 32 * (1 + T) ^ 33 :=
              mul_le_mul hKpow hTpow (by positivity) (by positivity)
            have hc : 0 ≤ 4 * (32 : ℝ) ^ 2 * 8 * cm ^ 32 * (W : ℝ) * P1⁻¹ := by positivity
            calc _ = (4 * (32 : ℝ) ^ 2 * 8 * cm ^ 32 * (W : ℝ) * P1⁻¹) * 3 ^ 30 * (K ^ 30 * (1 + T) ^ 32) := by
                  generalize (1 + T) = U; generalize K = k; generalize cm = c; ring
              _ ≤ (4 * (32 : ℝ) ^ 2 * 8 * cm ^ 32 * (W : ℝ) * P1⁻¹) * 3 ^ 32 * (K ^ 32 * (1 + T) ^ 33) := by
                  gcongr <;> norm_num
              _ = _ := by generalize (1 + T) = U; generalize K = k; generalize cm = c; ring
        _ ≤ _ := by
            have h := mul_le_mul_of_nonneg_left hP1_inv'
              (show 0 ≤ 4 * (32 : ℝ) ^ 2 * 8 * (3 * cm) ^ 32 * (W : ℝ) * K ^ 32 * (1 + T) ^ 33 by positivity)
            refine h.trans_eq ?_
            dsimp only [C_h]
            generalize (1 + T) ^ 33 = U; generalize K ^ 32 = k; generalize (3 * cm) ^ 32 = c
            generalize Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) = E; ring
    -- Subcase 2b: distinct p and distinct h
    have hmain : ∑ t ∈ (PHseq.filter (fun t => Function.Injective (Prod.fst ∘ t))).filter
          (fun t => Function.Injective (Prod.snd ∘ t)),
        (∏ i : Fin 32, ((t i).2 : ℝ)⁻¹) *
        ∑ x ∈ Xf, (if (∀ i : Fin 32,
              if i ∈ S_D then (t i).1 ∣ Dof (cOf A B x e) B (t i).2
              else (t i).1 ∣ Lof A B x (cOf A B x e) (t i).2 e) ∧
            ∀ i : Fin 32, (((Dof (cOf A B x e) B (t i).2 *
              Lof A B x (cOf A B x e) (t i).2 e).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S
         then (1 : ℝ) else 0) ≤
        (C_m / (2 : ℝ) ^ 32) * (W : ℝ) * K ^ 32 / Real.log z * (1 + T) ^ 33 *
          Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) := by
      let C_in : ℝ := Cs33 * Cs32 * (3 * Real.exp 1 * cMert3 * 37) * Real.exp (32 * (cMert2 + 1))
      have hC_in_nn : 0 ≤ C_in := by
        have := Cs33_B0_33_spec.1; have := Cs32_B0_32_spec.1; have := cMert3_pos; positivity
      have h1 : ∀ t ∈ (PHseq.filter (fun t => Function.Injective (Prod.fst ∘ t))).filter
            (fun t => Function.Injective (Prod.snd ∘ t)),
          ∑ x ∈ Xf, (if (∀ i : Fin 32,
                if i ∈ S_D then (t i).1 ∣ Dof (cOf A B x e) B (t i).2
                else (t i).1 ∣ Lof A B x (cOf A B x e) (t i).2 e) ∧
              ∀ i : Fin 32, (((Dof (cOf A B x e) B (t i).2 *
                Lof A B x (cOf A B x e) (t i).2 e).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S
           then (1 : ℝ) else 0) ≤
          Real.exp ((6 / 5 : ℝ) * Real.log 2 * 32 * S) *
            C_in * ((W : ℝ) / Real.log z) * (1 + T) *
            (∏ i : Fin 32, ((t i).1 : ℝ)⁻¹) * Real.exp (-(99 / 100 : ℝ) * 32 * S) := by
        intro t ht
        rcases mem_filter.mp ht with ⟨ht1, hhinj⟩; rcases mem_filter.mp ht1 with ⟨htP, hpinj⟩
        have htm : ∀ i, t i ∈ phSet := Fintype.mem_piFinset.mp htP
        have hlt_h : ∀ i, ((t i).2 : ℝ) < R0 := fun i => by
          obtain ⟨hp, hh⟩ := hph_mem _ (htm i)
          have hp2 := (mem_primesIoc.mp (mem_sdiff.mp hp).1).2.2
          have hh2 : ((t i).2 : ℝ) ≤ ((t i).1 : ℝ) * N :=
            (by exact_mod_cast (mem_Icc.mp hh).2 : ((t i).2 : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
          nlinarith
        -- Majorize 1_{ω ≤ 1.2 S ∀ i} by 2^{1.2 * 32 * S} * (1/2)^{|J'|}
        let Xgood := (Ico W (W + W)).filter (fun x => isZFree z x ∧ Nat.Coprime x B ∧
          ∀ i : Fin 32, if i ∈ S_D then (t i).1 ∣ Dof (cOf A B x e) B (t i).2
            else (t i).1 ∣ Lof A B x (cOf A B x e) (t i).2 e)
        have hmaj : ∑ x ∈ Xf, (if (∀ i : Fin 32,
                if i ∈ S_D then (t i).1 ∣ Dof (cOf A B x e) B (t i).2
                else (t i).1 ∣ Lof A B x (cOf A B x e) (t i).2 e) ∧
              ∀ i : Fin 32, (((Dof (cOf A B x e) B (t i).2 *
                Lof A B x (cOf A B x e) (t i).2 e).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S
            then (1 : ℝ) else 0) ≤
            Real.exp ((6 / 5 : ℝ) * Real.log 2 * 32 * S) *
              ∑ x ∈ Xgood, ((1 / 2 : ℝ)) ^ ((L_set.filter (fun l =>
                ∃ i : Fin 32, l ∣ Dof (cOf A B x e) B (t i).2 *
                  Lof A B x (cOf A B x e) (t i).2 e)).card) := by
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hsub : Xf.filter (fun x => (∀ i : Fin 32,
                if i ∈ S_D then (t i).1 ∣ Dof (cOf A B x e) B (t i).2
                else (t i).1 ∣ Lof A B x (cOf A B x e) (t i).2 e) ∧
              ∀ i : Fin 32, (((Dof (cOf A B x e) B (t i).2 *
                Lof A B x (cOf A B x e) (t i).2 e).primeFactors ∩ primesIoc R0 z).card : ℝ) ≤ (6 / 5 : ℝ) * S) ⊆ Xgood := fun x hx => by
            simp only [Xf, Xgood, mem_filter] at hx ⊢; exact ⟨hx.1.1, hx.1.2.1, hx.1.2.2, hx.2.1⟩
          refine (Finset.sum_le_sum fun x hx => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
          rcases mem_filter.mp hx with ⟨hxX, _, hom⟩
          rcases mem_filter.mp hxX with ⟨hxI, _, hxB⟩
          set J' := L_set.filter (fun l => ∃ i : Fin 32, l ∣ Dof (cOf A B x e) B (t i).2 *
            Lof A B x (cOf A B x e) (t i).2 e)
          have hJ_sub : J' ⊆ univ.biUnion (fun i : Fin 32 =>
              (Dof (cOf A B x e) B (t i).2 * Lof A B x (cOf A B x e) (t i).2 e).primeFactors ∩ primesIoc R0 z) := by
            intro l hl; rcases mem_filter.mp hl with ⟨hlL, i, hdi⟩
            have hpr := (mem_primesIoc.mp (mem_sdiff.mp hlL).1).1
            have hD1 : 1 ≤ Dof (cOf A B x e) B (t i).2 := by
              have hc1 := (cOf_spec hB (hcopAB.mul_left hxB) e).1; dsimp [Dof]; omega
            have hL1 : 1 ≤ Lof A B x (cOf A B x e) (t i).2 e :=
              Lof_pos hB hA (le_trans hW_ge (mem_Ico.mp hxI).1) (hcopAB.mul_left hxB) he
            exact mem_biUnion.mpr ⟨i, mem_univ _, mem_inter.mpr
              ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdi, (Nat.mul_pos hD1 hL1).ne'⟩, (mem_sdiff.mp hlL).1⟩⟩
          have hJ_le : (J'.card : ℝ) ≤ (6 / 5 : ℝ) * 32 * S := by
            calc (J'.card : ℝ) ≤ ∑ i : Fin 32,
                  (((Dof (cOf A B x e) B (t i).2 * Lof A B x (cOf A B x e) (t i).2 e).primeFactors ∩
                    primesIoc R0 z).card : ℝ) := by
                  exact_mod_cast (Finset.card_le_card hJ_sub).trans Finset.card_biUnion_le
              _ ≤ ∑ _i : Fin 32, (6 / 5 : ℝ) * S := Finset.sum_le_sum fun i _ => hom i
              _ = (6 / 5 : ℝ) * 32 * S := by simp; ring
          have hpow : ((1 / 2 : ℝ)) ^ J'.card = Real.exp (-(J'.card : ℝ) * Real.log 2) := by
            rw [one_div, inv_pow, show -(J'.card : ℝ) * Real.log 2 = -((J'.card : ℝ) * Real.log 2) by ring,
              Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
          rw [hpow, ← Real.exp_add]
          exact Real.one_le_exp (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
        have htup := sec6_distinct_tuple_bound hA hB hcopAB he hR0 hR0z hT1 hS0 h2T hE_pr hE_card
          hAB_free hP12_pr hS_mert hW_ge hW_range hB_range
          (fun i => (t i).1) (fun i => (t i).2) (fun i => (hph_mem _ (htm i)).1) hpinj hhinj hlt_h S_D
        refine hmaj.trans ((mul_le_mul_of_nonneg_left htup (by positivity)).trans_eq ?_)
        dsimp [C_in]; ring
      let B0 : ℝ := C_in * ((W : ℝ) / Real.log z) * (1 + T) *
        Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S)
      have hB0_nn : 0 ≤ B0 := by positivity
      calc _ ≤ ∑ t ∈ (PHseq.filter (fun t => Function.Injective (Prod.fst ∘ t))).filter
              (fun t => Function.Injective (Prod.snd ∘ t)),
            B0 * ∏ i : Fin 32, ((t i).1 : ℝ)⁻¹ * ((t i).2 : ℝ)⁻¹ :=
          Finset.sum_le_sum fun t ht =>
            (mul_le_mul_of_nonneg_left (h1 t ht) (Finset.prod_nonneg fun _ _ => by positivity)).trans_eq (by
              rw [Finset.prod_mul_distrib]
              have hexp : Real.exp ((6 / 5 : ℝ) * Real.log 2 * 32 * S) * Real.exp (-(99 / 100 : ℝ) * 32 * S) =
                  Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) := by
                rw [← Real.exp_add]; congr 1; ring
              dsimp only [B0]; rw [← hexp]; ring)
        _ = B0 * ∑ t ∈ (PHseq.filter (fun t => Function.Injective (Prod.fst ∘ t))).filter
              (fun t => Function.Injective (Prod.snd ∘ t)),
            ∏ i : Fin 32, ((t i).1 : ℝ)⁻¹ * ((t i).2 : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ B0 * ∑ t ∈ PHseq, ∏ i : Fin 32, ((t i).1 : ℝ)⁻¹ * ((t i).2 : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              ((filter_subset _ _).trans (filter_subset _ _)) fun _ _ _ => by positivity) hB0_nn
        _ = B0 * (∑ ph ∈ phSet, (ph.1 : ℝ)⁻¹ * (ph.2 : ℝ)⁻¹) ^ 32 := by
            dsimp only [PHseq]; rw [sum_piFinset_const (f := fun ph : ℕ × ℕ => (ph.1 : ℝ)⁻¹ * (ph.2 : ℝ)⁻¹)]
        _ ≤ B0 * (3 * cm * K * (1 + T)) ^ 32 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              (Finset.sum_nonneg fun _ _ => by positivity) hph_sum_inv 32) hB0_nn
        _ = _ := by
          dsimp only [B0, C_m, C_in]
          generalize (1 + T) = U; generalize K = k; generalize cm = c
          generalize Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) = E; ring
    refine (add_le_add hrep_h hmain).trans_eq ?_
    generalize C_h = ch; generalize C_m = cmv
    generalize (1 + T) ^ 33 = U; generalize K ^ 32 = k
    generalize Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) = E; ring
  have hpart2 : ∑ x ∈ Xf, ∑ p ∈ Pseq.filter (fun p => Function.Injective p),
        ∏ i : Fin 32, gPrime A B e R0 z N S x (p i) ≤
      (C_h + C_m) * (W : ℝ) * K ^ 32 / Real.log z * (1 + T) ^ 33 *
        Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) := by
    refine hswap.trans ((Finset.sum_le_sum hSD_bd).trans ?_)
    rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; apply le_of_eq
    generalize C_h = ch; generalize C_m = cmv
    generalize (1 + T) ^ 33 = U; generalize K ^ 32 = k
    generalize Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) = E; ring
  have hsum := add_le_add hpart1 hpart2
  have hextra : 0 ≤ (W : ℝ) * K ^ 32 / Real.log z * (1 + T) ^ 33 *
      Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) := by positivity
  refine hsum.trans ?_
  have hid : (C_p + C_h + C_m + 1) * (W : ℝ) * K ^ 32 / Real.log z * (1 + T) ^ 33 *
      Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) =
      (C_p * (W : ℝ) * K ^ 32 / Real.log z * (1 + T) ^ 33 *
        Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) +
      (C_h + C_m) * (W : ℝ) * K ^ 32 / Real.log z * (1 + T) ^ 33 *
        Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S)) +
      (W : ℝ) * K ^ 32 / Real.log z * (1 + T) ^ 33 *
        Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) := by
    generalize C_p = cp; generalize C_h = ch; generalize C_m = cmv
    generalize (1 + T) ^ 33 = U; generalize K ^ 32 = k
    generalize Real.exp (-((99 / 100 : ℝ) - (6 / 5 : ℝ) * Real.log 2) * 32 * S) = E; ring
  rw [hid]; exact le_add_of_nonneg_right hextra

end Erdos25Agxd3y.Sec6
