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

public import Erdos25Agxd3y.Sec3
public import Erdos25Agxd3y.Sec5
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 4: Constant High Digit and the Orientation-Coin Argument

This module formalizes Section 4 of `25/agxd3y`, handling a valid comparison `c` at large step
`s = c.stepOf J ≥ S4(θ, D₀)` (including the terminal comparison `c = .term`) when the high-digit
pivot index satisfies `r < j(w)^{1/10}`:
1. Above `W_seg = w^{exp(j^{1/10})}`, the high residue word of `a_q` is constant (`b_com : Bool`).
2. The short segment `P_seg = primesIoc w W_seg` carries `> 3 j^{1/10}` primes with `π`-probability
   `≤ exp(2 cMert2 - j^{1/10})`.
3. Over gaps `i ∈ {1, ..., ⌊s/2⌋}`, the joint law of `(S_d, ω)` factorizes into a gap skeleton
   and independent fair orientation coins `ε : Fin J → Bool` on canonical `(S_d, ω)` pairs of
   matching digit `b_com`.
4. The active pair set `A(sk)` satisfies `|A(sk)| < c_pair s^{7/30}` with probability
   `≤ exp(-c_pair s^{7/30})`.
5. Conditioning on the skeleton, `b_com`, and the short-segment 0-subset `seg0 ⊆ S_d ∩ P_seg`,
   the orientation coins in `A(sk)` are uniquely determined in increasing gap order by monotonicity
   and failure of earlier regular windows, giving `2^{-|A(sk)|}` per `seg0`.
-/

@[expose] public section

open scoped BigOperators Classical
open Finset Erdos25Arith Erdos25Agxd3y.Mertens Erdos25Agxd3y.Sec2 Erdos25Agxd3y.Sec3 Erdos25Agxd3y.Sec5

namespace Erdos25Agxd3y.Sec4

/-! ### 1. Constant-digit representation above the pivot -/

/-- Reconstructed high pattern on `S`: `seg0` records the `0`-primes inside `Pseg`, the remaining
primes of `S ∩ Pseg` get `1`, and all primes of `S \ Pseg` share the common digit `b_com`. -/
def guessedHiPat (Pseg : Finset ℕ) (b_com : Bool) (S seg0 : Finset ℕ) : Finset ℕ × Finset ℕ :=
  if b_com then
    (seg0, ((S ∩ Pseg) \ seg0) ∪ (S \ Pseg))
  else
    (seg0 ∪ (S \ Pseg), (S ∩ Pseg) \ seg0)

lemma guessedHiPat_mono {Pseg : Finset ℕ} {b_com : Bool} {S₁ S₂ seg0 : Finset ℕ}
    (h : S₁ ⊆ S₂) :
    patLe (guessedHiPat Pseg b_com S₁ seg0) (guessedHiPat Pseg b_com S₂ seg0) := by
  have h1 : (S₁ ∩ Pseg) \ seg0 ⊆ (S₂ ∩ Pseg) \ seg0 :=
    sdiff_subset_sdiff (fun x hx => mem_inter.mpr ⟨h (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩) Subset.rfl
  have h2 : S₁ \ Pseg ⊆ S₂ \ Pseg := sdiff_subset_sdiff h Subset.rfl
  cases b_com <;> simp only [guessedHiPat, patLe, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨union_subset_union Subset.rfl h2, h1⟩
  · exact ⟨Subset.rfl, union_subset_union h1 h2⟩

/-- When the pivot index of `(S0, S1)` is strictly below `L`, `resPat S r` is recovered by
`guessedHiPat` with `Pseg = primesIoc w (w ^ exp L)` for some common digit `b_com : Bool`. -/
lemma resPat_eq_guessedHiPat_of_low_pivot {w X L : ℝ} (hw : 2 ≤ w) (hwX : w ≤ X)
    {S : Finset ℕ} (hS : S ⊆ primesIoc w X) {r : ℤ}
    (hbin : ∀ p ∈ S, r ≡ 0 [ZMOD (p : ℤ)] ∨ r ≡ 1 [ZMOD (p : ℤ)])
    (hr : (highPivotIndex w
        (S.filter (fun p : ℕ => r ≡ 0 [ZMOD (p : ℤ)]))
        (S.filter (fun p : ℕ => r ≡ 1 [ZMOD (p : ℤ)])) : ℝ) < L) :
    let Pseg := primesIoc w (w ^ Real.exp L)
    let seg0 := S.filter (fun p : ℕ => r ≡ 0 [ZMOD (p : ℤ)]) ∩ Pseg
    seg0 ⊆ S ∩ Pseg ∧
    ∃ b_com : Bool, resPat S r = guessedHiPat Pseg b_com S seg0 := by
  intro Pseg seg0
  set S0 := S.filter (fun p : ℕ => r ≡ 0 [ZMOD (p : ℤ)])
  set S1 := S.filter (fun p : ℕ => r ≡ 1 [ZMOD (p : ℤ)])
  have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun p hp0 hp1 => by
    have hpr := primesIoc_prime (hS (mem_filter.mp hp0).1)
    have h01 : (0 : ℤ) ≡ 1 [ZMOD (p : ℤ)] := (mem_filter.mp hp0).2.symm.trans (mem_filter.mp hp1).2
    have hd : (p : ℤ) ∣ 1 := by
      have := Int.modEq_iff_dvd.mp h01; simpa using this
    exact hpr.not_dvd_one (Int.natCast_dvd_natCast.mp hd)
  have hcov : S0 ∪ S1 = S := by
    ext p; simp only [S0, S1, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp; rcases hbin p hp with h | h <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, h⟩]
  have hnot0 : ∀ p, p ∈ S1 ↔ p ∈ S ∧ p ∉ S0 := fun p => by
    constructor
    · intro hp; exact ⟨hcov ▸ mem_union_right _ hp, Finset.disjoint_right.mp hdisj hp⟩
    · rintro ⟨hp, hn⟩
      rw [← hcov] at hp; exact (mem_union.mp hp).resolve_left hn
  have hseg_sub : seg0 ⊆ S ∩ Pseg := fun x hx => mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩
  refine ⟨hseg_sub, ?_⟩
  have hcase_false : S1 ⊆ Pseg → resPat S r = guessedHiPat Pseg false S seg0 := by
    intro h1P
    simp only [resPat, guessedHiPat, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
    constructor
    · ext p; simp only [S0, S1, seg0, mem_filter, mem_union, mem_inter, mem_sdiff] at h1P hcov ⊢
      constructor
      · intro hp
        by_cases hpP : p ∈ Pseg
        · exact Or.inl ⟨hp, hpP⟩
        · exact Or.inr ⟨hp.1, hpP⟩
      · rintro (⟨hp, _⟩ | ⟨hp, hpP⟩)
        · exact hp
        · by_contra hn
          have : p ∈ S1 := (hnot0 p).mpr ⟨hp, by simpa [S0] using hn⟩
          exact hpP (h1P this)
    · ext p; simp only [mem_sdiff, mem_inter]
      constructor
      · intro hp
        have hp' : p ∈ S1 := hp
        exact ⟨⟨(hnot0 p).mp hp' |>.1, h1P hp'⟩, fun h => (hnot0 p).mp hp' |>.2 (mem_inter.mp h).1⟩
      · rintro ⟨⟨hpS, hpP⟩, hns⟩
        refine (hnot0 p).mpr ⟨hpS, fun h0 => hns (mem_inter.mpr ⟨h0, hpP⟩)⟩
  have hcase_true : S0 ⊆ Pseg → resPat S r = guessedHiPat Pseg true S seg0 := by
    intro h0P
    simp only [resPat, guessedHiPat, ↓reduceIte, Prod.mk.injEq]
    constructor
    · ext p; simp only [seg0, mem_inter]
      exact ⟨fun h => ⟨h, h0P h⟩, fun h => h.1⟩
    · ext p; simp only [mem_union, mem_sdiff, mem_inter]
      constructor
      · intro hp
        have hp' := (hnot0 p).mp hp
        by_cases hpP : p ∈ Pseg
        · exact Or.inl ⟨⟨hp'.1, hpP⟩, fun h => hp'.2 (mem_inter.mp h).1⟩
        · exact Or.inr ⟨hp'.1, hpP⟩
      · rintro (⟨⟨hpS, hpP⟩, hns⟩ | ⟨hpS, hpP⟩)
        · exact (hnot0 p).mpr ⟨hpS, fun h0 => hns (mem_inter.mpr ⟨h0, hpP⟩)⟩
        · exact (hnot0 p).mpr ⟨hpS, fun h0 => hpP (h0P h0)⟩
  by_cases h0 : S0.Nonempty
  · by_cases h1 : S1.Nonempty
    · have hb := highPivotIndex_bounds hw hwX ((filter_subset _ _).trans hS)
        ((filter_subset _ _).trans hS) h0 h1
      dsimp only at hb
      have hw1 : 1 ≤ w := by linarith only [hw]
      have hmin_le : ((min (S0.max' h0) (S1.max' h1) : ℕ) : ℝ) ≤ w ^ Real.exp L :=
        hb.2.1.trans (Real.rpow_le_rpow_of_exponent_le hw1 (Real.exp_le_exp.mpr hr.le))
      rcases le_total (S0.max' h0) (S1.max' h1) with hle | hle
      · refine ⟨true, hcase_true fun p hp => ?_⟩
        have hpm := mem_primesIoc.mp (hS (mem_filter.mp hp).1)
        refine mem_primesIoc.mpr ⟨hpm.1, hpm.2.1, ?_⟩
        have hp_le : (p : ℝ) ≤ (S0.max' h0 : ℝ) := by exact_mod_cast Finset.le_max' S0 p hp
        rw [min_eq_left hle] at hmin_le
        exact hp_le.trans hmin_le
      · refine ⟨false, hcase_false fun p hp => ?_⟩
        have hpm := mem_primesIoc.mp (hS (mem_filter.mp hp).1)
        refine mem_primesIoc.mpr ⟨hpm.1, hpm.2.1, ?_⟩
        have hp_le : (p : ℝ) ≤ (S1.max' h1 : ℝ) := by exact_mod_cast Finset.le_max' S1 p hp
        rw [min_eq_right hle] at hmin_le
        exact hp_le.trans hmin_le
    · rw [Finset.not_nonempty_iff_eq_empty] at h1
      exact ⟨false, hcase_false (by rw [h1]; exact empty_subset _)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at h0
    exact ⟨true, hcase_true (by rw [h0]; exact empty_subset _)⟩

/-! ### 2. Short-segment `π`-measure upper bound -/

/-- `π`-probability that `S_d` hits the short segment `(w, w^{exp L}]` more than `3 L` times. -/
lemma piWeight_short_seg_tail {w X L : ℝ} (hw : 2 ≤ w) (hL : 0 ≤ L)
    (hWX : w ^ Real.exp L ≤ X) :
    let Phi := primesIoc w X
    let Pseg := primesIoc w (w ^ Real.exp L)
    ∑ S ∈ Phi.powerset.filter (fun S : Finset ℕ => 3 * L < ((S ∩ Pseg).card : ℝ)), piWeight Phi S ≤
      Real.exp (2 * cMert2 - L) := by
  intro Phi Pseg
  have hPhi_pr : ∀ p ∈ Phi, Nat.Prime p := fun _ hp => primesIoc_prime hp
  have hw1 : 1 ≤ w := by linarith only [hw]
  have hw_pos : 0 < w := by linarith only [hw]
  have hlw_pos : 0 < Real.log w := Real.log_pos (by linarith only [hw])
  have hwW : w ≤ w ^ Real.exp L := by
    conv_lhs => rw [← Real.rpow_one w]
    exact Real.rpow_le_rpow_of_exponent_le hw1 (Real.one_le_exp hL)
  have hsub : Pseg ⊆ Phi := primesIoc_mono le_rfl hWX
  have hfilt : Phi.powerset.filter (fun S : Finset ℕ => 3 * L < ((S ∩ Pseg).card : ℝ)) ⊆
      Phi.powerset.filter (fun S : Finset ℕ => 3 * L ≤ ((S ∩ Pseg).card : ℝ)) :=
    fun S hS => mem_filter.mpr ⟨(mem_filter.mp hS).1, (mem_filter.mp hS).2.le⟩
  have hch := piWeight_chernoff_upper_sub hPhi_pr hsub (t := 1) (k := 3 * L) (by norm_num)
  have hsum_bd := (sum_inv_primes_Ioc_bounds hw hwW).2
  have hlog_eq : Real.log (Real.log (w ^ Real.exp L) / Real.log w) = L := by
    rw [Real.log_rpow hw_pos, mul_div_cancel_right₀ _ hlw_pos.ne', Real.log_exp]
  rw [hlog_eq] at hsum_bd
  have he1 : 0 ≤ Real.exp 1 - 1 ∧ Real.exp 1 - 1 ≤ 2 :=
    ⟨by linarith only [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)],
     by linarith only [Real.exp_one_lt_d9]⟩
  have hsum_nn : 0 ≤ ∑ p ∈ Pseg, (p : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
  refine (Finset.sum_le_sum_of_subset_of_nonneg hfilt fun S hS _ =>
    piWeight_nonneg hPhi_pr (mem_powerset.mp (mem_filter.mp hS).1)).trans (hch.trans ?_)
  apply Real.exp_le_exp.mpr
  nlinarith only [hsum_bd, he1.1, he1.2, hsum_nn]

/-! ### 3. Skeleton-orientation factorization over disjoint gaps -/

/-- Generic single-coordinate factorization on `Fintype.piFinset`. -/
lemma sum_piFinset_split_at {α : Type*} [DecidableEq α] {J : ℕ}
    (D : Fin J → Finset α) (W : Fin J → α → ℝ) (a : Fin J)
    (hWa : ∑ x ∈ D a, W a x = 1) (g : α → (Fin J → α) → ℝ)
    (hinv : ∀ x f t, g x (Function.update f a t) = g x f) :
    ∑ f ∈ Fintype.piFinset D, (∏ i : Fin J, W i (f i)) * g (f a) f =
      ∑ x ∈ D a, W a x * ∑ f ∈ Fintype.piFinset D, (∏ i : Fin J, W i (f i)) * g x f := by
  have hdecomp : ∀ x ∈ D a,
      ∑ f ∈ (Fintype.piFinset D).filter (fun f => f a = x), (∏ i : Fin J, W i (f i)) * g x f =
        W a x * ∑ f ∈ Fintype.piFinset D, (∏ i : Fin J, W i (f i)) * g x f := by
    intro x hx
    have hsplit_all : ∑ f ∈ Fintype.piFinset D, (∏ i : Fin J, W i (f i)) * g x f =
        ∑ y ∈ D a, ∑ f ∈ (Fintype.piFinset D).filter (fun f => f a = y),
          (∏ i : Fin J, W i (f i)) * g x f :=
      (Finset.sum_fiberwise_of_maps_to (fun f hf => Fintype.mem_piFinset.mp hf a) _).symm
    have hrel : ∀ y ∈ D a,
        (∑ f ∈ (Fintype.piFinset D).filter (fun f => f a = y), (∏ i : Fin J, W i (f i)) * g x f) * W a x =
          (∑ f ∈ (Fintype.piFinset D).filter (fun f => f a = x), (∏ i : Fin J, W i (f i)) * g x f) * W a y := by
      intro y hy
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_nbij' (fun f => Function.update f a x) (fun f => Function.update f a y) ?_ ?_ ?_ ?_ ?_
      · intro f hf
        rcases mem_filter.mp hf with ⟨hfd, _⟩
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, Function.update_self a x f⟩
        by_cases hia : i = a
        · subst hia; simpa using hx
        · simpa [hia] using Fintype.mem_piFinset.mp hfd i
      · intro f hf
        rcases mem_filter.mp hf with ⟨hfd, _⟩
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, Function.update_self a y f⟩
        by_cases hia : i = a
        · subst hia; simpa using hy
        · simpa [hia] using Fintype.mem_piFinset.mp hfd i
      · intro f hf
        ext i; by_cases hia : i = a
        · subst hia; simpa using (mem_filter.mp hf).2.symm
        · simp [hia]
      · intro f hf
        ext i; by_cases hia : i = a
        · subst hia; simpa using (mem_filter.mp hf).2.symm
        · simp [hia]
      · intro f hf
        have hfa : f a = y := (mem_filter.mp hf).2
        have hprod1 : ∏ i : Fin J, W i (f i) = W a y * ∏ i ∈ univ.erase a, W i (f i) := by
          rw [← Finset.mul_prod_erase univ _ (mem_univ a), hfa]
        have hprod2 : ∏ i : Fin J, W i (Function.update f a x i) = W a x * ∏ i ∈ univ.erase a, W i (f i) := by
          rw [← Finset.mul_prod_erase univ _ (mem_univ a), Function.update_self]
          exact congrArg (W a x * ·) (Finset.prod_congr rfl fun i hi => by
            rw [Function.update_of_ne (mem_erase.mp hi).1])
        rw [hprod1, hprod2, hinv]; ring
    rw [hsplit_all, Finset.mul_sum]
    calc _ = (∑ f ∈ (Fintype.piFinset D).filter (fun f => f a = x),
              (∏ i : Fin J, W i (f i)) * g x f) * ∑ y ∈ D a, W a y := by rw [hWa, mul_one]
      _ = ∑ y ∈ D a, (∑ f ∈ (Fintype.piFinset D).filter (fun f => f a = x),
              (∏ i : Fin J, W i (f i)) * g x f) * W a y := Finset.mul_sum ..
      _ = ∑ y ∈ D a, W a x * ∑ f ∈ (Fintype.piFinset D).filter (fun f => f a = y),
              (∏ i : Fin J, W i (f i)) * g x f :=
            Finset.sum_congr rfl fun y hy => by rw [← hrel y hy, mul_comm]
  calc _ = ∑ x ∈ D a, ∑ f ∈ (Fintype.piFinset D).filter (fun f => f a = x),
            (∏ i : Fin J, W i (f i)) * g (f a) f :=
          (Finset.sum_fiberwise_of_maps_to (fun f hf => Fintype.mem_piFinset.mp hf a) _).symm
    _ = ∑ x ∈ D a, ∑ f ∈ (Fintype.piFinset D).filter (fun f => f a = x),
            (∏ i : Fin J, W i (f i)) * g x f :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]
    _ = _ := Finset.sum_congr rfl hdecomp

/-- Splitting a uniform sum over `ε : Fin J → Bool` at coordinate `a`. -/
lemma sum_bool_fn_split_at {J : ℕ} (a : Fin J) (g : (Fin J → Bool) → ℝ) :
    ∑ ε : Fin J → Bool, ((1 : ℝ) / 2) ^ J * g ε =
      ∑ ε : Fin J → Bool, ((1 : ℝ) / 2) ^ J *
        (((1 : ℝ) / 2) * g (Function.update ε a false) +
         ((1 : ℝ) / 2) * g (Function.update ε a true)) := by
  have hpi : Fintype.piFinset (fun _ : Fin J => (univ : Finset Bool)) = univ := by
    ext f; simp
  have hW : (∏ _i : Fin J, ((1 : ℝ) / 2)) = ((1 : ℝ) / 2) ^ J := by
    rw [Finset.prod_const, card_univ, Fintype.card_fin]
  have hsum1 : ∑ _x ∈ (univ : Finset Bool), ((1 : ℝ) / 2) = 1 := by norm_num
  have hsp := sum_piFinset_split_at (fun _ : Fin J => (univ : Finset Bool))
    (fun _ _ => ((1 : ℝ) / 2)) a hsum1 (fun x ε => g (Function.update ε a x))
    (fun x ε t => by rw [Function.update_idem])
  simp only [hpi, hW, Function.update_eq_self] at hsp
  rw [hsp, Fintype.sum_bool, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ε _ => by ring

/-- Splitting a `piWeight` sum over a subset `A ⊆ P`. -/
lemma sum_piWeight_split {P A : Finset ℕ} (hAP : A ⊆ P) (g : Finset ℕ → ℝ) :
    ∑ S ∈ P.powerset, piWeight P S * g S =
      ∑ S_rem ∈ (P \ A).powerset, piWeight (P \ A) S_rem *
        ∑ S_a ∈ A.powerset, piWeight A S_a * g (S_rem ∪ S_a) := by
  have hhd : Disjoint (P \ A) A := disjoint_sdiff_self_left
  have hun : (P \ A) ∪ A = P := sdiff_union_of_subset hAP
  rw [show ∑ S_rem ∈ (P \ A).powerset, piWeight (P \ A) S_rem *
        ∑ S_a ∈ A.powerset, piWeight A S_a * g (S_rem ∪ S_a) =
      ∑ p ∈ (P \ A).powerset ×ˢ A.powerset,
        (piWeight (P \ A) p.1 * piWeight A p.2) * g (p.1 ∪ p.2) by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun S_rem _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S_a _ => by ring]
  refine Finset.sum_nbij' (fun S => (S \ A, S ∩ A)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    exact mem_product.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hS) Subset.rfl),
      mem_powerset.mpr inter_subset_right⟩
  · intro p hp
    rcases mem_product.mp hp with ⟨h1, h2⟩
    exact mem_powerset.mpr ((union_subset_union (mem_powerset.mp h1) (mem_powerset.mp h2)).trans hun.le)
  · intro S _; exact sdiff_union_inter S A
  · intro p hp
    rcases mem_product.mp hp with ⟨h1, h2⟩
    have h1' := mem_powerset.mp h1
    have h2' := mem_powerset.mp h2
    ext x
    · simp only [mem_sdiff, mem_union]
      have hx1 : x ∈ p.1 → x ∉ A := fun hx => Finset.disjoint_left.mp hhd (h1' hx)
      have hx2 : x ∈ p.2 → x ∈ A := fun hx => h2' hx
      tauto
    · simp only [mem_inter, mem_union]
      have hx1 : x ∈ p.1 → x ∉ A := fun hx => Finset.disjoint_left.mp hhd (h1' hx)
      have hx2 : x ∈ p.2 → x ∈ A := fun hx => h2' hx
      tauto
  · intro S hS
    have h1 : S \ A ⊆ P \ A := sdiff_subset_sdiff (mem_powerset.mp hS) Subset.rfl
    have h2 : S ∩ A ⊆ A := inter_subset_right
    dsimp only
    rw [sdiff_union_inter]
    conv_lhs => rw [← hun, ← sdiff_union_inter S A]
    rw [piWeight_disjoint_union hhd h1 h2, sdiff_union_inter]

/-- `piWeight` of a singleton `{p}` inside `I` equals `(p - 1)⁻¹ * ∏_{q ∈ I} (1 - q⁻¹)`. -/
lemma piWeight_singleton {I : Finset ℕ} {p : ℕ} (hp : p ∈ I) (hp2 : 2 ≤ p) :
    piWeight I {p} = ((p : ℝ) - 1)⁻¹ * ∏ q ∈ I, (1 - (q : ℝ)⁻¹) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hpm_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp2_r]
  have hfac : ∏ q ∈ I, (1 - (q : ℝ)⁻¹) = (1 - (p : ℝ)⁻¹) * ∏ q ∈ I \ {p}, (1 - (q : ℝ)⁻¹) := by
    rw [sdiff_singleton_eq_erase, Finset.mul_prod_erase I (fun q => 1 - (q : ℝ)⁻¹) hp]
  rw [hfac, piWeight, indepWeight, Finset.prod_singleton, ← mul_assoc]
  congr 1
  field_simp [hp_pos.ne', hpm_pos.ne']

/-- Joint domain for a single gap: `(S_d ∩ I, ω_k)`. -/
def GapDom (I T : Finset ℕ) : Finset (Finset ℕ × PropState) :=
  I.powerset ×ˢ propDom T

/-- Joint probability weight on a single gap. -/
noncomputable def gapW (k : ℕ) (I T : Finset ℕ) (x : Finset ℕ × PropState) : ℝ :=
  piWeight I x.1 * propW k T x.2

/-- Canonical ordered pair `({p}, some (p', b))` with `p, p' ∈ T` and `p < p'`. -/
def isCanonPair (T : Finset ℕ) (b : Bool) (x : Finset ℕ × PropState) : Prop :=
  match x.2 with
  | some (p', b') => b' = b ∧ p' ∈ T ∧ ∃ p ∈ T, p < p' ∧ x.1 = {p}
  | none => False

/-- Reverse ordered pair `({p}, some (p', b))` with `p, p' ∈ T` and `p' < p`. -/
def isRevPair (T : Finset ℕ) (b : Bool) (x : Finset ℕ × PropState) : Prop :=
  match x.2 with
  | some (p', b') => b' = b ∧ p' ∈ T ∧ ∃ p ∈ T, p' < p ∧ x.1 = {p}
  | none => False

/-- Swap the singleton prime and proposal prime of a gap state. -/
noncomputable def flipPair (x : Finset ℕ × PropState) : Finset ℕ × PropState :=
  match x.2 with
  | some (p', b') => if h : x.1.Nonempty then ({p'}, some (x.1.min' h, b')) else x
  | none => x

/-- Apply an orientation coin `ori` to a skeleton gap state. -/
noncomputable def realizeGap (T : Finset ℕ) (b : Bool) (x : Finset ℕ × PropState) (ori : Bool) :
    Finset ℕ × PropState :=
  if isCanonPair T b x ∧ ori then flipPair x else x

/-- Skeleton domain for a single gap (dropping reverse pairs). -/
noncomputable def skelDom (I T : Finset ℕ) (b : Bool) : Finset (Finset ℕ × PropState) :=
  (GapDom I T).filter (fun x => ¬ isRevPair T b x)

/-- Skeleton probability weight (doubling canonical pairs). -/
noncomputable def skelW (k : ℕ) (I T : Finset ℕ) (b : Bool) (x : Finset ℕ × PropState) : ℝ :=
  if isCanonPair T b x then 2 * gapW k I T x else gapW k I T x

/-- Both primes involved in a gap state (when `x` is a pair, `{p, p'}`). -/
def bothPrimes (x : Finset ℕ × PropState) : Finset ℕ :=
  match x.2 with
  | some (p', _) => insert p' x.1
  | none => x.1

lemma gapW_nonneg {k : ℕ} (hk : 1 ≤ k) {I T : Finset ℕ} (hTI : T ⊆ I)
    (hI : ∀ p ∈ I, Nat.Prime p) {x : Finset ℕ × PropState} (hx : x ∈ GapDom I T) :
    0 ≤ gapW k I T x :=
  mul_nonneg (piWeight_nonneg hI (mem_powerset.mp (mem_product.mp hx).1))
    (propW_nonneg hk (fun p hp => (hI p (hTI hp)).two_le) x.2)

lemma skelW_nonneg {k : ℕ} (hk : 1 ≤ k) {I T : Finset ℕ} (hTI : T ⊆ I)
    (hI : ∀ p ∈ I, Nat.Prime p) {b : Bool} {x : Finset ℕ × PropState} (hx : x ∈ skelDom I T b) :
    0 ≤ skelW k I T b x := by
  have hg := gapW_nonneg hk hTI hI (mem_filter.mp hx).1
  unfold skelW; split_ifs <;> linarith

lemma isCanonPair_not_rev {T : Finset ℕ} {b : Bool} {x : Finset ℕ × PropState}
    (hc : isCanonPair T b x) : ¬ isRevPair T b x := by
  rcases x with ⟨S, s⟩; cases s with
  | none => cases hc
  | some pb =>
    rcases hc with ⟨_, _, p, _, hlt, rfl⟩
    rintro ⟨_, _, q, _, hgt, heq⟩
    have : p = q := Finset.singleton_injective heq
    omega

lemma flipPair_canon {T : Finset ℕ} {b : Bool} {x : Finset ℕ × PropState}
    (hc : isCanonPair T b x) :
    isRevPair T b (flipPair x) ∧ flipPair (flipPair x) = x := by
  rcases x with ⟨S, s⟩; cases s with
  | none => cases hc
  | some pb =>
    rcases hc with ⟨rfl, hp', p, hp, hlt, rfl⟩
    have h1 : flipPair ({p}, some (pb.1, pb.2)) = ({pb.1}, some (p, pb.2)) := by
      simp [flipPair]
    rw [h1]
    exact ⟨⟨rfl, hp, pb.1, hp', hlt, rfl⟩, by simp [flipPair]⟩

lemma flipPair_rev {T : Finset ℕ} {b : Bool} {x : Finset ℕ × PropState}
    (hr : isRevPair T b x) :
    isCanonPair T b (flipPair x) ∧ flipPair (flipPair x) = x := by
  rcases x with ⟨S, s⟩; cases s with
  | none => cases hr
  | some pb =>
    rcases hr with ⟨rfl, hp', p, hp, hgt, rfl⟩
    have h1 : flipPair ({p}, some (pb.1, pb.2)) = ({pb.1}, some (p, pb.2)) := by
      simp [flipPair]
    rw [h1]
    exact ⟨⟨rfl, hp, pb.1, hp', hgt, rfl⟩, by simp [flipPair]⟩

lemma gapW_flipPair_eq {k : ℕ} {I T : Finset ℕ} (hTI : T ⊆ I) (hI : ∀ p ∈ I, Nat.Prime p)
    {b : Bool} {x : Finset ℕ × PropState} (hc : isCanonPair T b x) :
    gapW k I T (flipPair x) = gapW k I T x := by
  rcases x with ⟨S, s⟩; cases s with
  | none => cases hc
  | some pb =>
    rcases hc with ⟨rfl, hp', p, hp, _, rfl⟩
    simp only [flipPair, singleton_nonempty, ↓reduceDIte, min'_singleton, gapW]
    rw [piWeight_singleton (hTI hp') (hI _ (hTI hp')).two_le,
      piWeight_singleton (hTI hp) (hI _ (hTI hp)).two_le]
    simp only [propW, hp, hp', ↓reduceIte]
    ring

lemma sum_gapDom_eq_skel {k : ℕ} {I T : Finset ℕ} (hTI : T ⊆ I) (hI : ∀ p ∈ I, Nat.Prime p)
    (b : Bool) (g : Finset ℕ × PropState → ℝ) :
    ∑ x ∈ GapDom I T, gapW k I T x * g x =
      ∑ x ∈ skelDom I T b, skelW k I T b x *
        (((1 : ℝ) / 2) * g (realizeGap T b x false) + ((1 : ℝ) / 2) * g (realizeGap T b x true)) := by
  let sk := skelDom I T b
  let rv := (GapDom I T).filter (fun x => isRevPair T b x)
  let cn := sk.filter (fun x => isCanonPair T b x)
  let np := sk.filter (fun x => ¬ isCanonPair T b x)
  have h1 : GapDom I T = sk ∪ rv := by
    ext x; simp only [sk, rv, skelDom, mem_union, mem_filter]; tauto
  have hd1 : Disjoint sk rv := Finset.disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have h2 : sk = cn ∪ np := by
    ext x; simp only [cn, np, mem_union, mem_filter]; tauto
  have hd2 : Disjoint cn np := Finset.disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hmem_flip : ∀ x ∈ GapDom I T, isCanonPair T b x → flipPair x ∈ GapDom I T := by
    rintro ⟨S, s⟩ _ hc; cases s with
    | none => cases hc
    | some pb =>
      rcases hc with ⟨rfl, hp', p, hp, _, rfl⟩
      simp only [flipPair, singleton_nonempty, ↓reduceDIte, min'_singleton, GapDom, mem_product,
        mem_powerset, singleton_subset_iff, mem_propDom_some]
      exact ⟨hTI hp', hp⟩
  have hmem_flip_rev : ∀ x ∈ GapDom I T, isRevPair T b x → flipPair x ∈ GapDom I T := by
    rintro ⟨S, s⟩ _ hr; cases s with
    | none => cases hr
    | some pb =>
      rcases hr with ⟨rfl, hp', p, hp, _, rfl⟩
      simp only [flipPair, singleton_nonempty, ↓reduceDIte, min'_singleton, GapDom, mem_product,
        mem_powerset, singleton_subset_iff, mem_propDom_some]
      exact ⟨hTI hp', hp⟩
  have hbij : ∑ x ∈ rv, gapW k I T x * g x = ∑ x ∈ cn, gapW k I T x * g (flipPair x) := by
    refine (Finset.sum_nbij' flipPair flipPair ?_ ?_ ?_ ?_ ?_).symm
    · intro x hx
      have hxc := (mem_filter.mp hx).2
      have hxg := (mem_filter.mp (mem_filter.mp hx).1).1
      exact mem_filter.mpr ⟨hmem_flip x hxg hxc, (flipPair_canon hxc).1⟩
    · intro x hx
      have hxr := (mem_filter.mp hx).2
      have hxg := (mem_filter.mp hx).1
      have hfc := (flipPair_rev hxr).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hmem_flip_rev x hxg hxr, isCanonPair_not_rev hfc⟩, hfc⟩
    · intro x hx; exact (flipPair_canon (mem_filter.mp hx).2).2
    · intro x hx; exact (flipPair_rev (mem_filter.mp hx).2).2
    · intro x hx; rw [gapW_flipPair_eq hTI hI (mem_filter.mp hx).2]
  rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2, hbij]
  conv_rhs => rw [show skelDom I T b = cn ∪ np from h2, Finset.sum_union hd2]
  have hcn : ∑ x ∈ cn, skelW k I T b x *
      (((1 : ℝ) / 2) * g (realizeGap T b x false) + ((1 : ℝ) / 2) * g (realizeGap T b x true)) =
      ∑ x ∈ cn, gapW k I T x * g x + ∑ x ∈ cn, gapW k I T x * g (flipPair x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hc := (mem_filter.mp hx).2
    simp only [skelW, realizeGap, hc, and_true, and_false, ↓reduceIte, Bool.false_eq_true]; ring
  have hnp : ∑ x ∈ np, skelW k I T b x *
      (((1 : ℝ) / 2) * g (realizeGap T b x false) + ((1 : ℝ) / 2) * g (realizeGap T b x true)) =
      ∑ x ∈ np, gapW k I T x * g x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hc := (mem_filter.mp hx).2
    simp only [skelW, realizeGap, hc, false_and, ↓reduceIte]; ring
  rw [hcn, hnp]; ring

lemma sum_skelW {k : ℕ} {I T : Finset ℕ} (hTI : T ⊆ I) (hI : ∀ p ∈ I, Nat.Prime p)
    (hV : 0 < ∑ p ∈ T, ((p : ℝ) - 1)⁻¹) (b : Bool) :
    ∑ x ∈ skelDom I T b, skelW k I T b x = 1 := by
  have h := sum_gapDom_eq_skel (k := k) hTI hI b (fun _ => (1 : ℝ))
  have hl : ∑ x ∈ GapDom I T, gapW k I T x * 1 = 1 := by
    simp only [mul_one, GapDom, gapW, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_piWeight, sum_propW hV]
  have hr : ∑ x ∈ skelDom I T b, skelW k I T b x * (((1 : ℝ) / 2) * 1 + ((1 : ℝ) / 2) * 1) =
      ∑ x ∈ skelDom I T b, skelW k I T b x :=
    Finset.sum_congr rfl fun _ _ => by ring
  linarith only [h, hl, hr]

/-- Coordinate domain for the product skeleton over active gap index set `K`. -/
noncomputable def skelCoordDom {J : ℕ} (K : Finset (Fin J)) (Ifn Tfn : ℕ → Finset ℕ) (b : Bool)
    (i : Fin J) : Finset (Finset ℕ × PropState) :=
  if i ∈ K then skelDom (Ifn (i.1 + 1)) (Tfn (i.1 + 1)) b else {(∅, none)}

/-- Coordinate weight for the product skeleton over `K`. -/
noncomputable def skelCoordW {J : ℕ} (K : Finset (Fin J)) (Ifn Tfn : ℕ → Finset ℕ) (b : Bool)
    (i : Fin J) (x : Finset ℕ × PropState) : ℝ :=
  if i ∈ K then skelW (i.1 + 1) (Ifn (i.1 + 1)) (Tfn (i.1 + 1)) b x else 1

/-- Reconstructed high support `S_d` from remainder `S_rem`, skeleton `sk`, and coins `ε`. -/
noncomputable def applySkelS {J : ℕ} (K : Finset (Fin J)) (Tfn : ℕ → Finset ℕ) (b : Bool)
    (S_rem : Finset ℕ) (sk : Fin J → Finset ℕ × PropState) (ε : Fin J → Bool) : Finset ℕ :=
  S_rem ∪ K.biUnion fun i => (realizeGap (Tfn (i.1 + 1)) b (sk i) (ε i)).1

/-- Reconstructed proposal vector `ω` from remainder `ω_rem`, skeleton `sk`, and coins `ε`. -/
noncomputable def applySkelW {J : ℕ} (K : Finset (Fin J)) (Tfn : ℕ → Finset ℕ) (b : Bool)
    (ω_rem : Fin J → PropState) (sk : Fin J → Finset ℕ × PropState) (ε : Fin J → Bool) :
    Fin J → PropState :=
  fun i => if i ∈ K then (realizeGap (Tfn (i.1 + 1)) b (sk i) (ε i)).2 else ω_rem i

/-- Joint factorization of `(ω, S_d)` into `(ω_rem, S_rem, sk, ε)` over disjoint gaps `K`. -/
lemma sum_omegaDom_piWeight_factor {J : ℕ} (Ifn Tfn : ℕ → Finset ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hV : ∀ i : Fin J, 0 < ∑ p ∈ Tfn (i.1 + 1), ((p : ℝ) - 1)⁻¹)
    (b : Bool) (K : Finset (Fin J))
    (hTI : ∀ i ∈ K, Tfn (i.1 + 1) ⊆ Ifn (i.1 + 1))
    (hIP : ∀ i ∈ K, Ifn (i.1 + 1) ⊆ P)
    (hIdisj : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (Ifn (i.1 + 1)) (Ifn (j.1 + 1)))
    (G : (Fin J → PropState) → Finset ℕ → ℝ) :
    let P_rem := P \ K.biUnion (fun i => Ifn (i.1 + 1))
    ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω * ∑ S ∈ P.powerset, piWeight P S * G ω S =
      ∑ ω_rem ∈ omegaDom J Tfn, omegaW J Tfn ω_rem *
        ∑ S_rem ∈ P_rem.powerset, piWeight P_rem S_rem *
          ∑ sk ∈ Fintype.piFinset (skelCoordDom K Ifn Tfn b),
            (∏ i : Fin J, skelCoordW K Ifn Tfn b i (sk i)) *
              ∑ ε : Fin J → Bool, ((1 : ℝ) / 2) ^ J *
                G (applySkelW K Tfn b ω_rem sk ε) (applySkelS K Tfn b S_rem sk ε) := by
  induction K using Finset.induction_on generalizing G with
  | empty =>
    intro P_rem
    have hPrem : P_rem = P := by simp [P_rem]
    have hsk_dom : Fintype.piFinset (skelCoordDom (∅ : Finset (Fin J)) Ifn Tfn b) =
        {fun _ => (∅, none)} := by
      ext f; simp [skelCoordDom, funext_iff]
    rw [hPrem]
    refine Finset.sum_congr rfl fun ω _ => congrArg (omegaW J Tfn ω * ·) <|
      Finset.sum_congr rfl fun S _ => congrArg (piWeight P S * ·) ?_
    rw [hsk_dom, Finset.sum_singleton]
    have hW1 : ∏ i : Fin J, skelCoordW ∅ Ifn Tfn b i (∅, none) = 1 := by simp [skelCoordW]
    have hS_eq : ∀ ε : Fin J → Bool, applySkelS (∅ : Finset (Fin J)) Tfn b S (fun _ : Fin J => ((∅ : Finset ℕ), (none : PropState))) ε = S := fun _ => by simp [applySkelS]
    have hω_eq : ∀ ε : Fin J → Bool, applySkelW (∅ : Finset (Fin J)) Tfn b ω (fun _ : Fin J => ((∅ : Finset ℕ), (none : PropState))) ε = ω := fun _ => by
      ext i; simp [applySkelW]
    simp only [hW1, one_mul, hS_eq, hω_eq, ← Finset.sum_mul]
    have hbc : ∑ _ε : Fin J → Bool, ((1 : ℝ) / 2) ^ J = 1 := by
      rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
      norm_num
    rw [hbc, one_mul]
  | @insert a K ha ih =>
    intro P_rem
    have hTI_K : ∀ i ∈ K, Tfn (i.1 + 1) ⊆ Ifn (i.1 + 1) := fun i hi => hTI i (mem_insert_of_mem hi)
    have hIP_K : ∀ i ∈ K, Ifn (i.1 + 1) ⊆ P := fun i hi => hIP i (mem_insert_of_mem hi)
    have hId_K : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (Ifn (i.1 + 1)) (Ifn (j.1 + 1)) :=
      fun i hi j hj => hIdisj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have hTI_a := hTI a (mem_insert_self a K)
    have hIP_a := hIP a (mem_insert_self a K)
    have hIa_pr : ∀ p ∈ Ifn (a.1 + 1), Nat.Prime p := fun p hp => hP p (hIP_a hp)
    let P_remK := P \ K.biUnion (fun i => Ifn (i.1 + 1))
    have hIa_sub : Ifn (a.1 + 1) ⊆ P_remK := fun p hp => by
      refine mem_sdiff.mpr ⟨hIP_a hp, ?_⟩
      simp only [mem_biUnion, not_exists, not_and]
      intro j hj hjp
      have hne : a ≠ j := fun he => ha (he ▸ hj)
      exact Finset.disjoint_left.mp (hIdisj a (mem_insert_self a K) j (mem_insert_of_mem hj) hne) hp hjp
    have hPrem_eq : P_remK \ Ifn (a.1 + 1) = P_rem := by
      ext p; simp only [P_remK, P_rem, mem_sdiff, biUnion_insert, mem_union]; tauto
    -- Apply IH and pull `ω_rem a` and `S_remK ∩ Ifn (a.1+1)` out to the `sk` sum.
    let H : (Fin J → PropState) → Finset ℕ → ℝ := fun ω S =>
      ∑ sk ∈ Fintype.piFinset (skelCoordDom K Ifn Tfn b),
        (∏ i : Fin J, skelCoordW K Ifn Tfn b i (sk i)) *
          ∑ ε : Fin J → Bool, ((1 : ℝ) / 2) ^ J *
            G (applySkelW K Tfn b ω sk ε) (applySkelS K Tfn b S sk ε)
    have hih := ih hTI_K hIP_K hId_K G
    dsimp only at hih
    rw [hih]
    change ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω * ∑ S ∈ P_remK.powerset, piWeight P_remK S * H ω S = _
    -- Split `S ∈ P_remK.powerset` into `S_rem` and `S_a`, and swap `S_rem` outside.
    have h1 : ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω * ∑ S ∈ P_remK.powerset, piWeight P_remK S * H ω S =
        ∑ S_rem ∈ P_rem.powerset, piWeight P_rem S_rem *
          ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
            ∑ S_a ∈ (Ifn (a.1 + 1)).powerset, piWeight (Ifn (a.1 + 1)) S_a * H ω (S_rem ∪ S_a) := by
      calc _ = ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
                ∑ S_rem ∈ P_rem.powerset, piWeight P_rem S_rem *
                  ∑ S_a ∈ (Ifn (a.1 + 1)).powerset, piWeight (Ifn (a.1 + 1)) S_a * H ω (S_rem ∪ S_a) :=
              Finset.sum_congr rfl fun ω _ => congrArg (omegaW J Tfn ω * ·) <| by
                rw [sum_piWeight_split hIa_sub, hPrem_eq]
        _ = _ := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun S_rem _ => Finset.sum_congr rfl fun ω _ =>
                Finset.sum_congr rfl fun S_a _ => by ring
    -- Split `ω` at `a` for each `S_rem`, apply `sum_gapDom_eq_skel`.
    have hH_upd : ∀ ω S_rem S_a t,
        H (Function.update ω a t) (S_rem ∪ S_a) = H (Function.update ω a t) (S_rem ∪ S_a) := fun _ _ _ _ => rfl
    have h2 : ∀ S_rem ∈ P_rem.powerset,
        ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
          ∑ S_a ∈ (Ifn (a.1 + 1)).powerset, piWeight (Ifn (a.1 + 1)) S_a * H ω (S_rem ∪ S_a) =
        ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
          ∑ x_a ∈ skelDom (Ifn (a.1 + 1)) (Tfn (a.1 + 1)) b,
            skelW (a.1 + 1) (Ifn (a.1 + 1)) (Tfn (a.1 + 1)) b x_a *
              (((1 : ℝ) / 2) * H (Function.update ω a (realizeGap (Tfn (a.1 + 1)) b x_a false).2)
                  (S_rem ∪ (realizeGap (Tfn (a.1 + 1)) b x_a false).1) +
               ((1 : ℝ) / 2) * H (Function.update ω a (realizeGap (Tfn (a.1 + 1)) b x_a true).2)
                  (S_rem ∪ (realizeGap (Tfn (a.1 + 1)) b x_a true).1)) := by
      intro S_rem _
      have hsp := sum_omegaDom_split_at (Tfn := Tfn) a (hV a)
        (fun s ω => ∑ S_a ∈ (Ifn (a.1 + 1)).powerset,
          piWeight (Ifn (a.1 + 1)) S_a * H (Function.update ω a s) (S_rem ∪ S_a))
        (fun s ω t => by simp [Function.update_idem])
      simp only [Function.update_eq_self] at hsp
      rw [hsp]
      calc _ = ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
                ∑ x ∈ GapDom (Ifn (a.1 + 1)) (Tfn (a.1 + 1)),
                  gapW (a.1 + 1) (Ifn (a.1 + 1)) (Tfn (a.1 + 1)) x *
                    H (Function.update ω a x.2) (S_rem ∪ x.1) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [GapDom, Finset.sum_product, Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun S_a _ => by
                dsimp [gapW]; ring
        _ = _ := Finset.sum_congr rfl fun ω _ => congrArg (omegaW J Tfn ω * ·) <|
              sum_gapDom_eq_skel hTI_a hIa_pr b (fun x => H (Function.update ω a x.2) (S_rem ∪ x.1))
    rw [h1]
    have h3 : ∑ S_rem ∈ P_rem.powerset, piWeight P_rem S_rem *
        ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
          ∑ S_a ∈ (Ifn (a.1 + 1)).powerset, piWeight (Ifn (a.1 + 1)) S_a * H ω (S_rem ∪ S_a) =
        ∑ ω_rem ∈ omegaDom J Tfn, omegaW J Tfn ω_rem *
          ∑ S_rem ∈ P_rem.powerset, piWeight P_rem S_rem *
            ∑ x_a ∈ skelDom (Ifn (a.1 + 1)) (Tfn (a.1 + 1)) b,
              skelW (a.1 + 1) (Ifn (a.1 + 1)) (Tfn (a.1 + 1)) b x_a *
                (((1 : ℝ) / 2) * H (Function.update ω_rem a (realizeGap (Tfn (a.1 + 1)) b x_a false).2)
                    (S_rem ∪ (realizeGap (Tfn (a.1 + 1)) b x_a false).1) +
                 ((1 : ℝ) / 2) * H (Function.update ω_rem a (realizeGap (Tfn (a.1 + 1)) b x_a true).2)
                    (S_rem ∪ (realizeGap (Tfn (a.1 + 1)) b x_a true).1)) := by
      rw [Finset.sum_congr rfl fun S_rem hS => congrArg (piWeight P_rem S_rem * ·) (h2 S_rem hS)]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun S_rem _ =>
        Finset.sum_congr rfl fun x_a _ => by ring
    rw [h3]
    refine Finset.sum_congr rfl fun ω_rem _ => congrArg (omegaW J Tfn ω_rem * ·) <|
      Finset.sum_congr rfl fun S_rem _ => congrArg (piWeight P_rem S_rem * ·) ?_
    -- Split the RHS `sk` sum at `a` using `sum_piFinset_split_at`.
    have hWa_sum : ∑ x ∈ skelCoordDom (insert a K) Ifn Tfn b a,
        skelCoordW (insert a K) Ifn Tfn b a x = 1 := by
      simp only [skelCoordDom, skelCoordW, mem_insert_self, ↓reduceIte]
      exact sum_skelW hTI_a hIa_pr (hV a) b
    have hrhs_sp := sum_piFinset_split_at (skelCoordDom (insert a K) Ifn Tfn b)
      (skelCoordW (insert a K) Ifn Tfn b) a hWa_sum
      (fun x_a sk => ∑ ε : Fin J → Bool, ((1 : ℝ) / 2) ^ J *
        G (applySkelW (insert a K) Tfn b ω_rem (Function.update sk a x_a) ε)
          (applySkelS (insert a K) Tfn b S_rem (Function.update sk a x_a) ε))
      (fun x_a sk t => by simp [Function.update_idem])
    simp only [Function.update_eq_self] at hrhs_sp
    have hdom_a : skelCoordDom (insert a K) Ifn Tfn b a = skelDom (Ifn (a.1 + 1)) (Tfn (a.1 + 1)) b := by
      simp only [skelCoordDom, mem_insert_self, ↓reduceIte]
    have hwt_a : ∀ x, skelCoordW (insert a K) Ifn Tfn b a x = skelW (a.1 + 1) (Ifn (a.1 + 1)) (Tfn (a.1 + 1)) b x := fun x => by
      simp only [skelCoordW, mem_insert_self, ↓reduceIte]
    rw [hrhs_sp, hdom_a]
    refine Finset.sum_congr rfl fun x_a hx_a => (congrArg (skelW (a.1 + 1) (Ifn (a.1 + 1)) (Tfn (a.1 + 1)) b x_a * ·) ?_).trans (by rw [hwt_a x_a])
    -- First show `sk` with coordinate `a` set to `(∅, none)` connects `skelCoordDom K` and `skelCoordDom (insert a K)`.
    have hsk_bridge : ∀ f : (Fin J → Finset ℕ × PropState) → ℝ,
        (∀ sk t, f (Function.update sk a t) = f sk) →
        ∑ sk ∈ Fintype.piFinset (skelCoordDom K Ifn Tfn b),
          (∏ i : Fin J, skelCoordW K Ifn Tfn b i (sk i)) * f sk =
        ∑ sk ∈ Fintype.piFinset (skelCoordDom (insert a K) Ifn Tfn b),
          (∏ i : Fin J, skelCoordW (insert a K) Ifn Tfn b i (sk i)) * f sk := by
      intro f hf
      have hsp1 := sum_piFinset_split_at (skelCoordDom (insert a K) Ifn Tfn b)
        (skelCoordW (insert a K) Ifn Tfn b) a hWa_sum (fun _ sk => f sk) (fun _ sk t => hf sk t)
      rw [hsp1]
      have hfib : ∑ sk ∈ Fintype.piFinset (skelCoordDom (insert a K) Ifn Tfn b),
          (∏ i : Fin J, skelCoordW (insert a K) Ifn Tfn b i (sk i)) * f sk =
          ∑ sk ∈ Fintype.piFinset (skelCoordDom K Ifn Tfn b),
            (∏ i : Fin J, skelCoordW K Ifn Tfn b i (sk i)) * f sk := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun sk => Function.update sk a (∅, none))
          (t := Fintype.piFinset (skelCoordDom K Ifn Tfn b)) ?_]
        · refine Finset.sum_congr rfl fun sk0 hsk0 => ?_
          have hsk0_a : sk0 a = (∅, none) := by
            have := Fintype.mem_piFinset.mp hsk0 a
            simpa [skelCoordDom, ha] using this
          have hprod0 : ∏ i : Fin J, skelCoordW K Ifn Tfn b i (sk0 i) =
              ∏ i ∈ univ.erase a, skelCoordW K Ifn Tfn b i (sk0 i) := by
            rw [← Finset.mul_prod_erase univ _ (mem_univ a)]
            simp [skelCoordW, ha]
          have hbij_fib : ∑ sk ∈ (Fintype.piFinset (skelCoordDom (insert a K) Ifn Tfn b)).filter
                (fun sk => Function.update sk a (∅, none) = sk0),
                (∏ i : Fin J, skelCoordW (insert a K) Ifn Tfn b i (sk i)) * f sk =
              ∑ y ∈ skelCoordDom (insert a K) Ifn Tfn b a,
                skelCoordW (insert a K) Ifn Tfn b a y *
                  ((∏ i ∈ univ.erase a, skelCoordW K Ifn Tfn b i (sk0 i)) * f sk0) := by
            refine Finset.sum_nbij' (fun sk => sk a) (fun y => Function.update sk0 a y) ?_ ?_ ?_ ?_ ?_
            · intro sk hsk; exact Fintype.mem_piFinset.mp (mem_filter.mp hsk).1 a
            · intro y hy
              refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
              · by_cases hia : i = a
                · subst hia; simpa using hy
                · have := Fintype.mem_piFinset.mp hsk0 i
                  simpa [hia, skelCoordDom, mem_insert] using this
              · rw [Function.update_idem, ← hsk0_a, Function.update_eq_self]
            · intro sk hsk
              have heq := (mem_filter.mp hsk).2
              funext i; by_cases hia : i = a
              · subst hia; simp
              · rw [Function.update_of_ne hia, ← heq, Function.update_of_ne hia]
            · intro y _; exact Function.update_self a y sk0
            · intro sk hsk
              have heq := (mem_filter.mp hsk).2
              have hprod : ∏ i : Fin J, skelCoordW (insert a K) Ifn Tfn b i (sk i) =
                  skelCoordW (insert a K) Ifn Tfn b a (sk a) *
                    ∏ i ∈ univ.erase a, skelCoordW K Ifn Tfn b i (sk0 i) := by
                rw [← Finset.mul_prod_erase univ _ (mem_univ a)]
                refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
                have hne := (mem_erase.mp hi).1
                have := congrFun heq i; simp only [Function.update_of_ne hne] at this
                rw [this]; simp [skelCoordW, mem_insert, hne]
              have hf_eq : f sk = f sk0 := by rw [← heq, hf]
              rw [hprod, hf_eq, mul_assoc]
          rw [hbij_fib, ← Finset.sum_mul, hWa_sum, one_mul, hprod0]
        · intro sk hsk
          refine Fintype.mem_piFinset.mpr fun i => ?_
          by_cases hia : i = a
          · subst hia; simp [skelCoordDom, ha]
          · have := Fintype.mem_piFinset.mp hsk i
            simpa [hia, skelCoordDom, mem_insert] using this
      rw [hfib, ← Finset.sum_mul, hWa_sum, one_mul]
    have hbr := hsk_bridge (fun sk => ∑ ε : Fin J → Bool, ((1 : ℝ) / 2) ^ J *
      G (applySkelW (insert a K) Tfn b ω_rem (Function.update sk a x_a) ε)
        (applySkelS (insert a K) Tfn b S_rem (Function.update sk a x_a) ε))
      (fun sk t => by simp [Function.update_idem])
    rw [← hbr]
    dsimp only [H]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun sk _ => ?_
    have hpull : ∀ c1 c2 : ℝ, (∏ i : Fin J, skelCoordW K Ifn Tfn b i (sk i)) * c1 =
        (∏ i : Fin J, skelCoordW K Ifn Tfn b i (sk i)) * c1 := fun _ _ => rfl
    rw [show ∀ p x y : ℝ, ((1 : ℝ) / 2) * (p * x) + ((1 : ℝ) / 2) * (p * y) =
      p * (((1 : ℝ) / 2) * x + ((1 : ℝ) / 2) * y) by intros; ring]
    refine congrArg ((∏ i : Fin J, skelCoordW K Ifn Tfn b i (sk i)) * ·) ?_
    conv_rhs => rw [sum_bool_fn_split_at a]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ε _ => ?_
    have hupd_eq : ∀ ori : Bool,
        applySkelW K Tfn b (Function.update ω_rem a (realizeGap (Tfn (a.1 + 1)) b x_a ori).2) sk ε =
          applySkelW (insert a K) Tfn b ω_rem (Function.update sk a x_a) (Function.update ε a ori) ∧
        applySkelS K Tfn b (S_rem ∪ (realizeGap (Tfn (a.1 + 1)) b x_a ori).1) sk ε =
          applySkelS (insert a K) Tfn b S_rem (Function.update sk a x_a) (Function.update ε a ori) := by
      intro ori; constructor
      · ext i; simp only [applySkelW, mem_insert]
        by_cases hia : i = a
        · subst hia; simp [ha]
        · by_cases hiK : i ∈ K <;> simp [hia, hiK]
      · simp only [applySkelS, biUnion_insert, Function.update_self]
        have hbi : K.biUnion (fun i => (realizeGap (Tfn (i.1 + 1)) b (sk i) (ε i)).1) =
            K.biUnion (fun i => (realizeGap (Tfn (i.1 + 1)) b (Function.update sk a x_a i)
              (Function.update ε a ori i)).1) := by
          refine Finset.biUnion_congr rfl fun i hi => ?_
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          simp [hne]
        rw [hbi, union_assoc]
    rw [(hupd_eq false).1, (hupd_eq false).2, (hupd_eq true).1, (hupd_eq true).2]
    ring

/-! ### 4. Lower tail on the number of active paired gaps -/

/-- The canonical-pair probability in a single gap `k ∈ [1, s/2]`. -/
lemma pair_prob_ge {θ X D0 : ℝ} (hθ : 0 < θ) (hX : 1 < X) (hD0 : 1 ≤ D0)
    {k : ℕ} (hk : 1 ≤ k) (hy24 : Real.exp 24 ≤ yScale θ X D0 k) (b : Bool) :
    let I := Igap θ X D0 k
    let T := Ttop θ X D0 k
    1 / (96 * cMert3 * Dscale D0 k) * (k : ℝ) ^ (-(2 / 3 : ℝ)) ≤
      ∑ x ∈ (skelDom I T b).filter (fun x => isCanonPair T b x), skelW k I T b x := by
  intro I T
  have hTI : T ⊆ I := Ttop_subset_Igap hθ hX hD0 hk
  have hI_pr : ∀ p ∈ I, Nat.Prime p := fun _ hp => primesIoc_prime hp
  have hgc := gap_chain hθ hX hD0 hk
  have hV := Vgap_bounds hθ hX hD0 hk hy24
  have hV_pos : 0 < Vgap θ X D0 k := by linarith only [hV.1]
  have hy_ge25 : 25 ≤ yScale θ X D0 k := (by linarith only [Real.add_one_le_exp (24 : ℝ)] : (25 : ℝ) ≤ Real.exp 24).trans hy24
  have hz_ge2 : 2 ≤ zScale θ X D0 k := by linarith only [hy_ge25, hgc.1]
  have hz_pos : 0 < zScale θ X D0 k := by linarith only [hz_ge2]
  have hzw : zScale θ X D0 k ≤ wScale θ X D0 k := hgc.2.1.trans hgc.2.2
  have hD_pos : 0 < Dscale D0 k := by linarith only [hD0, Dscale_ge D0 k]
  have hlog_ratio : Real.log (zScale θ X D0 k) / Real.log (wScale θ X D0 k) = 1 / (2 * Dscale D0 k) := by
    have hlw : Real.log (wScale θ X D0 k) = 2 * Dscale D0 k * Real.log (zScale θ X D0 k) := by
      rw [← zScale_rpow_D_sq hk hD0, Real.log_pow, Real.log_rpow hz_pos]; push_cast; ring
    have hlz_ne : Real.log (zScale θ X D0 k) ≠ 0 := (Real.log_pos (by linarith only [hz_ge2])).ne'
    rw [hlw]; field_simp [hlz_ne, hD_pos.ne']
  have hprod_lb : 1 / (6 * cMert3 * Dscale D0 k) ≤ ∏ q ∈ I, (1 - (q : ℝ)⁻¹) := by
    have h1 := (prod_one_sub_inv_Ioc_bounds hz_ge2 hzw).1
    rw [hlog_ratio] at h1
    refine (le_of_eq ?_).trans h1
    field_simp [cMert3_pos.ne', hD_pos.ne']; ring
  -- Rewrite the LHS sum over `skelDom` back into `2 * ∑_{canon} gapW = ∑_{p ≠ p' ∈ T} gapW ({p}, some (p', b))`.
  have hsum_eq : ∑ x ∈ (skelDom I T b).filter (fun x => isCanonPair T b x), skelW k I T b x =
      ∑ p ∈ T, ∑ p' ∈ T.erase p, gapW k I T ({p}, some (p', b)) := by
    have hsum_pair := sum_gapDom_eq_skel (k := k) hTI hI_pr b
      (fun x => if isCanonPair T b x ∨ isRevPair T b x then (1 : ℝ) else 0)
    have hrhs : ∑ x ∈ skelDom I T b, skelW k I T b x *
        (((1 : ℝ) / 2) * (if isCanonPair T b (realizeGap T b x false) ∨ isRevPair T b (realizeGap T b x false) then 1 else 0) +
         ((1 : ℝ) / 2) * (if isCanonPair T b (realizeGap T b x true) ∨ isRevPair T b (realizeGap T b x true) then 1 else 0)) =
        ∑ x ∈ (skelDom I T b).filter (fun x => isCanonPair T b x), skelW k I T b x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hnr := (mem_filter.mp hx).2
      by_cases hc : isCanonPair T b x
      · have hfr := (flipPair_canon hc).1
        simp only [realizeGap, hc, hfr, and_false, and_true, ↓reduceIte, Bool.false_eq_true,
          true_or, or_true]; ring
      · simp only [realizeGap, hc, hnr, false_and, ↓reduceIte, or_self]; ring
    rw [← hrhs, ← hsum_pair]
    have hflt_eq : ∑ x ∈ GapDom I T, gapW k I T x *
        (if isCanonPair T b x ∨ isRevPair T b x then (1 : ℝ) else 0) =
        ∑ x ∈ (GapDom I T).filter (fun x => isCanonPair T b x ∨ isRevPair T b x), gapW k I T x := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hflt_eq]
    symm
    have hprod_er : ∑ p ∈ T, ∑ p' ∈ T.erase p, gapW k I T ({p}, some (p', b)) =
        ∑ q ∈ (T ×ˢ T).filter (fun q : ℕ × ℕ => q.1 ≠ q.2), gapW k I T ({q.1}, some (q.2, b)) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p'; simp only [mem_erase, mem_filter, ne_comm, and_comm]
    rw [hprod_er]
    refine Finset.sum_nbij (fun q : ℕ × ℕ => ({q.1}, some (q.2, b))) ?_ ?_ ?_ ?_
    · rintro ⟨p, p'⟩ hq
      rcases mem_filter.mp hq with ⟨hpp, hne⟩
      rcases mem_product.mp hpp with ⟨hp, hp'T⟩
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (hTI hp)),
        mem_propDom_some.mpr hp'T⟩, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨rfl, hp'T, p, hp, hlt, rfl⟩
      · exact Or.inr ⟨rfl, hp'T, p, hp, hgt, rfl⟩
    · rintro ⟨p1, p1'⟩ _ ⟨p2, p2'⟩ _ heq
      simp only [Prod.mk.injEq, Option.some.injEq, Finset.singleton_inj] at heq
      exact Prod.ext heq.1 heq.2.1
    · rintro ⟨S, s⟩ hx
      rcases mem_filter.mp hx with ⟨_, hpr⟩
      cases s with
      | none => rcases hpr with h | h <;> exact False.elim h
      | some pb =>
        rcases hpr with ⟨rfl, hp', p, hp, hlt, rfl⟩ | ⟨rfl, hp', p, hp, hgt, rfl⟩
        · exact ⟨(p, pb.1), mem_filter.mpr ⟨mem_product.mpr ⟨hp, hp'⟩, hlt.ne⟩, rfl⟩
        · exact ⟨(p, pb.1), mem_filter.mpr ⟨mem_product.mpr ⟨hp, hp'⟩, hgt.ne'⟩, rfl⟩
    · intro q _; rfl
  rw [hsum_eq]
  have hprod_nn : 0 ≤ ∏ q ∈ I, (1 - (q : ℝ)⁻¹) := Finset.prod_nonneg fun q hq => by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hI_pr q hq).two_le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have hrk_nn : 0 ≤ (k : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
  have hinner : ∀ p ∈ T,
      ((k : ℝ) ^ (-(2 / 3 : ℝ)) / 4) * ((p : ℝ) - 1)⁻¹ * (∏ q ∈ I, (1 - (q : ℝ)⁻¹)) ≤
        ∑ p' ∈ T.erase p, gapW k I T ({p}, some (p', b)) := by
    intro p hp
    have hp_ge25 : (25 : ℝ) ≤ (p : ℝ) :=
      hy_ge25.trans (hgc.1.trans (hgc.2.1.trans (mem_primesIoc.mp hp).2.1.le))
    have hp_inv : ((p : ℝ) - 1)⁻¹ ≤ 1 / 8 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hp_inv_nn : 0 ≤ ((p : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by linarith)
    have hV_er : Vgap θ X D0 k / 2 ≤ ∑ p' ∈ T.erase p, ((p' : ℝ) - 1)⁻¹ := by
      have := Finset.add_sum_erase T (fun q : ℕ => ((q : ℝ) - 1)⁻¹) hp
      change ((p : ℝ) - 1)⁻¹ + ∑ p' ∈ T.erase p, ((p' : ℝ) - 1)⁻¹ = Vgap θ X D0 k at this
      linarith only [this, hp_inv, hV.1]
    have hrew : ∑ p' ∈ T.erase p, gapW k I T ({p}, some (p', b)) =
        (((k : ℝ) ^ (-(2 / 3 : ℝ)) / (2 * Vgap θ X D0 k)) * ((p : ℝ) - 1)⁻¹ *
          (∏ q ∈ I, (1 - (q : ℝ)⁻¹))) * ∑ p' ∈ T.erase p, ((p' : ℝ) - 1)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' hp' => ?_
      have hp'T := (mem_erase.mp hp').2
      simp only [gapW, piWeight_singleton (hTI hp) (hI_pr p (hTI hp)).two_le, propW, hp'T, ↓reduceIte]
      change _ = _
      have : ∑ q ∈ T, ((q : ℝ) - 1)⁻¹ = Vgap θ X D0 k := rfl
      rw [this]; ring
    rw [hrew]
    have hfac_nn : 0 ≤ ((k : ℝ) ^ (-(2 / 3 : ℝ)) / (2 * Vgap θ X D0 k)) * ((p : ℝ) - 1)⁻¹ *
        (∏ q ∈ I, (1 - (q : ℝ)⁻¹)) := by positivity
    calc _ = (((k : ℝ) ^ (-(2 / 3 : ℝ)) / (2 * Vgap θ X D0 k)) * ((p : ℝ) - 1)⁻¹ *
              (∏ q ∈ I, (1 - (q : ℝ)⁻¹))) * (Vgap θ X D0 k / 2) := by
            field_simp [hV_pos.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hV_er hfac_nn
  calc _ ≤ ((k : ℝ) ^ (-(2 / 3 : ℝ)) / 4) * (1 / (6 * cMert3 * Dscale D0 k)) * (1 / 4) := by
          field_simp [cMert3_pos.ne', hD_pos.ne']; norm_num
    _ ≤ ((k : ℝ) ^ (-(2 / 3 : ℝ)) / 4) * (∏ q ∈ I, (1 - (q : ℝ)⁻¹)) * Vgap θ X D0 k := by
          have h1 := mul_le_mul_of_nonneg_left hprod_lb (by positivity : 0 ≤ (k : ℝ) ^ (-(2 / 3 : ℝ)) / 4)
          exact mul_le_mul h1 hV.1 (by norm_num) (by positivity)
    _ = ∑ p ∈ T, ((k : ℝ) ^ (-(2 / 3 : ℝ)) / 4) * ((p : ℝ) - 1)⁻¹ * (∏ q ∈ I, (1 - (q : ℝ)⁻¹)) := by
          change _ * ∑ p ∈ T, ((p : ℝ) - 1)⁻¹ = _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ _ := Finset.sum_le_sum hinner

lemma sum_piFinset_prod {α : Type*} : ∀ {n : ℕ} (D : Fin n → Finset α) (f : Fin n → α → ℝ),
    ∑ ω ∈ Fintype.piFinset D, ∏ i : Fin n, f i (ω i) = ∏ i : Fin n, ∑ x ∈ D i, f i x
  | 0, D, f => by
    have : Fintype.piFinset D = {Fin.elim0} := by
      ext ω; simp only [Fintype.mem_piFinset, mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    simp [this]
  | n + 1, D, f => by
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      { toFun := fun ω => (ω 0, fun i => ω i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun ω => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨_, _⟩ => rfl }
    have hsum : ∑ ω ∈ Fintype.piFinset D, ∏ i : Fin (n + 1), f i (ω i) =
        ∑ p ∈ D 0 ×ˢ Fintype.piFinset (fun i : Fin n => D i.succ),
          f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
      refine Finset.sum_nbij' e e.symm ?_ ?_ (fun _ _ => e.left_inv _) (fun _ _ => e.right_inv _) ?_
      · intro ω hω; simp [e, Fintype.mem_piFinset, Fin.forall_fin_succ] at hω ⊢; exact hω
      · intro p hp; simp [e, Fintype.mem_piFinset, Fin.forall_fin_succ] at hp ⊢; exact hp
      · intro ω _; rw [Fin.prod_univ_succ]; rfl
    rw [hsum, Finset.sum_product, Fin.prod_univ_succ]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_piFinset_prod]

/-- Product Chernoff lower tail on the active canonical-pair count `|A(sk)|`. -/
lemma skel_pair_count_lower_tail {J : ℕ} (K : Finset (Fin J)) (Ifn Tfn : ℕ → Finset ℕ) (b : Bool)
    (hTI : ∀ i ∈ K, Tfn (i.1 + 1) ⊆ Ifn (i.1 + 1))
    (hI : ∀ i ∈ K, ∀ p ∈ Ifn (i.1 + 1), Nat.Prime p)
    (hV : ∀ i ∈ K, 0 < ∑ p ∈ Tfn (i.1 + 1), ((p : ℝ) - 1)⁻¹)
    {L : ℝ}
    (hμ : 4 * L ≤ ∑ i ∈ K, ∑ x ∈ (skelDom (Ifn (i.1 + 1)) (Tfn (i.1 + 1)) b).filter
      (fun x => isCanonPair (Tfn (i.1 + 1)) b x), skelW (i.1 + 1) (Ifn (i.1 + 1)) (Tfn (i.1 + 1)) b x) :
    let act := fun sk : Fin J → Finset ℕ × PropState =>
      K.filter (fun i => isCanonPair (Tfn (i.1 + 1)) b (sk i))
    ∑ sk ∈ (Fintype.piFinset (skelCoordDom K Ifn Tfn b)).filter (fun sk => ((act sk).card : ℝ) < L),
      (∏ i : Fin J, skelCoordW K Ifn Tfn b i (sk i)) ≤ Real.exp (-L) := by
  intro act
  set D := skelCoordDom K Ifn Tfn b
  set W := skelCoordW K Ifn Tfn b
  let p_i : Fin J → ℝ := fun i =>
    ∑ x ∈ (skelDom (Ifn (i.1 + 1)) (Tfn (i.1 + 1)) b).filter
      (fun x => isCanonPair (Tfn (i.1 + 1)) b x), skelW (i.1 + 1) (Ifn (i.1 + 1)) (Tfn (i.1 + 1)) b x
  have hW_nn : ∀ sk ∈ Fintype.piFinset D, 0 ≤ ∏ i : Fin J, W i (sk i) := fun sk hsk =>
    Finset.prod_nonneg fun i _ => by
      dsimp only [W, skelCoordW]
      split_ifs with hi
      · have := Fintype.mem_piFinset.mp hsk i
        simp only [D, skelCoordDom, hi, ↓reduceIte] at this
        exact skelW_nonneg (Nat.succ_pos _) (hTI i hi) (hI i hi) this
      · norm_num
  have hmarkov : Real.exp (-L) *
      ∑ sk ∈ (Fintype.piFinset D).filter (fun sk => ((act sk).card : ℝ) < L), (∏ i : Fin J, W i (sk i)) ≤
      ∑ sk ∈ Fintype.piFinset D, (∏ i : Fin J, W i (sk i)) * Real.exp (-((act sk).card : ℝ)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun sk hsk => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun sk hsk _ =>
        mul_nonneg (hW_nn sk hsk) (Real.exp_pos _).le)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [(mem_filter.mp hsk).2]))
      (hW_nn sk (mem_filter.mp hsk).1)
  have hmgf : ∑ sk ∈ Fintype.piFinset D, (∏ i : Fin J, W i (sk i)) * Real.exp (-((act sk).card : ℝ)) =
      ∏ i : Fin J, ∑ x ∈ D i, W i x *
        (if i ∈ K ∧ isCanonPair (Tfn (i.1 + 1)) b x then Real.exp (-1) else 1) := by
    rw [← sum_piFinset_prod]
    refine Finset.sum_congr rfl fun sk _ => ?_
    have hexp : Real.exp (-((act sk).card : ℝ)) =
        ∏ i : Fin J, (if i ∈ K ∧ isCanonPair (Tfn (i.1 + 1)) b (sk i) then Real.exp (-1) else 1) := by
      rw [← Finset.prod_filter, Finset.prod_const, ← Real.exp_nat_mul]
      congr 1
      have : (univ.filter fun i : Fin J => i ∈ K ∧ isCanonPair (Tfn (i.1 + 1)) b (sk i)) = act sk := by
        ext i; simp [act]
      rw [this]; ring
    rw [hexp, ← Finset.prod_mul_distrib]
  have hfac : ∀ i : Fin J,
      ∑ x ∈ D i, W i x * (if i ∈ K ∧ isCanonPair (Tfn (i.1 + 1)) b x then Real.exp (-1) else 1) ≤
        if i ∈ K then Real.exp (-(p_i i / 2)) else 1 := by
    intro i
    by_cases hi : i ∈ K
    · simp only [D, W, skelCoordDom, skelCoordW, hi, true_and, ↓reduceIte]
      have htot := sum_skelW (k := i.1 + 1) (hTI i hi) (hI i hi) (hV i hi) b
      have hrew : ∑ x ∈ skelDom (Ifn (i.1 + 1)) (Tfn (i.1 + 1)) b,
          skelW (i.1 + 1) (Ifn (i.1 + 1)) (Tfn (i.1 + 1)) b x *
            (if isCanonPair (Tfn (i.1 + 1)) b x then Real.exp (-1) else 1) =
          1 - (1 - Real.exp (-1)) * p_i i := by
        calc _ = ∑ x ∈ skelDom (Ifn (i.1 + 1)) (Tfn (i.1 + 1)) b,
                  (skelW (i.1 + 1) (Ifn (i.1 + 1)) (Tfn (i.1 + 1)) b x -
                    (1 - Real.exp (-1)) * (if isCanonPair (Tfn (i.1 + 1)) b x
                      then skelW (i.1 + 1) (Ifn (i.1 + 1)) (Tfn (i.1 + 1)) b x else 0)) :=
                Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
          _ = 1 - (1 - Real.exp (-1)) * p_i i := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htot, ← Finset.sum_filter]
      rw [hrew]
      have he_neg : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith only [Real.add_one_le_exp (1 : ℝ)]
      have hpi_nn : 0 ≤ p_i i := Finset.sum_nonneg fun x hx =>
        skelW_nonneg (Nat.succ_pos _) (hTI i hi) (hI i hi) (mem_filter.mp hx).1
      exact (by nlinarith only [he_neg, hpi_nn] : 1 - (1 - Real.exp (-1)) * p_i i ≤ 1 - p_i i / 2).trans
        (one_sub_le_exp_neg _)
    · simp [D, W, skelCoordDom, skelCoordW, hi]
  have hprod_le : ∏ i : Fin J, ∑ x ∈ D i, W i x *
        (if i ∈ K ∧ isCanonPair (Tfn (i.1 + 1)) b x then Real.exp (-1) else 1) ≤
      Real.exp (-(2 * L)) := by
    calc _ ≤ ∏ i : Fin J, (if i ∈ K then Real.exp (-(p_i i / 2)) else 1) := by
            refine prod_le_prod_real (fun i _ => Finset.sum_nonneg fun x hx => ?_) (fun i _ => hfac i)
            dsimp only [W, skelCoordW, D, skelCoordDom] at hx ⊢
            by_cases hi : i ∈ K
            · simp only [hi, ↓reduceIte, true_and] at hx ⊢
              exact mul_nonneg (skelW_nonneg (Nat.succ_pos _) (hTI i hi) (hI i hi) hx)
                (by split_ifs; exact (Real.exp_pos _).le; norm_num)
            · simp [hi]
      _ = Real.exp (-((∑ i ∈ K, p_i i) / 2)) := by
            rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, univ_inter, ← Real.exp_sum,
              Finset.sum_neg_distrib]
            congr 2; rw [div_eq_mul_inv, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => div_eq_mul_inv _ _
      _ ≤ Real.exp (-(2 * L)) := Real.exp_le_exp.mpr (by linarith only [hμ])
  have htot := hmarkov.trans (hmgf.le.trans hprod_le)
  have hrew2 : Real.exp (-(2 * L)) = Real.exp (-L) * Real.exp (-L) := by rw [← Real.exp_add]; congr 1; ring
  rw [hrew2] at htot
  exact le_of_mul_le_mul_left htot (Real.exp_pos (-L))

/-- Counting bound on `ε : Fin J → Bool` whose coordinates on `A` are uniquely determined
by the strictly earlier coordinates in `A` and the fixed coordinates outside `A`. -/
lemma card_bool_fn_det_on_le {J : ℕ} (A : Finset (Fin J)) (P : (Fin J → Bool) → Prop)
    (hdet : ∀ a ∈ A, ∀ ε₁ ε₂ : Fin J → Bool, P ε₁ → P ε₂ →
      (∀ i ∈ A, i.1 < a.1 → ε₁ i = ε₂ i) → ε₁ a = ε₂ a) :
    ((univ.filter P).card : ℝ) * ((1 : ℝ) / 2) ^ J ≤ (2 : ℝ) ^ (-(A.card : ℝ)) := by
  let g : (Fin J → Bool) → (↥(univ \ A) → Bool) := fun ε i => ε i.1
  have hinj : Set.InjOn g (univ.filter P : Set (Fin J → Bool)) := by
    intro ε₁ h1 ε₂ h2 heq
    have hP1 := (mem_filter.mp (Finset.mem_coe.mp h1)).2
    have hP2 := (mem_filter.mp (Finset.mem_coe.mp h2)).2
    have hstrong : ∀ m : ℕ, ∀ i : Fin J, i.1 = m → ε₁ i = ε₂ i := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro i hi
        by_cases hiA : i ∈ A
        · exact hdet i hiA ε₁ ε₂ hP1 hP2 fun j _ hj => ih j.1 (hi ▸ hj) j rfl
        · have := congrFun heq ⟨i, mem_sdiff.mpr ⟨mem_univ i, hiA⟩⟩
          exact this
    ext i; exact hstrong i.1 i rfl
  have hcard : (univ.filter P).card ≤ 2 ^ (J - A.card) := by
    calc (univ.filter P).card ≤ Fintype.card (↥(univ \ A) → Bool) :=
          (Finset.card_le_card_of_injOn g (fun _ _ => mem_univ _) hinj).trans_eq (Finset.card_univ)
      _ = 2 ^ (J - A.card) := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_sdiff,
            inter_univ, Finset.card_univ, Fintype.card_fin]
  have hAJ : A.card ≤ J := (Finset.card_le_univ A).trans_eq (Fintype.card_fin J)
  have hcard_r : ((univ.filter P).card : ℝ) ≤ (2 : ℝ) ^ (J - A.card) := by exact_mod_cast hcard
  refine (mul_le_mul_of_nonneg_right hcard_r (by positivity)).trans_eq ?_
  rw [one_div, inv_pow, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hpow : (2 : ℝ) ^ J = (2 : ℝ) ^ (J - A.card) * (2 : ℝ) ^ A.card := by
    rw [← pow_add, Nat.sub_add_cancel hAJ]
  rw [hpow, mul_inv_rev]; field_simp

/-! ### 5. Low-pivot comparison event and main Section 4 bound -/

/-- Arithmetic hit event for comparison `c` restricted to witnesses `q` with low pivot index
`highPivotIndex w S0 S1 < j(X, w)^{1/10}`. -/
def cmpHitLowPivot (α θ D0 : ℝ) (Y Ystar X : ℕ) (Q_X Q₀ : Finset ℕ) (a : ℕ → ℤ)
    (c : Cmp) (ω : Fin (Jmax θ (X : ℝ) D0 Ystar) → PropState) (n : ℕ) : Prop :=
  let J := Jmax θ (X : ℝ) D0 Ystar
  let w := c.wOf θ (X : ℝ) D0 Ystar
  let j := jParam (X : ℝ) w
  isGoodN α θ D0 Y Ystar X n ∧ n ∉ fullCong Q₀ a ∧
  ¬ hasCollision ω (natPat (primesIoc (Y : ℝ) ((X : ℝ) ^ θ)) n) ∧
  ∃ q ∈ Q_X, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
    selectedCmp Y J θ (X : ℝ) D0 Ystar Q_X Q₀ a n q ω = c ∧
    let S_d := highSupp w q
    (highPivotIndex w
      (S_d.filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)]))
      (S_d.filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])) : ℝ) < j ^ ((1 : ℝ) / 10)

/-- Lower bound `y_{s+1} ≤ c.wOf` for every valid comparison `c` at step `s = c.stepOf J`. -/
lemma yScale_succ_step_le_wOf {α θ D0 : ℝ} {Y Ystar X : ℕ} (h : ScaleHyp α θ D0 Y Ystar X)
    {c : Cmp} (hc : c.valid (Jmax θ (X : ℝ) D0 Ystar)) :
    yScale θ (X : ℝ) D0 (c.stepOf (Jmax θ (X : ℝ) D0 Ystar) + 1) ≤ c.wOf θ (X : ℝ) D0 Ystar := by
  have hD0_1 : 1 ≤ D0 := by linarith only [h.hD0_100]
  have hJs := Jmax_spec h.hθ h.hX1 hD0_1 h.hYs2 h.hYs_y0
  cases c with
  | win i =>
    simp only [Cmp.stepOf, Cmp.wOf, wScale]
    exact yScale_antitone h.hθ h.hX1 hD0_1 (by omega)
  | mark m =>
    simp only [Cmp.stepOf, Cmp.wOf]
    exact yScale_antitone h.hθ h.hX1 hD0_1 (by omega)
  | term =>
    simp only [Cmp.stepOf, Cmp.wOf]
    exact hJs.2.le

/-- Core model-space bound for Section 4 (uniform over `(rF, u_lo)`): given a valid comparison `c`
at sufficiently large step `s = c.stepOf J`, the `(ω, S_d)`-probability that some witness `(n, q)`
realizes `cmpHitLowPivot` with `(n % F = rF, natPat Plo n = u_lo, highSupp w q = S_d)` is
`≤ exp (2 cMert2 - j^{1/10}) + 4 * exp (-L_pair / 4)`. -/
private lemma sec4_model_prob_le {α θ D0 : ℝ} {Y Ystar X : ℕ} {Q_X Q₀ : Finset ℕ} {a : ℕ → ℤ}
    (h : ScaleHyp α θ D0 Y Ystar X)
    (hQsf : ∀ q ∈ Q_X, 1 ≤ q ∧ Squarefree q ∧ q ≤ X)
    (hQbin : ∀ q ∈ Q_X, ∀ p ∈ q.primeFactors, a q ≡ 0 [ZMOD (p : ℤ)] ∨ a q ≡ 1 [ZMOD (p : ℤ)])
    (hQ0 : ∀ q₀ ∈ Q₀, 1 ≤ q₀ ∧ Squarefree q₀ ∧ q₀ ≤ Y)
    (c : Cmp) (hc : c.valid (Jmax θ (X : ℝ) D0 Ystar))
    (hs4 : 4 ≤ c.stepOf (Jmax θ (X : ℝ) D0 Ystar))
    (hj_s : jParam (X : ℝ) (c.wOf θ (X : ℝ) D0 Ystar) ≤
      ((c.stepOf (Jmax θ (X : ℝ) D0 Ystar) : ℝ) / 2) ^ 10)
    (hseg_pair : 3 * jParam (X : ℝ) (c.wOf θ (X : ℝ) D0 Ystar) ^ ((1 : ℝ) / 10) ≤
      (1 / (1152 * cMert3 * (D0 + 1)) * (c.stepOf (Jmax θ (X : ℝ) D0 Ystar) : ℝ) ^ ((7 : ℝ) / 30)) / 2)
    (rF : ℕ) (u_lo : Finset ℕ × Finset ℕ) :
    let J := Jmax θ (X : ℝ) D0 Ystar
    let s := c.stepOf J
    let w := c.wOf θ (X : ℝ) D0 Ystar
    let z := c.zOf θ (X : ℝ) D0 Ystar
    let j := jParam (X : ℝ) w
    let F := ∏ p ∈ Nat.primesLE Y, p
    let Plo := primesIoc (Y : ℝ) z
    let Phi := primesIoc w (X : ℝ)
    let Tfn := Ttop θ (X : ℝ) D0
    let L_pair := 1 / (1152 * cMert3 * (D0 + 1)) * (s : ℝ) ^ ((7 : ℝ) / 30)
    let Phit : (Fin J → PropState) → Finset ℕ → Prop := fun ω S_d =>
      ∃ n ∈ Icc 1 X, n % F = rF ∧ natPat Plo n = u_lo ∧
        isGoodN α θ D0 Y Ystar X n ∧ n ∉ fullCong Q₀ a ∧
        ¬ hasCollision ω (natPat (primesIoc (Y : ℝ) ((X : ℝ) ^ θ)) n) ∧
        ∃ q ∈ Q_X, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
          selectedCmp Y J θ (X : ℝ) D0 Ystar Q_X Q₀ a n q ω = c ∧
          highSupp w q = S_d ∧
          (highPivotIndex w
            (S_d.filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)]))
            (S_d.filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])) : ℝ) < j ^ ((1 : ℝ) / 10)
    ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
      ∑ S_d ∈ Phi.powerset, (if Phit ω S_d then piWeight Phi S_d else 0) ≤
      Real.exp (2 * cMert2 - j ^ ((1 : ℝ) / 10)) + 4 * Real.exp (-(L_pair / 4)) := by
  intro J s w z j F Plo Phi Tfn L_pair Phit
  have hD0_1 : 1 ≤ D0 := by linarith only [h.hD0_100]
  have hD0p_pos : 0 < D0 + 1 := by linarith only [hD0_1]
  have hJs := Jmax_spec h.hθ h.hX1 hD0_1 h.hYs2 h.hYs_y0
  have hzw := cmp_zw_bounds h hc
  have hw2 : 2 ≤ w := (by exact_mod_cast h.hYs2 : (2 : ℝ) ≤ Ystar).trans (hzw.1.trans hzw.2.1)
  have hw1 : 1 < w := by linarith only [hw2]
  have hwX : w ≤ (X : ℝ) := hzw.2.2.1.trans h.y0_le_X
  have hYz : (Y : ℝ) ≤ z := (by exact_mod_cast h.hYY : (Y : ℝ) ≤ Ystar).trans hzw.1
  have hYw : (Y : ℝ) ≤ w := hYz.trans hzw.2.1
  have hs4' : 4 ≤ s := hs4
  have hsJ : s ≤ J := by cases c <;> simp only [s, Cmp.stepOf, Cmp.valid] at hc ⊢ <;> omega
  have hj_ge_s : (s : ℝ) ≤ j := jParam_ge_step h.hθ h.hθ1 h.hX1 hD0_1 s hw1 hzw.2.2.2
  have hj_nn : 0 ≤ j := (Nat.cast_nonneg s : (0 : ℝ) ≤ (s : ℝ)).trans hj_ge_s
  let Lseg : ℝ := j ^ ((1 : ℝ) / 10)
  have hLseg_nn : 0 ≤ Lseg := Real.rpow_nonneg hj_nn _
  let Wseg : ℝ := w ^ Real.exp Lseg
  let Pseg : Finset ℕ := primesIoc w Wseg
  have hw_Wseg : w ≤ Wseg := by
    conv_lhs => rw [← Real.rpow_one w]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hw1]) (Real.one_le_exp hLseg_nn)
  have hWseg_zh : Wseg ≤ zScale θ (X : ℝ) D0 (s / 2) :=
    w_rpow_exp_j_le_zScale_half h.hθ h.hθ1 h.hX1 hD0_1 hs4 hw1 hzw.2.2.2 hj_s
  have hsh_pos : 1 ≤ s / 2 := by omega
  have hzh_X : zScale θ (X : ℝ) D0 (s / 2) ≤ (X : ℝ) :=
    ((gap_chain h.hθ h.hX1 hD0_1 hsh_pos).2.1.trans (gap_chain h.hθ h.hX1 hD0_1 hsh_pos).2.2).trans
      ((yScale_antitone h.hθ h.hX1 hD0_1 (Nat.zero_le _)).trans h.y0_le_X)
  have hWseg_X : Wseg ≤ (X : ℝ) := hWseg_zh.trans hzh_X
  have hPhi_pr : ∀ p ∈ Phi, Nat.Prime p := fun _ hp => primesIoc_prime hp
  have hPseg_sub : Pseg ⊆ Phi := primesIoc_mono le_rfl hWseg_X
  let Ifn := Igap θ (X : ℝ) D0
  have hV_all : ∀ i : Fin J, 0 < ∑ p ∈ Tfn (i.1 + 1), ((p : ℝ) - 1)⁻¹ := fun i => by
    have hy : Real.exp 24 ≤ yScale θ (X : ℝ) D0 (i.1 + 1) :=
      h.hYs24.trans (hJs.1 (i.1 + 1) (by omega))
    exact lt_of_lt_of_le (by norm_num) (Vgap_bounds h.hθ h.hX1 hD0_1 (Nat.succ_pos _) hy).1
  have hT2 : ∀ i : Fin J, ∀ p ∈ Tfn (i.1 + 1), 2 ≤ p := fun _ _ hp => (primesIoc_prime hp).two_le
  -- Split `Phit` into short-segment exception `|S_d ∩ Pseg| > 3 Lseg` and `PhitB false ∨ PhitB true`.
  let PhitB : Bool → (Fin J → PropState) → Finset ℕ → Prop := fun b_com ω S_d =>
    ((S_d ∩ Pseg).card : ℝ) ≤ 3 * Lseg ∧
    ∃ seg0 ⊆ S_d ∩ Pseg,
      ∃ n ∈ Icc 1 X, n % F = rF ∧ natPat Plo n = u_lo ∧
        isGoodN α θ D0 Y Ystar X n ∧ n ∉ fullCong Q₀ a ∧
        ¬ hasCollision ω (natPat (primesIoc (Y : ℝ) ((X : ℝ) ^ θ)) n) ∧
        ∃ q ∈ Q_X, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
          selectedCmp Y J θ (X : ℝ) D0 Ystar Q_X Q₀ a n q ω = c ∧
          highSupp w q = S_d ∧
          resPat S_d (a q) = guessedHiPat Pseg b_com S_d seg0
  have hsplit_pt : ∀ ω S_d, S_d ∈ Phi.powerset →
      (if Phit ω S_d then piWeight Phi S_d else 0) ≤
        (if 3 * Lseg < ((S_d ∩ Pseg).card : ℝ) then piWeight Phi S_d else 0) +
        (if PhitB false ω S_d then piWeight Phi S_d else 0) +
        (if PhitB true ω S_d then piWeight Phi S_d else 0) := by
    intro ω S_d hSd
    have hnn := piWeight_nonneg hPhi_pr (mem_powerset.mp hSd)
    by_cases hph : Phit ω S_d
    · by_cases hbig : 3 * Lseg < ((S_d ∩ Pseg).card : ℝ)
      · simp only [hph, hbig, ↓reduceIte]; split_ifs <;> linarith
      · have hle : ((S_d ∩ Pseg).card : ℝ) ≤ 3 * Lseg := not_lt.mp hbig
        simp only [hph, hbig, ↓reduceIte]
        rcases hph with ⟨n, hnI, hnr, hnu, hgood, hnQ0, hnc, q, hqQ, hqn, hmod, hsel, hSd_eq, hpiv⟩
        have hbinS : ∀ p ∈ S_d, a q ≡ 0 [ZMOD (p : ℤ)] ∨ a q ≡ 1 [ZMOD (p : ℤ)] := fun p hp =>
          hQbin q hqQ p (mem_filter.mp (hSd_eq ▸ hp)).1
        obtain ⟨hseg_sub, b_com, hres_eq⟩ := resPat_eq_guessedHiPat_of_low_pivot hw2 hwX
          (mem_powerset.mp hSd) hbinS hpiv
        have hpb : PhitB b_com ω S_d :=
          ⟨hle, _, hseg_sub, n, hnI, hnr, hnu, hgood, hnQ0, hnc, q, hqQ, hqn, hmod, hsel, hSd_eq, hres_eq⟩
        cases b_com <;> (simp only [hpb, ↓reduceIte]; split_ifs <;> linarith)
    · simp only [hph, ↓reduceIte]; split_ifs <;> linarith
  -- Bound the short-segment term.
  have hseg_term : ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
      ∑ S_d ∈ Phi.powerset, (if 3 * Lseg < ((S_d ∩ Pseg).card : ℝ) then piWeight Phi S_d else 0) ≤
      Real.exp (2 * cMert2 - Lseg) := by
    rw [← Finset.sum_mul, sum_omegaW hV_all, one_mul, ← Finset.sum_filter]
    exact piWeight_short_seg_tail hw2 hLseg_nn hWseg_X
  -- Active gap set `K = {i : Fin J | i.1 + 1 ≤ s / 2}`.
  let K : Finset (Fin J) := univ.filter (fun i : Fin J => i.1 + 1 ≤ s / 2)
  have hK_card : K.card = s / 2 := by
    have hbij : K.card = (range (s / 2)).card := by
      refine Finset.card_nbij (fun i => i.1) ?_ ?_ ?_
      · intro i hi
        have hi' : i.1 + 1 ≤ s / 2 := (mem_filter.mp hi).2
        exact mem_range.mpr (Nat.lt_of_succ_le hi')
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro m hm
        have hm' : m < s / 2 := mem_range.mp hm
        have hsd : s / 2 ≤ s := Nat.div_le_self s 2
        have hmJ : m < J := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hm' hsd) hsJ
        exact ⟨⟨m, hmJ⟩, mem_filter.mpr ⟨mem_univ _, show m + 1 ≤ s / 2 by omega⟩, rfl⟩
    rw [hbij, card_range]
  have hTI_K : ∀ i ∈ K, Tfn (i.1 + 1) ⊆ Ifn (i.1 + 1) := fun _ _ =>
    Ttop_subset_Igap h.hθ h.hX1 hD0_1 (Nat.succ_pos _)
  have hIP_K : ∀ i ∈ K, Ifn (i.1 + 1) ⊆ Phi := fun i hi => by
    have hiK := (mem_filter.mp hi).2
    have hzh : zScale θ (X : ℝ) D0 (s / 2) ≤ zScale θ (X : ℝ) D0 (i.1 + 1) := by
      have := yScale_antitone h.hθ h.hX1 hD0_1 hiK
      have hnn := (yScale_pos θ (X : ℝ) D0 (s / 2)).le
      unfold zScale; nlinarith only [this, hnn]
    exact primesIoc_mono (hw_Wseg.trans (hWseg_zh.trans hzh))
      ((yScale_antitone h.hθ h.hX1 hD0_1 (Nat.zero_le _)).trans h.y0_le_X)
  have hId_K : ∀ i ∈ K, ∀ i' ∈ K, i ≠ i' → Disjoint (Ifn (i.1 + 1)) (Ifn (i'.1 + 1)) :=
    fun i _ i' _ hne => Igap_disjoint_ne h.hθ h.hX1 hD0_1 (Nat.succ_pos _) (Nat.succ_pos _)
      (by intro he; exact hne (Fin.ext (by omega)))
  have hI_disj_Pseg : ∀ i ∈ K, Disjoint Pseg (Ifn (i.1 + 1)) := fun i hi => by
    have hiK := (mem_filter.mp hi).2
    have hzh : zScale θ (X : ℝ) D0 (s / 2) ≤ zScale θ (X : ℝ) D0 (i.1 + 1) := by
      have := yScale_antitone h.hθ h.hX1 hD0_1 hiK
      unfold zScale; nlinarith only [this, (yScale_pos θ (X : ℝ) D0 (s / 2)).le]
    exact primesIoc_disjoint (hWseg_zh.trans hzh)
  have hI_disj_Plo : ∀ i ∈ K, Disjoint Plo (Ifn (i.1 + 1)) := fun i hi => by
    have hiK := (mem_filter.mp hi).2
    have hzh : zScale θ (X : ℝ) D0 (s / 2) ≤ zScale θ (X : ℝ) D0 (i.1 + 1) := by
      have := yScale_antitone h.hθ h.hX1 hD0_1 hiK
      unfold zScale; nlinarith only [this, (yScale_pos θ (X : ℝ) D0 (s / 2)).le]
    exact primesIoc_disjoint (hzw.2.1.trans (hw_Wseg.trans (hWseg_zh.trans hzh)))
  -- Bound each `PhitB b_com` by `2 * exp (-L_pair / 4)`.
  have hbranch : ∀ b_com : Bool,
      ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
        ∑ S_d ∈ Phi.powerset, (if PhitB b_com ω S_d then piWeight Phi S_d else 0) ≤
        2 * Real.exp (-(L_pair / 4)) := by
    intro b_com
    have hrew : ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
        ∑ S_d ∈ Phi.powerset, (if PhitB b_com ω S_d then piWeight Phi S_d else 0) =
        ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
          ∑ S_d ∈ Phi.powerset, piWeight Phi S_d * (if PhitB b_com ω S_d then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring)
    rw [hrew, sum_omegaDom_piWeight_factor Ifn Tfn hPhi_pr hV_all b_com K hTI_K hIP_K hId_K]
    set P_rem := Phi \ K.biUnion (fun i => Ifn (i.1 + 1))
    set Dsk := skelCoordDom K Ifn Tfn b_com
    set Wsk := skelCoordW K Ifn Tfn b_com
    let act : (Fin J → Finset ℕ × PropState) → Finset (Fin J) := fun sk =>
      K.filter (fun i => isCanonPair (Tfn (i.1 + 1)) b_com (sk i))
    have hμ : 4 * L_pair ≤ ∑ i ∈ K, ∑ x ∈ (skelDom (Ifn (i.1 + 1)) (Tfn (i.1 + 1)) b_com).filter
        (fun x => isCanonPair (Tfn (i.1 + 1)) b_com x),
        skelW (i.1 + 1) (Ifn (i.1 + 1)) (Tfn (i.1 + 1)) b_com x := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
      have hs_third : (s : ℝ) / 3 ≤ ((s / 2 : ℕ) : ℝ) := by
        have hnat : s ≤ 3 * (s / 2) := by omega
        have : (s : ℝ) ≤ 3 * ((s / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith only [this]
      have hterm : ∀ i ∈ K,
          (1 / (96 * cMert3 * (D0 + 1))) * (s : ℝ) ^ (-(23 / 30 : ℝ)) ≤
            ∑ x ∈ (skelDom (Ifn (i.1 + 1)) (Tfn (i.1 + 1)) b_com).filter
              (fun x => isCanonPair (Tfn (i.1 + 1)) b_com x),
              skelW (i.1 + 1) (Ifn (i.1 + 1)) (Tfn (i.1 + 1)) b_com x := by
        intro i hi
        have hiK := (mem_filter.mp hi).2
        have hy : Real.exp 24 ≤ yScale θ (X : ℝ) D0 (i.1 + 1) :=
          h.hYs24.trans (hJs.1 (i.1 + 1) (by omega))
        have hpp := pair_prob_ge h.hθ h.hX1 hD0_1 (Nat.succ_pos i.1) hy b_com
        dsimp only at hpp
        refine le_trans ?_ hpp
        have hk_le_s : ((i.1 + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show i.1 + 1 ≤ s by omega)
        have hk_pos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
        have hDk_pos : 0 < Dscale D0 (i.1 + 1) := by linarith only [hD0_1, Dscale_ge D0 (i.1 + 1)]
        have hDk_le : Dscale D0 (i.1 + 1) ≤ (D0 + 1) * (s : ℝ) ^ ((1 : ℝ) / 10) := by
          refine (Dscale_succ_le_mul D0 hD0_1 i.1).trans ?_
          rw [show (1 : ℝ) + (i.1 : ℝ) = ((i.1 + 1 : ℕ) : ℝ) by push_cast; ring]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk_pos.le hk_le_s (by norm_num)) hD0p_pos.le
        have hinv_D : 1 / (96 * cMert3 * ((D0 + 1) * (s : ℝ) ^ ((1 : ℝ) / 10))) ≤
            1 / (96 * cMert3 * Dscale D0 (i.1 + 1)) :=
          one_div_le_one_div_of_le (by have := cMert3_pos; positivity)
            (mul_le_mul_of_nonneg_left hDk_le (by have := cMert3_pos; positivity))
        have hrk : (s : ℝ) ^ (-(2 / 3 : ℝ)) ≤ ((i.1 + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hk_pos hk_le_s (by norm_num)
        refine (le_of_eq ?_).trans (mul_le_mul hinv_D hrk (by positivity) (by have := cMert3_pos; positivity))
        have hexp : (s : ℝ) ^ (-(23 / 30 : ℝ)) = ((s : ℝ) ^ ((1 : ℝ) / 10))⁻¹ * (s : ℝ) ^ (-(2 / 3 : ℝ)) := by
          rw [← Real.rpow_neg hs_pos.le, ← Real.rpow_add hs_pos]; congr 1; norm_num
        rw [hexp]
        have := cMert3_pos.ne'; have := hD0p_pos.ne'
        have := (Real.rpow_pos_of_pos hs_pos ((1 : ℝ) / 10)).ne'
        field_simp
      calc 4 * L_pair = ((s : ℝ) / 3) * ((1 / (96 * cMert3 * (D0 + 1))) * (s : ℝ) ^ (-(23 / 30 : ℝ))) := by
              dsimp only [L_pair]
              have hexp : (s : ℝ) * (s : ℝ) ^ (-(23 / 30 : ℝ)) = (s : ℝ) ^ ((7 : ℝ) / 30) := by
                conv_lhs => arg 1; rw [← Real.rpow_one (s : ℝ)]
                rw [← Real.rpow_add hs_pos]; congr 1; norm_num
              have := cMert3_pos.ne'; have := hD0p_pos.ne'
              rw [← hexp]; field_simp; ring
        _ ≤ (K.card : ℝ) * ((1 / (96 * cMert3 * (D0 + 1))) * (s : ℝ) ^ (-(23 / 30 : ℝ))) := by
              rw [hK_card]
              exact mul_le_mul_of_nonneg_right hs_third (by have := cMert3_pos; positivity)
        _ = ∑ _i ∈ K, (1 / (96 * cMert3 * (D0 + 1))) * (s : ℝ) ^ (-(23 / 30 : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hterm
    -- For every `(ω_rem, S_rem, sk)` with `L_pair ≤ |act sk|`, bound the orientation-coin sum.
    have hcoin_bd : ∀ ω_rem ∈ omegaDom J Tfn, ∀ S_rem ∈ P_rem.powerset,
        ∀ sk ∈ Fintype.piFinset Dsk, L_pair ≤ ((act sk).card : ℝ) →
        ∑ ε : Fin J → Bool, ((1 : ℝ) / 2) ^ J *
          (if PhitB b_com (applySkelW K Tfn b_com ω_rem sk ε)
              (applySkelS K Tfn b_com S_rem sk ε) then (1 : ℝ) else 0) ≤
          Real.exp (-(L_pair / 4)) := by
      intro ω_rem hωr S_rem hSr sk hsk hA_ge
      have hSr_sub : S_rem ⊆ P_rem := mem_powerset.mp hSr
      have hS_inter_Pseg : ∀ ε : Fin J → Bool,
          applySkelS K Tfn b_com S_rem sk ε ∩ Pseg = S_rem ∩ Pseg := by
        intro ε
        ext p; simp only [applySkelS, mem_inter, mem_union, mem_biUnion]
        constructor
        · rintro ⟨h1 | ⟨i, hi, hp⟩, hpP⟩
          · exact ⟨h1, hpP⟩
          · have hsk_i := Fintype.mem_piFinset.mp hsk i
            simp only [Dsk, skelCoordDom, hi, ↓reduceIte, skelDom, mem_filter] at hsk_i
            have hreal_sub : (realizeGap (Tfn (i.1 + 1)) b_com (sk i) (ε i)).1 ⊆ Ifn (i.1 + 1) := by
              unfold realizeGap; split_ifs with hc
              · obtain ⟨_, _⟩ := flipPair_canon hc.1
                rcases hsk_i' : sk i with ⟨Si, si⟩
                have hc1 : isCanonPair (Tfn (i.1 + 1)) b_com (Si, si) := hsk_i' ▸ hc.1
                cases si with
                | none => cases hc1
                | some pb =>
                  rcases hc1 with ⟨_, hp', p0, _, _, rfl⟩
                  simp [flipPair, singleton_subset_iff, hTI_K i hi hp']
              · exact mem_powerset.mp (mem_product.mp hsk_i.1).1
            exact False.elim (Finset.disjoint_left.mp (hI_disj_Pseg i hi) hpP (hreal_sub hp))
        · rintro ⟨h1, hpP⟩; exact ⟨Or.inl h1, hpP⟩
      by_cases hcard_seg : ((S_rem ∩ Pseg).card : ℝ) ≤ 3 * Lseg
      · -- Union bound over `seg0 ⊆ S_rem ∩ Pseg`.
        let goodAt : Finset ℕ → (Fin J → Bool) → Prop := fun seg0 ε =>
          let ω := applySkelW K Tfn b_com ω_rem sk ε
          let S_d := applySkelS K Tfn b_com S_rem sk ε
          ∃ n ∈ Icc 1 X, n % F = rF ∧ natPat Plo n = u_lo ∧
            isGoodN α θ D0 Y Ystar X n ∧ n ∉ fullCong Q₀ a ∧
            ¬ hasCollision ω (natPat (primesIoc (Y : ℝ) ((X : ℝ) ^ θ)) n) ∧
            ∃ q ∈ Q_X, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
              selectedCmp Y J θ (X : ℝ) D0 Ystar Q_X Q₀ a n q ω = c ∧
              highSupp w q = S_d ∧
              resPat S_d (a q) = guessedHiPat Pseg b_com S_d seg0
        have hcov_eps : ∑ ε : Fin J → Bool, ((1 : ℝ) / 2) ^ J *
              (if PhitB b_com (applySkelW K Tfn b_com ω_rem sk ε)
                  (applySkelS K Tfn b_com S_rem sk ε) then (1 : ℝ) else 0) ≤
            ∑ seg0 ∈ (S_rem ∩ Pseg).powerset,
              ((univ.filter (goodAt seg0)).card : ℝ) * ((1 : ℝ) / 2) ^ J := by
          calc _ = ∑ ε : Fin J → Bool, (if PhitB b_com (applySkelW K Tfn b_com ω_rem sk ε)
                    (applySkelS K Tfn b_com S_rem sk ε) then ((1 : ℝ) / 2) ^ J else 0) :=
                  Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
            _ ≤ ∑ ε : Fin J → Bool, ∑ seg0 ∈ (S_rem ∩ Pseg).powerset,
                  (if goodAt seg0 ε then ((1 : ℝ) / 2) ^ J else 0) := by
                refine Finset.sum_le_sum fun ε _ => ?_
                split_ifs with hp
                · obtain ⟨_, seg0, hseg, rest⟩ := hp
                  rw [hS_inter_Pseg ε] at hseg
                  refine (le_of_eq ?_).trans (Finset.single_le_sum
                    (f := fun s0 => if goodAt s0 ε then ((1 : ℝ) / 2) ^ J else 0)
                    (fun _ _ => by split_ifs <;> positivity) (mem_powerset.mpr hseg))
                  exact (ite_eq_left_iff.mpr fun h => False.elim (h rest)).symm
                · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
            _ = _ := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun seg0 _ => ?_
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        -- Helper: `testPat c u_lo ω u_hi` is unchanged when `ω` replaces `ω_rem` on `K`.
        have htestPat_ω : ∀ ε : Fin J → Bool, ∀ u_hi : Finset ℕ × Finset ℕ,
            testPat Y J θ (X : ℝ) D0 Ystar c u_lo (applySkelW K Tfn b_com ω_rem sk ε) u_hi =
              testPat Y J θ (X : ℝ) D0 Ystar c u_lo ω_rem u_hi := by
          intro ε u_hi
          have hreal_mem_I : ∀ i ∈ K, ∀ p b',
              (realizeGap (Tfn (i.1 + 1)) b_com (sk i) (ε i)).2 = some (p, b') → p ∈ Ifn (i.1 + 1) := by
            intro i hi p b' hsome
            have hsk_i := Fintype.mem_piFinset.mp hsk i
            simp only [Dsk, skelCoordDom, hi, ↓reduceIte, skelDom, mem_filter] at hsk_i
            unfold realizeGap at hsome; split_ifs at hsome with hc
            · rcases hsk_i' : sk i with ⟨Si, si⟩
              rw [hsk_i'] at hsome
              have hc1 : isCanonPair (Tfn (i.1 + 1)) b_com (Si, si) := hsk_i' ▸ hc.1
              cases si with
              | none => cases hc1
              | some pb =>
                rcases hc1 with ⟨_, _, p0, hp0, _, rfl⟩
                simp only [flipPair, singleton_nonempty, ↓reduceDIte, min'_singleton,
                  Option.some.injEq, Prod.mk.injEq] at hsome
                exact hTI_K i hi (hsome.1 ▸ hp0)
            · have hp_mem := (mem_product.mp hsk_i.1).2
              rw [hsome] at hp_mem
              exact hTI_K i hi (mem_propDom_some.mp hp_mem)
          have hps : propSet (applySkelW K Tfn b_com ω_rem sk ε) Plo = propSet ω_rem Plo := by
            simp only [propSet, Prod.mk.injEq]
            have hcol : ∀ b' : Bool,
                Plo.filter (fun p => ∃ i : Fin J, applySkelW K Tfn b_com ω_rem sk ε i = some (p, b')) =
                Plo.filter (fun p => ∃ i : Fin J, ω_rem i = some (p, b')) := fun b' => by
              ext p; rw [mem_filter, mem_filter]
              refine and_congr_right fun hpP => exists_congr fun i => ?_
              dsimp only [applySkelW]
              by_cases hi : i ∈ K
              · simp only [hi, ↓reduceIte]
                have h1 : (realizeGap (Tfn (i.1 + 1)) b_com (sk i) (ε i)).2 ≠ some (p, b') := fun hs =>
                  Finset.disjoint_left.mp (hI_disj_Plo i hi) hpP (hreal_mem_I i hi p b' hs)
                have h2 : ω_rem i ≠ some (p, b') := fun hs => by
                  have := Fintype.mem_piFinset.mp hωr i
                  rw [hs] at this
                  exact Finset.disjoint_left.mp (hI_disj_Plo i hi) hpP
                    (hTI_K i hi (mem_propDom_some.mp this))
                exact iff_of_false h1 h2
              · simp only [hi, ↓reduceIte]
            exact ⟨hcol false, hcol true⟩
          unfold testPat
          change (match c with | .win i => _ | .mark _ => _ | .term => _) = _
          cases c with
          | mark _ => dsimp only; rw [hps]
          | term => dsimp only; rw [hps]
          | win r =>
            dsimp only
            have hr_notin : ∀ h' : 1 ≤ r ∧ r ≤ J, (⟨r - 1, by omega⟩ : Fin J) ∉ K := by
              intro h' hm
              have hle : (r - 1) + 1 ≤ s / 2 := (mem_filter.mp hm).2
              have : s = r - 1 := rfl
              omega
            have hoa : omegaAt (applySkelW K Tfn b_com ω_rem sk ε) r = omegaAt ω_rem r := by
              unfold omegaAt; split_ifs with h'
              · simp only [applySkelW, hr_notin h', ↓reduceIte]
              · rfl
            rw [hps, hoa]
        -- Helper: each `i ∈ K` with `realizeGap` stays inside `Ifn (i.1 + 1)`.
        have hreal1_sub : ∀ i ∈ K, ∀ ε : Fin J → Bool,
            (realizeGap (Tfn (i.1 + 1)) b_com (sk i) (ε i)).1 ⊆ Ifn (i.1 + 1) := by
          intro i hi ε
          have hsk_i := Fintype.mem_piFinset.mp hsk i
          simp only [Dsk, skelCoordDom, hi, ↓reduceIte, skelDom, mem_filter] at hsk_i
          unfold realizeGap; split_ifs with hc
          · rcases hsk_i' : sk i with ⟨Si, si⟩
            have hc1 : isCanonPair (Tfn (i.1 + 1)) b_com (Si, si) := hsk_i' ▸ hc.1
            cases si with
            | none => cases hc1
            | some pb =>
              rcases hc1 with ⟨_, hp', p0, _, _, rfl⟩
              simp [flipPair, singleton_subset_iff, hTI_K i hi hp']
          · exact mem_powerset.mp (mem_product.mp hsk_i.1).1
        have hreal2_mem : ∀ i ∈ K, ∀ ε : Fin J → Bool, ∀ p b',
            (realizeGap (Tfn (i.1 + 1)) b_com (sk i) (ε i)).2 = some (p, b') → p ∈ Tfn (i.1 + 1) := by
          intro i hi ε p b' hs
          have hsk_i := Fintype.mem_piFinset.mp hsk i
          simp only [Dsk, skelCoordDom, hi, ↓reduceIte, skelDom, mem_filter] at hsk_i
          unfold realizeGap at hs; split_ifs at hs with hc
          · rcases hsk_i' : sk i with ⟨Si, si⟩
            rw [hsk_i'] at hs
            have hc1 : isCanonPair (Tfn (i.1 + 1)) b_com (Si, si) := hsk_i' ▸ hc.1
            cases si with
            | none => cases hc1
            | some pb =>
              rcases hc1 with ⟨_, _, p0, hp0, _, rfl⟩
              simp only [flipPair, singleton_nonempty, ↓reduceDIte, min'_singleton,
                Option.some.injEq, Prod.mk.injEq] at hs
              exact hs.1 ▸ hp0
          · have hm := (mem_product.mp hsk_i.1).2; rw [hs] at hm; exact mem_propDom_some.mp hm
        -- For each `seg0 ⊆ S_rem ∩ Pseg`, apply `card_bool_fn_det_on_le` on `act sk`.
        have hseg_bd : ∀ seg0 ∈ (S_rem ∩ Pseg).powerset,
            ((univ.filter (goodAt seg0)).card : ℝ) * ((1 : ℝ) / 2) ^ J ≤
              (2 : ℝ) ^ (-((act sk).card : ℝ)) := by
          intro seg0 hseg0
          have hseg0_sub : seg0 ⊆ S_rem ∩ Pseg := mem_powerset.mp hseg0
          let maskSet : ℕ → (Fin J → Bool) → Finset ℕ := fun a_idx ε =>
            S_rem ∪
              ((K \ act sk).biUnion fun i => (sk i).1) ∪
              (((act sk).filter (fun i => i.1 < a_idx)).biUnion fun i =>
                (realizeGap (Tfn (i.1 + 1)) b_com (sk i) (ε i)).1) ∪
              (((act sk).filter (fun i => a_idx ≤ i.1)).biUnion fun i => bothPrimes (sk i))
          have hmask_congr : ∀ a_idx : ℕ, ∀ ε₁ ε₂ : Fin J → Bool,
              (∀ i ∈ act sk, i.1 < a_idx → ε₁ i = ε₂ i) →
              maskSet a_idx ε₁ = maskSet a_idx ε₂ := by
            intro a_idx ε₁ ε₂ heq
            dsimp only [maskSet]
            congr 2
            exact Finset.biUnion_congr rfl fun i hi => by
              rw [heq i (mem_filter.mp hi).1 (mem_filter.mp hi).2]
          have hmask_sup : ∀ a_idx : ℕ, ∀ ε : Fin J → Bool,
              applySkelS K Tfn b_com S_rem sk ε ⊆ maskSet a_idx ε := by
            intro a_idx ε p hp
            rcases mem_union.mp hp with hpS | hpU
            · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hpS))
            · rcases mem_biUnion.mp hpU with ⟨i, hiK, hpi⟩
              by_cases hiA : i ∈ act sk
              · by_cases hlt : i.1 < a_idx
                · exact mem_union_left _ (mem_union_right _
                    (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hiA, hlt⟩, hpi⟩))
                · refine mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hiA, not_lt.mp hlt⟩, ?_⟩)
                  have hc_i := (mem_filter.mp hiA).2
                  rcases hsk_i' : sk i with ⟨Si, si⟩
                  rw [hsk_i'] at hpi hc_i
                  cases si with
                  | none => cases hc_i
                  | some pb =>
                    rcases hc_i with ⟨_, hp', p0, hp0, _, rfl⟩
                    unfold realizeGap at hpi; split_ifs at hpi
                    · simp only [flipPair, singleton_nonempty, ↓reduceDIte, min'_singleton,
                        mem_singleton] at hpi
                      simp [bothPrimes, hpi]
                    · simp only [mem_singleton] at hpi
                      simp [bothPrimes, hpi]
              · have hnc : ¬ isCanonPair (Tfn (i.1 + 1)) b_com (sk i) := fun hc =>
                  hiA (mem_filter.mpr ⟨hiK, hc⟩)
                simp only [realizeGap, hnc, false_and, ↓reduceIte] at hpi
                exact mem_union_left _ (mem_union_left _ (mem_union_right _
                  (mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨hiK, hiA⟩, hpi⟩)))
          have hdet_single : ∀ i0 ∈ act sk, ∀ ε : Fin J → Bool, goodAt seg0 ε →
              ∀ p_lo p_hi : ℕ, sk i0 = ({p_lo}, some (p_hi, b_com)) → p_lo < p_hi →
              p_lo ∈ Tfn (i0.1 + 1) → p_hi ∈ Tfn (i0.1 + 1) →
              (ε i0 = true → testF Y Q_X Q₀ a rF (testPat Y J θ (X : ℝ) D0 Ystar c u_lo ω_rem
                (guessedHiPat Pseg b_com ((maskSet i0.1 ε).erase p_lo) seg0))) ∧
              (ε i0 = false → ¬ testF Y Q_X Q₀ a rF (testPat Y J θ (X : ℝ) D0 Ystar c u_lo ω_rem
                (guessedHiPat Pseg b_com ((maskSet i0.1 ε).erase p_lo) seg0))) := by
            intro i0 hi0A ε hgood p_lo p_hi hsk0 hlt hplo_T hphi_T
            have hi0K := (mem_filter.mp hi0A).1
            have hi0_le := (mem_filter.mp hi0K).2
            rcases hgood with ⟨n, hnI, hnr, hnu, _, hnQ0, hnc, q, hqQ, hqn, hmod, hsel, hSd_eq, hres_eq⟩
            have hqsf' := hQsf q hqQ
            have hspec := selectedCmp_spec h hqQ hqn (mem_Icc.mp hnI).2 (mem_Icc.mp hnI).1 hnQ0
              (fun q₀ hq₀ => ⟨(hQ0 q₀ hq₀).2.2, (hQ0 q₀ hq₀).2.1⟩) hmod
              (applySkelW K Tfn b_com ω_rem sk ε)
            dsimp only at hspec
            rw [hsel, hnr, hnu, hSd_eq, hres_eq, htestPat_ω] at hspec
            have hS_inter_i0 : applySkelS K Tfn b_com S_rem sk ε ∩ Ifn (i0.1 + 1) =
                (realizeGap (Tfn (i0.1 + 1)) b_com (sk i0) (ε i0)).1 := by
              ext p; simp only [applySkelS, mem_inter, mem_union, mem_biUnion]
              constructor
              · rintro ⟨hpS | ⟨i, hiK, hpi⟩, hpI⟩
                · have := (mem_sdiff.mp (hSr_sub hpS)).2
                  exact False.elim (this (mem_biUnion.mpr ⟨i0, hi0K, hpI⟩))
                · by_cases hii : i = i0
                  · subst hii; exact hpi
                  · exact False.elim (Finset.disjoint_left.mp (hId_K i hiK i0 hi0K hii)
                      (hreal1_sub i hiK ε hpi) hpI)
              · intro hp; exact ⟨Or.inr ⟨i0, hi0K, hp⟩, hreal1_sub i0 hi0K ε hp⟩
            constructor
            · intro htrue
              have hp_notin : p_lo ∉ applySkelS K Tfn b_com S_rem sk ε := by
                intro hmem
                have h1 : p_lo ∈ (realizeGap (Tfn (i0.1 + 1)) b_com (sk i0) true).1 := by
                  rw [← htrue, ← hS_inter_i0]; exact mem_inter.mpr ⟨hmem, hTI_K i0 hi0K hplo_T⟩
                have hc0 := (mem_filter.mp hi0A).2
                have hrf : realizeGap (Tfn (i0.1 + 1)) b_com (sk i0) true = ({p_hi}, some (p_lo, b_com)) := by
                  have hc0' : isCanonPair (Tfn (i0.1 + 1)) b_com ({p_lo}, some (p_hi, b_com)) :=
                    ⟨rfl, hphi_T, p_lo, hplo_T, hlt, rfl⟩
                  rw [hsk0]; simp [realizeGap, hc0', flipPair]
                rw [hrf] at h1
                have heq : p_lo = p_hi := mem_singleton.mp h1
                omega
              have hsub : applySkelS K Tfn b_com S_rem sk ε ⊆ (maskSet i0.1 ε).erase p_lo :=
                subset_erase.mpr ⟨hmask_sup i0.1 ε, hp_notin⟩
              exact testF_mono (testPat_mono_hi (guessedHiPat_mono hsub)) hspec.2.2.2.1
            · intro hfalse htf
              set k := i0.1 + 1
              set ω := applySkelW K Tfn b_com ω_rem sk ε
              set S_d := applySkelS K Tfn b_com S_rem sk ε
              have hc0 := (mem_filter.mp hi0A).2
              have hreal0 : realizeGap (Tfn k) b_com (sk i0) false = ({p_lo}, some (p_hi, b_com)) := by
                simp only [realizeGap, Bool.false_eq_true, and_false, ↓reduceIte, hsk0]
              have hplo_S : p_lo ∈ S_d := by
                refine mem_union_right _ (mem_biUnion.mpr ⟨i0, hi0K, ?_⟩)
                rw [hfalse, hreal0]; exact mem_singleton_self p_lo
              have hplo_q : p_lo ∣ q :=
                Nat.dvd_of_mem_primeFactors (mem_filter.mp (hSd_eq.symm ▸ hplo_S)).1
              have hreg : isRegular θ (X : ℝ) D0 k n q :=
                isRegular_of_mem_Ttop hqsf'.2.1 hqn hplo_q hplo_T
              have hfail := hspec.2.2.2.2 k (mem_Icc.mpr ⟨Nat.succ_pos _, hi0_le.trans (Nat.div_le_self s 2)⟩) hreg
              apply hfail
              refine testF_mono ?_ htf
              -- Show `patLe u_fail u_win` where `u_win = testPat (.win k) ...`.
              have hz_le_zk : z ≤ zScale θ (X : ℝ) D0 k := by
                have hzh : zScale θ (X : ℝ) D0 (s / 2) ≤ zScale θ (X : ℝ) D0 k := by
                  have := yScale_antitone h.hθ h.hX1 hD0_1 hi0_le
                  unfold zScale; nlinarith only [this, (yScale_pos θ (X : ℝ) D0 (s / 2)).le]
                exact hzw.2.1.trans (hw_Wseg.trans (hWseg_zh.trans hzh))
              have hzk_le_y0 : zScale θ (X : ℝ) D0 k ≤ (X : ℝ) ^ θ := by
                rw [← yScale_zero (by linarith only [h.hX1])]
                exact ((gap_chain h.hθ h.hX1 hD0_1 (Nat.succ_pos _)).2.1.trans
                  (gap_chain h.hθ h.hX1 hD0_1 (Nat.succ_pos _)).2.2).trans
                  (yScale_antitone h.hθ h.hX1 hD0_1 (Nat.zero_le _))
              set Pzk := primesIoc (Y : ℝ) (zScale θ (X : ℝ) D0 k)
              have hPlo_sub : Plo ⊆ Pzk := primesIoc_mono le_rfl hz_le_zk
              have hPzk_sub : Pzk ⊆ primesIoc (Y : ℝ) ((X : ℝ) ^ θ) := primesIoc_mono le_rfl hzk_le_y0
              have hprop_in_fill : ∀ p : ℕ, ∀ b' : Bool, p ∈ Pzk →
                  (∃ i : Fin J, ω i = some (p, b')) →
                  if b' then p ∈ (fillPat (natPat Pzk n) (propSet ω Pzk)).2
                  else p ∈ (fillPat (natPat Pzk n) (propSet ω Pzk)).1 := by
                intro p b' hpP ⟨i, hi⟩
                have hnb : p ∉ (natPat Pzk n).1 ∪ (natPat Pzk n).2 := fun hm => by
                  apply hnc; refine ⟨i, p, b', hi, ?_⟩
                  simp only [natPat, mem_union, mem_filter] at hm ⊢
                  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨hPzk_sub h1, h2⟩
                  · exact Or.inr ⟨hPzk_sub h1, h2⟩
                cases b' <;> dsimp only [fillPat, propSet, Bool.false_eq_true, ↓reduceIte] <;>
                  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hpP, i, hi⟩, hnb⟩)
              have hnat_in_fill : ∀ p : ℕ, ∀ b' : Bool, p ∈ Pzk →
                  (if b' then (n : ℤ) ≡ 1 [ZMOD (p : ℤ)] else (n : ℤ) ≡ 0 [ZMOD (p : ℤ)]) →
                  if b' then p ∈ (fillPat (natPat Pzk n) (propSet ω Pzk)).2
                  else p ∈ (fillPat (natPat Pzk n) (propSet ω Pzk)).1 := by
                intro p b' hpP hm
                cases b' <;> simp only [fillPat, natPat, mem_union, mem_filter] at hm ⊢
                · exact Or.inl ⟨hpP, hm⟩
                · exact Or.inl ⟨hpP, hm⟩
              have hplo_fill : ∀ p : ℕ,
                  (p ∈ (fillPat u_lo (propSet ω_rem Plo)).1 →
                    p ∈ (fillPat (natPat Pzk n) (propSet ω Pzk)).1) ∧
                  (p ∈ (fillPat u_lo (propSet ω_rem Plo)).2 →
                    p ∈ (fillPat (natPat Pzk n) (propSet ω Pzk)).2) := by
                intro p
                have hgo : ∀ b' : Bool,
                    (if b' then p ∈ (fillPat u_lo (propSet ω_rem Plo)).2
                     else p ∈ (fillPat u_lo (propSet ω_rem Plo)).1) →
                    (if b' then p ∈ (fillPat (natPat Pzk n) (propSet ω Pzk)).2
                     else p ∈ (fillPat (natPat Pzk n) (propSet ω Pzk)).1) := by
                  intro b' hm
                  have hps_eq : propSet ω Plo = propSet ω_rem Plo := by
                    simp only [propSet, Prod.mk.injEq]
                    have hc' : ∀ b0 : Bool,
                        Plo.filter (fun p => ∃ i : Fin J, ω i = some (p, b0)) =
                        Plo.filter (fun p => ∃ i : Fin J, ω_rem i = some (p, b0)) := fun b0 => by
                      ext x; simp only [mem_filter, ω, applySkelW]
                      refine and_congr_right fun hxP => exists_congr fun i => ?_
                      by_cases hi : i ∈ K
                      · simp only [hi, ↓reduceIte]
                        refine iff_of_false (fun hs => Finset.disjoint_left.mp (hI_disj_Plo i hi) hxP
                            (hTI_K i hi (hreal2_mem i hi ε x b0 hs))) (fun hs => by
                          have := Fintype.mem_piFinset.mp hωr i; rw [hs] at this
                          exact Finset.disjoint_left.mp (hI_disj_Plo i hi) hxP
                            (hTI_K i hi (mem_propDom_some.mp this)))
                      · simp only [hi, ↓reduceIte]
                    exact ⟨hc' false, hc' true⟩
                  rw [← hnu, ← hps_eq] at hm
                  cases b'
                  · simp only [fillPat, natPat, propSet, mem_union, mem_sdiff, mem_filter] at hm
                    rcases hm with ⟨hpP, hm0⟩ | ⟨⟨hpP, ex⟩, _⟩
                    · exact hnat_in_fill p false (hPlo_sub hpP) hm0
                    · exact hprop_in_fill p false (hPlo_sub hpP) ex
                  · simp only [fillPat, natPat, propSet, mem_union, mem_sdiff, mem_filter] at hm
                    rcases hm with ⟨hpP, hm1⟩ | ⟨⟨hpP, ex⟩, _⟩
                    · exact hnat_in_fill p true (hPlo_sub hpP) hm1
                    · exact hprop_in_fill p true (hPlo_sub hpP) ex
                exact ⟨hgo false, hgo true⟩
              let u_win := testPat Y J θ (X : ℝ) D0 Ystar (.win k) (natPat Pzk n) ω
                (resPat (highSupp (wScale θ (X : ℝ) D0 k) q) (a q))
              have hfill_in_win : ∀ p : ℕ, ∀ b' : Bool,
                  (if b' then p ∈ (fillPat (natPat Pzk n) (propSet ω Pzk)).2
                   else p ∈ (fillPat (natPat Pzk n) (propSet ω Pzk)).1) →
                  if b' then p ∈ u_win.2 else p ∈ u_win.1 := by
                intro p b' hm
                cases b' <;> simp only [u_win, testPat, Cmp.zOf, patUnion, mem_union] at hm ⊢ <;>
                  exact Or.inl hm
              have hhi_in_win : ∀ p : ℕ, ∀ b' : Bool,
                  (if b' then p ∈ (guessedHiPat Pseg b_com ((maskSet i0.1 ε).erase p_lo) seg0).2
                   else p ∈ (guessedHiPat Pseg b_com ((maskSet i0.1 ε).erase p_lo) seg0).1) →
                  if b' then p ∈ u_win.2 else p ∈ u_win.1 := by
                intro p b' hm
                -- Extract whether `p ∈ S_d` or `p ∈ bothPrimes (sk i)` for some `i ∈ act sk, i0.1 ≤ i.1`.
                have hp_mem_info : (p ∈ S_d ∧ p ≠ p_lo ∧
                    (if b' then p ∈ (resPat S_d (a q)).2 else p ∈ (resPat S_d (a q)).1)) ∨
                    (b' = b_com ∧ p ≠ p_lo ∧ ∃ i ∈ act sk, i0.1 ≤ i.1 ∧ p ∈ bothPrimes (sk i) ∧ p ∉ S_d) := by
                  have hseg0_S : ∀ x ∈ seg0, x ∈ S_d ∧ x ∈ Pseg ∧ x ≠ p_lo := fun x hx => by
                    have h1 := hseg0_sub hx
                    have h2 := mem_inter.mp h1
                    have hne : x ≠ p_lo := fun he =>
                      Finset.disjoint_left.mp (hI_disj_Pseg i0 hi0K) (he ▸ h2.2) (hTI_K i0 hi0K hplo_T)
                    exact ⟨mem_union_left _ h2.1, h2.2, hne⟩
                  by_cases hp_seg : p ∈ seg0
                  · obtain ⟨hpS, _, hne⟩ := hseg0_S p hp_seg
                    have hcol : b' = false := by
                      cases b' with
                      | false => rfl
                      | true =>
                        cases b_com <;> simp only [guessedHiPat, Bool.false_eq_true, ↓reduceIte,
                          mem_sdiff, mem_union, mem_inter] at hm
                        · exact False.elim (hm.2 hp_seg)
                        · rcases hm with ⟨_, hns⟩ | ⟨_, hnP⟩
                          · exact False.elim (hns hp_seg)
                          · exact False.elim (hnP (mem_inter.mp (hseg0_sub hp_seg)).2)
                    subst hcol
                    refine Or.inl ⟨hpS, hne, ?_⟩
                    rw [hres_eq]
                    cases b_com <;> simp [guessedHiPat, hp_seg]
                  · have hp_er : p ∈ (maskSet i0.1 ε).erase p_lo := by
                      cases b_com <;> cases b' <;> simp only [guessedHiPat, Bool.false_eq_true,
                        ↓reduceIte, mem_union, mem_sdiff, mem_inter] at hm
                      · rcases hm with h | h; exact False.elim (hp_seg h); exact h.1
                      · exact hm.1.1
                      · exact False.elim (hp_seg hm)
                      · rcases hm with h | h; exact h.1.1; exact h.1
                    have hne : p ≠ p_lo := (mem_erase.mp hp_er).1
                    have hp_m := (mem_erase.mp hp_er).2
                    by_cases hpP : p ∈ Pseg
                    · have hpS : p ∈ S_d := by
                        have hnot_K : ∀ i ∈ K, p ∉ Ifn (i.1 + 1) := fun i hi =>
                          Finset.disjoint_left.mp (hI_disj_Pseg i hi) hpP
                        simp only [maskSet, mem_union, mem_biUnion] at hp_m
                        rcases hp_m with ((hpSr | ⟨i, hi, hpi⟩) | ⟨i, hi, hpi⟩) | ⟨i, hi, hpi⟩
                        · exact mem_union_left _ hpSr
                        · have hiK := (mem_sdiff.mp hi).1
                          have hsk_i := Fintype.mem_piFinset.mp hsk i
                          simp only [Dsk, skelCoordDom, hiK, ↓reduceIte, skelDom, mem_filter] at hsk_i
                          exact False.elim (hnot_K i hiK (mem_powerset.mp (mem_product.mp hsk_i.1).1 hpi))
                        · exact False.elim (hnot_K i (mem_filter.mp (mem_filter.mp hi).1).1
                            (hreal1_sub i (mem_filter.mp (mem_filter.mp hi).1).1 ε hpi))
                        · have hiA := (mem_filter.mp hi).1
                          have hiK := (mem_filter.mp hiA).1
                          have hc_i := (mem_filter.mp hiA).2
                          rcases hsk_i' : sk i with ⟨Si, si⟩
                          rw [hsk_i'] at hpi hc_i
                          cases si with
                          | none => cases hc_i
                          | some pb =>
                            rcases hc_i with ⟨_, hp', p0, hp0, _, rfl⟩
                            simp only [bothPrimes, mem_insert, mem_singleton] at hpi
                            rcases hpi with rfl | rfl <;>
                              exact False.elim (hnot_K i hiK (hTI_K i hiK (by assumption)))
                      have hcol : b' = true := by
                        cases b' with
                        | true => rfl
                        | false =>
                          cases b_com <;> simp only [guessedHiPat, Bool.false_eq_true, ↓reduceIte,
                            mem_union, mem_sdiff] at hm
                          · rcases hm with h | h; exact False.elim (hp_seg h); exact False.elim (h.2 hpP)
                          · exact False.elim (hp_seg hm)
                      subst hcol
                      refine Or.inl ⟨hpS, hne, ?_⟩
                      rw [hres_eq]
                      cases b_com <;> simp [guessedHiPat, hpS, hpP, hp_seg]
                    · have hcol : b' = b_com := by
                        cases b_com <;> cases b' <;> simp only [guessedHiPat, Bool.false_eq_true,
                          ↓reduceIte, mem_union, mem_sdiff, mem_inter] at hm ⊢
                        · exact False.elim (hpP hm.1.2)
                        · exact False.elim (hp_seg hm)
                      subst hcol
                      by_cases hpS : p ∈ S_d
                      · refine Or.inl ⟨hpS, hne, ?_⟩
                        rw [hres_eq]
                        cases b' <;> simp [guessedHiPat, hpS, hpP]
                      · refine Or.inr ⟨rfl, hne, ?_⟩
                        simp only [maskSet, mem_union, mem_biUnion] at hp_m
                        rcases hp_m with ((hpSr | ⟨i, hi, hpi⟩) | ⟨i, hi, hpi⟩) | ⟨i, hi, hpi⟩
                        · exact False.elim (hpS (mem_union_left _ hpSr))
                        · rcases mem_sdiff.mp hi with ⟨hiK, hniA⟩
                          have hnc' : ¬ isCanonPair (Tfn (i.1 + 1)) b' (sk i) := fun hc =>
                            hniA (mem_filter.mpr ⟨hiK, hc⟩)
                          refine False.elim (hpS (mem_union_right _ (mem_biUnion.mpr ⟨i, hiK, ?_⟩)))
                          simpa only [realizeGap, hnc', false_and, ↓reduceIte] using hpi
                        · have hiK := (mem_filter.mp (mem_filter.mp hi).1).1
                          exact False.elim (hpS (mem_union_right _ (mem_biUnion.mpr ⟨i, hiK, hpi⟩)))
                        · rcases mem_filter.mp hi with ⟨hiA, hge⟩
                          exact ⟨i, hiA, hge, hpi, hpS⟩
                rcases hp_mem_info with ⟨hpS, hne, hres⟩ | ⟨rfl, hne, i, hiA, hge, hpb, hp_notS⟩
                · have hp_q : p ∈ q.primeFactors := (mem_filter.mp (hSd_eq.symm ▸ hpS)).1
                  have hp_w : Nat.floor w < p := (mem_filter.mp (hSd_eq.symm ▸ hpS)).2
                  have hpr := Nat.prime_of_mem_primeFactors hp_q
                  have hp_gt_Y : (Y : ℝ) < (p : ℝ) := hYw.trans_lt ((Nat.floor_lt (by linarith only [hw1])).mp hp_w)
                  by_cases hle_zk : (p : ℝ) ≤ zScale θ (X : ℝ) D0 k
                  · refine hfill_in_win p b' (hnat_in_fill p b'
                      (mem_primesIoc.mpr ⟨hpr, hp_gt_Y, hle_zk⟩) ?_)
                    have hnq : (n : ℤ) ≡ a q [ZMOD (p : ℤ)] :=
                      hmod.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp_q))
                    cases b' <;> simp only [resPat, mem_filter] at hres ⊢
                    · exact hnq.trans hres.2
                    · exact hnq.trans hres.2
                  · by_cases hgt_wk : wScale θ (X : ℝ) D0 k < (p : ℝ)
                    · have hwk_nn : 0 ≤ wScale θ (X : ℝ) D0 k := (yScale_pos ..).le
                      have hp_hi : p ∈ highSupp (wScale θ (X : ℝ) D0 k) q :=
                        mem_filter.mpr ⟨hp_q, (Nat.floor_lt hwk_nn).mpr hgt_wk⟩
                      cases b' <;> simp only [resPat, u_win, testPat, patUnion, mem_union, mem_filter] at hres ⊢
                      · exact Or.inr (Or.inr ⟨hp_hi, hres.2⟩)
                      · exact Or.inr (Or.inr ⟨hp_hi, hres.2⟩)
                    · have hpI : p ∈ Ifn k := mem_primesIoc.mpr ⟨hpr, not_le.mp hle_zk, not_lt.mp hgt_wk⟩
                      have hp1 : p ∈ (realizeGap (Tfn k) b_com (sk i0) (ε i0)).1 := by
                        rw [← hS_inter_i0]; exact mem_inter.mpr ⟨hpS, hpI⟩
                      rw [hfalse, hreal0] at hp1
                      exact False.elim (hne (mem_singleton.mp hp1))
                · have hiK := (mem_filter.mp hiA).1
                  have hc_i := (mem_filter.mp hiA).2
                  have hω_i : ω i = some (p, b') ∧ p ∈ Tfn (i.1 + 1) := by
                    rcases hsk_i' : sk i with ⟨Si, si⟩
                    rw [hsk_i'] at hpb hc_i
                    cases si with
                    | none => cases hc_i
                    | some pb =>
                      rcases hc_i with ⟨rfl, hp', p0, hp0, _, rfl⟩
                      simp only [bothPrimes, mem_insert, mem_singleton] at hpb
                      have hmem_S : ∀ x, x ∈ (realizeGap (Tfn (i.1 + 1)) pb.2 ({p0}, some (pb.1, pb.2)) (ε i)).1 → x ∈ S_d :=
                        fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨i, hiK, by rw [hsk_i']; exact hx⟩)
                      have hci : isCanonPair (Tfn (i.1 + 1)) pb.2 ({p0}, some (pb.1, pb.2)) :=
                        ⟨rfl, hp', p0, hp0, by assumption, rfl⟩
                      cases hεi : ε i
                      · rcases hpb with rfl | rfl
                        · refine ⟨?_, hp'⟩
                          simp [ω, applySkelW, hiK, hsk_i', hεi, realizeGap]
                        · refine False.elim (hp_notS (hmem_S p ?_))
                          simp [hεi, realizeGap]
                      · rcases hpb with rfl | rfl
                        · refine False.elim (hp_notS (hmem_S pb.1 ?_))
                          simp [hεi, realizeGap, hci, flipPair]
                        · refine ⟨?_, hp0⟩
                          simp [ω, applySkelW, hiK, hsk_i', hεi, realizeGap, hci, flipPair]
                  by_cases heq : i.1 = i0.1
                  · have hi_eq : i = i0 := Fin.ext heq
                    subst hi_eq
                    have hoa : omegaAt ω k = some (p, b') := by
                      unfold omegaAt
                      have hk_b : 1 ≤ k ∧ k ≤ J := ⟨Nat.succ_pos _, by omega⟩
                      simp only [hk_b, and_self, ↓reduceDIte]
                      exact hω_i.1
                    cases b' <;> dsimp only [u_win, testPat, patUnion, Bool.false_eq_true, ↓reduceIte] <;>
                      rw [hoa] <;> simp [singlePropPat]
                  · have hlt_i : k ≤ i.1 := by omega
                    have hpI := mem_primesIoc.mp (hTI_K i hiK hω_i.2)
                    have hp_zk : (p : ℝ) ≤ zScale θ (X : ℝ) D0 k :=
                      hpI.2.2.trans ((yScale_antitone h.hθ h.hX1 hD0_1 (by simp; omega)).trans
                        (gap_chain h.hθ h.hX1 hD0_1 (Nat.succ_pos _)).1)
                    have hp_Y : (Y : ℝ) < (p : ℝ) :=
                      hYw.trans_lt (mem_primesIoc.mp (hIP_K i hiK (hTI_K i hiK hω_i.2))).2.1
                    exact hfill_in_win p b' (hprop_in_fill p b'
                      (mem_primesIoc.mpr ⟨hpI.1, hp_Y, hp_zk⟩) ⟨i, hω_i.1⟩)
              -- Assemble `patLe` across the three cases of `c`.
              cases c with
              | mark _ =>
                constructor <;> intro p hp <;> simp only [testPat, patUnion, mem_union] at hp
                · rcases hp with h1 | h2
                  · exact hfill_in_win p false ((hplo_fill p).1 h1)
                  · exact hhi_in_win p false h2
                · rcases hp with h1 | h2
                  · exact hfill_in_win p true ((hplo_fill p).2 h1)
                  · exact hhi_in_win p true h2
              | term =>
                constructor <;> intro p hp <;> simp only [testPat, patUnion, mem_union] at hp
                · rcases hp with h1 | h2
                  · exact hfill_in_win p false ((hplo_fill p).1 h1)
                  · exact hhi_in_win p false h2
                · rcases hp with h1 | h2
                  · exact hfill_in_win p true ((hplo_fill p).2 h1)
                  · exact hhi_in_win p true h2
              | win r =>
                have hr_prop : ∀ p : ℕ, ∀ b' : Bool,
                    (if b' then p ∈ (singlePropPat (omegaAt ω_rem r)).2
                     else p ∈ (singlePropPat (omegaAt ω_rem r)).1) →
                    if b' then p ∈ u_win.2 else p ∈ u_win.1 := by
                  intro p b' hm
                  have hr_b : 1 ≤ r ∧ r ≤ J := hc
                  have hoa_r : omegaAt ω_rem r = ω_rem ⟨r - 1, by omega⟩ := by
                    simp only [omegaAt, hr_b, and_self, ↓reduceDIte]
                  have hoa_ω : omegaAt ω r = ω ⟨r - 1, by omega⟩ := by
                    simp only [omegaAt, hr_b, and_self, ↓reduceDIte]
                  have hnr_K : (⟨r - 1, by omega⟩ : Fin J) ∉ K := fun hmK => by
                    have hmK' : (r - 1) + 1 ≤ s / 2 := (mem_filter.mp hmK).2
                    have : s = r - 1 := rfl
                    omega
                  have hsame : ω ⟨r - 1, by omega⟩ = ω_rem ⟨r - 1, by omega⟩ := by
                    simp only [ω, applySkelW, hnr_K, ↓reduceIte]
                  rw [hoa_r] at hm
                  have hsome : ω_rem ⟨r - 1, by omega⟩ = some (p, b') := by
                    cases hcur : ω_rem ⟨r - 1, by omega⟩ with
                    | none => cases b' <;> simp [hcur, singlePropPat] at hm
                    | some pb =>
                      rcases pb with ⟨pp, bb⟩
                      cases bb <;> cases b' <;> simp only [hcur, singlePropPat, mem_singleton,
                        notMem_empty, Bool.false_eq_true, ↓reduceIte] at hm
                      · exact congrArg some (Prod.ext hm.symm rfl)
                      · exact congrArg some (Prod.ext hm.symm rfl)
                  have hpT : p ∈ Tfn r := by
                    have := Fintype.mem_piFinset.mp hωr ⟨r - 1, by omega⟩
                    rw [hsome, mem_propDom_some] at this
                    simpa [show r - 1 + 1 = r by omega] using this
                  have hpI := mem_primesIoc.mp (Ttop_subset_Igap h.hθ h.hX1 hD0_1 hr_b.1 hpT)
                  have hp_zk : (p : ℝ) ≤ zScale θ (X : ℝ) D0 k :=
                    hpI.2.2.trans ((yScale_antitone h.hθ h.hX1 hD0_1 (by have : s = r - 1 := rfl; omega)).trans
                      (gap_chain h.hθ h.hX1 hD0_1 (Nat.succ_pos _)).1)
                  have hp_Y : (Y : ℝ) < (p : ℝ) :=
                    ((by exact_mod_cast h.hYY : (Y : ℝ) ≤ Ystar).trans
                      ((hJs.1 r hr_b.2).trans (gap_chain h.hθ h.hX1 hD0_1 hr_b.1).1)).trans_lt hpI.2.1
                  exact hfill_in_win p b' (hprop_in_fill p b'
                    (mem_primesIoc.mpr ⟨hpI.1, hp_Y, hp_zk⟩) ⟨⟨r - 1, by omega⟩, hsame.trans hsome⟩)
                constructor <;> intro p hp <;> simp only [testPat, patUnion, mem_union] at hp
                · rcases hp with h1 | h2 | h3
                  · exact hfill_in_win p false ((hplo_fill p).1 h1)
                  · exact hr_prop p false h2
                  · exact hhi_in_win p false h3
                · rcases hp with h1 | h2 | h3
                  · exact hfill_in_win p true ((hplo_fill p).2 h1)
                  · exact hr_prop p true h2
                  · exact hhi_in_win p true h3
          refine le_trans (le_of_eq ?_) (card_bool_fn_det_on_le (act sk) (goodAt seg0) fun i0 hi0A ε₁ ε₂ hg1 hg2 hprev => ?_)
          · congr 1; congr 1; congr 1; ext ε; simp
          have hc0 := (mem_filter.mp hi0A).2
          rcases hsk0 : sk i0 with ⟨S0, s0⟩
          rw [hsk0] at hc0
          cases s0 with
          | none => cases hc0
          | some pb =>
            rcases hc0 with ⟨rfl, hphi_T, p_lo, hplo_T, hlt, rfl⟩
            have hd1 := hdet_single i0 hi0A ε₁ hg1 p_lo pb.1 hsk0 hlt hplo_T hphi_T
            have hd2 := hdet_single i0 hi0A ε₂ hg2 p_lo pb.1 hsk0 hlt hplo_T hphi_T
            rw [hmask_congr i0.1 ε₁ ε₂ hprev] at hd1
            cases h1 : ε₁ i0 <;> cases h2 : ε₂ i0
            · rfl
            · exact False.elim ((hd1.2 h1) (hd2.1 h2))
            · exact False.elim ((hd2.2 h2) (hd1.1 h1))
            · rfl
        calc _ ≤ ∑ _seg0 ∈ (S_rem ∩ Pseg).powerset, (2 : ℝ) ^ (-((act sk).card : ℝ)) :=
                hcov_eps.trans (Finset.sum_le_sum hseg_bd)
          _ = (2 : ℝ) ^ ((S_rem ∩ Pseg).card : ℝ) * (2 : ℝ) ^ (-((act sk).card : ℝ)) := by
                rw [Finset.sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
                  Real.rpow_natCast]
          _ = (2 : ℝ) ^ (((S_rem ∩ Pseg).card : ℝ) - ((act sk).card : ℝ)) := by
                rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
          _ ≤ (2 : ℝ) ^ (-(L_pair / 2)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hcard_seg, hseg_pair, hA_ge])
          _ ≤ Real.exp (-(L_pair / 4)) := by
                rw [Real.rpow_def_of_pos (by norm_num)]
                apply Real.exp_le_exp.mpr
                have hLp_nn : 0 ≤ L_pair := by have := cMert3_pos; positivity
                nlinarith only [half_le_log_two, hLp_nn]
      · -- When `|S_rem ∩ Pseg| > 3 Lseg`, `PhitB` is vacuously false for all `ε`.
        refine (le_of_eq ?_).trans (Real.exp_pos _).le
        exact Finset.sum_eq_zero fun ε _ => by
          have hnf : ¬ PhitB b_com (applySkelW K Tfn b_com ω_rem sk ε)
              (applySkelS K Tfn b_com S_rem sk ε) := fun hp =>
            hcard_seg (by have h1 := hp.1; rwa [hS_inter_Pseg ε] at h1)
          simp [hnf]
    -- Combine the `|act sk| < L_pair` and `L_pair ≤ |act sk|` parts.
    have hWsk_nn : ∀ sk ∈ Fintype.piFinset Dsk, 0 ≤ ∏ i : Fin J, Wsk i (sk i) := fun sk hsk =>
      Finset.prod_nonneg fun i _ => by
        dsimp only [Wsk, skelCoordW]
        split_ifs with hi
        · have := Fintype.mem_piFinset.mp hsk i
          simp only [Dsk, skelCoordDom, hi, ↓reduceIte] at this
          exact skelW_nonneg (Nat.succ_pos _) (hTI_K i hi) (fun p hp => hPhi_pr p (hIP_K i hi hp)) this
        · norm_num
    have hsum_Wsk : ∑ sk ∈ Fintype.piFinset Dsk, (∏ i : Fin J, Wsk i (sk i)) = 1 := by
      rw [sum_piFinset_prod]
      exact Finset.prod_eq_one fun i _ => by
        dsimp only [Dsk, Wsk, skelCoordDom, skelCoordW]
        split_ifs with hi
        · exact sum_skelW (hTI_K i hi) (fun p hp => hPhi_pr p (hIP_K i hi hp)) (hV_all i) b_com
        · simp
    have hbc_sum : ∑ _ε : Fin J → Bool, ((1 : ℝ) / 2) ^ J = 1 := by
      rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
    have hsk_le : ∀ ω_rem ∈ omegaDom J Tfn, ∀ S_rem ∈ P_rem.powerset,
        ∑ sk ∈ Fintype.piFinset Dsk, (∏ i : Fin J, Wsk i (sk i)) *
          ∑ ε : Fin J → Bool, ((1 : ℝ) / 2) ^ J *
            (if PhitB b_com (applySkelW K Tfn b_com ω_rem sk ε)
                (applySkelS K Tfn b_com S_rem sk ε) then (1 : ℝ) else 0) ≤
          2 * Real.exp (-(L_pair / 4)) := by
      intro ω_rem hωr S_rem hSr
      let A_lo := (Fintype.piFinset Dsk).filter (fun sk => ((act sk).card : ℝ) < L_pair)
      let A_hi := (Fintype.piFinset Dsk).filter (fun sk => ¬ ((act sk).card : ℝ) < L_pair)
      have hpart : Fintype.piFinset Dsk = A_lo ∪ A_hi := by
        ext sk; simp only [A_lo, A_hi, mem_union, mem_filter]; tauto
      have hdisj : Disjoint A_lo A_hi :=
        Finset.disjoint_left.mpr fun sk h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      rw [hpart, Finset.sum_union hdisj]
      have hlo : ∑ sk ∈ A_lo, (∏ i : Fin J, Wsk i (sk i)) *
          ∑ ε : Fin J → Bool, ((1 : ℝ) / 2) ^ J *
            (if PhitB b_com (applySkelW K Tfn b_com ω_rem sk ε)
                (applySkelS K Tfn b_com S_rem sk ε) then (1 : ℝ) else 0) ≤ Real.exp (-L_pair) := by
        refine (Finset.sum_le_sum fun sk hsk => ?_).trans
          (skel_pair_count_lower_tail K Ifn Tfn b_com hTI_K
            (fun i hi p hp => hPhi_pr p (hIP_K i hi hp)) (fun i _ => hV_all i) hμ)
        refine (mul_le_mul_of_nonneg_left ?_ (hWsk_nn sk (mem_filter.mp hsk).1)).trans_eq (mul_one _)
        calc _ ≤ ∑ _ε : Fin J → Bool, ((1 : ℝ) / 2) ^ J :=
                Finset.sum_le_sum fun ε _ => by
                  have hnn : 0 ≤ ((1 : ℝ) / 2) ^ J := by positivity
                  split_ifs <;> linarith only [hnn]
          _ = 1 := hbc_sum
      have hhi : ∑ sk ∈ A_hi, (∏ i : Fin J, Wsk i (sk i)) *
          ∑ ε : Fin J → Bool, ((1 : ℝ) / 2) ^ J *
            (if PhitB b_com (applySkelW K Tfn b_com ω_rem sk ε)
                (applySkelS K Tfn b_com S_rem sk ε) then (1 : ℝ) else 0) ≤ Real.exp (-(L_pair / 4)) := by
        calc _ ≤ ∑ sk ∈ A_hi, (∏ i : Fin J, Wsk i (sk i)) * Real.exp (-(L_pair / 4)) :=
                Finset.sum_le_sum fun sk hsk => mul_le_mul_of_nonneg_left
                  (hcoin_bd ω_rem hωr S_rem hSr sk (mem_filter.mp hsk).1 (not_lt.mp (mem_filter.mp hsk).2))
                  (hWsk_nn sk (mem_filter.mp hsk).1)
          _ ≤ ∑ sk ∈ Fintype.piFinset Dsk, (∏ i : Fin J, Wsk i (sk i)) * Real.exp (-(L_pair / 4)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun sk hsk _ =>
                  mul_nonneg (hWsk_nn sk hsk) (Real.exp_pos _).le
          _ = Real.exp (-(L_pair / 4)) := by rw [← Finset.sum_mul, hsum_Wsk, one_mul]
      have hLp_nn : 0 ≤ L_pair := by have := cMert3_pos; positivity
      have hexp_le : Real.exp (-L_pair) ≤ Real.exp (-(L_pair / 4)) :=
        Real.exp_le_exp.mpr (by linarith only [hLp_nn])
      linarith only [hlo, hhi, hexp_le]
    have hPrem_pr : ∀ p ∈ P_rem, Nat.Prime p := fun p hp => hPhi_pr p (mem_sdiff.mp hp).1
    calc _ ≤ ∑ ω_rem ∈ omegaDom J Tfn, omegaW J Tfn ω_rem *
              ∑ S_rem ∈ P_rem.powerset, piWeight P_rem S_rem * (2 * Real.exp (-(L_pair / 4))) :=
            Finset.sum_le_sum fun ω_rem hωr => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun S_rem hSr => mul_le_mul_of_nonneg_left
                (hsk_le ω_rem hωr S_rem hSr) (piWeight_nonneg hPrem_pr (mem_powerset.mp hSr)))
              (omegaW_nonneg hT2 ω_rem)
      _ = 2 * Real.exp (-(L_pair / 4)) := by
            calc _ = ∑ ω_rem ∈ omegaDom J Tfn, omegaW J Tfn ω_rem * (2 * Real.exp (-(L_pair / 4))) :=
                    Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_mul, sum_piWeight, one_mul]
              _ = 2 * Real.exp (-(L_pair / 4)) := by rw [← Finset.sum_mul, sum_omegaW hV_all, one_mul]
  -- Combine all three terms.
  have hcomb : ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
      ∑ S_d ∈ Phi.powerset, (if Phit ω S_d then piWeight Phi S_d else 0) ≤
      (∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
        ∑ S_d ∈ Phi.powerset, (if 3 * Lseg < ((S_d ∩ Pseg).card : ℝ) then piWeight Phi S_d else 0)) +
      (∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
        ∑ S_d ∈ Phi.powerset, (if PhitB false ω S_d then piWeight Phi S_d else 0)) +
      (∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
        ∑ S_d ∈ Phi.powerset, (if PhitB true ω S_d then piWeight Phi S_d else 0)) := by
    calc _ ≤ ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
              ∑ S_d ∈ Phi.powerset,
                ((if 3 * Lseg < ((S_d ∩ Pseg).card : ℝ) then piWeight Phi S_d else 0) +
                 (if PhitB false ω S_d then piWeight Phi S_d else 0) +
                 (if PhitB true ω S_d then piWeight Phi S_d else 0)) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun S_d hSd => hsplit_pt ω S_d hSd) (omegaW_nonneg hT2 ω)
      _ = _ := by
            simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  linarith only [hcomb, hseg_term, hbranch false, hbranch true]

/-- Main theorem of Section 4: for any `θ > 0` and `D₀ ≥ 1`, there exist `C4 > 0` and `S4 ≥ 100`
such that for every valid comparison `c` at step `s = c.stepOf J ≥ S4`, the expected logarithmic
weight of `cmpHitLowPivot` is `≤ C4 * C / s^2` when `c ≠ .term`, and
`≤ C4 * C * (∏_{p ≤ Y_*} p) / J^2` when `c = .term`. -/
theorem sec4_comparison_bound {θ D0 : ℝ} (hθ : 0 < θ) (hD0 : 1 ≤ D0) :
    ∃ (C4 : ℝ) (S4 : ℕ), 0 < C4 ∧ 100 ≤ S4 ∧
      ∀ {α : ℝ} {C Y Ystar X : ℕ} {Q_X Q₀ : Finset ℕ} {a : ℕ → ℤ},
        ScaleHyp α θ D0 Y Ystar X → 1 ≤ C →
        (∀ q ∈ Q_X, 1 ≤ q ∧ Squarefree q ∧ q ≤ X) →
        (∀ q ∈ Q_X, ∀ p ∈ q.primeFactors, a q ≡ 0 [ZMOD (p : ℤ)] ∨ a q ≡ 1 [ZMOD (p : ℤ)]) →
        HasBoundedHighTuples C (Q_X : Set ℕ) a →
        (∀ q₀ ∈ Q₀, 1 ≤ q₀ ∧ Squarefree q₀ ∧ q₀ ≤ Y) →
        ∀ (c : Cmp), c.valid (Jmax θ (X : ℝ) D0 Ystar) →
          let J := Jmax θ (X : ℝ) D0 Ystar
          let Tfn := Ttop θ (X : ℝ) D0
          let s := c.stepOf J
          S4 ≤ s →
          (c ≠ .term →
            ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
              ((Real.log (X : ℝ))⁻¹ *
                ∑ n ∈ (Icc 1 X).filter (cmpHitLowPivot α θ D0 Y Ystar X Q_X Q₀ a c ω), (n : ℝ)⁻¹) ≤
              C4 * (C : ℝ) / (s : ℝ) ^ 2) ∧
          (c = .term →
            ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
              ((Real.log (X : ℝ))⁻¹ *
                ∑ n ∈ (Icc 1 X).filter (cmpHitLowPivot α θ D0 Y Ystar X Q_X Q₀ a c ω), (n : ℝ)⁻¹) ≤
              C4 * (C : ℝ) * ((∏ p ∈ Nat.primesLE Ystar, p : ℕ) : ℝ) / (J : ℝ) ^ 2) := by
  let c_pair : ℝ := 1 / (1152 * cMert3 * (D0 + 1))
  have hD0p : 0 < D0 + 1 := by linarith only [hD0]
  have hcp_pos : 0 < c_pair := by have := cMert3_pos; positivity
  let C_j : ℝ := max (Real.log (1 / θ)) 0 + 16 * (D0 + 1)
  have hCj_pos : 0 < C_j := by
    have : 0 ≤ max (Real.log (1 / θ)) 0 := le_max_right _ _
    dsimp only [C_j]; linarith only [this, hD0p]
  let c_min : ℝ := min 1 (c_pair / 4)
  have hcmin_pos : 0 < c_min := lt_min (by norm_num) (by positivity)
  let K_abs : ℝ := (2 + 2 * C0scale θ D0) * (Real.exp (2 * cMert2) + 4)
  obtain ⟨J_abs, _, hJ_abs⟩ := exists_pow_le_exp_mul c_min hcmin_pos 30 K_abs
  let S4_r : ℝ := max (max 100 (max (Real.log (1 / θ)) 1 + 100 * (D0 + 1) + 100))
    (max ((6 * C_j ^ ((1 : ℝ) / 10) / c_pair) ^ 30) (J_abs ^ 10))
  let C4 : ℝ := max cDom2 (12 * cMert3)
  refine ⟨C4, Nat.ceil S4_r, lt_of_lt_of_le cDom2_pos (le_max_left _ _),
    (by
      have h1 : (100 : ℝ) ≤ S4_r := (le_max_left _ _).trans (le_max_left _ _)
      exact_mod_cast h1.trans (Nat.le_ceil S4_r)), ?_⟩
  intro α C Y Ystar X Q_X Q₀ a h hC hQsf hQbin hQbdd hQ0 c hc J Tfn s hs_S4
  have hs_r : S4_r ≤ (s : ℝ) := (Nat.le_ceil S4_r).trans (by exact_mod_cast hs_S4)
  have hs100 : 100 ≤ s := by
    have : (100 : ℝ) ≤ (s : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hs_r
    exact_mod_cast this
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hD0_1 : 1 ≤ D0 := by linarith only [h.hD0_100]
  have hJs := Jmax_spec h.hθ h.hX1 hD0_1 h.hYs2 h.hYs_y0
  let w := c.wOf θ (X : ℝ) D0 Ystar
  let z := c.zOf θ (X : ℝ) D0 Ystar
  let M := Mscale θ D0 s
  let j := jParam (X : ℝ) w
  let F := ∏ p ∈ Nat.primesLE Y, p
  let Plo := primesIoc (Y : ℝ) z
  let Phi := primesIoc w (X : ℝ)
  have hzw := cmp_zw_bounds h hc
  have hYz : (Y : ℝ) ≤ z := (by exact_mod_cast h.hYY : (Y : ℝ) ≤ Ystar).trans hzw.1
  have hwX : w ≤ (X : ℝ) := hzw.2.2.1.trans h.y0_le_X
  have hw2 : 2 ≤ w := (by exact_mod_cast h.hYs2 : (2 : ℝ) ≤ Ystar).trans (hzw.1.trans hzw.2.1)
  have hM0 : 0 ≤ M := Mscale_nonneg hD0_1 s
  have hF_pos : 1 ≤ F := prod_primes_pos _ fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hF_cast : (F : ℝ) = ∏ p ∈ Nat.primesLE Y, (p : ℝ) := by dsimp [F]; push_cast; rfl
  have hPlo_pr : ∀ p ∈ Plo, Nat.Prime p ∧ 3 ≤ p := fun p hp =>
    ⟨primesIoc_prime hp, by
      have hY3 : (3 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast h.hY
      have := (mem_primesIoc.mp hp).2.1
      exact_mod_cast (hY3.trans this.le)⟩
  have hj_ge_s : (s : ℝ) ≤ j := jParam_ge_step h.hθ h.hθ1 h.hX1 hD0_1 s (by linarith only [hw2]) hzw.2.2.2
  have hj_poly : j ≤ C_j * (s : ℝ) ^ 2 := by
    have hp := jParam_le_poly h.hθ h.hX1 hD0_1 s (yScale_succ_step_le_wOf h hc)
    have hs2 : ((s : ℝ) + 2) ^ 2 ≤ 4 * (s : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
      nlinarith only [this]
    have hs1_sq : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
      nlinarith only [this]
    have hlt1 : Real.log (1 / θ) ≤ max (Real.log (1 / θ)) 0 * (s : ℝ) ^ 2 :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hs1_sq)
    dsimp only [C_j]; nlinarith only [hp, hs2, hlt1, hD0p]
  have hj_s : j ≤ ((s : ℝ) / 2) ^ 10 :=
    jParam_le_half_pow_ten h.hθ h.hX1 hD0_1 (yScale_succ_step_le_wOf h hc)
      (((le_max_right _ _).trans (le_max_left _ _)).trans hs_r)
  have hseg_pair : 3 * j ^ ((1 : ℝ) / 10) ≤ (c_pair * (s : ℝ) ^ ((7 : ℝ) / 30)) / 2 := by
    have hj_nn : 0 ≤ j := hs_pos.le.trans hj_ge_s
    have h1 : j ^ ((1 : ℝ) / 10) ≤ C_j ^ ((1 : ℝ) / 10) * (s : ℝ) ^ ((6 : ℝ) / 30) := by
      refine (Real.rpow_le_rpow hj_nn hj_poly (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow hCj_pos.le (sq_nonneg _), ← Real.rpow_natCast (s : ℝ) 2,
        ← Real.rpow_mul hs_pos.le]
      congr 2; norm_num
    have h2 : 6 * C_j ^ ((1 : ℝ) / 10) / c_pair ≤ (s : ℝ) ^ ((1 : ℝ) / 30) := by
      have hpow_le : (6 * C_j ^ ((1 : ℝ) / 10) / c_pair) ^ 30 ≤ (s : ℝ) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hs_r
      have hbase_nn : 0 ≤ 6 * C_j ^ ((1 : ℝ) / 10) / c_pair := by positivity
      calc 6 * C_j ^ ((1 : ℝ) / 10) / c_pair
          = ((6 * C_j ^ ((1 : ℝ) / 10) / c_pair) ^ (30 : ℕ)) ^ ((1 : ℝ) / 30) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]; norm_num
        _ ≤ (s : ℝ) ^ ((1 : ℝ) / 30) := Real.rpow_le_rpow (pow_nonneg hbase_nn _) hpow_le (by norm_num)
    have h3 : (s : ℝ) ^ ((6 : ℝ) / 30) * (s : ℝ) ^ ((1 : ℝ) / 30) = (s : ℝ) ^ ((7 : ℝ) / 30) := by
      rw [← Real.rpow_add hs_pos]; congr 1; norm_num
    have h2' : 6 * C_j ^ ((1 : ℝ) / 10) ≤ c_pair * (s : ℝ) ^ ((1 : ℝ) / 30) := by
      conv_rhs => rw [mul_comm]
      exact (div_le_iff₀ hcp_pos).mp h2
    have h4 := mul_le_mul_of_nonneg_left h2' (Real.rpow_nonneg hs_pos.le ((6 : ℝ) / 30))
    have h4' : 6 * (C_j ^ ((1 : ℝ) / 10) * (s : ℝ) ^ ((6 : ℝ) / 30)) ≤ c_pair * (s : ℝ) ^ ((7 : ℝ) / 30) := by
      calc _ = (s : ℝ) ^ ((6 : ℝ) / 30) * (6 * C_j ^ ((1 : ℝ) / 10)) := by ring
        _ ≤ (s : ℝ) ^ ((6 : ℝ) / 30) * (c_pair * (s : ℝ) ^ ((1 : ℝ) / 30)) := h4
        _ = c_pair * ((s : ℝ) ^ ((6 : ℝ) / 30) * (s : ℝ) ^ ((1 : ℝ) / 30)) := by ring
        _ = _ := by rw [h3]
    linarith only [h1, h4']
  have habsorb : (1 + M) * (Real.exp (2 * cMert2 - j ^ ((1 : ℝ) / 10)) +
      4 * Real.exp (-(c_pair * (s : ℝ) ^ ((7 : ℝ) / 30) / 4))) ≤ 1 / (s : ℝ) ^ 2 := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
    have hM_le : 1 + M ≤ (2 + 2 * C0scale θ D0) * (s : ℝ) := by
      have h1s : (1 + (s : ℝ)) ^ ((1 : ℝ) / 4) ≤ 1 + (s : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans_eq (Real.rpow_one _)
      have hC0_nn := (C0scale_pos (θ := θ) hD0_1).le
      dsimp only [M, Mscale]
      nlinarith only [h1s, hs1, hC0_nn]
    set x := (s : ℝ) ^ ((1 : ℝ) / 10)
    have hx_pos : 0 < x := by positivity
    have hx_J : J_abs ≤ x := by
      have hJ_le : J_abs ^ 10 ≤ (s : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hs_r
      have hJ_nn : 0 ≤ J_abs := by linarith only [‹1 ≤ J_abs›]
      calc J_abs = (J_abs ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hJ_nn]; norm_num
        _ ≤ x := Real.rpow_le_rpow (pow_nonneg hJ_nn _) hJ_le (by norm_num)
    have hexp1 : Real.exp (2 * cMert2 - j ^ ((1 : ℝ) / 10)) ≤ Real.exp (2 * cMert2) * Real.exp (-(c_min * x)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hxj : x ≤ j ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow hs_pos.le hj_ge_s (by norm_num)
      have hcm1 : c_min ≤ 1 := min_le_left _ _
      nlinarith only [hxj, hcm1, hx_pos]
    have hexp2 : Real.exp (-(c_pair * (s : ℝ) ^ ((7 : ℝ) / 30) / 4)) ≤ Real.exp (-(c_min * x)) := by
      apply Real.exp_le_exp.mpr
      have hx7 : x ≤ (s : ℝ) ^ ((7 : ℝ) / 30) :=
        Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
      have hcm2 : c_min ≤ c_pair / 4 := min_le_right _ _
      nlinarith only [hx7, hcm2, hcp_pos, hx_pos]
    have hK_le : K_abs * x ^ 30 ≤ Real.exp (c_min * x) := hJ_abs x hx_J
    have hx30 : x ^ 30 = (s : ℝ) ^ 3 := by
      dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
    rw [hx30] at hK_le
    have hsum_exp : (1 + M) * (Real.exp (2 * cMert2 - j ^ ((1 : ℝ) / 10)) +
        4 * Real.exp (-(c_pair * (s : ℝ) ^ ((7 : ℝ) / 30) / 4))) * (s : ℝ) ^ 2 ≤
        K_abs * (s : ℝ) ^ 3 * Real.exp (-(c_min * x)) := by
      have h1 : Real.exp (2 * cMert2 - j ^ ((1 : ℝ) / 10)) +
          4 * Real.exp (-(c_pair * (s : ℝ) ^ ((7 : ℝ) / 30) / 4)) ≤
          (Real.exp (2 * cMert2) + 4) * Real.exp (-(c_min * x)) := by linarith only [hexp1, hexp2]
      have hC0_nn := (C0scale_pos (θ := θ) hD0_1).le
      have h2 := mul_le_mul hM_le h1 (by positivity) (by nlinarith only [hs_pos, hC0_nn])
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (s : ℝ))
      dsimp only [K_abs]
      linarith only [h3]
    have hprod1 : K_abs * (s : ℝ) ^ 3 * Real.exp (-(c_min * x)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hK_le (Real.exp_pos (-(c_min * x))).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    rw [le_div_iff₀ (sq_pos_of_pos hs_pos)]
    linarith only [hsum_exp, hprod1]
  -- Unify the domination step for a general coefficient `K_cmp ≥ 0`.
  let Phit : ℕ → Finset ℕ × Finset ℕ → (Fin J → PropState) → Finset ℕ → Prop := fun rF u_lo ω S_d =>
    ∃ n ∈ Icc 1 X, n % F = rF ∧ natPat Plo n = u_lo ∧
      isGoodN α θ D0 Y Ystar X n ∧ n ∉ fullCong Q₀ a ∧
      ¬ hasCollision ω (natPat (primesIoc (Y : ℝ) ((X : ℝ) ^ θ)) n) ∧
      ∃ q ∈ Q_X, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)] ∧
        selectedCmp Y J θ (X : ℝ) D0 Ystar Q_X Q₀ a n q ω = c ∧
        highSupp w q = S_d ∧
        (highPivotIndex w
          (S_d.filter (fun p : ℕ => a q ≡ 0 [ZMOD (p : ℤ)]))
          (S_d.filter (fun p : ℕ => a q ≡ 1 [ZMOD (p : ℤ)])) : ℝ) < j ^ ((1 : ℝ) / 10)
  have hT2 : ∀ i : Fin J, ∀ p ∈ Tfn (i.1 + 1), 2 ≤ p := fun _ _ hp => (primesIoc_prime hp).two_le
  have hrun : ∀ K_cmp : ℝ, 0 ≤ K_cmp →
      (∀ ω : Fin J → PropState,
        (Real.log (X : ℝ))⁻¹ *
            ∑ n ∈ (Icc 1 X).filter (cmpHitLowPivot α θ D0 Y Ystar X Q_X Q₀ a c ω), (n : ℝ)⁻¹ ≤
          K_cmp * (1 + M) * ∑ _idx : Fin C, (F : ℝ)⁻¹ * ∑ rF ∈ range F,
            ∑ u_lo ∈ patSpace Plo, nuWeight Plo u_lo *
              ∑ S_d ∈ Phi.powerset, (if Phit rF u_lo ω S_d then piWeight Phi S_d else 0)) →
      ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
        ((Real.log (X : ℝ))⁻¹ *
          ∑ n ∈ (Icc 1 X).filter (cmpHitLowPivot α θ D0 Y Ystar X Q_X Q₀ a c ω), (n : ℝ)⁻¹) ≤
        K_cmp * (C : ℝ) / (s : ℝ) ^ 2 := by
    intro K_cmp hK_nn hdom
    have hcoef_nn : 0 ≤ K_cmp * (1 + M) := mul_nonneg hK_nn (by linarith only [hM0])
    calc _ ≤ ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
              (K_cmp * (1 + M) * ∑ _idx : Fin C, (F : ℝ)⁻¹ * ∑ rF ∈ range F,
                ∑ u_lo ∈ patSpace Plo, nuWeight Plo u_lo *
                  ∑ S_d ∈ Phi.powerset, (if Phit rF u_lo ω S_d then piWeight Phi S_d else 0)) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hdom ω) (omegaW_nonneg hT2 ω)
      _ = K_cmp * (1 + M) * ∑ _idx : Fin C, (F : ℝ)⁻¹ * ∑ rF ∈ range F,
            ∑ u_lo ∈ patSpace Plo, nuWeight Plo u_lo *
              ∑ ω ∈ omegaDom J Tfn, omegaW J Tfn ω *
                ∑ S_d ∈ Phi.powerset, (if Phit rF u_lo ω S_d then piWeight Phi S_d else 0) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _idx _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun rF _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u_lo _ => Finset.sum_congr rfl fun ω _ =>
              Finset.sum_congr rfl fun S_d _ => by ring
      _ ≤ K_cmp * (1 + M) * ∑ _idx : Fin C, (F : ℝ)⁻¹ * ∑ rF ∈ range F,
            ∑ u_lo ∈ patSpace Plo, nuWeight Plo u_lo *
              (Real.exp (2 * cMert2 - j ^ ((1 : ℝ) / 10)) +
                4 * Real.exp (-(c_pair * (s : ℝ) ^ ((7 : ℝ) / 30) / 4))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _idx _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun rF _ =>
                Finset.sum_le_sum fun u_lo hulo => mul_le_mul_of_nonneg_left
                  (sec4_model_prob_le h hQsf hQbin hQ0 c hc (show 4 ≤ s by omega) hj_s hseg_pair rF u_lo)
                  (nuWeight_nonneg hPlo_pr hulo)) (by positivity)) hcoef_nn
      _ = K_cmp * (C : ℝ) * ((1 + M) * (Real.exp (2 * cMert2 - j ^ ((1 : ℝ) / 10)) +
            4 * Real.exp (-(c_pair * (s : ℝ) ^ ((7 : ℝ) / 30) / 4)))) := by
            set B_exp := Real.exp (2 * cMert2 - j ^ ((1 : ℝ) / 10)) +
              4 * Real.exp (-(c_pair * (s : ℝ) ^ ((7 : ℝ) / 30) / 4))
            have hi1 : ∀ _rF : ℕ, ∑ u_lo ∈ patSpace Plo, nuWeight Plo u_lo * B_exp = B_exp := fun _ => by
              rw [← Finset.sum_mul, sum_nuWeight, one_mul]
            have hi2 : ∀ _idx : Fin C, (F : ℝ)⁻¹ * ∑ _rF ∈ range F, B_exp = B_exp := fun _ => by
              rw [Finset.sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ (Nat.cast_pos.mpr hF_pos).ne', one_mul]
            rw [Finset.sum_congr rfl fun idx _ => by
              rw [Finset.sum_congr rfl fun rF _ => hi1 rF, hi2 idx]]
            rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      _ ≤ K_cmp * (C : ℝ) * (1 / (s : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left habsorb (mul_nonneg hK_nn (Nat.cast_nonneg C))
      _ = K_cmp * (C : ℝ) / (s : ℝ) ^ 2 := by ring
  obtain ⟨rfn, hrfn⟩ := exists_indexed_high_tuples hC hQbdd (Nat.floor w) (Nat.le_floor hw2)
  have hnn_inv : ∀ n : ℕ, 0 ≤ (n : ℝ)⁻¹ := fun _ => by positivity
  have hL_nn : 0 ≤ (Real.log (X : ℝ))⁻¹ := inv_nonneg.mpr (Real.log_pos h.hX1).le
  constructor
  · intro hc_nt
    refine (hrun cDom2 cDom2_pos.le ?_).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg C)) (sq_nonneg _))
    intro ω
    let E := (Icc 1 X).filter (cmpHitLowPivot α θ D0 Y Ystar X Q_X Q₀ a c ω)
    let box := fun (idx : Fin C) (rF : ℕ) (u_lo : Finset ℕ × Finset ℕ) (S_d : Finset ℕ) =>
      if Phit rF u_lo ω S_d then
        (Icc 1 X).filter (fun n : ℕ =>
          n % F = rF ∧ natPat Plo n = u_lo ∧
          (n : ℤ) ≡ rfn idx S_d [ZMOD ((∏ p ∈ S_d, p : ℕ) : ℤ)] ∧
          z ^ B1 * ((∏ p ∈ S_d, p : ℕ) : ℝ) ≤ (n : ℝ) ∧
          (n : ℝ) ≤ ((∏ p ∈ S_d, p : ℕ) : ℝ) * w ^ M ∧
          (F : ℝ) * (∏ p ∈ u_lo.1 ∪ u_lo.2, (p : ℝ)) *
            ((F : ℝ) * (∏ p ∈ u_lo.1 ∪ u_lo.2, (p : ℝ))) * ((∏ p ∈ S_d, p : ℕ) : ℝ) ≤ (n : ℝ))
      else ∅
    have hcov : E ⊆ univ.biUnion fun idx => (range F).biUnion fun rF =>
        (patSpace Plo).biUnion fun u_lo => Phi.powerset.biUnion fun S_d => box idx rF u_lo S_d := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hnI, hgood, hnQ0, hnc, q, hqQ, hqn, hmod, hsel, hpiv⟩
      have hqsf' := hQsf q hqQ
      have hspec := selectedCmp_spec h hqQ hqn (mem_Icc.mp hnI).2 (mem_Icc.mp hnI).1 hnQ0
        (fun q₀ hq₀ => ⟨(hQ0 q₀ hq₀).2.2, (hQ0 q₀ hq₀).2.1⟩) hmod ω
      dsimp only at hspec; rw [hsel] at hspec
      have hcb := comparison_bounds h hnI hgood hqsf'.1 hqsf'.2.1 hqn hmod (hQbin q hqQ) c hspec.2.2.1
      dsimp only at hcb
      have hnt := hcb.2 hc_nt
      obtain ⟨idx, hidx⟩ := hrfn q hqQ
      have hSd_sub : highSupp w q ⊆ Phi := highSupp_subset_primesIoc (by linarith only [hw2]) hqsf'.2.2
      have hph : Phit (n % F) (natPat Plo n) ω (highSupp w q) :=
        ⟨n, hnI, rfl, rfl, hgood, hnQ0, hnc, q, hqQ, hqn, hmod, hsel, rfl, hpiv⟩
      have hnr : (n : ℤ) ≡ rfn idx (highSupp w q) [ZMOD ((∏ p ∈ highSupp w q, p : ℕ) : ℤ)] :=
        (hmod.of_dvd (Int.natCast_dvd_natCast.mpr (highPart_dvd hqsf'.2.1))).trans hidx
      have hSu : (Sprod Plo n : ℝ) = ∏ p ∈ (natPat Plo n).1 ∪ (natPat Plo n).2, (p : ℝ) := by
        unfold Sprod; push_cast; rfl
      refine mem_biUnion.mpr ⟨idx, mem_univ _, mem_biUnion.mpr ⟨n % F, mem_range.mpr (Nat.mod_lt n hF_pos),
        mem_biUnion.mpr ⟨natPat Plo n, natPat_mem (fun _ hp => primesIoc_prime hp) n,
          mem_biUnion.mpr ⟨highSupp w q, mem_powerset.mpr hSd_sub, ?_⟩⟩⟩⟩
      simp only [box, hph, ↓reduceIte]
      exact mem_filter.mpr ⟨hnI, rfl, rfl, hnr, hnt.1, hcb.1, by rw [← hSu]; convert hnt.2 using 2; exact_mod_cast prod_highSupp_eq w q⟩
    have hsum_cov : ∑ n ∈ E, (n : ℝ)⁻¹ ≤
        ∑ idx : Fin C, ∑ rF ∈ range F, ∑ u_lo ∈ patSpace Plo, ∑ S_d ∈ Phi.powerset,
          ∑ n ∈ box idx rF u_lo S_d, (n : ℝ)⁻¹ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcov fun n _ _ => hnn_inv n).trans
        ((sum_biUnion_le_of_nonneg hnn_inv).trans (Finset.sum_le_sum fun _ _ =>
          (sum_biUnion_le_of_nonneg hnn_inv).trans (Finset.sum_le_sum fun _ _ =>
            (sum_biUnion_le_of_nonneg hnn_inv).trans (Finset.sum_le_sum fun _ _ =>
              sum_biUnion_le_of_nonneg hnn_inv))))
    calc (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E, (n : ℝ)⁻¹
        ≤ ∑ idx : Fin C, ∑ rF ∈ range F, ∑ u_lo ∈ patSpace Plo, ∑ S_d ∈ Phi.powerset,
            (Real.log (X : ℝ))⁻¹ * ∑ n ∈ box idx rF u_lo S_d, (n : ℝ)⁻¹ := by
          refine (mul_le_mul_of_nonneg_left hsum_cov hL_nn).trans_eq ?_; simp only [Finset.mul_sum]
      _ ≤ ∑ idx : Fin C, ∑ rF ∈ range F, ∑ u_lo ∈ patSpace Plo, ∑ S_d ∈ Phi.powerset,
            (if Phit rF u_lo ω S_d then cDom2 * (1 + M) * piWeight Phi S_d * (F : ℝ)⁻¹ * nuWeight Plo u_lo else 0) := by
          refine Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun rF _ =>
            Finset.sum_le_sum fun u_lo hulo => Finset.sum_le_sum fun S_d hSd => ?_
          dsimp only [box]; split_ifs
          · exact (joint_domination_fixed_res h.hY hYz hzw.2.1 hwX hM0 (mem_powerset.mp hSd) (rfn idx S_d) rF u_lo hulo).trans_eq (by rw [← hF_cast])
          · simp
      _ = _ := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  · intro hc_t
    have hs_eq_J : s = J := by simp [s, hc_t, Cmp.stepOf]
    have hw_eq : w = (Ystar : ℝ) := by simp [w, hc_t, Cmp.wOf]
    have hz_eq : z = (Ystar : ℝ) := by simp [z, hc_t, Cmp.zOf]
    have hYX : Ystar ≤ X := by exact_mod_cast (hw_eq ▸ hwX)
    let K_t : ℝ := 12 * cMert3 * ((∏ p ∈ Nat.primesLE Ystar, p : ℕ) : ℝ)
    have hKt_nn : 0 ≤ K_t := by have := cMert3_pos; positivity
    have hbd := hrun K_t hKt_nn ?_
    · rw [hs_eq_J] at hbd
      refine hbd.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      have h1 : 12 * cMert3 ≤ C4 := le_max_right _ _
      have h2 : 0 ≤ ((∏ p ∈ Nat.primesLE Ystar, p : ℕ) : ℝ) * (C : ℝ) := by positivity
      dsimp only [K_t]; nlinarith only [h1, h2]
    · intro ω
      let E := (Icc 1 X).filter (cmpHitLowPivot α θ D0 Y Ystar X Q_X Q₀ a c ω)
      let box := fun (idx : Fin C) (rF : ℕ) (u_lo : Finset ℕ × Finset ℕ) (S_d : Finset ℕ) =>
        if Phit rF u_lo ω S_d then
          (Icc 1 X).filter (fun n : ℕ =>
            n % F = rF ∧ natPat Plo n = u_lo ∧
            (∏ p ∈ S_d, p) ≤ n ∧
            (n : ℝ) ≤ ((∏ p ∈ S_d, p : ℕ) : ℝ) * (Ystar : ℝ) ^ M ∧
            (n : ℤ) ≡ rfn idx S_d [ZMOD ((∏ p ∈ S_d, p : ℕ) : ℤ)])
        else ∅
      have hcov : E ⊆ univ.biUnion fun idx => (range F).biUnion fun rF =>
          (patSpace Plo).biUnion fun u_lo => Phi.powerset.biUnion fun S_d => box idx rF u_lo S_d := by
        intro n hn
        rcases mem_filter.mp hn with ⟨hnI, hgood, hnQ0, hnc, q, hqQ, hqn, hmod, hsel, hpiv⟩
        have hqsf' := hQsf q hqQ
        have hspec := selectedCmp_spec h hqQ hqn (mem_Icc.mp hnI).2 (mem_Icc.mp hnI).1 hnQ0
          (fun q₀ hq₀ => ⟨(hQ0 q₀ hq₀).2.2, (hQ0 q₀ hq₀).2.1⟩) hmod ω
        dsimp only at hspec; rw [hsel] at hspec
        have hcb := comparison_bounds h hnI hgood hqsf'.1 hqsf'.2.1 hqn hmod (hQbin q hqQ) c hspec.2.2.1
        dsimp only at hcb
        obtain ⟨idx, hidx⟩ := hrfn q hqQ
        have hSd_sub : highSupp w q ⊆ Phi := highSupp_subset_primesIoc (by linarith only [hw2]) hqsf'.2.2
        have hph : Phit (n % F) (natPat Plo n) ω (highSupp w q) :=
          ⟨n, hnI, rfl, rfl, hgood, hnQ0, hnc, q, hqQ, hqn, hmod, hsel, rfl, hpiv⟩
        have hd_le_n : ∏ p ∈ highSupp w q, p ≤ n :=
          (Nat.le_of_dvd hqsf'.1 (highPart_dvd hqsf'.2.1)).trans hqn
        have hnr : (n : ℤ) ≡ rfn idx (highSupp w q) [ZMOD ((∏ p ∈ highSupp w q, p : ℕ) : ℤ)] :=
          (hmod.of_dvd (Int.natCast_dvd_natCast.mpr (highPart_dvd hqsf'.2.1))).trans hidx
        refine mem_biUnion.mpr ⟨idx, mem_univ _, mem_biUnion.mpr ⟨n % F, mem_range.mpr (Nat.mod_lt n hF_pos),
          mem_biUnion.mpr ⟨natPat Plo n, natPat_mem (fun _ hp => primesIoc_prime hp) n,
            mem_biUnion.mpr ⟨highSupp w q, mem_powerset.mpr hSd_sub, ?_⟩⟩⟩⟩
        simp only [box, hph, ↓reduceIte]
        have hup : (n : ℝ) ≤ ((∏ p ∈ highSupp w q, p : ℕ) : ℝ) * (Ystar : ℝ) ^ M := by
          have h1 := hcb.1
          change (n : ℝ) ≤ (highPart (Nat.floor w) q : ℝ) * w ^ M at h1
          simpa only [hw_eq, prod_highSupp_eq] using h1
        exact mem_filter.mpr ⟨hnI, rfl, rfl, hd_le_n, hup, hnr⟩
      have hsum_cov : ∑ n ∈ E, (n : ℝ)⁻¹ ≤
          ∑ idx : Fin C, ∑ rF ∈ range F, ∑ u_lo ∈ patSpace Plo, ∑ S_d ∈ Phi.powerset,
            ∑ n ∈ box idx rF u_lo S_d, (n : ℝ)⁻¹ :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcov fun n _ _ => hnn_inv n).trans
          ((sum_biUnion_le_of_nonneg hnn_inv).trans (Finset.sum_le_sum fun _ _ =>
            (sum_biUnion_le_of_nonneg hnn_inv).trans (Finset.sum_le_sum fun _ _ =>
              (sum_biUnion_le_of_nonneg hnn_inv).trans (Finset.sum_le_sum fun _ _ =>
                sum_biUnion_le_of_nonneg hnn_inv))))
      calc (Real.log (X : ℝ))⁻¹ * ∑ n ∈ E, (n : ℝ)⁻¹
          ≤ ∑ idx : Fin C, ∑ rF ∈ range F, ∑ u_lo ∈ patSpace Plo, ∑ S_d ∈ Phi.powerset,
              (Real.log (X : ℝ))⁻¹ * ∑ n ∈ box idx rF u_lo S_d, (n : ℝ)⁻¹ := by
            refine (mul_le_mul_of_nonneg_left hsum_cov hL_nn).trans_eq ?_; simp only [Finset.mul_sum]
        _ ≤ ∑ idx : Fin C, ∑ rF ∈ range F, ∑ u_lo ∈ patSpace Plo, ∑ S_d ∈ Phi.powerset,
              (if Phit rF u_lo ω S_d then K_t * (1 + M) * piWeight Phi S_d * (F : ℝ)⁻¹ * nuWeight Plo u_lo else 0) := by
            refine Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun rF _ =>
              Finset.sum_le_sum fun u_lo hulo => Finset.sum_le_sum fun S_d hSd => ?_
            dsimp only [box]; split_ifs
            · have hSd' : S_d ⊆ primesIoc (Ystar : ℝ) (X : ℝ) := hw_eq ▸ mem_powerset.mp hSd
              have hulo' : u_lo ∈ patSpace (primesIoc (Y : ℝ) (Ystar : ℝ)) := hz_eq ▸ hulo
              have hdt := direct_sum_terminal_fixed_res h.hY h.hYY hYX hM0 hSd' (rfn idx S_d) rF u_lo hulo'
              dsimp only at hdt
              simpa only [Plo, Phi, hw_eq, hz_eq, hF_cast, K_t] using hdt
            · simp
        _ = _ := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

end Erdos25Agxd3y.Sec4
