/-
Copyright 2026 Formalization of Erdős Problem 25 (Probability & Supermartingale Core).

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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.NNReal.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Discrete Probability, Truncated Poisson, Hölder, and Supermartingale Lemmas (`25/4g4rzh`)

Purely elementary finite-sum and `ENNReal` `tsum` lemmas implementing Sections 5–6
of `25/4g4rzh` with zero heavy `MeasureTheory` or filtration boilerplate:
1. Cycle-index identity `∑_{∑_{a=1}^N a k_a = v} ∏ (1/a)^{k_a} / k_a! = 1` for `v ≤ N`.
2. Poisson PMF convolution, splitting, MGF, and truncated geometric-valuation comparison.
3. Young/Hölder helper and `(1 + δ)^P - 1 - P δ ≤ exp A * P^2 * δ^2` for `P δ ≤ A`.
4. Finite-product predictable supermartingale bound by direct induction on `s : ℕ`.
5. Shifted harmonic summation by parts (equation (7) of `25/4g4rzh`).
-/

@[expose] public section

open scoped ENNReal NNReal
open Finset

namespace Erdos25Prob

/-! ### 1. Cycle-index identity (Poisson jump sum = geometric valuation) -/

/-- The weight `∏_{a=1}^N (1/a)^{k a} / (k a)!` for a tuple `k : Fin N → ℕ`. -/
noncomputable def jumpCoeff (N : ℕ) (k : Fin N → ℕ) : ℝ :=
  ∏ a : Fin N, (((a.val + 1 : ℕ) : ℝ)⁻¹ ^ k a) / ((k a).factorial : ℝ)

/-- Total jump size `∑_{a=1}^N a * k_a`. -/
def jumpSum (N : ℕ) (k : Fin N → ℕ) : ℕ :=
  ∑ a : Fin N, (a.val + 1) * k a

/-- Finite box of tuples `k : Fin N → ℕ` with `∀ a, k a ≤ v` (mapped via `Fin (v + 1)`). -/
noncomputable def cycleWeight (N v : ℕ) : ℝ :=
  ∑ k : Fin N → Fin (v + 1),
    if jumpSum N (fun a => (k a).val) = v then jumpCoeff N (fun a => (k a).val) else 0

lemma jumpCoeff_nonneg (N : ℕ) (k : Fin N → ℕ) : 0 ≤ jumpCoeff N k :=
  Finset.prod_nonneg fun _ _ => by positivity

/-- Exact cycle-index identity: `∑_{∑_{a=1}^N a k_a = v} ∏ (1/a)^{k_a} / k_a! = 1` for `v ≤ N`. -/
theorem cycleWeight_eq_one (N v : ℕ) (hv : v ≤ N) : cycleWeight N v = 1 := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hv0 : v = 0
    · subst hv0
      unfold cycleWeight
      have huniq : (Finset.univ : Finset (Fin N → Fin 1)) = {fun _ => 0} := by
        ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext a; exact Fin.eq_zero (k a)
      rw [huniq, Finset.sum_singleton]
      simp [jumpSum, jumpCoeff]
    · have hv_pos : 0 < v := Nat.pos_of_ne_zero hv0
      have hvr_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv0
      have hmul : (v : ℝ) * cycleWeight N v = ∑ b : Fin v, cycleWeight N (v - (b.val + 1)) := by
        unfold cycleWeight
        rw [Finset.mul_sum]
        have hstep1 : ∑ k : Fin N → Fin (v + 1),
              (v : ℝ) * (if jumpSum N (fun a => (k a).val) = v then jumpCoeff N (fun a => (k a).val) else 0) =
            ∑ b : Fin v, ∑ k : Fin N → Fin (v + 1),
              if jumpSum N (fun a => (k a).val) = v ∧ 1 ≤ (k ⟨b.val, by omega⟩).val
              then ((b.val + 1 : ℕ) : ℝ) * ((k ⟨b.val, by omega⟩).val : ℝ) * jumpCoeff N (fun a => (k a).val)
              else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hsum : jumpSum N (fun a => (k a).val) = v
          · simp only [hsum, ↓reduceIte]
            have hvr : (v : ℝ) = ∑ b : Fin v, ((b.val + 1 : ℕ) : ℝ) * ((k ⟨b.val, by omega⟩).val : ℝ) := by
              have hnat : v = ∑ b : Fin v, (b.val + 1) * (k ⟨b.val, by omega⟩).val := by
                refine hsum.symm.trans ?_; unfold jumpSum
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin N => a.val < v)]
                have hzero : ∑ a ∈ Finset.univ.filter (fun a : Fin N => ¬ a.val < v),
                    (a.val + 1) * (k a).val = 0 := by
                  refine Finset.sum_eq_zero fun a ha => ?_
                  have hge : v ≤ a.val := Nat.le_of_not_lt (Finset.mem_filter.mp ha).2
                  have hle : (a.val + 1) * (k a).val ≤ v :=
                    (Finset.single_le_sum (f := fun x : Fin N => (x.val + 1) * (k x).val)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans_eq hsum
                  have hk0 : (k a).val = 0 := by nlinarith
                  simp [hk0]
                rw [hzero, add_zero]
                refine Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin v → ℕ) h)
                · intro b _; exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
                · intro _ _; rfl
              exact_mod_cast hnat
            rw [hvr, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hb1 : 1 ≤ (k ⟨b.val, by omega⟩).val
            · simp [hb1]
            · have hb0 : (k ⟨b.val, by omega⟩).val = 0 := by omega
              simp [hb0]
          · simp [hsum]
        rw [hstep1]
        refine Finset.sum_congr rfl fun b _ => ?_
        let bi : Fin N := ⟨b.val, by omega⟩
        let w : ℕ := v - (b.val + 1)
        simp_rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun k hk a =>
            if h : a = bi then ⟨(k bi).val - 1, by
              have hjs := (Finset.mem_filter.mp hk).2.1
              have h1 := (Finset.mem_filter.mp hk).2.2
              have hle : (bi.val + 1) * (k bi).val ≤ v :=
                (Finset.single_le_sum (f := fun x : Fin N => (x.val + 1) * (k x).val)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ bi)).trans_eq hjs
              have hmul_eq : (bi.val + 1) * (k bi).val = (bi.val + 1) * ((k bi).val - 1) + (bi.val + 1) := by
                cases hv' : (k bi).val with
                | zero => change (k ⟨b.val, by omega⟩).val = 0 at hv'; omega
                | succ t => simp [Nat.mul_succ]
              have hge1 : (k bi).val - 1 ≤ (bi.val + 1) * ((k bi).val - 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
              dsimp only [bi, w] at *; omega⟩
            else ⟨(k a).val, by
              have hjs := (Finset.mem_filter.mp hk).2.1
              have h1 := (Finset.mem_filter.mp hk).2.2
              have hpair : (a.val + 1) * (k a).val + (bi.val + 1) * (k bi).val ≤ v :=
                (Finset.add_le_sum (f := fun x : Fin N => (x.val + 1) * (k x).val)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ a) (Finset.mem_univ bi) h).trans_eq hjs
              have ha_le : (k a).val ≤ (a.val + 1) * (k a).val := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
              have hb_le : b.val + 1 ≤ (bi.val + 1) * (k bi).val := by
                dsimp only [bi] at h1 ⊢; exact Nat.le_mul_of_pos_right _ h1
              dsimp only [bi, w] at *; omega⟩) ?_ ?_ ?_ ?_
        · intro k hk
          rcases (Finset.mem_filter.mp hk).2 with ⟨hjs, hb1⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hadd : jumpSum N (fun a => (k a).val) =
              (bi.val + 1) * (k bi).val + ∑ a ∈ Finset.univ.erase bi, (a.val + 1) * (k a).val :=
            (Finset.add_sum_erase Finset.univ (fun a => (a.val + 1) * (k a).val) (Finset.mem_univ bi)).symm
          unfold jumpSum
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ bi)]
          simp only [↓reduceDIte]
          rw [Finset.sum_congr rfl (g := fun a => (a.val + 1) * (k a).val) fun a ha => by simp [Finset.ne_of_mem_erase ha]]
          have hmul_sub : (bi.val + 1) * (k bi).val = (bi.val + 1) * ((k bi).val - 1) + (bi.val + 1) := by
            cases hkv : (k bi).val with
            | zero => change 1 ≤ (k bi).val at hb1; omega
            | succ t => simp [Nat.mul_succ]
          dsimp only [bi, w] at *; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          have hb1₁ := (Finset.mem_filter.mp hk₁).2.2
          have hb1₂ := (Finset.mem_filter.mp hk₂).2.2
          funext a
          have ha := congrArg Fin.val (congrFun heq a)
          by_cases hab : a = bi
          · subst hab; simp only [↓reduceDIte] at ha; change 1 ≤ (k₁ bi).val at hb1₁; change 1 ≤ (k₂ bi).val at hb1₂; exact Fin.ext (by omega)
          · simp only [hab, ↓reduceDIte] at ha; exact Fin.ext ha
        · intro k' hk'
          have hjs' := (Finset.mem_filter.mp hk').2
          let k : Fin N → Fin (v + 1) := fun a =>
            if a = bi then ⟨(k' bi).val + 1, by omega⟩
            else ⟨(k' a).val, by omega⟩
          refine ⟨k, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, k]
            refine ⟨?_, by simp only [show (⟨b.val, by omega⟩ : Fin N) = bi from rfl, ↓reduceIte]; omega⟩
            unfold jumpSum at hjs' ⊢
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ bi)] at hjs' ⊢
            simp only [↓reduceIte]
            rw [Finset.sum_congr rfl (g := fun a => (a.val + 1) * (k' a).val) fun a ha => by simp [Finset.ne_of_mem_erase ha], Nat.mul_succ]
            dsimp only [bi, w] at *; omega
          · funext a
            by_cases hab : a = bi
            · subst hab; apply Fin.ext; simp [k]
            · apply Fin.ext; simp [k, hab]
        · intro k hk
          have hb1 := (Finset.mem_filter.mp hk).2.2
          unfold jumpCoeff
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ bi),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ bi), ← mul_assoc]
          congr 1
          · simp only [↓reduceDIte]
            cases hkv : (k bi).val with
            | zero => change 1 ≤ (k bi).val at hb1; omega
            | succ t =>
              simp only [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ, Nat.cast_mul]
              have hbr : ((b.val + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have htr : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hfac : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
              dsimp only [bi]
              field_simp [hbr, htr, hfac]
          · refine Finset.prod_congr rfl fun a ha => by simp [Finset.ne_of_mem_erase ha]
      have hrhs : ∑ b : Fin v, cycleWeight N (v - (b.val + 1)) = (v : ℝ) := by
        have h1 : ∑ b : Fin v, cycleWeight N (v - (b.val + 1)) = ∑ _b : Fin v, (1 : ℝ) :=
          Finset.sum_congr rfl fun b _ => ih (v - (b.val + 1)) (by omega) (by omega)
        simp [h1]
      rw [hrhs] at hmul
      exact mul_left_cancel₀ hvr_ne (by linarith)

/-- Upper bound `cycleWeight N v ≤ 1` for ALL `N v : ℕ` (including `v > N`), since any tuple
`k : Fin N → Fin (v + 1)` with `jumpSum N k = v` pads with zeros to `Fin (max N v) → Fin (v + 1)`. -/
theorem cycleWeight_le_one (N v : ℕ) : cycleWeight N v ≤ 1 := by
  let M := max N v
  have hNM : N ≤ M := le_max_left N v
  have hvM : v ≤ M := le_max_right N v
  rw [← cycleWeight_eq_one M v hvM]
  unfold cycleWeight
  simp_rw [← Finset.sum_filter]
  let ext : (Fin N → Fin (v + 1)) → (Fin M → Fin (v + 1)) := fun k a =>
    if h : a.val < N then k ⟨a.val, h⟩ else 0
  have hext_sum : ∀ k : Fin N → Fin (v + 1), jumpSum M (fun a => (ext k a).val) = jumpSum N (fun a => (k a).val) := by
    intro k; unfold jumpSum
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin M => a.val < N)]
    have hz : ∑ a ∈ Finset.univ.filter (fun a : Fin M => ¬ a.val < N), (a.val + 1) * (ext k a).val = 0 :=
      Finset.sum_eq_zero fun a ha => by simp [ext, (Finset.mem_filter.mp ha).2]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
    · intro b _; exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
    · intro a ha; simp [ext, (Finset.mem_filter.mp ha).2]
  have hext_coeff : ∀ k : Fin N → Fin (v + 1), jumpCoeff M (fun a => (ext k a).val) = jumpCoeff N (fun a => (k a).val) := by
    intro k; unfold jumpCoeff
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin M => a.val < N)]
    have ho : ∏ a ∈ Finset.univ.filter (fun a : Fin M => ¬ a.val < N),
        (((a.val + 1 : ℕ) : ℝ)⁻¹ ^ (ext k a).val) / ((ext k a).val.factorial : ℝ) = 1 :=
      Finset.prod_eq_one fun a ha => by simp [ext, (Finset.mem_filter.mp ha).2]
    rw [ho, mul_one]
    refine Finset.prod_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
    · intro b _; exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
    · intro a ha; simp [ext, (Finset.mem_filter.mp ha).2]
  calc ∑ k ∈ Finset.univ.filter (fun k : Fin N → Fin (v + 1) => jumpSum N (fun a => (k a).val) = v),
          jumpCoeff N (fun a => (k a).val)
      = ∑ k ∈ (Finset.univ.filter (fun k : Fin N → Fin (v + 1) => jumpSum N (fun a => (k a).val) = v)).image ext,
          jumpCoeff M (fun a => (k a).val) := by
        symm
        refine Finset.sum_image (fun k₁ _ k₂ _ h => ?_) |>.trans ?_
        · funext a
          have := congrFun h ⟨a.val, by omega⟩
          simpa [ext, a.isLt] using this
        · exact Finset.sum_congr rfl fun k _ => hext_coeff k
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => jumpCoeff_nonneg M _)
        intro k' hk'
        rcases Finset.mem_image.mp hk' with ⟨k, hk, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rwa [hext_sum k]

/-! ### 2. Elementary Poisson PMF helpers -/

/-- Poisson probability mass `exp(-r) * r^k / k!` (defined for `r ≥ 0`, with `0^0 = 1`). -/
noncomputable def poisPMF (r : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-r) * r ^ k / (k.factorial : ℝ)

lemma poisPMF_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ poisPMF r k := by
  unfold poisPMF; positivity

lemma poisPMF_zero_rate (k : ℕ) : poisPMF 0 k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [poisPMF]
  | succ n => simp [poisPMF]

private lemma real_hasSum_exp (r : ℝ) : HasSum (fun k : ℕ => r ^ k / (k.factorial : ℝ)) (Real.exp r) :=
  Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp r

lemma hasSum_poisPMF (r : ℝ) : HasSum (poisPMF r) 1 := by
  have h := (real_hasSum_exp r).mul_left (Real.exp (-r))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  refine h.congr_fun fun k => ?_
  unfold poisPMF; ring

lemma hasSum_poisPMF_exp_moment (r u : ℝ) :
    HasSum (fun k => poisPMF r k * u ^ k) (Real.exp (r * (u - 1))) := by
  have h := (real_hasSum_exp (r * u)).mul_left (Real.exp (-r))
  rw [← Real.exp_add, show -r + r * u = r * (u - 1) by ring] at h
  refine h.congr_fun fun k => ?_
  unfold poisPMF; rw [mul_pow]; ring

/-- Poisson convolution: sum of independent `Poisson(r)` and `Poisson(s)` is `Poisson(r + s)`. -/
theorem sum_poisPMF_conv (r s : ℝ) (c : ℕ) :
    ∑ k ∈ Finset.range (c + 1), poisPMF r k * poisPMF s (c - k) = poisPMF (r + s) c := by
  unfold poisPMF
  have hfac : (c.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
  have hterm : ∀ k ∈ Finset.range (c + 1),
      (Real.exp (-r) * r ^ k / (k.factorial : ℝ)) *
        (Real.exp (-s) * s ^ (c - k) / ((c - k).factorial : ℝ)) =
      (Real.exp (-(r + s)) / (c.factorial : ℝ)) *
        (r ^ k * s ^ (c - k) * (Nat.choose c k : ℝ)) := by
    intro k hk
    have hkc : k ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (Nat.choose c k : ℝ) * (k.factorial : ℝ) * ((c - k).factorial : ℝ) = (c.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkc
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hck_ne : ((c - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (c - k))
    rw [neg_add, Real.exp_add]
    field_simp [hfac, hk_ne, hck_ne]
    rw [← hch]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow]
  ring

/-- Poisson splitting identity: `P(K = k, A = c - k) = P(K + A = c) * Binom(c, (1+δ)⁻¹)(k)`. -/
theorem poisPMF_split (r δ : ℝ) (hδ : 0 ≤ δ) (c k : ℕ) (hk : k ≤ c) :
    poisPMF r k * poisPMF (δ * r) (c - k) =
      poisPMF ((1 + δ) * r) c *
        ((Nat.choose c k : ℝ) * ((1 + δ)⁻¹) ^ k * (δ * (1 + δ)⁻¹) ^ (c - k)) := by
  unfold poisPMF
  have hch : (Nat.choose c k : ℝ) * (k.factorial : ℝ) * ((c - k).factorial : ℝ) = (c.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hd_ne : (1 + δ) ≠ 0 := by linarith
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hck_ne : ((c - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (c - k))
  have hc_ne : (c.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
  have hexp : Real.exp (-r) * Real.exp (-(δ * r)) = Real.exp (-((1 + δ) * r)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow_r : r ^ k * r ^ (c - k) = r ^ c := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have hpow_d : ((1 + δ)⁻¹) ^ k * ((1 + δ)⁻¹) ^ (c - k) = ((1 + δ) ^ c)⁻¹ := by
    rw [← pow_add, Nat.add_sub_cancel' hk, inv_pow]
  rw [mul_pow δ r, mul_pow (1 + δ) r, mul_pow δ (1 + δ)⁻¹]
  have h1 : Real.exp (-r) * r ^ k / ↑k.factorial * (Real.exp (-(δ * r)) * (δ ^ (c - k) * r ^ (c - k)) / ↑(c - k).factorial) =
      Real.exp (-((1 + δ) * r)) * r ^ c * δ ^ (c - k) / (↑k.factorial * ↑(c - k).factorial) := by
    rw [← hexp, ← hpow_r]; ring
  rw [h1]
  have h2 : (1 + δ)⁻¹ ^ k * (δ ^ (c - k) * (1 + δ)⁻¹ ^ (c - k)) = δ ^ (c - k) * ((1 + δ) ^ c)⁻¹ := by
    rw [← hpow_d]; ring
  have h3 : Real.exp (-((1 + δ) * r)) * ((1 + δ) ^ c * r ^ c) / ↑c.factorial *
      (↑(Nat.choose c k) * (1 + δ)⁻¹ ^ k * (δ ^ (c - k) * (1 + δ)⁻¹ ^ (c - k))) =
      Real.exp (-((1 + δ) * r)) * r ^ c * δ ^ (c - k) * ((Nat.choose c k : ℝ) / ↑c.factorial) := by
    rw [mul_assoc (Nat.choose c k : ℝ), h2]
    field_simp [hc_ne, pow_ne_zero c hd_ne]
  rw [h3]
  field_simp [hk_ne, hck_ne, hc_ne]
  rw [← hch]; ring

/-- Single-prime truncated harmonic rate `∑_{a=1}^N 1 / (a * p^a)`. -/
noncomputable def primeRateSum (p N : ℕ) : ℝ :=
  ∑ a : Fin N, (((a.val + 1 : ℕ) : ℝ) * (p : ℝ) ^ (a.val + 1))⁻¹

/-- Truncated Poisson rate sum vs `-log(1 - 1/p)` for `p ≥ 2` and any `N : ℕ`. -/
theorem primeRateSum_bounds (p N : ℕ) (hp : 2 ≤ p) :
    primeRateSum p N ≤ -Real.log (1 - (p : ℝ)⁻¹) ∧
    -Real.log (1 - (p : ℝ)⁻¹) ≤ primeRateSum p N + 2 * ((p : ℝ)⁻¹) ^ (N + 1) := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hhs := Real.hasSum_pow_div_log_of_abs_lt_one (x := (p : ℝ)⁻¹)
    (by rw [abs_of_pos (inv_pos.mpr hp_pos)]; exact hlt)
  -- ∑_{n=1}^∞ (p⁻¹)^n / n = -log(1 - p⁻¹)
  have hhs' : HasSum (fun a : ℕ => (((a + 1 : ℕ) : ℝ) * (p : ℝ) ^ (a + 1))⁻¹)
      (-Real.log (1 - (p : ℝ)⁻¹)) := by
    refine hhs.congr_fun fun a => ?_
    push_cast; rw [inv_pow, mul_inv, div_eq_mul_inv, mul_comm]
  have hpart : primeRateSum p N = ∑ a ∈ Finset.range N, (((a + 1 : ℕ) : ℝ) * (p : ℝ) ^ (a + 1))⁻¹ := by
    exact Fin.sum_univ_eq_sum_range (fun a => (((a + 1 : ℕ) : ℝ) * (p : ℝ) ^ (a + 1))⁻¹) N
  constructor
  · rw [hpart]
    exact sum_le_hasSum (Finset.range N) (fun _ _ => by positivity) hhs'
  · have htail : HasSum (fun k : ℕ => (((k + N + 1 : ℕ) : ℝ) * (p : ℝ) ^ (k + N + 1))⁻¹)
        (-Real.log (1 - (p : ℝ)⁻¹) - primeRateSum p N) :=
      (hasSum_nat_add_iff (f := fun a => (((a + 1 : ℕ) : ℝ) * (p : ℝ) ^ (a + 1))⁻¹) N).mpr
        (by rwa [← hpart, sub_add_cancel])
    have hgeom : HasSum (fun k : ℕ => ((p : ℝ)⁻¹) ^ (N + 1) * ((p : ℝ)⁻¹) ^ k)
        (((p : ℝ)⁻¹) ^ (N + 1) * (1 - (p : ℝ)⁻¹)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) hlt).mul_left _
    have hle := hasSum_le (fun k => by
      have hk1 : (1 : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + N + 1)
      rw [← pow_add, inv_pow, mul_inv]
      have hexp : k + N + 1 = N + 1 + k := by omega
      rw [hexp] at hk1 ⊢
      exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hk1)) htail hgeom
    have h2 : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
      have : (1 : ℝ) / 2 ≤ 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hp_pos (by norm_num)]; norm_num; exact hp
        linarith
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have := mul_le_mul_of_nonneg_left h2 (pow_nonneg (inv_nonneg.mpr hp_pos.le) (N + 1))
    linarith

/-- Exponentiated form: `1 - 1/p ≤ exp(-primeRateSum p N) ≤ (1 - 1/p) * exp(2 * p^{-(N+1)})`. -/
theorem exp_neg_primeRateSum_bounds (p N : ℕ) (hp : 2 ≤ p) :
    1 - (p : ℝ)⁻¹ ≤ Real.exp (-primeRateSum p N) ∧
    Real.exp (-primeRateSum p N) ≤ (1 - (p : ℝ)⁻¹) * Real.exp (2 * ((p : ℝ)⁻¹) ^ (N + 1)) := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  rcases primeRateSum_bounds p N hp with ⟨hl, hu⟩
  constructor
  · calc 1 - (p : ℝ)⁻¹ = Real.exp (Real.log (1 - (p : ℝ)⁻¹)) := (Real.exp_log h1).symm
      _ ≤ Real.exp (-primeRateSum p N) := Real.exp_le_exp.mpr (by linarith)
  · calc Real.exp (-primeRateSum p N)
        ≤ Real.exp (Real.log (1 - (p : ℝ)⁻¹) + 2 * ((p : ℝ)⁻¹) ^ (N + 1)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (1 - (p : ℝ)⁻¹) * Real.exp (2 * ((p : ℝ)⁻¹) ^ (N + 1)) := by
          rw [Real.exp_add, Real.exp_log h1]

/-! ### 3. Elementary analytic inequalities for Section 5 (Hölder) -/

/-- Young's inequality: `x * y ≤ x^P / P + y^Q / Q` for `P > 1`, `Q = P / (P - 1)`, `x, y ≥ 0`. -/
theorem young_rpow_le {P x y : ℝ} (hP : 1 < P) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ≤ x ^ P / P + y ^ (P / (P - 1)) / (P / (P - 1)) := by
  have hconj : P.HolderConjugate (P / (P - 1)) := Real.holderConjugate_iff.mpr ⟨hP, by
    field_simp [show P ≠ 0 by linarith, show P - 1 ≠ 0 by linarith]; ring⟩
  exact Real.young_inequality_of_nonneg hx hy hconj

/-- For `P ≥ 1`, `0 ≤ δ`, and `P * δ ≤ A`, `(1 + δ)^P - 1 - P * δ ≤ exp A * (P * δ)^2`. -/
theorem rpow_one_add_sub_one_sub_le {P δ A : ℝ} (hP : 0 ≤ P) (hδ : 0 ≤ δ) (hA : P * δ ≤ A) :
    (1 + δ) ^ P - 1 - P * δ ≤ Real.exp A * (P * δ) ^ 2 := by
  have h1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
  have h2 : (1 + δ) ^ P ≤ Real.exp (P * δ) := by
    calc (1 + δ) ^ P ≤ (Real.exp δ) ^ P := Real.rpow_le_rpow (by linarith) h1 hP
      _ = Real.exp (P * δ) := by rw [← Real.exp_mul, mul_comm]
  set x := P * δ
  have hx : 0 ≤ x := mul_nonneg hP hδ
  have h3 : Real.exp x - 1 - x ≤ Real.exp A * x ^ 2 := by
    -- Real.exp x - 1 - x ≤ x^2 * exp x for all x ≥ 0 (since e^x - 1 - x = ∑_{n≥2} x^n / n! ≤ x^2 ∑ x^k / k!)
    have hterm : HasSum (fun k : ℕ => x ^ (k + 2) / ((k + 2).factorial : ℝ)) (Real.exp x - 1 - x) :=
      (hasSum_nat_add_iff (f := fun k => x ^ k / (k.factorial : ℝ)) 2).mpr (by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one]
        rw [show Real.exp x - 1 - x + (1 + x) = Real.exp x by ring]
        exact real_hasSum_exp x)
    have hdom : HasSum (fun k : ℕ => x ^ 2 * (x ^ k / (k.factorial : ℝ))) (x ^ 2 * Real.exp x) :=
      (real_hasSum_exp x).mul_left _
    have hle := hasSum_le (fun k => by
      rw [pow_add, mul_comm (x ^ k), ← mul_div_assoc']
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
      exact div_le_div_of_nonneg_left (pow_nonneg hx k)
        (Nat.cast_pos.mpr (Nat.factorial_pos k))
        (Nat.cast_le.mpr (Nat.factorial_le (by omega)))) hterm hdom
    have hexp_le : Real.exp x ≤ Real.exp A := Real.exp_le_exp.mpr hA
    nlinarith [sq_nonneg x]
  linarith

/-- For `0 ≤ x ≤ 1`, `x / 2 ≤ log (1 + x)`. -/
theorem log_one_add_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have h := Real.add_one_le_exp (-(x / 2))
  have h1 : Real.exp (x / 2) ≤ 1 + x := by
    rw [Real.exp_neg] at h
    have hexp_pos : 0 < Real.exp (x / 2) := Real.exp_pos _
    have h2 : (1 - x / 2) * Real.exp (x / 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h hexp_pos.le
      rwa [inv_mul_cancel₀ hexp_pos.ne'] at this |> fun h' => by linarith
    have h3 : 1 ≤ (1 - x / 2) * (1 + x) := by nlinarith
    have h4 : 0 < 1 - x / 2 := by linarith
    nlinarith
  calc x / 2 = Real.log (Real.exp (x / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log (1 + x) := Real.log_le_log (Real.exp_pos _) h1

/-! ### 4. Finite-product predictable supermartingale bound (Section 6) -/

/-- Finite-product predictable supermartingale inequality (proved by direct induction on `s`). -/
theorem fin_supermartingale_le_one (s : ℕ) (Ω : Fin s → Type) [∀ r, Fintype (Ω r)]
    (pmf : ∀ r, Ω r → ℝ) (hpmf_nn : ∀ r x, 0 ≤ pmf r x)
    (hpmf_sum : ∀ r, ∑ x : Ω r, pmf r x = 1)
    (δ : Fin s → ℝ) (hδ_nn : ∀ r, 0 ≤ δ r)
    (dem : ∀ r : Fin s, (∀ j : Fin r.val, Ω ⟨j.val, by omega⟩) → Bool)
    (bad : ∀ r : Fin s, (∀ j : Fin r.val, Ω ⟨j.val, by omega⟩) → Ω r → Bool)
    (hbad : ∀ (r : Fin s) (hist : ∀ j : Fin r.val, Ω ⟨j.val, by omega⟩),
      dem r hist = true → ∑ x : Ω r, (if bad r hist x then pmf r x else 0) ≤ (1 + δ r)⁻¹) :
    ∑ ω : ∀ r, Ω r,
      (∏ r : Fin s, pmf r (ω r)) *
        (∏ r : Fin s,
          let hist : ∀ j : Fin r.val, Ω ⟨j.val, by omega⟩ := fun j => ω ⟨j.val, by omega⟩
          if dem r hist = true then (if bad r hist (ω r) = true then 1 + δ r else 0) else 1) ≤ 1 := by
  induction s with
  | zero =>
    simp
  | succ m ih =>
    let Ω' : Fin m → Type := fun j => Ω j.castSucc
    let last := Fin.last m
    let e : (∀ r : Fin (m + 1), Ω r) ≃ (∀ j : Fin m, Ω' j) × Ω last :=
      { toFun := fun ω => (fun j => ω j.castSucc, ω last)
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun ω => by
          funext r
          refine Fin.lastCases ?_ ?_ r
          · simp [last]
          · intro j; simp
        right_inv := fun ⟨hist, x⟩ => by
          ext j
          · simp
          · simp [last] }
    let F : (∀ r : Fin (m + 1), Ω r) → ℝ := fun ω =>
      (∏ r : Fin (m + 1), pmf r (ω r)) *
        (∏ r : Fin (m + 1),
          let hist : ∀ j : Fin r.val, Ω ⟨j.val, by omega⟩ := fun j => ω ⟨j.val, by omega⟩
          if dem r hist = true then (if bad r hist (ω r) = true then 1 + δ r else 0) else 1)
    change ∑ ω, F ω ≤ 1
    rw [Fintype.sum_equiv e F (fun p => F (e.symm p)) (fun ω => by simp [F])]
    dsimp only [F]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (hist : ∀ j : Fin m, Ω' j) (x : Ω last),
        (∏ r : Fin (m + 1), pmf r (e.symm (hist, x) r)) *
          (∏ r : Fin (m + 1),
            let h : ∀ j : Fin r.val, Ω ⟨j.val, by omega⟩ := fun j => e.symm (hist, x) ⟨j.val, by omega⟩
            if dem r h = true then (if bad r h (e.symm (hist, x) r) = true then 1 + δ r else 0) else 1) =
        ((∏ j : Fin m, pmf j.castSucc (hist j)) *
          (∏ j : Fin m,
            let h : ∀ i : Fin j.val, Ω' ⟨i.val, by omega⟩ := fun i => hist ⟨i.val, by omega⟩
            if dem j.castSucc h = true then (if bad j.castSucc h (hist j) = true then 1 + δ j.castSucc else 0) else 1)) *
        (pmf last x * (if dem last hist = true then (if bad last hist x = true then 1 + δ last else 0) else 1)) := by
      intro hist x
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have h1 : ∀ j : Fin m, e.symm (hist, x) j.castSucc = hist j := fun j => by simp [e]
      have h2 : e.symm (hist, x) last = x := by simp [e, last]
      have h3 : (fun j : Fin last.val => e.symm (hist, x) ⟨j.val, by omega⟩) = hist := by
        funext j; exact h1 j
      have h2' : e.symm (hist, x) (Fin.last m) = x := h2
      simp only [h1, h2']
      have hp1 : ∏ j : Fin m,
          (if dem j.castSucc (fun i : Fin j.castSucc.val => e.symm (hist, x) ⟨i.val, by omega⟩) = true
           then if bad j.castSucc (fun i : Fin j.castSucc.val => e.symm (hist, x) ⟨i.val, by omega⟩) (hist j) = true
                then 1 + δ j.castSucc else 0
           else 1) =
          ∏ j : Fin m,
          (if dem j.castSucc (fun i : Fin j.val => hist ⟨i.val, by omega⟩) = true
           then if bad j.castSucc (fun i : Fin j.val => hist ⟨i.val, by omega⟩) (hist j) = true
                then 1 + δ j.castSucc else 0
           else 1) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have hhist_eq : (fun i : Fin j.castSucc.val => e.symm (hist, x) ⟨i.val, by omega⟩) =
            (fun i : Fin j.val => hist ⟨i.val, by omega⟩) := by
          funext i; exact h1 ⟨i.val, by omega⟩
        rw [hhist_eq]
      rw [hp1, h3]; dsimp only [last]; ring
    simp_rw [hsplit, ← Finset.mul_sum]
    have hinner : ∀ hist : ∀ j : Fin m, Ω' j,
        ∑ x : Ω last, pmf last x *
          (if dem last hist = true then (if bad last hist x = true then 1 + δ last else 0) else 1) ≤ 1 := by
      intro hist
      cases hd : dem last hist
      · simp [hpmf_sum last]
      · simp only [↓reduceIte, mul_ite, mul_zero]
        rw [show (∑ x : Ω last, if bad last hist x = true then pmf last x * (1 + δ last) else 0) =
            (∑ x : Ω last, if bad last hist x = true then pmf last x else 0) * (1 + δ last) by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring]
        have hpos : 0 < 1 + δ last := by linarith [hδ_nn last]
        have := mul_le_mul_of_nonneg_right (hbad last hist hd) hpos.le
        rwa [inv_mul_cancel₀ hpos.ne'] at this
    calc ∑ hist : ∀ j : Fin m, Ω' j, _ * _
        ≤ ∑ hist : ∀ j : Fin m, Ω' j,
            (∏ j : Fin m, pmf j.castSucc (hist j)) *
              (∏ j : Fin m,
                let h : ∀ i : Fin j.val, Ω' ⟨i.val, by omega⟩ := fun i => hist ⟨i.val, by omega⟩
                if dem j.castSucc h = true then (if bad j.castSucc h (hist j) = true then 1 + δ j.castSucc else 0) else 1) := by
          refine Finset.sum_le_sum fun hist _ => ?_
          have hnn : 0 ≤ (∏ j : Fin m, pmf j.castSucc (hist j)) *
              (∏ j : Fin m,
                let h : ∀ i : Fin j.val, Ω' ⟨i.val, by omega⟩ := fun i => hist ⟨i.val, by omega⟩
                if dem j.castSucc h = true then (if bad j.castSucc h (hist j) = true then 1 + δ j.castSucc else 0) else 1) := by
            refine mul_nonneg (Finset.prod_nonneg fun j _ => hpmf_nn _ _)
              (Finset.prod_nonneg fun j _ => ?_)
            dsimp only; split_ifs <;> linarith [hδ_nn j.castSucc]
          exact mul_le_of_le_one_right hnn (hinner hist)
      _ ≤ 1 := ih Ω' (fun j => pmf j.castSucc) (fun j => hpmf_nn j.castSucc)
          (fun j => hpmf_sum j.castSucc) (fun j => δ j.castSucc) (fun j => hδ_nn j.castSucc)
          (fun j => dem j.castSucc) (fun j => bad j.castSucc) (fun j => hbad j.castSucc)

/-! ### 5. Shifted harmonic summation by parts (equation (7)) -/

/-- If `#{r < k : dem r} ≥ γ * k` for all `k₀ ≤ k ≤ s`, then
`∑_{r : Fin s, dem r} 1 / (P + r + 1) ≥ γ * log ((P + s + 1) / (P + k₀))`. -/
theorem sum_harmonic_shifted_dem {P γ : ℝ} (hP : 0 < P) (hγ : 0 ≤ γ)
    {k₀ s : ℕ} (hk0_pos : 1 ≤ k₀) (hks : k₀ ≤ s) (dem : Fin s → Bool)
    (hcnt : ∀ k : ℕ, k₀ ≤ k → k ≤ s →
      γ * (k : ℝ) ≤ ((Finset.univ.filter (fun r : Fin s => r.val < k ∧ dem r = true)).card : ℝ)) :
    γ * Real.log ((P + (s : ℝ) + 1) / (P + (k₀ : ℝ))) ≤
      ∑ r : Fin s, if dem r = true then (P + (r.val : ℝ) + 1)⁻¹ else 0 := by
  let M : ℕ → ℝ := fun k => ((Finset.univ.filter (fun r : Fin s => r.val < k ∧ dem r = true)).card : ℝ)
  have hM_nn : ∀ k, 0 ≤ M k := fun _ => Nat.cast_nonneg _
  have hM0 : M 0 = 0 := by simp [M]
  have hM_step : ∀ r : Fin s, M (r.val + 1) - M r.val = if dem r = true then 1 else 0 := by
    intro r
    have hfilt : (Finset.univ.filter (fun x : Fin s => x.val < r.val + 1 ∧ dem x = true)) =
        (if dem r = true then {r} else ∅) ∪
          Finset.univ.filter (fun x : Fin s => x.val < r.val ∧ dem x = true) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hdr : dem r = true
      · simp only [hdr, ↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro ⟨hlt, hdx⟩
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr ⟨hlt', hdx⟩
        · rintro (rfl | ⟨hlt', hdx⟩)
          · exact ⟨Nat.lt_succ_self _, hdr⟩
          · exact ⟨Nat.lt_succ_of_lt hlt', hdx⟩
      · have hdr' : dem r = false := Bool.eq_false_iff.mpr hdr
        simp only [hdr', Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, false_or]
        constructor
        · rintro ⟨hlt, hdx⟩
          refine ⟨?_, hdx⟩
          by_contra hge
          have : x = r := Fin.ext (by omega)
          exact hdr (this ▸ hdx)
        · rintro ⟨hlt', hdx⟩; exact ⟨Nat.lt_succ_of_lt hlt', hdx⟩
    have hdisj : Disjoint (if dem r = true then ({r} : Finset (Fin s)) else ∅)
        (Finset.univ.filter (fun x : Fin s => x.val < r.val ∧ dem x = true)) := by
      by_cases hdr : dem r = true <;> simp [hdr]
    dsimp only [M]
    rw [hfilt, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    by_cases hdr : dem r = true <;> simp [hdr]
  -- Summation by parts identity for arbitrary sequence F (with F 0 = 0) and a_k = (P + k)⁻¹
  have hsbp : ∀ (n : ℕ) (F : ℕ → ℝ), F 0 = 0 →
      ∑ r ∈ Finset.range n, (F (r + 1) - F r) * (P + (r : ℝ) + 1)⁻¹ =
        F n * (P + (n : ℝ))⁻¹ +
          ∑ k ∈ Finset.Ico 1 n, F k * ((P + (k : ℝ))⁻¹ - (P + (k : ℝ) + 1)⁻¹) := by
    intro n F hF0
    induction n with
    | zero => simp [hF0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hm : m = 0
      · subst hm; simp [hF0]
      · rw [Finset.sum_Ico_succ_top (by omega)]; push_cast; ring
  have hsum_eq : ∑ r : Fin s, (if dem r = true then (P + (r.val : ℝ) + 1)⁻¹ else 0) =
      M s * (P + (s : ℝ))⁻¹ +
        ∑ k ∈ Finset.Ico 1 s, M k * ((P + (k : ℝ))⁻¹ - (P + (k : ℝ) + 1)⁻¹) := by
    have hfin : (∑ r : Fin s, if dem r = true then (P + (r.val : ℝ) + 1)⁻¹ else 0) =
        ∑ r ∈ Finset.range s, if hr : r < s then if dem ⟨r, hr⟩ = true then (P + (r : ℝ) + 1)⁻¹ else 0 else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if hr : i < s then if dem ⟨i, hr⟩ = true then (P + (i : ℝ) + 1)⁻¹ else 0 else 0) s]
      exact Finset.sum_congr rfl fun r _ => by simp
    rw [hfin]
    rw [← hsbp s M hM0]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrs : r < s := Finset.mem_range.mp hr
    simp only [hrs, ↓reduceDIte, hM_step ⟨r, hrs⟩]
    split_ifs <;> ring
  have hdiff_nn : ∀ k : ℕ, 0 ≤ (P + (k : ℝ))⁻¹ - (P + (k : ℝ) + 1)⁻¹ := fun k =>
    sub_nonneg.mpr (inv_anti₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith))
  have hlog_step : ∀ (a b : ℕ), a ≤ b →
      Real.log ((P + (b : ℝ) + 1) / (P + (a : ℝ) + 1)) ≤ ∑ r ∈ Finset.Ico a b, (P + (r : ℝ) + 1)⁻¹ := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm]
      have hpa : 0 < P + (a : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) a]
      have hpm : 0 < P + (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hpm1 : 0 < P + ((m + 1 : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
      have hstep : Real.log ((P + ((m + 1 : ℕ) : ℝ) + 1) / (P + (m : ℝ) + 1)) ≤ (P + (m : ℝ) + 1)⁻¹ := by
        have h := Real.log_le_sub_one_of_pos (div_pos hpm1 hpm)
        have hid : (P + ((m + 1 : ℕ) : ℝ) + 1) / (P + (m : ℝ) + 1) - 1 = (P + (m : ℝ) + 1)⁻¹ := by
          push_cast; field_simp [hpm.ne']; ring
        linarith
      have hmul_log : Real.log ((P + ((m + 1 : ℕ) : ℝ) + 1) / (P + (a : ℝ) + 1)) =
          Real.log ((P + (m : ℝ) + 1) / (P + (a : ℝ) + 1)) +
          Real.log ((P + ((m + 1 : ℕ) : ℝ) + 1) / (P + (m : ℝ) + 1)) := by
        rw [← Real.log_mul (div_pos hpm hpa).ne' (div_pos hpm1 hpm).ne']
        congr 1; field_simp [hpa.ne', hpm.ne']
      linarith
  by_cases hk0 : k₀ = 0
  · omega
  ·
    let G' : ℕ → ℝ := fun k => if k₀ ≤ k then ((k - (k₀ - 1) : ℕ) : ℝ) else 0
    have hG'0 : G' 0 = 0 := by simp [G', show ¬ k₀ ≤ 0 by omega]
    have hM_ge_G' : ∀ k ≤ s, γ * G' k ≤ M k := by
      intro k hk
      by_cases hkk : k₀ ≤ k
      · simp only [G', hkk, ↓reduceIte]
        have hle : ((k - (k₀ - 1) : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
        exact (mul_le_mul_of_nonneg_left hle hγ).trans (hcnt k hkk hk)
      · simp only [G', hkk, ↓reduceIte, mul_zero]; exact hM_nn k
    have hG'_sbp := hsbp s G' hG'0
    have hG'_lhs : ∑ r ∈ Finset.range s, (G' (r + 1) - G' r) * (P + (r : ℝ) + 1)⁻¹ =
        ∑ r ∈ Finset.Ico (k₀ - 1) s, (P + (r : ℝ) + 1)⁻¹ := by
      have heq : ∑ r ∈ Finset.range s, (G' (r + 1) - G' r) * (P + (r : ℝ) + 1)⁻¹ =
          ∑ r ∈ Finset.range s, if k₀ - 1 ≤ r then (P + (r : ℝ) + 1)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hkr : k₀ - 1 ≤ r
        · by_cases hkr0 : k₀ ≤ r
          · simp only [G', hkr, hkr0, show k₀ ≤ r + 1 by omega, ↓reduceIte]
            have : r + 1 - (k₀ - 1) = r - (k₀ - 1) + 1 := by omega
            rw [this]; push_cast; ring
          · have hreq : r + 1 = k₀ := by omega
            simp only [G', hkr, hkr0, hreq, le_rfl, ↓reduceIte]
            have : k₀ - (k₀ - 1) = 1 := by omega
            rw [this]; simp
        · simp only [G', hkr, show ¬ k₀ ≤ r by omega, show ¬ k₀ ≤ r + 1 by omega, ↓reduceIte]; ring
      rw [heq, ← Finset.sum_filter]
      congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; tauto
    have hcmp : γ * (G' s * (P + (s : ℝ))⁻¹ +
        ∑ k ∈ Finset.Ico 1 s, G' k * ((P + (k : ℝ))⁻¹ - (P + (k : ℝ) + 1)⁻¹)) ≤
        M s * (P + (s : ℝ))⁻¹ +
        ∑ k ∈ Finset.Ico 1 s, M k * ((P + (k : ℝ))⁻¹ - (P + (k : ℝ) + 1)⁻¹) := by
      rw [mul_add, Finset.mul_sum]
      refine add_le_add ?_ ?_
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hM_ge_G' s le_rfl)
          (inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) s]))
      · refine Finset.sum_le_sum fun k hk => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hM_ge_G' k (Finset.mem_Ico.mp hk).2.le) (hdiff_nn k)
    have hlog := hlog_step (k₀ - 1) s (by omega)
    rw [Nat.cast_sub hk0_pos, Nat.cast_one, show P + ((k₀ : ℝ) - 1) + 1 = P + (k₀ : ℝ) by ring] at hlog
    rw [hsum_eq]
    rw [← hG'_sbp, hG'_lhs] at hcmp
    exact (mul_le_mul_of_nonneg_left hlog hγ).trans hcmp

end Erdos25Prob
