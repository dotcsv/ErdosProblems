/-
Copyright 2026 Formalization of Erdős Problem 25 (Section 6: Demand Supermartingale & Main Estimate).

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

public import Erdos25.Arith
public import Erdos25.Smooth
public import Erdos25.Prob
public import Erdos25.Geo
public import Erdos25.Sec3
public import Erdos25.Sec4
public import Erdos25.Sec5
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: Why Many Failed Erasures Are Costly

Combines Sections 3–5 via Poisson splitting and the finite-product predictable supermartingale
(`Erdos25Prob.fin_supermartingale_le_one`) to prove the conditional demand bound, equation `(7)`,
and the finite quantitative estimate `(1)` (`main_finite_estimate_c`) for a shifted congruence
system `n + c ≡ 0 (mod q)` with `c : ℕ`.
-/

@[expose] public section

open scoped BigOperators ENNReal Classical
open Erdos25Arith Erdos25Smooth Erdos25Prob Erdos25Geo Erdos25Sec3 Erdos25Sec4 Erdos25Sec5

namespace Erdos25Sec6

set_option maxHeartbeats 800000

private lemma tsum_finset_sum_ennreal {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑' a : α, ∑ i ∈ s, f i a) = ∑ i ∈ s, ∑' a : α, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, ih]

/-! ### 1. Binomial weights and single-jump decrements -/

/-- Binomial PMF term `C(c, k) * (1 + δ)⁻ᵏ * (δ / (1 + δ))^(c - k)`. -/
noncomputable def binomTerm (δ : ℝ) (c k : ℕ) : ℝ :=
  (Nat.choose c k : ℝ) * ((1 + δ)⁻¹) ^ k * (δ * (1 + δ)⁻¹) ^ (c - k)

lemma binomTerm_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (c k : ℕ) : 0 ≤ binomTerm δ c k := by
  unfold binomTerm; positivity

lemma sum_binomTerm_eq_one {δ : ℝ} (hδ : 0 ≤ δ) (c : ℕ) :
    ∑ k : Fin (c + 1), binomTerm δ c k.val = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => binomTerm δ c k)]
  have h1 : ∀ k ∈ Finset.range (c + 1),
      binomTerm δ c k = ((1 + δ)⁻¹) ^ k * (δ * (1 + δ)⁻¹) ^ (c - k) * (Nat.choose c k : ℝ) := by
    intro k _; unfold binomTerm; ring
  rw [Finset.sum_congr rfl h1, ← add_pow]
  have hne : (1 + δ : ℝ) ≠ 0 := by linarith
  have hsum : (1 + δ)⁻¹ + δ * (1 + δ)⁻¹ = 1 := by field_simp [hne]
  rw [hsum, one_pow]

lemma binomTerm_self {δ : ℝ} (c : ℕ) : binomTerm δ c c = ((1 + δ)⁻¹) ^ c := by
  unfold binomTerm; simp

/-- Remove one copy of the jump `(p, a)` from a jump configuration. -/
noncomputable def decJump {S : Finset ℕ} {N : ℕ} (κ : JumpCfg S N) (e : ↥S × Fin N) :
    JumpCfg S N :=
  open Classical in Function.update κ e (κ e - 1)

lemma evalJump_dvd_of_le {S : Finset ℕ} (N : ℕ) {κ₁ κ₂ : JumpCfg S N}
    (hle : ∀ e, κ₁ e ≤ κ₂ e) :
    evalJump S N κ₁ ∣ evalJump S N κ₂ := by
  have heq : κ₂ = fun e => κ₁ e + (κ₂ e - κ₁ e) :=
    funext fun e => (Nat.add_sub_of_le (hle e)).symm
  conv_rhs => rw [heq]
  rw [evalJump_add]
  exact dvd_mul_right _ _

lemma evalJump_decJump_mul {S : Finset ℕ} (N : ℕ) (κ : JumpCfg S N) (e : ↥S × Fin N)
    (he : 1 ≤ κ e) :
    e.1.val ^ (e.2.val + 1) * evalJump S N (decJump κ e) = evalJump S N κ := by
  classical
  let unit : JumpCfg S N := Function.update 0 e 1
  have hadd : κ = fun x => unit x + decJump κ e x := by
    funext x
    by_cases hx : x = e
    · subst hx; simp [unit, decJump]; omega
    · simp [unit, decJump, hx]
  have hunit : evalJump S N unit = e.1.val ^ (e.2.val + 1) := by
    unfold evalJump
    rw [Finset.prod_eq_single e.1]
    · congr 1
      unfold jumpSum
      rw [Finset.sum_eq_single e.2]
      · simp [unit]
      · intro a _ ha; simp [unit, show (e.1, a) ≠ e from fun h => ha (congrArg Prod.snd h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p _ hp
      have h0 : jumpSum N (fun a => unit (p, a)) = 0 := by
        unfold jumpSum
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [unit, show (p, a) ≠ e from fun h => hp (congrArg Prod.fst h)]
      rw [h0, pow_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_rhs => rw [hadd]
  rw [evalJump_add, hunit]

/-! ### 2. Demand & bad-event mechanism for a fixed combined block configuration -/

/-- Outcome space for original-jump counts inside block `r` given combined counts `c_in r`. -/
abbrev SplitΩ (X s N : ℕ) (τ : ℝ) (c_in : BlockCfg X s N τ) (r : Fin s) : Type :=
  ∀ e : ↥(blockPrimes X τ (r.val + 1)) × Fin N, Fin (c_in r e + 1)

/-- Revealed state `V_r` before inspecting block `r`. -/
noncomputable def vState (X s N : ℕ) (τ : ℝ) (vOut : ℕ) (c_in : BlockCfg X s N τ)
    (r : Fin s) (hist : ∀ j : Fin r.val, SplitΩ X s N τ c_in ⟨j.val, by omega⟩) : ℕ :=
  vOut * ∏ j : Fin s,
    if h : j.val < r.val
    then evalJump (blockPrimes X τ (j.val + 1)) N (fun e => (hist ⟨j.val, h⟩ e).val)
    else evalJump (blockPrimes X τ (j.val + 1)) N (c_in j)

/-- `V_r` with one copy of jump `e` removed from block `r`. -/
noncomputable def vStateDec (X s N : ℕ) (τ : ℝ) (vOut : ℕ) (c_in : BlockCfg X s N τ)
    (r : Fin s) (hist : ∀ j : Fin r.val, SplitΩ X s N τ c_in ⟨j.val, by omega⟩)
    (e : ↥(blockPrimes X τ (r.val + 1)) × Fin N) : ℕ :=
  vOut * ∏ j : Fin s,
    if h : j.val < r.val
    then evalJump (blockPrimes X τ (j.val + 1)) N (fun x => (hist ⟨j.val, h⟩ x).val)
    else if hr : j = r
    then evalJump (blockPrimes X τ (j.val + 1)) N (decJump (c_in j) (hr ▸ e))
    else evalJump (blockPrimes X τ (j.val + 1)) N (c_in j)

lemma evalBlocks_pos {X s N : ℕ} {τ : ℝ} (c : BlockCfg X s N τ) :
    0 < evalBlocks X s N τ c :=
  Finset.prod_pos fun _ _ => evalJump_pos (fun _ hp => blockPrimes_prime hp) N _

lemma vState_pos {X s N : ℕ} {τ : ℝ} {vOut : ℕ} (hv : 0 < vOut)
    (c_in : BlockCfg X s N τ) (r : Fin s)
    (hist : ∀ j : Fin r.val, SplitΩ X s N τ c_in ⟨j.val, by omega⟩) :
    0 < vState X s N τ vOut c_in r hist := by
  unfold vState
  refine mul_pos hv (Finset.prod_pos fun j _ => ?_)
  split_ifs <;> exact evalJump_pos (fun _ hp => blockPrimes_prime hp) N _

lemma vStateDec_pos {X s N : ℕ} {τ : ℝ} {vOut : ℕ} (hv : 0 < vOut)
    (c_in : BlockCfg X s N τ) (r : Fin s)
    (hist : ∀ j : Fin r.val, SplitΩ X s N τ c_in ⟨j.val, by omega⟩)
    (e : ↥(blockPrimes X τ (r.val + 1)) × Fin N) :
    0 < vStateDec X s N τ vOut c_in r hist e := by
  unfold vStateDec
  refine mul_pos hv (Finset.prod_pos fun j _ => ?_)
  split_ifs <;> exact evalJump_pos (fun _ hp => blockPrimes_prime hp) N _

lemma vStateDec_mul_eq {X s N : ℕ} {τ : ℝ} (vOut : ℕ) (c_in : BlockCfg X s N τ)
    (r : Fin s) (hist : ∀ j : Fin r.val, SplitΩ X s N τ c_in ⟨j.val, by omega⟩)
    (e : ↥(blockPrimes X τ (r.val + 1)) × Fin N) (he : 1 ≤ c_in r e) :
    e.1.val ^ (e.2.val + 1) * vStateDec X s N τ vOut c_in r hist e =
      vState X s N τ vOut c_in r hist := by
  unfold vStateDec vState
  rw [← mul_left_comm]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ (fun j : Fin s =>
      if h : j.val < r.val
      then evalJump (blockPrimes X τ (j.val + 1)) N (fun x => (hist ⟨j.val, h⟩ x).val)
      else evalJump (blockPrimes X τ (j.val + 1)) N (c_in j)) (Finset.mem_univ r)]
  rw [← mul_assoc]
  congr 1
  · simp only [lt_irrefl, ↓reduceDIte]
    exact evalJump_decJump_mul N (c_in r) e he
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ r := (Finset.mem_erase.mp hj).1
    by_cases hlt : j.val < r.val
    · simp [hlt]
    · simp [hlt, hne]

/-- Whether a demand is triggered at block `r` given history `hist`. -/
noncomputable def demAt (X s N : ℕ) (τ : ℝ) (Q Q₀ : Finset ℕ) (vOut : ℕ)
    (c_in : BlockCfg X s N τ) (r : Fin s)
    (hist : ∀ j : Fin r.val, SplitΩ X s N τ c_in ⟨j.val, by omega⟩) : Bool :=
  open Classical in
  decide (testF Q Q₀ (vState X s N τ vOut c_in r hist) = true ∧
    ∃ e : ↥(blockPrimes X τ (r.val + 1)) × Fin N,
      1 ≤ c_in r e ∧ testF Q Q₀ (vStateDec X s N τ vOut c_in r hist e) = false)

/-- Whether outcome `x` at block `r` keeps all copies of the chosen critical jump original. -/
noncomputable def badAt (X s N : ℕ) (τ : ℝ) (Q Q₀ : Finset ℕ) (vOut : ℕ)
    (c_in : BlockCfg X s N τ) (r : Fin s)
    (hist : ∀ j : Fin r.val, SplitΩ X s N τ c_in ⟨j.val, by omega⟩)
    (x : SplitΩ X s N τ c_in r) : Bool :=
  open Classical in
  if h : ∃ e : ↥(blockPrimes X τ (r.val + 1)) × Fin N,
      1 ≤ c_in r e ∧ testF Q Q₀ (vStateDec X s N τ vOut c_in r hist e) = false
  then decide ((x (Classical.choose h)).val = c_in r (Classical.choose h))
  else false

/-- Binomial splitting PMF on block `r`. -/
noncomputable def splitPMF (X s N : ℕ) (τ P : ℝ) (c_in : BlockCfg X s N τ) (r : Fin s)
    (x : SplitΩ X s N τ c_in r) : ℝ :=
  ∏ e : ↥(blockPrimes X τ (r.val + 1)) × Fin N,
    binomTerm (deltaVal P (r.val + 1)) (c_in r e) (x e).val

lemma splitPMF_nonneg {X s N : ℕ} {τ P : ℝ} (hP : AConst < P) (c_in : BlockCfg X s N τ)
    (r : Fin s) (x : SplitΩ X s N τ c_in r) : 0 ≤ splitPMF X s N τ P c_in r x :=
  Finset.prod_nonneg fun _ _ => binomTerm_nonneg (deltaVal_bounds hP r.val).1.le _ _

lemma sum_splitPMF_eq_one {X s N : ℕ} {τ P : ℝ} (hP : AConst < P) (c_in : BlockCfg X s N τ)
    (r : Fin s) : ∑ x : SplitΩ X s N τ c_in r, splitPMF X s N τ P c_in r x = 1 := by
  unfold splitPMF
  rw [← Fintype.prod_sum (fun e (k : Fin (c_in r e + 1)) =>
    binomTerm (deltaVal P (r.val + 1)) (c_in r e) k.val)]
  exact Finset.prod_eq_one fun e _ => sum_binomTerm_eq_one (deltaVal_bounds hP r.val).1.le (c_in r e)

/-- Conditional probability of meeting a single triggered demand is at most `(1 + δ_r)⁻¹`. -/
lemma sum_splitPMF_bad_le {X s N : ℕ} {τ P : ℝ} (hP : AConst < P) (Q Q₀ : Finset ℕ)
    (vOut : ℕ) (c_in : BlockCfg X s N τ) (r : Fin s)
    (hist : ∀ j : Fin r.val, SplitΩ X s N τ c_in ⟨j.val, by omega⟩)
    (hdem : demAt X s N τ Q Q₀ vOut c_in r hist = true) :
    ∑ x : SplitΩ X s N τ c_in r,
      (if badAt X s N τ Q Q₀ vOut c_in r hist x then splitPMF X s N τ P c_in r x else 0) ≤
    (1 + deltaVal P (r.val + 1))⁻¹ := by
  classical
  have hex : ∃ e : ↥(blockPrimes X τ (r.val + 1)) × Fin N,
      1 ≤ c_in r e ∧ testF Q Q₀ (vStateDec X s N τ vOut c_in r hist e) = false := by
    unfold demAt at hdem; exact (of_decide_eq_true hdem).2
  set e₀ := Classical.choose hex
  have he₀ : 1 ≤ c_in r e₀ := (Classical.choose_spec hex).1
  set δ := deltaVal P (r.val + 1)
  have hδ0 : 0 ≤ δ := (deltaVal_bounds hP r.val).1.le
  let f : ∀ e : ↥(blockPrimes X τ (r.val + 1)) × Fin N, Fin (c_in r e + 1) → ℝ :=
    fun e k => if e = e₀ then (if k.val = c_in r e then binomTerm δ (c_in r e) k.val else 0)
      else binomTerm δ (c_in r e) k.val
  have hrew : ∀ x : SplitΩ X s N τ c_in r,
      (if badAt X s N τ Q Q₀ vOut c_in r hist x = true then splitPMF X s N τ P c_in r x else 0) =
      ∏ e, f e (x e) := by
    intro x
    have hbad_eq : badAt X s N τ Q Q₀ vOut c_in r hist x =
        decide ((x e₀).val = c_in r e₀) := by
      unfold badAt; simp only [hex, ↓reduceDIte]; rfl
    rw [hbad_eq]
    by_cases hx : (x e₀).val = c_in r e₀
    · simp only [hx, decide_true, ↓reduceIte, splitPMF]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e = e₀
      · subst he; simp [f, hx, δ]
      · simp [f, he, δ]
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [f, hx])
  simp_rw [hrew]
  rw [← Fintype.prod_sum f, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
  have hrest : ∏ e ∈ Finset.univ.erase e₀, ∑ k : Fin (c_in r e + 1), f e k = 1 := by
    refine Finset.prod_eq_one fun e he => ?_
    have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
    simp only [f, hne, ↓reduceIte]
    exact sum_binomTerm_eq_one hδ0 (c_in r e)
  have hmain : ∑ k : Fin (c_in r e₀ + 1), f e₀ k = ((1 + δ)⁻¹) ^ (c_in r e₀) := by
    rw [Finset.sum_eq_single (Fin.last (c_in r e₀))]
    · simp [f, binomTerm_self]
    · intro k _ hkne
      have hne : k.val ≠ c_in r e₀ := fun h => hkne (Fin.ext h)
      simp [f, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrest, mul_one, hmain]
  have hinv_le : (1 + δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact pow_le_of_le_one (by positivity) hinv_le (by omega)

/-- The necessary demand condition on a split outcome `ω`. -/
def demandOK (X s N k₀ : ℕ) (τ : ℝ) (Q Q₀ : Finset ℕ) (vOut : ℕ)
    (c_in : BlockCfg X s N τ) (ω : ∀ r : Fin s, SplitΩ X s N τ c_in r) : Prop :=
  open Classical in
  testF Q Q₀ (vOut * evalBlocks X s N τ c_in) = true ∧
  (∀ r : Fin s,
    let hist : ∀ j : Fin r.val, SplitΩ X s N τ c_in ⟨j.val, by omega⟩ := fun j => ω ⟨j.val, by omega⟩
    demAt X s N τ Q Q₀ vOut c_in r hist = true →
      badAt X s N τ Q Q₀ vOut c_in r hist (ω r) = true) ∧
  (∀ k : ℕ, k₀ ≤ k → k ≤ s →
    gammaConst * (k : ℝ) ≤
      ((Finset.univ.filter (fun r : Fin s => r.val < k ∧
        demAt X s N τ Q Q₀ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true)).card : ℝ))

private lemma demandOK_congr {X s N k₀ : ℕ} {τ : ℝ} {Q Q₀ : Finset ℕ} {vOut : ℕ}
    {c₁ c₂ : BlockCfg X s N τ} (hc : c₁ = c₂)
    (ω₁ : ∀ r : Fin s, SplitΩ X s N τ c₁ r) (ω₂ : ∀ r : Fin s, SplitΩ X s N τ c₂ r)
    (hω : ∀ r e, (ω₁ r e).val = (ω₂ r e).val) :
    demandOK X s N k₀ τ Q Q₀ vOut c₁ ω₁ = demandOK X s N k₀ τ Q Q₀ vOut c₂ ω₂ := by
  subst hc; congr 1; funext r e; exact Fin.ext (hω r e)

/-- Explicit polynomial decay factor `((P + k₀) / (P + s + 1))^3` for `s ≥ k₀`, else `1`. -/
noncomputable def decayFactor (P : ℝ) (k₀ s : ℕ) : ℝ :=
  if k₀ ≤ s then ((P + (k₀ : ℝ)) / (P + (s : ℝ) + 1)) ^ 3 else 1

lemma decayFactor_nonneg {P : ℝ} (hP : 0 < P) (k₀ s : ℕ) : 0 ≤ decayFactor P k₀ s := by
  unfold decayFactor; split_ifs <;> positivity

lemma decayFactor_le_one {P : ℝ} (hP : 0 < P) (k₀ s : ℕ) : decayFactor P k₀ s ≤ 1 := by
  unfold decayFactor
  split_ifs with h
  · have hks : (k₀ : ℝ) ≤ s := by exact_mod_cast h
    exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  · exact le_rfl

/-- Conditional supermartingale bound on `demandOK` for fixed `(vOut, c_in)`. -/
theorem cond_demand_bound {X s N k₀ : ℕ} {τ P : ℝ} (hP : AConst < P) (hk0 : 1 ≤ k₀)
    (Q Q₀ : Finset ℕ) (vOut : ℕ) (c_in : BlockCfg X s N τ) :
    (∑ ω : (∀ r : Fin s, SplitΩ X s N τ c_in r),
      if demandOK X s N k₀ τ Q Q₀ vOut c_in ω then ∏ r : Fin s, splitPMF X s N τ P c_in r (ω r) else 0) ≤
    if testF Q Q₀ (vOut * evalBlocks X s N τ c_in) = true then decayFactor P k₀ s else 0 := by
  classical
  have hP0 : 0 < P := lt_trans (by linarith [AConst_ge_one]) hP
  by_cases htest : testF Q Q₀ (vOut * evalBlocks X s N τ c_in) = true
  · simp only [htest, ↓reduceIte]
    by_cases hks : k₀ ≤ s
    · have hsm := fin_supermartingale_le_one s (SplitΩ X s N τ c_in)
        (splitPMF X s N τ P c_in) (splitPMF_nonneg hP c_in) (sum_splitPMF_eq_one hP c_in)
        (fun r => deltaVal P (r.val + 1)) (fun r => (deltaVal_bounds hP r.val).1.le)
        (demAt X s N τ Q Q₀ vOut c_in) (badAt X s N τ Q Q₀ vOut c_in)
        (sum_splitPMF_bad_le hP Q Q₀ vOut c_in)
      set ratio : ℝ := (P + (s : ℝ) + 1) / (P + (k₀ : ℝ))
      have hratio_ge : 1 ≤ ratio := by
        have : (k₀ : ℝ) ≤ s := by exact_mod_cast hks
        exact (one_le_div (by positivity)).mpr (by linarith)
      have hratio_pos : 0 < ratio := by linarith
      set W : ℝ := ratio ^ 3
      have hW_pos : 0 < W := pow_pos hratio_pos 3
      have hdecay_eq : decayFactor P k₀ s = 1 / W := by
        simp only [decayFactor, hks, ↓reduceIte, W, ratio, one_div]
        rw [← inv_pow, inv_div]
      rw [hdecay_eq, le_div_iff₀ hW_pos, Finset.sum_mul]
      refine (Finset.sum_le_sum fun ω _ => ?_).trans hsm
      by_cases hok : demandOK X s N k₀ τ Q Q₀ vOut c_in ω
      · simp only [hok, ↓reduceIte]
        have hpmf_nn : 0 ≤ ∏ r : Fin s, splitPMF X s N τ P c_in r (ω r) :=
          Finset.prod_nonneg fun r _ => splitPMF_nonneg hP c_in r (ω r)
        refine mul_le_mul_of_nonneg_left ?_ hpmf_nn
        have hprod_eq : (∏ r : Fin s,
            if demAt X s N τ Q Q₀ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true then
              (if badAt X s N τ Q Q₀ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) (ω r) = true
               then 1 + deltaVal P (r.val + 1) else 0)
            else 1) =
            ∏ r : Fin s, Real.exp (if demAt X s N τ Q Q₀ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true
              then Real.log (1 + deltaVal P (r.val + 1)) else 0) := by
          refine Finset.prod_congr rfl fun r _ => ?_
          by_cases hd : demAt X s N τ Q Q₀ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true
          · have hb := hok.2.1 r hd
            have hδ0 := (deltaVal_bounds hP r.val).1.le
            simp only [hd, hb, ↓reduceIte]
            exact (Real.exp_log (by linarith)).symm
          · simp [hd]
        rw [hprod_eq, ← Real.exp_sum]
        have hW_eq : W = Real.exp (3 * Real.log ratio) := by
          change ratio ^ 3 = Real.exp (3 * Real.log ratio)
          rw [show (3 : ℝ) * Real.log ratio = Real.log (ratio ^ 3) by rw [Real.log_pow]; norm_num, Real.exp_log hW_pos]
        rw [hW_eq]
        refine Real.exp_le_exp.mpr ?_
        have hharm := sum_harmonic_shifted_dem hP0 gammaConst_pos.le hk0 hks
          (fun r : Fin s => demAt X s N τ Q Q₀ vOut c_in r (fun j => ω ⟨j.val, by omega⟩)) hok.2.2
        have hlog_step : (∑ r : Fin s,
            if demAt X s N τ Q Q₀ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true
            then (AConst / 2) * (P + (r.val : ℝ) + 1)⁻¹ else 0) ≤
            ∑ r : Fin s,
              if demAt X s N τ Q Q₀ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true
              then Real.log (1 + deltaVal P (r.val + 1)) else 0 := by
          refine Finset.sum_le_sum fun r _ => ?_
          by_cases hd : demAt X s N τ Q Q₀ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true
          · simp only [hd, ↓reduceIte]
            have hdb := deltaVal_bounds hP r.val
            have h1 := log_one_add_ge_half hdb.1.le hdb.2.1
            have heq : (AConst / 2) * (P + (r.val : ℝ) + 1)⁻¹ = deltaVal P (r.val + 1) / 2 := by
              unfold deltaVal; push_cast; ring
            linarith
          · simp [hd]
        have hpull : (∑ r : Fin s,
            if demAt X s N τ Q Q₀ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true
            then (AConst / 2) * (P + (r.val : ℝ) + 1)⁻¹ else 0) =
            (AConst / 2) * ∑ r : Fin s,
              if demAt X s N τ Q Q₀ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true
              then (P + (r.val : ℝ) + 1)⁻¹ else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
        have hA2_nn : 0 ≤ AConst / 2 := by linarith [AConst_ge_one]
        have hlogr_nn : 0 ≤ Real.log ratio := Real.log_nonneg hratio_ge
        have hAg := AConst_mul_gamma_ge_six
        nlinarith
      · simp only [hok, ↓reduceIte, zero_mul]
        refine mul_nonneg (Finset.prod_nonneg fun r _ => splitPMF_nonneg hP c_in r (ω r)) ?_
        refine Finset.prod_nonneg fun r _ => ?_
        have hδ0 := (deltaVal_bounds hP r.val).1.le
        split_ifs <;> linarith
    · simp only [decayFactor, hks, ↓reduceIte]
      calc ∑ ω : (∀ r : Fin s, SplitΩ X s N τ c_in r),
            (if demandOK X s N k₀ τ Q Q₀ vOut c_in ω then ∏ r : Fin s, splitPMF X s N τ P c_in r (ω r) else 0)
          ≤ ∑ ω : (∀ r : Fin s, SplitΩ X s N τ c_in r),
            ∏ r : Fin s, splitPMF X s N τ P c_in r (ω r) :=
            Finset.sum_le_sum fun ω _ => by
              split_ifs
              · exact le_rfl
              · exact Finset.prod_nonneg fun r _ => splitPMF_nonneg hP c_in r (ω r)
        _ = ∏ r : Fin s, ∑ x : SplitΩ X s N τ c_in r, splitPMF X s N τ P c_in r x :=
            (Fintype.prod_sum (splitPMF X s N τ P c_in)).symm
        _ = 1 := Finset.prod_eq_one fun r _ => sum_splitPMF_eq_one hP c_in r
  · simp only [htest, Bool.false_eq_true, ↓reduceIte]
    have h0 : ∀ ω, ¬ demandOK X s N k₀ τ Q Q₀ vOut c_in ω := fun ω h =>
      absurd h.1 (by simp [htest])
    simp [h0]

/-! ### 3. Block-splitting equivalence and Equation `(7)` -/

/-- Tail block configurations for `l : Fin K` with `s ≤ l.val`. -/
abbrev BlockTailCfg (X K N s : ℕ) (τ : ℝ) : Type :=
  ∀ l : {l : Fin K // ¬ l.val < s}, JumpCfg (blockPrimes X τ (l.1.val + 1)) N

noncomputable def blockTailPMF (X K N s : ℕ) (τ : ℝ) (δ : Fin K → ℝ)
    (κ : BlockTailCfg X K N s τ) : ℝ≥0∞ :=
  ∏ l : {l : Fin K // ¬ l.val < s}, jumpPMF (blockPrimes X τ (l.1.val + 1)) N (fun _ => δ l.1) (κ l)

noncomputable def joinBlockCfg {X K N s : ℕ} {τ : ℝ} (k₁ : BlockCfg X s N τ)
    (k₂ : BlockTailCfg X K N s τ) : BlockCfg X K N τ :=
  fun l => if h : l.val < s then k₁ ⟨l.val, h⟩ else k₂ ⟨l, h⟩

noncomputable def splitBlockCfgEquiv (X K N s : ℕ) (τ : ℝ) (hs : s ≤ K) :
    BlockCfg X K N τ ≃ BlockCfg X s N τ × BlockTailCfg X K N s τ :=
  { toFun := fun k => (fun r => k ⟨r.val, by omega⟩, fun l => k l.1)
    invFun := fun p => joinBlockCfg p.1 p.2
    left_inv := fun k => by
      funext l; dsimp [joinBlockCfg]; split_ifs <;> rfl
    right_inv := fun ⟨k₁, k₂⟩ => by
      ext r e
      · dsimp [joinBlockCfg]; simp [r.isLt]
      · dsimp [joinBlockCfg]; simp [r.2] }

lemma prod_fin_split {M : Type*} [CommMonoid M] {K s : ℕ} (hs : s ≤ K) (f : Fin K → M) :
    (∏ l : Fin K, f l) =
      (∏ r : Fin s, f ⟨r.val, by omega⟩) * ∏ l : {l : Fin K // ¬ l.val < s}, f l.1 := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l : Fin K => l.val < s)]
  congr 1
  · refine Finset.prod_bij (fun l hl => ⟨l.val, (Finset.mem_filter.mp hl).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => Fin.ext (congrArg (Fin.val (n := s)) h))
      (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩)
      (fun _ _ => rfl)
  · exact Finset.prod_subtype (Finset.univ.filter (fun l : Fin K => ¬ l.val < s))
      (p := fun l : Fin K => ¬ l.val < s) (fun l => by simp) f

lemma blockPMF_join {X K N s : ℕ} {τ : ℝ} (hs : s ≤ K) (δ : Fin K → ℝ)
    (k₁ : BlockCfg X s N τ) (k₂ : BlockTailCfg X K N s τ) :
    blockPMF X K N τ δ (joinBlockCfg k₁ k₂) =
      blockPMF X s N τ (fun r => δ ⟨r.val, by omega⟩) k₁ * blockTailPMF X K N s τ δ k₂ := by
  unfold blockPMF blockTailPMF
  rw [prod_fin_split hs]
  congr 1
  · refine Finset.prod_congr rfl fun r _ => ?_
    simp [joinBlockCfg, r.isLt]
  · refine Finset.prod_congr rfl fun l _ => ?_
    simp [joinBlockCfg, l.2]

lemma evalBlocks_join {X K N s : ℕ} {τ : ℝ} (hs : s ≤ K)
    (k₁ : BlockCfg X s N τ) (k₂ : BlockTailCfg X K N s τ) :
    evalBlocks X K N τ (joinBlockCfg k₁ k₂) =
      evalBlocks X s N τ k₁ *
        ∏ l : {l : Fin K // ¬ l.val < s}, evalJump (blockPrimes X τ (l.1.val + 1)) N (k₂ l) := by
  unfold evalBlocks
  rw [prod_fin_split hs]
  congr 1
  · refine Finset.prod_congr rfl fun r _ => ?_; simp [joinBlockCfg, r.isLt]
  · refine Finset.prod_congr rfl fun l _ => ?_; simp [joinBlockCfg, l.2]

lemma tsum_split_blocks {X K N s : ℕ} {τ : ℝ} (hs : s ≤ K) (g : BlockCfg X K N τ → ℝ≥0∞) :
    (∑' k : BlockCfg X K N τ, g k) =
      ∑' k₁ : BlockCfg X s N τ, ∑' k₂ : BlockTailCfg X K N s τ, g (joinBlockCfg k₁ k₂) := by
  rw [← (splitBlockCfgEquiv X K N s τ hs).symm.tsum_eq, tsum_prod']
  rfl

lemma blockTailPMF_conv (X K N s : ℕ) (τ : ℝ) {δ₁ δ₂ : Fin K → ℝ}
    (hδ₁ : ∀ l, 0 ≤ δ₁ l) (hδ₂ : ∀ l, 0 ≤ δ₂ l)
    (g : BlockTailCfg X K N s τ → ℝ≥0∞) :
    (∑' k₂ : BlockTailCfg X K N s τ, ∑' d₂ : BlockTailCfg X K N s τ,
      blockTailPMF X K N s τ δ₁ k₂ * blockTailPMF X K N s τ δ₂ d₂ *
        g (fun l e => k₂ l e + d₂ l e)) =
      ∑' c₂ : BlockTailCfg X K N s τ, blockTailPMF X K N s τ (fun l => δ₁ l + δ₂ l) c₂ * g c₂ := by
  let idx := Σ l : {l : Fin K // ¬ l.val < s}, ↥(blockPrimes X τ (l.1.val + 1)) × Fin N
  let eqv : BlockTailCfg X K N s τ ≃ (idx → ℕ) :=
    { toFun := fun f x => f x.1 x.2
      invFun := fun f l e => f ⟨l, e⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  conv_lhs => rw [← eqv.symm.tsum_eq]
  conv_lhs => arg 1; ext k; rw [← eqv.symm.tsum_eq]
  rw [tsum_conv_pi]
  conv_rhs => rw [← eqv.symm.tsum_eq]
  refine tsum_congr fun c₂' => ?_
  generalize hc₂ : eqv.symm c₂' = c₂
  have hc₂' : c₂' = eqv c₂ := by rw [← hc₂]; rfl
  subst hc₂'
  dsimp only [eqv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  have hg_eq : ∀ ω : (∀ x : idx, Fin (c₂ x.1 x.2 + 1)),
      g (fun l e => (ω ⟨l, e⟩).val + (c₂ l e - (ω ⟨l, e⟩).val)) = g c₂ := fun ω => by
    congr 1; funext l e; exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp (ω ⟨l, e⟩).isLt)
  simp_rw [hg_eq, ← Finset.sum_mul]
  congr 1
  unfold blockTailPMF jumpPMF
  have hprod_mul : ∀ ω : (∀ x : idx, Fin (c₂ x.1 x.2 + 1)),
      (∏ l : {l : Fin K // ¬ l.val < s}, ∏ e : ↥(blockPrimes X τ (l.1.val + 1)) × Fin N,
        ENNReal.ofReal (poisPMF (δ₁ l.1 * jumpRate e.1.val e.2) (ω ⟨l, e⟩).val)) *
      (∏ l : {l : Fin K // ¬ l.val < s}, ∏ e : ↥(blockPrimes X τ (l.1.val + 1)) × Fin N,
        ENNReal.ofReal (poisPMF (δ₂ l.1 * jumpRate e.1.val e.2) (c₂ l e - (ω ⟨l, e⟩).val))) =
      ∏ x : idx,
        (ENNReal.ofReal (poisPMF (δ₁ x.1.1 * jumpRate x.2.1.val x.2.2) (ω x).val) *
         ENNReal.ofReal (poisPMF (δ₂ x.1.1 * jumpRate x.2.1.val x.2.2) (c₂ x.1 x.2 - (ω x).val))) := by
    intro ω
    rw [← Finset.prod_mul_distrib]
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sigma (fun x : idx => ENNReal.ofReal (poisPMF (δ₁ x.1.1 * jumpRate x.2.1.val x.2.2) (ω x).val) * ENNReal.ofReal (poisPMF (δ₂ x.1.1 * jumpRate x.2.1.val x.2.2) (c₂ x.1 x.2 - (ω x).val)))).symm
  simp_rw [hprod_mul]
  rw [← Fintype.prod_sum (fun (x : idx) (a : Fin (c₂ x.1 x.2 + 1)) =>
    ENNReal.ofReal (poisPMF (δ₁ x.1.1 * jumpRate x.2.1.val x.2.2) a.val) *
      ENNReal.ofReal (poisPMF (δ₂ x.1.1 * jumpRate x.2.1.val x.2.2) (c₂ x.1 x.2 - a.val))),
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun l _ => Finset.prod_congr rfl fun e _ => ?_
  set r := jumpRate e.1.val e.2
  have h1 : ∀ a : Fin (c₂ l e + 1),
      ENNReal.ofReal (poisPMF (δ₁ l.1 * r) a.val) * ENNReal.ofReal (poisPMF (δ₂ l.1 * r) (c₂ l e - a.val)) =
      ENNReal.ofReal (poisPMF (δ₁ l.1 * r) a.val * poisPMF (δ₂ l.1 * r) (c₂ l e - a.val)) := fun a =>
    (ENNReal.ofReal_mul (poisPMF_nonneg (mul_nonneg (hδ₁ l.1) (jumpRate_nonneg _ _)) _)).symm
  change ∑ a : Fin (c₂ l e + 1), _ = _
  simp_rw [h1]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg
      (poisPMF_nonneg (mul_nonneg (hδ₁ l.1) (jumpRate_nonneg _ _)) _)
      (poisPMF_nonneg (mul_nonneg (hδ₂ l.1) (jumpRate_nonneg _ _)) _)),
    Fin.sum_univ_eq_sum_range (fun k => poisPMF (δ₁ l.1 * r) k * poisPMF (δ₂ l.1 * r) (c₂ l e - k)),
    sum_poisPMF_conv, ← add_mul]

/-- Outside factor `vOut` formed from `u₀` and tail blocks `s ≤ l.val` selected by `useK, useD`. -/
noncomputable def vOutTail (X K N s : ℕ) (τ : ℝ) (useK useD : Fin K → Bool)
    (u₀ : ℕ) (k₂ d₂ : BlockTailCfg X K N s τ) : ℕ :=
  u₀ * ∏ l : {l : Fin K // ¬ l.val < s},
    (if useK l.1 then evalJump (blockPrimes X τ (l.1.val + 1)) N (k₂ l) else 1) *
    (if useD l.1 then evalJump (blockPrimes X τ (l.1.val + 1)) N (d₂ l) else 1)

noncomputable def vOutOf (X K N s : ℕ) (τ : ℝ) (useK useD : Fin K → Bool)
    (u₀ : ℕ) (k d : BlockCfg X K N τ) : ℕ :=
  u₀ * ∏ l : Fin K,
    if s ≤ l.val then
      (if useK l then evalJump (blockPrimes X τ (l.val + 1)) N (k l) else 1) *
      (if useD l then evalJump (blockPrimes X τ (l.val + 1)) N (d l) else 1)
    else 1

lemma vOutOf_join {X K N s : ℕ} {τ : ℝ} (hs : s ≤ K) (useK useD : Fin K → Bool)
    (u₀ : ℕ) (k₁ d₁ : BlockCfg X s N τ) (k₂ d₂ : BlockTailCfg X K N s τ) :
    vOutOf X K N s τ useK useD u₀ (joinBlockCfg k₁ k₂) (joinBlockCfg d₁ d₂) =
      vOutTail X K N s τ useK useD u₀ k₂ d₂ := by
  unfold vOutOf vOutTail
  rw [prod_fin_split hs]
  have hpref : ∏ r : Fin s,
      (if s ≤ r.val then
        (if useK ⟨r.val, by omega⟩ then evalJump (blockPrimes X τ (r.val + 1)) N (joinBlockCfg k₁ k₂ ⟨r.val, by omega⟩) else 1) *
        (if useD ⟨r.val, by omega⟩ then evalJump (blockPrimes X τ (r.val + 1)) N (joinBlockCfg d₁ d₂ ⟨r.val, by omega⟩) else 1)
      else 1) = 1 := Finset.prod_eq_one fun r _ => by simp [show ¬ s ≤ r.val by omega]
  rw [hpref, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  have hge : s ≤ l.1.val := by have := l.2; omega
  simp [hge, joinBlockCfg, l.2]

/-- Multiplying by a `blockPrimes`-smooth positive number preserves `testF Q Q₀ = true`. -/
lemma testF_mul_blocks_gt_Y {Y : ℕ} {Q Q₀ : Finset ℕ}
    (hQ₀_le : ∀ r ∈ Q₀, r ≤ Y) (hQ₀_pos : ∀ r ∈ Q₀, 1 ≤ r)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hb_gt : ∀ p ∈ b.primeFactors, Y < p)
    (hfa : testF Q Q₀ a = true) :
    testF Q Q₀ (a * b) = true := by
  refine testF_mono_above_pos hQ₀_le hQ₀_pos ha (Nat.mul_pos ha hb) ?_ ?_ hfa
  · intro p _
    rw [Nat.factorization_mul (by omega) (by omega), add_apply]; omega
  · intro p hp hpY
    rw [Nat.factorization_mul (by omega) (by omega), add_apply]
    have hbp : b.factorization p = 0 := by
      by_contra hne
      have hmem : p ∈ b.primeFactors := by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
      linarith [hb_gt p hmem]
    omega

/-- Any `evalJump` on block `i` (`1 ≤ i ≤ K`) has all prime factors strictly above `Y`. -/
lemma primeFactors_evalJump_gt_Y {X Y i N : ℕ} {τ : ℝ} (hY : 2 ≤ Y)
    (hi1 : 1 ≤ i) (hiK : i ≤ KBlocks X Y τ) (κ : JumpCfg (blockPrimes X τ i) N) :
    ∀ p ∈ (evalJump (blockPrimes X τ i) N κ).primeFactors, Y < p := by
  intro p hp
  have hsm := evalJump_isSmooth (fun _ hq => blockPrimes_prime hq) N κ
  exact blockPrimes_gt_Y hY hi1 hiK (hsm.2 p hp)

/-- Unified `demandOK` lift for a full pair `(k, d) : BlockCfg X K N τ`. -/
def demandOKPair {X K N : ℕ} {τ : ℝ} (s : ℕ) (hs : s ≤ K) (k₀ : ℕ) (Q Q₀ : Finset ℕ)
    (useK useD : Fin K → Bool) (u₀ : ℕ) (k d : BlockCfg X K N τ) : Prop :=
  demandOK X s N k₀ τ Q Q₀ (vOutOf X K N s τ useK useD u₀ k d)
    (fun r e => k ⟨r.val, by omega⟩ e + d ⟨r.val, by omega⟩ e)
    (fun r e => ⟨k ⟨r.val, by omega⟩ e, by dsimp; omega⟩)

/-- Equation `(7)` unified over `(useK, useD)` tail masks. -/
theorem eq7_of_vout {X Y K N s k₀ : ℕ} {Q Q₀ : Finset ℕ} {τ : ℝ}
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hXN : X + 1 ≤ N) (hK : K = KBlocks X Y τ)
    (hQ₀_le : ∀ r ∈ Q₀, r ≤ Y) (hQ₀_pos : ∀ r ∈ Q₀, 1 ≤ r)
    (hτ_eq : tauENN X Q Q₀ = ENNReal.ofReal τ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hs : s ≤ K) (hk0 : 1 ≤ k₀)
    (useK useD : Fin K → Bool) :
    (∑' u₀ : ℕ, ∑' k : BlockCfg X K N τ, ∑' d : BlockCfg X K N τ,
      geoWeight (restPrimes X K τ) u₀ *
        blockPMF X K N τ (fun _ => 1) k *
        blockPMF X K N τ (fun l => deltaVal (PConst τ) (l.val + 1)) d *
        if demandOKPair s hs k₀ Q Q₀ useK useD u₀ k d then 1 else 0) ≤
      ENNReal.ofReal (decayFactor (PConst τ) k₀ s) * ENNReal.ofReal (c6Sec5 * τ) := by
  classical
  set P := PConst τ
  set δ : Fin K → ℝ := fun l => deltaVal P (l.val + 1)
  have hP_gtA := PConst_gt_AConst hτ0 hτ1
  have hP0 : 0 < P := lt_trans (by linarith [AConst_ge_one]) hP_gtA
  have hδ0 : ∀ l, 0 ≤ δ l := fun l => (deltaVal_bounds hP_gtA l.val).1.le
  refine le_trans ?_ (mul_le_mul_right ((hK ▸ eq6_bound hX hY hXN hτ_eq hτ0 hτ1)) _)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum (fun u₀ => ?_) 
  by_cases hu₀ : IsSmooth (restPrimes X K τ) u₀
  · have hu₀_pos : 1 ≤ u₀ := hu₀.1
    rw [tsum_split_blocks hs]
    have hsplit_d : ∀ k₁ k₂,
        (∑' d : BlockCfg X K N τ,
          geoWeight (restPrimes X K τ) u₀ * blockPMF X K N τ (fun _ => 1) (joinBlockCfg k₁ k₂) *
            blockPMF X K N τ δ d *
            if demandOKPair s hs k₀ Q Q₀ useK useD u₀ (joinBlockCfg k₁ k₂) d then 1 else 0) =
        ∑' d₁ : BlockCfg X s N τ, ∑' d₂ : BlockTailCfg X K N s τ,
          (geoWeight (restPrimes X K τ) u₀ *
            blockTailPMF X K N s τ (fun _ => 1) k₂ * blockTailPMF X K N s τ δ d₂) *
          (blockPMF X s N τ (fun _ => 1) k₁ * blockPMF X s N τ (fun r => δ ⟨r.val, by omega⟩) d₁ *
            if demandOK X s N k₀ τ Q Q₀ (vOutTail X K N s τ useK useD u₀ k₂ d₂)
                (fun r e => k₁ r e + d₁ r e) (fun r e => ⟨k₁ r e, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩) then 1 else 0) := by
      intro k₁ k₂
      rw [tsum_split_blocks hs]
      refine tsum_congr fun d₁ => tsum_congr fun d₂ => ?_
      rw [blockPMF_join hs, blockPMF_join hs]
      have hdok : demandOKPair s hs k₀ Q Q₀ useK useD u₀ (joinBlockCfg k₁ k₂) (joinBlockCfg d₁ d₂) ↔
          demandOK X s N k₀ τ Q Q₀ (vOutTail X K N s τ useK useD u₀ k₂ d₂)
            (fun r e => k₁ r e + d₁ r e) (fun r e => ⟨k₁ r e, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩) := by
        unfold demandOKPair
        rw [vOutOf_join hs]
        have h1 : ∀ r : Fin s, joinBlockCfg k₁ k₂ ⟨r.val, by omega⟩ = k₁ r := fun r => by
          simp [joinBlockCfg, r.isLt]
        have h2 : ∀ r : Fin s, joinBlockCfg d₁ d₂ ⟨r.val, by omega⟩ = d₁ r := fun r => by
          simp [joinBlockCfg, r.isLt]
        have hf : (fun r : Fin s => fun e => joinBlockCfg k₁ k₂ ⟨r.val, by omega⟩ e + joinBlockCfg d₁ d₂ ⟨r.val, by omega⟩ e) = (fun r e => k₁ r e + d₁ r e) := by funext r e; simp [joinBlockCfg, r.isLt]
        simp only [demandOK, vState, vStateDec, demAt, badAt, joinBlockCfg, Fin.is_lt, ↓reduceDIte]
      simp only [hdok]
      ring
    simp_rw [hsplit_d]
    rw [tsum_comm]
    have hswap : ∀ k₂ : BlockTailCfg X K N s τ,
        (∑' k₁ : BlockCfg X s N τ, ∑' d₁ : BlockCfg X s N τ, ∑' d₂ : BlockTailCfg X K N s τ,
          (geoWeight (restPrimes X K τ) u₀ *
            blockTailPMF X K N s τ (fun _ => 1) k₂ * blockTailPMF X K N s τ δ d₂) *
          (blockPMF X s N τ (fun _ => 1) k₁ * blockPMF X s N τ (fun r => δ ⟨r.val, by omega⟩) d₁ *
            if demandOK X s N k₀ τ Q Q₀ (vOutTail X K N s τ useK useD u₀ k₂ d₂)
                (fun r e => k₁ r e + d₁ r e) (fun r e => ⟨k₁ r e, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩) then 1 else 0)) ≤
        ∑' d₂ : BlockTailCfg X K N s τ,
          (geoWeight (restPrimes X K τ) u₀ *
            blockTailPMF X K N s τ (fun _ => 1) k₂ * blockTailPMF X K N s τ δ d₂) *
          ∑' c₁ : BlockCfg X s N τ,
            ENNReal.ofReal (decayFactor P k₀ s) *
              blockPMF X s N τ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
              if testF Q Q₀ (u₀ * evalBlocks X K N τ
                  (joinBlockCfg c₁ (fun l e => k₂ l e + d₂ l e))) = true then 1 else 0 := by
      intro k₂
      have hswap3 : ∀ F : BlockCfg X s N τ → BlockCfg X s N τ → BlockTailCfg X K N s τ → ℝ≥0∞,
          (∑' a, ∑' b, ∑' c, F a b c) = ∑' c, ∑' a, ∑' b, F a b c :=
        fun F => (tsum_congr fun a => tsum_comm).trans tsum_comm
      rw [hswap3]
      refine tsum_le_tsum (fun d₂ => ?_) 
      simp_rw [ENNReal.tsum_mul_left]
      refine mul_le_mul_right ?_ _
      set vOut := vOutTail X K N s τ useK useD u₀ k₂ d₂
      have hvOut_pos : 1 ≤ vOut := by
        unfold vOut vOutTail
        refine Nat.mul_pos hu₀_pos (Finset.prod_pos fun l _ => Nat.mul_pos ?_ ?_) <;>
          (split_ifs <;> first | exact Nat.one_pos | exact evalJump_pos (fun _ hp => blockPrimes_prime hp) N _)
      rw [tsum_conv_blocks (g := fun k₁ d₁ : BlockCfg X s N τ =>
        blockPMF X s N τ (fun _ => 1) k₁ * blockPMF X s N τ (fun r => δ ⟨r.val, by omega⟩) d₁ *
          if demandOK X s N k₀ τ Q Q₀ vOut (fun r e => k₁ r e + d₁ r e)
              (fun r e => ⟨k₁ r e, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩) then 1 else 0)]
      refine tsum_le_tsum (fun c₁ => ?_) 
      have hterm : ∀ ω : (∀ r : Fin s, SplitΩ X s N τ c₁ r),
          blockPMF X s N τ (fun _ => 1) (fun r e => (ω r e).val) *
            blockPMF X s N τ (fun r => δ ⟨r.val, by omega⟩) (fun r e => c₁ r e - (ω r e).val) *
            (if demandOK X s N k₀ τ Q Q₀ vOut
                (fun r e => (ω r e).val + (c₁ r e - (ω r e).val))
                (fun r e => ⟨(ω r e).val, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩) then (1 : ℝ≥0∞) else 0) =
          blockPMF X s N τ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
            ENNReal.ofReal (if demandOK X s N k₀ τ Q Q₀ vOut c₁ ω
              then ∏ r : Fin s, splitPMF X s N τ P c₁ r (ω r) else 0) := by
        intro ω
        have hc_eq : (fun r e => (ω r e).val + (c₁ r e - (ω r e).val)) = c₁ :=
          funext fun r => funext fun e => Nat.add_sub_of_le (Nat.lt_succ_iff.mp (ω r e).isLt)
        have hdok_eq : demandOK X s N k₀ τ Q Q₀ vOut
            (fun r e => (ω r e).val + (c₁ r e - (ω r e).val))
            (fun r e => ⟨(ω r e).val, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩) =
            demandOK X s N k₀ τ Q Q₀ vOut c₁ ω :=
          demandOK_congr hc_eq _ _ (fun _ _ => rfl)
        rw [hdok_eq]
        have hpmf_split :
            blockPMF X s N τ (fun _ => 1) (fun r e => (ω r e).val) *
              blockPMF X s N τ (fun r => δ ⟨r.val, by omega⟩) (fun r e => c₁ r e - (ω r e).val) =
            blockPMF X s N τ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
              ENNReal.ofReal (∏ r : Fin s, splitPMF X s N τ P c₁ r (ω r)) := by
          unfold blockPMF jumpPMF splitPMF
          rw [ENNReal.ofReal_prod_of_nonneg (fun r _ => Finset.prod_nonneg fun e _ =>
            binomTerm_nonneg (hδ0 ⟨r.val, by omega⟩) _ _),
            ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [ENNReal.ofReal_prod_of_nonneg (fun e _ =>
            binomTerm_nonneg (hδ0 ⟨r.val, by omega⟩) _ _),
            ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun e _ => ?_
          simp only [one_mul]
          have hle : (ω r e).val ≤ c₁ r e := Nat.lt_succ_iff.mp (ω r e).isLt
          have hsp := poisPMF_split (jumpRate e.1.val e.2) (deltaVal P (r.val + 1))
            (deltaVal_bounds hP_gtA r.val).1.le (c₁ r e) (ω r e).val hle
          rw [← ENNReal.ofReal_mul (poisPMF_nonneg (jumpRate_nonneg _ _) _),
            ← ENNReal.ofReal_mul (poisPMF_nonneg (mul_nonneg (by linarith [(deltaVal_bounds hP_gtA r.val).1.le])
              (jumpRate_nonneg _ _)) _)]
          congr 1
        rw [hpmf_split]
        by_cases hok : demandOK X s N k₀ τ Q Q₀ vOut c₁ ω <;> simp [hok]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← ENNReal.ofReal_sum_of_nonneg (f := fun ω : (∀ r : Fin s, SplitΩ X s N τ c₁ r) =>
          if demandOK X s N k₀ τ Q Q₀ vOut c₁ ω then ∏ r : Fin s, splitPMF X s N τ P c₁ r (ω r) else 0)
        (fun ω _ => by
          split_ifs
          · exact Finset.prod_nonneg fun r _ => splitPMF_nonneg hP_gtA c₁ r (ω r)
          · exact le_rfl)]
      have hcb := cond_demand_bound hP_gtA hk0 Q Q₀ vOut c₁
      calc blockPMF X s N τ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ * ENNReal.ofReal _
          ≤ blockPMF X s N τ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
            ENNReal.ofReal (if testF Q Q₀ (vOut * evalBlocks X s N τ c₁) = true
              then decayFactor P k₀ s else 0) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal hcb) _
        _ ≤ ENNReal.ofReal (decayFactor P k₀ s) *
            blockPMF X s N τ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
            if testF Q Q₀ (u₀ * evalBlocks X K N τ (joinBlockCfg c₁ (fun l e => k₂ l e + d₂ l e))) = true
            then 1 else 0 := by
            by_cases htf : testF Q Q₀ (vOut * evalBlocks X s N τ c₁) = true
            · have htf_big : testF Q Q₀ (u₀ * evalBlocks X K N τ
                  (joinBlockCfg c₁ (fun l e => k₂ l e + d₂ l e))) = true := by
                let extra : ℕ := ∏ l : {l : Fin K // ¬ l.val < s},
                  (if useK l.1 then 1 else evalJump (blockPrimes X τ (l.1.val + 1)) N (k₂ l)) *
                  (if useD l.1 then 1 else evalJump (blockPrimes X τ (l.1.val + 1)) N (d₂ l))
                have heq : u₀ * evalBlocks X K N τ (joinBlockCfg c₁ (fun l e => k₂ l e + d₂ l e)) =
                    (vOut * evalBlocks X s N τ c₁) * extra := by
                  rw [evalBlocks_join hs]
                  unfold vOut vOutTail extra
                  have hprod_eq : (∏ l : {l : Fin K // ¬ l.val < s},
                      evalJump (blockPrimes X τ (l.1.val + 1)) N (fun e => k₂ l e + d₂ l e)) =
                      (∏ l : {l : Fin K // ¬ l.val < s},
                        (if useK l.1 then evalJump (blockPrimes X τ (l.1.val + 1)) N (k₂ l) else 1) *
                        (if useD l.1 then evalJump (blockPrimes X τ (l.1.val + 1)) N (d₂ l) else 1)) *
                      (∏ l : {l : Fin K // ¬ l.val < s},
                        (if useK l.1 then 1 else evalJump (blockPrimes X τ (l.1.val + 1)) N (k₂ l)) *
                        (if useD l.1 then 1 else evalJump (blockPrimes X τ (l.1.val + 1)) N (d₂ l))) := by
                    rw [← Finset.prod_mul_distrib]
                    refine Finset.prod_congr rfl fun l _ => ?_
                    rw [evalJump_add]
                    cases useK l.1 <;> cases useD l.1 <;> simp
                    ring
                  rw [hprod_eq]; ring
                rw [heq]
                refine testF_mul_blocks_gt_Y hQ₀_le hQ₀_pos
                  (Nat.mul_pos hvOut_pos (evalBlocks_pos c₁))
                  (Finset.prod_pos fun l _ => Nat.mul_pos
                    (by split_ifs <;> first | exact Nat.one_pos | exact evalJump_pos (fun _ hp => blockPrimes_prime hp) N _)
                    (by split_ifs <;> first | exact Nat.one_pos | exact evalJump_pos (fun _ hp => blockPrimes_prime hp) N _))
                  (fun p hp => ?_) htf
                have hsm : IsSmooth (allBlockPrimes X K τ) extra := by
                  unfold extra
                  refine Finset.prod_induction _ (IsSmooth (allBlockPrimes X K τ))
                    (fun _ _ ha hb => by simpa [Finset.union_self] using isSmooth_mul ha hb)
                    (isSmooth_one _) fun l _ => ?_
                  have hsub : blockPrimes X τ (l.1.val + 1) ⊆ allBlockPrimes X K τ :=
                    Finset.subset_biUnion_of_mem (u := fun i : Fin K => blockPrimes X τ (i.val + 1)) (Finset.mem_univ l.1)
                  have ha : IsSmooth (allBlockPrimes X K τ) (if useK l.1 then 1 else evalJump (blockPrimes X τ (l.1.val + 1)) N (k₂ l)) := by
                    cases useK l.1
                    · exact isSmooth_mono hsub (evalJump_isSmooth (fun _ hq => blockPrimes_prime hq) N _)
                    · exact isSmooth_one _
                  have hb : IsSmooth (allBlockPrimes X K τ) (if useD l.1 then 1 else evalJump (blockPrimes X τ (l.1.val + 1)) N (d₂ l)) := by
                    cases useD l.1
                    · exact isSmooth_mono hsub (evalJump_isSmooth (fun _ hq => blockPrimes_prime hq) N _)
                    · exact isSmooth_one _
                  simpa [Finset.union_self] using isSmooth_mul ha hb
                rcases Finset.mem_biUnion.mp (hsm.2 p hp) with ⟨l, _, hpl⟩
                exact blockPrimes_gt_Y hY (by omega) (hK ▸ l.isLt) hpl
              simp only [htf, htf_big, ↓reduceIte, mul_one]; ring_nf; exact le_rfl
            · simp [htf]
    refine (tsum_le_tsum hswap ).trans ?_
    have hrecomb : (∑' k₂ : BlockTailCfg X K N s τ, ∑' d₂ : BlockTailCfg X K N s τ,
        (geoWeight (restPrimes X K τ) u₀ *
          blockTailPMF X K N s τ (fun _ => 1) k₂ * blockTailPMF X K N s τ δ d₂) *
        (∑' c₁ : BlockCfg X s N τ,
          ENNReal.ofReal (decayFactor P k₀ s) *
            blockPMF X s N τ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
            if testF Q Q₀ (u₀ * evalBlocks X K N τ
                (joinBlockCfg c₁ (fun l e => k₂ l e + d₂ l e))) = true then 1 else 0)) =
      ENNReal.ofReal (decayFactor P k₀ s) *
        ∑' c : BlockCfg X K N τ,
          geoWeight (restPrimes X K τ) u₀ * blockPMF X K N τ (fun l => 1 + δ l) c *
            if testF Q Q₀ (u₀ * evalBlocks X K N τ c) = true then 1 else 0 := by
      have hfactor : ∀ k₂ d₂,
          (geoWeight (restPrimes X K τ) u₀ *
            blockTailPMF X K N s τ (fun _ => 1) k₂ * blockTailPMF X K N s τ δ d₂) *
          (∑' c₁ : BlockCfg X s N τ,
            ENNReal.ofReal (decayFactor P k₀ s) *
              blockPMF X s N τ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
              if testF Q Q₀ (u₀ * evalBlocks X K N τ
                  (joinBlockCfg c₁ (fun l e => k₂ l e + d₂ l e))) = true then 1 else 0) =
          blockTailPMF X K N s τ (fun _ => 1) k₂ * blockTailPMF X K N s τ δ d₂ *
            (ENNReal.ofReal (decayFactor P k₀ s) * geoWeight (restPrimes X K τ) u₀ *
              ∑' c₁ : BlockCfg X s N τ,
                blockPMF X s N τ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
                  if testF Q Q₀ (u₀ * evalBlocks X K N τ
                      (joinBlockCfg c₁ (fun l e => k₂ l e + d₂ l e))) = true then 1 else 0) := by
        intro k₂ d₂
        have hpull : (∑' c₁ : BlockCfg X s N τ,
            ENNReal.ofReal (decayFactor P k₀ s) *
              blockPMF X s N τ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
              if testF Q Q₀ (u₀ * evalBlocks X K N τ
                  (joinBlockCfg c₁ (fun l e => k₂ l e + d₂ l e))) = true then 1 else 0) =
            ENNReal.ofReal (decayFactor P k₀ s) *
              ∑' c₁ : BlockCfg X s N τ,
                blockPMF X s N τ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
                  if testF Q Q₀ (u₀ * evalBlocks X K N τ
                      (joinBlockCfg c₁ (fun l e => k₂ l e + d₂ l e))) = true then 1 else 0 := by
          rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun _ => by ring
        rw [hpull]; ring
      simp_rw [hfactor]
      rw [blockTailPMF_conv X K N s τ (fun _ => zero_le_one) hδ0 (fun c₂ =>
        ENNReal.ofReal (decayFactor P k₀ s) * geoWeight (restPrimes X K τ) u₀ *
          ∑' c₁ : BlockCfg X s N τ,
            blockPMF X s N τ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
              if testF Q Q₀ (u₀ * evalBlocks X K N τ (joinBlockCfg c₁ c₂)) = true then 1 else 0)]
      rw [tsum_split_blocks hs, tsum_comm]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun c₂ => ?_
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun c₁ => ?_
      rw [blockPMF_join hs]; ring
    exact le_of_eq hrecomb
  · simp [geoWeight, hu₀]

/-! ### 4. Lifting `geoWeight` and `nuX` into `demandOKPair` -/

noncomputable def usePrimes (X K : ℕ) (τ : ℝ) (useK : Fin K → Bool) : Finset ℕ :=
  restPrimes X K τ ∪ (Finset.univ.filter (fun l : Fin K => useK l = true)).biUnion
    (fun l => blockPrimes X τ (l.val + 1))

lemma allBlockPrimes_subset_primesLE {X K : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    allBlockPrimes X K τ ⊆ Nat.primesLE X :=
  Finset.biUnion_subset.mpr fun _ _ => blockPrimes_subset_primesLE hX hτ0 hτ1 _

lemma blockPrimes_pairwise_disjoint {X K : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ) :
    Pairwise (fun i j : Fin K => Disjoint (blockPrimes X τ (i.val + 1)) (blockPrimes X τ (j.val + 1))) := by
  intro i j hij
  exact blockPrimes_disjoint hX hτ0 (by omega) (by omega) (fun h => hij (Fin.ext (by omega)))

lemma usePrimes_all_true {X K : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    usePrimes X K τ (fun _ => true) = Nat.primesLE X := by
  unfold usePrimes restPrimes allBlockPrimes
  simp only [Finset.filter_true]
  exact Finset.sdiff_union_of_subset (allBlockPrimes_subset_primesLE hX hτ0 hτ1)

lemma usePrimes_ne_eq_erasePrimes {X K s : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hs : s < K) :
    usePrimes X K τ (fun l => decide (l.val ≠ s)) = erasePrimes X τ (s + 1) := by
  ext p
  simp only [usePrimes, restPrimes, allBlockPrimes, erasePrimes, highPrimes, lowPrimes,
    Nat.add_sub_cancel, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ,
    Finset.mem_filter, true_and, decide_eq_true_eq]
  constructor
  · rintro (⟨hpX, hnot⟩ | ⟨l, hlne, hpl⟩)
    · by_cases hps : p ∈ Nat.primesLE ⌊yScale X τ s⌋₊
      · right
        by_contra hps1
        exact hnot ⟨⟨s, hs⟩, Finset.mem_sdiff.mpr ⟨hps, hps1⟩⟩
      · left; exact ⟨hpX, hps⟩
    · have hpX := blockPrimes_subset_primesLE hX hτ0 hτ1 _ hpl
      have hdisj := blockPrimes_disjoint hX hτ0 (by omega) (by omega)
        (show l.val + 1 ≠ s + 1 by omega)
      have hnot_s : p ∉ blockPrimes X τ (s + 1) := Finset.disjoint_left.mp hdisj hpl
      by_cases hps : p ∈ Nat.primesLE ⌊yScale X τ s⌋₊
      · right; by_contra hps1; exact hnot_s (Finset.mem_sdiff.mpr ⟨hps, hps1⟩)
      · left; exact ⟨hpX, hps⟩
  · rintro (⟨hpX, hnot⟩ | hps1)
    · have hnot_s : p ∉ blockPrimes X τ (s + 1) := fun h => hnot (Finset.mem_sdiff.mp h).1
      by_cases hall : ∃ l : Fin K, p ∈ blockPrimes X τ (l.val + 1)
      · rcases hall with ⟨l, hpl⟩
        right; exact ⟨l, fun heq => hnot_s (heq ▸ hpl), hpl⟩
      · left; exact ⟨hpX, hall⟩
    · have hpX : p ∈ Nat.primesLE X := by
        have h1 := Nat.mem_primesLE.mp hps1
        have hy : yScale X τ (s + 1) ≤ (X : ℝ) :=
          (yScale_anti hX hτ0 (Nat.zero_le _)).trans (yScale_zero_le hX hτ0 hτ1)
        exact Nat.mem_primesLE.mpr ⟨h1.1.trans (Nat.floor_le_of_le hy), h1.2⟩
      have hnot_s : p ∉ blockPrimes X τ (s + 1) := fun h => (Finset.mem_sdiff.mp h).2 hps1
      by_cases hall : ∃ l : Fin K, p ∈ blockPrimes X τ (l.val + 1)
      · rcases hall with ⟨l, hpl⟩
        right; exact ⟨l, fun heq => hnot_s (heq ▸ hpl), hpl⟩
      · left; exact ⟨hpX, hall⟩

def matchesUseK {X K N : ℕ} {τ : ℝ} (useK : Fin K → Bool) (v : ℕ) (k : BlockCfg X K N τ) : Prop :=
  ∀ l : Fin K, useK l = true →
    evalJump (blockPrimes X τ (l.val + 1)) N (k l) = restrictSmooth (blockPrimes X τ (l.val + 1)) v

lemma isSmooth_usePrimes_eq_mul {X K N : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ)
    (useK : Fin K → Bool) {v : ℕ} (hv : IsSmooth (usePrimes X K τ useK) v)
    {k : BlockCfg X K N τ} (hmk : matchesUseK useK v k) :
    v = restrictSmooth (restPrimes X K τ) v *
      ∏ l : Fin K, if useK l = true then evalJump (blockPrimes X τ (l.val + 1)) N (k l) else 1 := by
  have hup_p : ∀ p ∈ usePrimes X K τ useK, Nat.Prime p := fun p hp => by
    rcases Finset.mem_union.mp hp with h | h
    · exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp h).1).2
    · rcases Finset.mem_biUnion.mp h with ⟨l, _, hpl⟩; exact blockPrimes_prime hpl
  have hdisj_rb : Disjoint (restPrimes X K τ)
      ((Finset.univ.filter (fun l : Fin K => useK l = true)).biUnion
        (fun l => blockPrimes X τ (l.val + 1))) := by
    refine Finset.disjoint_left.mpr fun p hpr hpb => ?_
    rcases Finset.mem_biUnion.mp hpb with ⟨l, _, hpl⟩
    exact (Finset.mem_sdiff.mp hpr).2 (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hpl⟩)
  conv_lhs => rw [← restrictSmooth_eq_self hup_p hv, usePrimes, restrictSmooth_union hdisj_rb]
  congr 1
  unfold restrictSmooth
  rw [Finset.prod_biUnion (fun i _ j _ hij => blockPrimes_pairwise_disjoint hX hτ0 hij),
    ← Finset.prod_filter]
  exact Finset.prod_congr rfl fun l hl => (hmk l (Finset.mem_filter.mp hl).2).symm

lemma geoWeight_usePrimes_le_jump {X K N : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ)
    (useK : Fin K → Bool) {v : ℕ} (hv_le : ∀ p ∈ Nat.primesLE X, v.factorization p ≤ N)
    (hτ1 : τ ≤ 1) :
    geoWeight (usePrimes X K τ useK) v ≤
      if IsSmooth (usePrimes X K τ useK) v then
        geoWeight (restPrimes X K τ) (restrictSmooth (restPrimes X K τ) v) *
          ∑' k : BlockCfg X K N τ,
            if matchesUseK useK v k then blockPMF X K N τ (fun _ => 1) k else 0
      else 0 := by
  classical
  by_cases hv : IsSmooth (usePrimes X K τ useK) v
  · simp only [hv, ↓reduceIte]
    set J := Finset.univ.filter (fun l : Fin K => useK l = true)
    set BJ := J.biUnion (fun l => blockPrimes X τ (l.val + 1))
    have hrest_p : ∀ p ∈ restPrimes X K τ, Nat.Prime p := fun p hp =>
      (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
    have hBJ_p : ∀ p ∈ BJ, Nat.Prime p := fun p hp => by
      rcases Finset.mem_biUnion.mp hp with ⟨l, _, hpl⟩; exact blockPrimes_prime hpl
    have hdisj : Disjoint (restPrimes X K τ) BJ := by
      refine Finset.disjoint_left.mpr fun p hpr hpb => ?_
      rcases Finset.mem_biUnion.mp hpb with ⟨l, _, hpl⟩
      exact (Finset.mem_sdiff.mp hpr).2 (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hpl⟩)
    have hup_p : ∀ p ∈ usePrimes X K τ useK, Nat.Prime p := fun p hp =>
      (Finset.mem_union.mp hp).elim (hrest_p p) (hBJ_p p)
    have hv_eq : v = restrictSmooth (restPrimes X K τ) v * restrictSmooth BJ v := by
      rw [← restrictSmooth_union hdisj, ← usePrimes, restrictSmooth_eq_self hup_p hv]
    have hgw : geoWeight (usePrimes X K τ useK) v =
        geoWeight (restPrimes X K τ) (restrictSmooth (restPrimes X K τ) v) *
          geoWeight BJ (restrictSmooth BJ v) := by
      conv_lhs => rw [hv_eq, usePrimes]
      exact geoWeight_disjoint_mul hdisj (restrictSmooth_isSmooth hrest_p v)
        (restrictSmooth_isSmooth hBJ_p v)
    rw [hgw]
    refine mul_le_mul_right ?_ _
    have hBJ_eq : BJ = Finset.univ.biUnion (fun l : {l : Fin K // useK l = true} =>
        blockPrimes X τ (l.1.val + 1)) := by
      ext p; simp [BJ, J]
    have hgb := geoWeight_blocks_le_jump
      (fun l : {l : Fin K // useK l = true} => blockPrimes X τ (l.1.val + 1))
      (fun _ _ hp => blockPrimes_prime hp)
      (fun a b hab => blockPrimes_pairwise_disjoint hX hτ0 (fun h => hab (Subtype.ext h)))
      N (restrictSmooth BJ v) (fun l p hp => by
        rw [factorization_restrictSmooth hBJ_p]
        have hpBJ : p ∈ BJ := Finset.mem_biUnion.mpr ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, hp⟩
        simp only [hpBJ, ↓reduceIte]
        exact hv_le p (blockPrimes_subset_primesLE hX hτ0 hτ1 _ hp))
    rw [← hBJ_eq] at hgb
    refine hgb.trans (le_of_eq ?_)
    rw [tsum_pi_subtype (fun l : Fin K => useK l = true)]
    refine tsum_congr fun k₁ => ?_
    have hmatch_iff : ∀ k₂ : (∀ l : {l : Fin K // ¬ useK l = true}, JumpCfg (blockPrimes X τ (l.1.val + 1)) N),
        matchesUseK useK v (fun l => if h : useK l = true then k₁ ⟨l, h⟩ else k₂ ⟨l, h⟩) ↔
        ∀ l : {l : Fin K // useK l = true},
          evalJump (blockPrimes X τ (l.1.val + 1)) N (k₁ l) =
            restrictSmooth (blockPrimes X τ (l.1.val + 1)) (restrictSmooth BJ v) := by
      intro k₂; constructor
      · intro hm l
        have h1 := hm l.1 l.2
        simp only [l.2, ↓reduceDIte] at h1
        rw [h1]; change ∏ p ∈ _, _ = ∏ p ∈ _, _
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [factorization_restrictSmooth hBJ_p]
        have hpBJ : p ∈ BJ := Finset.mem_biUnion.mpr ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, hp⟩
        simp [hpBJ]
      · intro hm l hl
        simp only [hl, ↓reduceDIte]
        have h1 := hm ⟨l, hl⟩
        rw [h1]; change ∏ p ∈ _, _ = ∏ p ∈ _, _
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [factorization_restrictSmooth hBJ_p]
        have hpBJ : p ∈ BJ := Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, hp⟩
        simp [hpBJ]
    have hpmf_split : ∀ k₂ : (∀ l : {l : Fin K // ¬ useK l = true}, JumpCfg (blockPrimes X τ (l.1.val + 1)) N),
        blockPMF X K N τ (fun _ => 1) (fun l => if h : useK l = true then k₁ ⟨l, h⟩ else k₂ ⟨l, h⟩) =
        (∏ l : {l : Fin K // useK l = true}, jumpPMF (blockPrimes X τ (l.1.val + 1)) N (fun _ => 1) (k₁ l)) *
        (∏ l : {l : Fin K // ¬ useK l = true}, jumpPMF (blockPrimes X τ (l.1.val + 1)) N (fun _ => 1) (k₂ l)) := by
      intro k₂
      unfold blockPMF
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l : Fin K => useK l = true)]
      congr 1
      · rw [Finset.prod_subtype (Finset.univ.filter (fun l : Fin K => useK l = true)) (p := fun l : Fin K => useK l = true) (by simp)]
        exact Finset.prod_congr rfl fun l _ => by simp [l.2]
      · rw [Finset.prod_subtype (Finset.univ.filter (fun l : Fin K => ¬ useK l = true)) (p := fun l : Fin K => ¬ useK l = true) (by simp)]
        exact Finset.prod_congr rfl fun l _ => by simp [l.2]
    simp_rw [hmatch_iff, hpmf_split]
    by_cases hall : ∀ l : {l : Fin K // useK l = true},
        evalJump (blockPrimes X τ (l.1.val + 1)) N (k₁ l) =
          restrictSmooth (blockPrimes X τ (l.1.val + 1)) (restrictSmooth BJ v)
    · have hall' : ∀ i : {l : Fin K // useK l = true}, evalJump (blockPrimes X τ (i.1.val + 1)) N (k₁ i) = restrictSmooth (blockPrimes X τ (i.1.val + 1)) (restrictSmooth BJ v) := hall
      simp only [ite_eq_left_iff.mpr (fun h => absurd hall' h)]
      rw [ENNReal.tsum_mul_left,
        tsum_fintype_pi (fun (l : {l : Fin K // ¬ useK l = true}) (κ : JumpCfg (blockPrimes X τ (l.1.val + 1)) N) =>
          jumpPMF (blockPrimes X τ (l.1.val + 1)) N (fun _ => 1) κ),
        Finset.prod_eq_one (fun _ _ => tsum_jumpPMF N (fun _ _ => zero_le_one)), mul_one]
    · simp only [ite_eq_right_iff.mpr (fun h => absurd h hall), tsum_zero]
  · simp [geoWeight, hv]

/-- Unified lift from a bounded finite sum of `geoWeight (usePrimes useK) v` on good `v ∈ Icc 1 X`
to the `(u₀, k)` sum of `demandOKPair`. -/
lemma sum_geoWeight_goodV_le {X K N s k₀ : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hXN : X + 1 ≤ N)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hs : s ≤ K) (Q Q₀ : Finset ℕ)
    (useK useD : Fin K → Bool) (d : BlockCfg X K N τ) (goodV : ℕ → Prop)
    (hgood : ∀ v ∈ Finset.Icc 1 X, goodV v →
      IsSmooth (usePrimes X K τ useK) v ∧
      ∀ k : BlockCfg X K N τ, matchesUseK useK v k →
        demandOKPair s hs k₀ Q Q₀ useK useD (restrictSmooth (restPrimes X K τ) v) k d) :
    (∑ v ∈ Finset.Icc 1 X, if goodV v then geoWeight (usePrimes X K τ useK) v else 0) ≤
      ∑' u₀ : ℕ, ∑' k : BlockCfg X K N τ,
        geoWeight (restPrimes X K τ) u₀ * blockPMF X K N τ (fun _ => 1) k *
          if demandOKPair s hs k₀ Q Q₀ useK useD u₀ k d then 1 else 0 := by
  classical
  have hstep : ∀ v ∈ Finset.Icc 1 X,
      (if goodV v then geoWeight (usePrimes X K τ useK) v else 0) ≤
      ∑' k : BlockCfg X K N τ,
        if goodV v ∧ matchesUseK useK v k then
          geoWeight (restPrimes X K τ) (restrictSmooth (restPrimes X K τ) v) *
            blockPMF X K N τ (fun _ => 1) k
        else 0 := by
    intro v hvI
    by_cases hgv : goodV v
    · simp only [hgv, ↓reduceIte, true_and]
      rcases hgood v hvI hgv with ⟨hsm, _⟩
      have hvX : v ≤ X := (Finset.mem_Icc.mp hvI).2
      have hfac_le : ∀ p ∈ Nat.primesLE X, v.factorization p ≤ N := fun p hp => by
        have hpr := (Nat.mem_primesLE.mp hp).2
        have hpow : 2 ^ v.factorization p ≤ p ^ v.factorization p := Nat.pow_le_pow_left hpr.two_le _
        have hdvd : p ^ v.factorization p ≤ v := Nat.le_of_dvd (Finset.mem_Icc.mp hvI).1 (Nat.ordProj_dvd v p)
        exact (Nat.lt_two_pow_self (n := v.factorization p)).le.trans (hpow.trans (hdvd.trans (by omega)))
      have hgb := geoWeight_usePrimes_le_jump hX hτ0 useK hfac_le hτ1
      simp only [hsm, ↓reduceIte] at hgb
      refine hgb.trans (le_of_eq ?_)
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun k => by split_ifs <;> simp
    · simp [hgv]
  calc ∑ v ∈ Finset.Icc 1 X, (if goodV v then geoWeight (usePrimes X K τ useK) v else 0)
      ≤ ∑ v ∈ Finset.Icc 1 X, ∑' k : BlockCfg X K N τ,
          if goodV v ∧ matchesUseK useK v k then
            geoWeight (restPrimes X K τ) (restrictSmooth (restPrimes X K τ) v) *
              blockPMF X K N τ (fun _ => 1) k
          else 0 := Finset.sum_le_sum hstep
    _ = ∑' k : BlockCfg X K N τ, ∑ v ∈ Finset.Icc 1 X,
          if goodV v ∧ matchesUseK useK v k then
            geoWeight (restPrimes X K τ) (restrictSmooth (restPrimes X K τ) v) *
              blockPMF X K N τ (fun _ => 1) k
          else 0 := (tsum_finset_sum_ennreal _ _).symm
    _ ≤ ∑' k : BlockCfg X K N τ, ∑' u₀ : ℕ,
          geoWeight (restPrimes X K τ) u₀ * blockPMF X K N τ (fun _ => 1) k *
            if demandOKPair s hs k₀ Q Q₀ useK useD u₀ k d then 1 else 0 := by
        refine tsum_le_tsum (fun k => ?_) 
        let S := (Finset.Icc 1 X).filter (fun v => goodV v ∧ matchesUseK useK v k)
        let img := S.image (restrictSmooth (restPrimes X K τ))
        have hrew : (∑ v ∈ Finset.Icc 1 X,
            if goodV v ∧ matchesUseK useK v k then
              geoWeight (restPrimes X K τ) (restrictSmooth (restPrimes X K τ) v) *
                blockPMF X K N τ (fun _ => 1) k
            else 0) =
            ∑ v ∈ S,
              geoWeight (restPrimes X K τ) (restrictSmooth (restPrimes X K τ) v) *
                blockPMF X K N τ (fun _ => 1) k := by
          rw [Finset.sum_filter]
        rw [hrew]
        have hinj : Set.InjOn (restrictSmooth (restPrimes X K τ)) (S : Set ℕ) := by
          intro v₁ hv₁ v₂ hv₂ heq
          rcases Finset.mem_filter.mp hv₁ with ⟨hv₁I, hg₁, hm₁⟩
          rcases Finset.mem_filter.mp hv₂ with ⟨hv₂I, hg₂, hm₂⟩
          rw [isSmooth_usePrimes_eq_mul hX hτ0 useK (hgood v₁ hv₁I hg₁).1 hm₁,
            isSmooth_usePrimes_eq_mul hX hτ0 useK (hgood v₂ hv₂I hg₂).1 hm₂, heq]
        calc ∑ v ∈ S, geoWeight (restPrimes X K τ) (restrictSmooth (restPrimes X K τ) v) *
              blockPMF X K N τ (fun _ => 1) k
            ≤ ∑ u₀ ∈ img, geoWeight (restPrimes X K τ) u₀ * blockPMF X K N τ (fun _ => 1) k *
                if demandOKPair s hs k₀ Q Q₀ useK useD u₀ k d then 1 else 0 := by
              rw [Finset.sum_image hinj]
              refine Finset.sum_le_sum fun v hvS => ?_
              rcases Finset.mem_filter.mp hvS with ⟨hvI, hgv, hmk⟩
              have hdok := (hgood v hvI hgv).2 k hmk
              simp [hdok]
          _ ≤ _ := sum_le_tsum img
    _ = _ := tsum_comm

/-! ### 5. Verifying `demandOKPair` on arithmetic witnesses -/

/-- Added blocks from index `a` upward (`D_{\ge a+1}`). -/
noncomputable def dTailFrom {X K N : ℕ} {τ : ℝ} (d : BlockCfg X K N τ) (a : ℕ) : ℕ :=
  ∏ l : Fin K, if a ≤ l.val then evalJump (blockPrimes X τ (l.val + 1)) N (d l) else 1

/-- Success of index `i` (`1 ≤ i ≤ K`) for arithmetic input `n` and additions `d`. -/
def isSuccess {X K N : ℕ} {τ : ℝ} (Q Q₀ : Finset ℕ) (c : ℕ) (d : BlockCfg X K N τ)
    (i n : ℕ) : Prop :=
  isRegular X τ i (maxMatch Q c n) n c ∧
    testF Q Q₀ (zVec X τ i (maxMatch Q c n) (n + c) * dTailFrom d (i - 1)) = true

lemma factorization_prod_evalJump {X K N : ℕ} {τ : ℝ}
    (P : Fin K → Prop) [DecidablePred P] (d : BlockCfg X K N τ) (p : ℕ) :
    (∏ l : Fin K, if P l then evalJump (blockPrimes X τ (l.val + 1)) N (d l) else 1).factorization p =
      ∑ l : Fin K, if P l then (evalJump (blockPrimes X τ (l.val + 1)) N (d l)).factorization p else 0 := by
  rw [Nat.factorization_prod (fun l _ => by
    split_ifs
    · exact (evalJump_pos (fun _ hq => blockPrimes_prime hq) N _).ne'
    · exact one_ne_zero)]
  change (FunLike.evalAddMonoidHom (ℕ →₀ ℕ) p) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [FunLike.evalAddMonoidHom_apply]
  split_ifs <;> simp

lemma primeFactors_zVec_mul_dTail {X Y K N c i m n : ℕ} {Q₀ : Finset ℕ} {τ : ℝ}
    (hK : K = KBlocks X Y τ)
    (hX : 1 ≤ X) (hY : 2 ≤ Y) (hτ0 : 0 ≤ τ)
    (hQ₀_le : ∀ r ∈ Q₀, r ≤ Y) (hQ₀_pos : ∀ r ∈ Q₀, 1 ≤ r)
    (hi1 : 1 ≤ i) (hm_dvd : m ∣ n + c) (hnc : 1 ≤ n + c)
    (hno : ∀ r ∈ Q₀, ¬ r ∣ n + c) (d : BlockCfg X K N τ) (a : ℕ) :
    ∀ r ∈ Q₀, ¬ r ∣ zVec X τ i m (n + c) * dTailFrom d a := by
  have hz_pos : 0 < zVec X τ i m (n + c) :=
    Nat.mul_pos (restrictSmooth_pos (fun _ hp => highPrimes_prime hp) m) (smoothPart_pos _ _)
  have hd_pos : 0 < dTailFrom d a := Finset.prod_pos fun l _ => by
    split_ifs; exact evalJump_pos (fun _ hp => blockPrimes_prime hp) N _; exact Nat.one_pos
  have hdisj := disjoint_high_low hX hτ0 hi1
  intro r hr hdiv
  apply hno r hr
  have hr1 := hQ₀_pos r hr
  rw [← Nat.factorization_le_iff_dvd (by omega) (Nat.mul_pos hz_pos hd_pos).ne'] at hdiv
  rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
  intro p
  by_cases hp : p ∈ r.primeFactors
  · have hpr := Nat.prime_of_mem_primeFactors hp
    have hpY : p ≤ Y := (Nat.le_of_dvd hr1 (Nat.dvd_of_mem_primeFactors hp)).trans (hQ₀_le r hr)
    have hle := hdiv p
    rw [Nat.factorization_mul hz_pos.ne' hd_pos.ne', add_apply] at hle
    have hdp : (dTailFrom d a).factorization p = 0 := by
      unfold dTailFrom
      rw [factorization_prod_evalJump]
      refine Finset.sum_eq_zero fun l _ => ?_
      split_ifs
      · rw [factorization_evalJump (fun _ hq => blockPrimes_prime hq)]
        have hnot : p ∉ blockPrimes X τ (l.val + 1) := fun hmem =>
          by linarith [blockPrimes_gt_Y hY (by omega) (hK ▸ l.isLt) hmem]
        simp [hnot]
      · rfl
    have hzp : (zVec X τ i m (n + c)).factorization p ≤ (n + c).factorization p := by
      unfold zVec
      rw [Nat.factorization_mul (restrictSmooth_pos (fun _ hq => highPrimes_prime hq) m).ne'
        (smoothPart_pos _ _).ne', add_apply,
        factorization_restrictSmooth (fun _ hq => highPrimes_prime hq),
        factorization_smoothPart]
      by_cases hph : p ∈ highPrimes X τ (i - 1)
      · have hnotl : p ∉ Nat.primesLE ⌊yScale X τ i⌋₊ := Finset.disjoint_left.mp hdisj hph
        simp only [hph, ↓reduceIte, hnotl, add_zero]
        have hm1 : m ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hm_dvd; omega
        exact (Nat.factorization_le_iff_dvd hm1 (by omega)).mpr hm_dvd p
      · simp only [hph, ↓reduceIte, zero_add]
        split_ifs <;> omega
    omega
  · rw [← Nat.support_factorization] at hp
    rw [Finsupp.notMem_support_iff.mp hp]; exact Nat.zero_le _

lemma factorization_zVec_eq {X i m nc p : ℕ} {τ : ℝ} (hpr : Nat.Prime p) :
    (zVec X τ i m nc).factorization p =
      (if p ∈ highPrimes X τ (i - 1) then m.factorization p else 0) +
      (if p ≤ ⌊yScale X τ i⌋₊ then nc.factorization p else 0) := by
  unfold zVec
  rw [Nat.factorization_mul (restrictSmooth_pos (fun _ hq => highPrimes_prime hq) m).ne'
    (smoothPart_pos _ _).ne', add_apply,
    factorization_restrictSmooth (fun _ hq => highPrimes_prime hq),
    factorization_smoothPart]
  simp [Nat.mem_primesLE, hpr]

/-- Unified arithmetic verification of `demandOKPair` for both Case A (first success `i₀ = s + 1`)
and Case B (no success, `s = j`). -/
theorem mk_demandOKPair {X Y K N c s k₀ v n : ℕ} {Q Q₀ : Finset ℕ} {τ : ℝ}
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hN : 0 < N) (hK : K = KBlocks X Y τ)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 100)
    (hQ₀_le : ∀ r ∈ Q₀, r ≤ Y) (hQ₀_pos : ∀ r ∈ Q₀, 1 ≤ r)
    (hs : s ≤ K)
    (useK useD : Fin K → Bool)
    (huseK : ∀ l : Fin K, l.val < s → useK l = true)
    (huseD : ∀ l : Fin K, l.val < s → useD l = true)
    (d k : BlockCfg X K N τ)
    (htail : inTail Q Q₀ c n) (hnbad : ¬ badSec4 X Y c k₀ Q τ n)
    (hs_j : s ≤ marker X Y τ (maxMatch Q c n) n)
    (hv_sm : IsSmooth (usePrimes X K τ useK) v)
    (hv_dvd : ∀ p : ℕ, Nat.Prime p → v.factorization p ≤ (n + c).factorization p)
    (hv_high : ∀ p : ℕ, Nat.Prime p → p ∈ Nat.primesLE X → ⌊yScale X τ s⌋₊ < p →
      v.factorization p = (maxMatch Q c n).factorization p)
    (hmk : matchesUseK useK v k)
    (hfail : ∀ r : Fin s, ¬ isSuccess Q Q₀ c d (r.val + 1) n)
    (htest_vp : testF Q Q₀ (v * ∏ l : Fin K,
      if s ≤ l.val ∧ useD l = true then evalJump (blockPrimes X τ (l.val + 1)) N (d l) else 1) = true) :
    demandOKPair s hs k₀ Q Q₀ useK useD (restrictSmooth (restPrimes X K τ) v) k d := by
  classical
  set m := maxMatch Q c n
  set u₀ := restrictSmooth (restPrimes X K τ) v
  set vOut := vOutOf X K N s τ useK useD u₀ k d
  set c_in : BlockCfg X s N τ := fun r e => k ⟨r.val, by omega⟩ e + d ⟨r.val, by omega⟩ e
  set ω : ∀ r : Fin s, SplitΩ X s N τ c_in r := fun r e => ⟨k ⟨r.val, by omega⟩ e, by dsimp [c_in]; omega⟩
  have hsp := maxMatch_spec htail
  have hnc : 1 ≤ n + c := by have := htail.1; omega
  have hm_dvd : m ∣ n + c := hsp.2.2.1
  have hm1 : 1 ≤ m := hsp.1
  have hτ0' : 0 ≤ τ := hτ0.le
  have hτ1' : τ ≤ 1 := by linarith
  have hX1 : 1 ≤ X := by omega
  have hu₀_pos : 1 ≤ u₀ := restrictSmooth_pos (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2) v
  have hvOut_pos : 1 ≤ vOut := by
    unfold vOut vOutOf
    refine Nat.mul_pos hu₀_pos (Finset.prod_pos fun l _ => ?_)
    by_cases h1 : s ≤ l.val
    · simp only [h1, ↓reduceIte]
      exact Nat.mul_pos
        (by cases useK l <;> simp [evalJump_pos (fun _ hp => blockPrimes_prime hp) N])
        (by cases useD l <;> simp [evalJump_pos (fun _ hp => blockPrimes_prime hp) N])
    · simp [h1]
  set vPrime := v * ∏ l : Fin K,
    if s ≤ l.val ∧ useD l = true then evalJump (blockPrimes X τ (l.val + 1)) N (d l) else 1
  have hvPrime_pos : 1 ≤ vPrime := Nat.mul_pos hv_sm.1 (Finset.prod_pos fun l _ => by
    split_ifs; exact evalJump_pos (fun _ hp => blockPrimes_prime hp) N _; exact Nat.one_pos)
  have hvPrime_eq : vPrime = vOut * ∏ r : Fin s, evalJump (blockPrimes X τ (r.val + 1)) N (k ⟨r.val, by omega⟩) := by
    unfold vPrime vOut vOutOf
    rw [isSmooth_usePrimes_eq_mul hX1 hτ0' useK hv_sm hmk]
    rw [prod_fin_split hs (fun l : Fin K => if useK l = true then evalJump (blockPrimes X τ (l.val + 1)) N (k l) else 1)]
    rw [prod_fin_split hs (fun l : Fin K => if s ≤ l.val ∧ useD l = true then evalJump (blockPrimes X τ (l.val + 1)) N (d l) else 1)]
    rw [prod_fin_split hs (fun l : Fin K => if s ≤ l.val then
      (if useK l then evalJump (blockPrimes X τ (l.val + 1)) N (k l) else 1) *
      (if useD l then evalJump (blockPrimes X τ (l.val + 1)) N (d l) else 1) else 1)]
    have h1 : (∏ r : Fin s, if useK ⟨r.val, by omega⟩ = true then evalJump (blockPrimes X τ (r.val + 1)) N (k ⟨r.val, by omega⟩) else 1) =
        ∏ r : Fin s, evalJump (blockPrimes X τ (r.val + 1)) N (k ⟨r.val, by omega⟩) :=
      Finset.prod_congr rfl fun r _ => by simp [huseK ⟨r.val, by omega⟩ r.isLt]
    have h2 : (∏ r : Fin s, if s ≤ r.val ∧ useD ⟨r.val, by omega⟩ = true then evalJump (blockPrimes X τ (r.val + 1)) N (d ⟨r.val, by omega⟩) else 1) = 1 :=
      Finset.prod_eq_one fun r _ => by simp [show ¬ s ≤ r.val by omega]
    have h3 : (∏ r : Fin s, if s ≤ r.val then
        (if useK ⟨r.val, by omega⟩ then evalJump (blockPrimes X τ (r.val + 1)) N (k ⟨r.val, by omega⟩) else 1) *
        (if useD ⟨r.val, by omega⟩ then evalJump (blockPrimes X τ (r.val + 1)) N (d ⟨r.val, by omega⟩) else 1) else 1) = 1 :=
      Finset.prod_eq_one fun r _ => by simp [show ¬ s ≤ r.val by omega]
    have h4 : (∏ l : {l : Fin K // ¬ l.val < s},
        if s ≤ l.1.val then
          (if useK l.1 then evalJump (blockPrimes X τ (l.1.val + 1)) N (k l.1) else 1) *
          (if useD l.1 then evalJump (blockPrimes X τ (l.1.val + 1)) N (d l.1) else 1) else 1) =
        (∏ l : {l : Fin K // ¬ l.val < s}, if useK l.1 = true then evalJump (blockPrimes X τ (l.1.val + 1)) N (k l.1) else 1) *
        (∏ l : {l : Fin K // ¬ l.val < s}, if s ≤ l.1.val ∧ useD l.1 = true then evalJump (blockPrimes X τ (l.1.val + 1)) N (d l.1) else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => by simp [show s ≤ l.1.val by have := l.2; omega]
    rw [h1, h2, h3, h4]; ring
  have hvOut_eval_cin : vOut * evalBlocks X s N τ c_in =
      vPrime * ∏ r : Fin s, evalJump (blockPrimes X τ (r.val + 1)) N (d ⟨r.val, by omega⟩) := by
    rw [hvPrime_eq]; unfold evalBlocks
    have : (∏ r : Fin s, evalJump (blockPrimes X τ (r.val + 1)) N (c_in r)) =
        (∏ r : Fin s, evalJump (blockPrimes X τ (r.val + 1)) N (k ⟨r.val, by omega⟩)) *
        (∏ r : Fin s, evalJump (blockPrimes X τ (r.val + 1)) N (d ⟨r.val, by omega⟩)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ => evalJump_add _ N _ _
    rw [this]; ring
  have hprod_d_gt_Y : ∀ (P : Fin s → Prop) [DecidablePred P],
      ∀ p ∈ (∏ r : Fin s, if P r then evalJump (blockPrimes X τ (r.val + 1)) N (d ⟨r.val, by omega⟩) else 1).primeFactors,
        Y < p := by
    intro P _ p hp
    have hsm : IsSmooth (allBlockPrimes X K τ)
        (∏ r : Fin s, if P r then evalJump (blockPrimes X τ (r.val + 1)) N (d ⟨r.val, by omega⟩) else 1) := by
      refine Finset.prod_induction (fun r : Fin s => if P r then evalJump (blockPrimes X τ (r.val + 1)) N (d ⟨r.val, by omega⟩) else 1)
        (IsSmooth (allBlockPrimes X K τ))
        (fun _ _ ha hb => by simpa [Finset.union_self] using isSmooth_mul ha hb)
        (isSmooth_one _) fun r _ => ?_
      by_cases hPr : P r
      · simp only [hPr, ↓reduceIte]
        have hsub : blockPrimes X τ (r.val + 1) ⊆ allBlockPrimes X K τ := fun q hq =>
          Finset.mem_biUnion.mpr ⟨⟨r.val, by omega⟩, Finset.mem_univ _, hq⟩
        exact isSmooth_mono hsub (evalJump_isSmooth (fun _ hq => blockPrimes_prime hq) N _)
      · simp only [hPr, ↓reduceIte]; exact isSmooth_one _
    rcases Finset.mem_biUnion.mp (hsm.2 p hp) with ⟨l, _, hpl⟩
    exact blockPrimes_gt_Y hY (by omega) (hK ▸ l.isLt) hpl
  -- Part 1: `testF (vOut * evalBlocks c_in) = true`
  refine ⟨?_, ?_, ?_⟩
  · rw [hvOut_eval_cin]
    exact testF_mul_blocks_gt_Y hQ₀_le hQ₀_pos hvPrime_pos
      (Finset.prod_pos fun r _ => evalJump_pos (fun _ hp => blockPrimes_prime hp) N _)
      (fun p hp => hprod_d_gt_Y (fun _ => True) p (by simpa only [ite_true] using hp)) htest_vp
  -- Part 2: Every triggered demand is met by `ω r`
  · intro r hist hdem
    have hex : ∃ e : ↥(blockPrimes X τ (r.val + 1)) × Fin N,
        1 ≤ c_in r e ∧ testF Q Q₀ (vStateDec X s N τ vOut c_in r hist e) = false := by
      unfold demAt at hdem; exact (of_decide_eq_true hdem).2
    change (if h : ∃ e : ↥(blockPrimes X τ (r.val + 1)) × Fin N,
        1 ≤ c_in r e ∧ testF Q Q₀ (vStateDec X s N τ vOut c_in r hist e) = false
      then decide ((ω r (Classical.choose h)).val = c_in r (Classical.choose h)) else false) = true
    simp only [hex, ↓reduceDIte, decide_eq_true_eq]
    set e₀ := Classical.choose hex
    have he₀_spec := Classical.choose_spec hex
    by_contra hne
    have hlt : (ω r e₀).val < c_in r e₀ := lt_of_le_of_ne (Nat.lt_succ_iff.mp (ω r e₀).isLt) hne
    have hkle : ∀ e, k ⟨r.val, by omega⟩ e ≤ decJump (c_in r) e₀ e := by
      intro e; unfold decJump
      by_cases he : e = e₀
      · subst he; simp only [Function.update_self]; dsimp [ω] at hlt; omega
      · simp only [Function.update_of_ne he]; dsimp [c_in]; omega
    have hdvd_vp : vPrime ∣ vStateDec X s N τ vOut c_in r hist e₀ := by
      rw [hvPrime_eq]; unfold vStateDec
      refine mul_dvd_mul_left vOut (Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ?_)
      by_cases hjr : j.val < r.val
      · simp only [hjr, ↓reduceDIte]; exact dvd_rfl
      · simp only [hjr, ↓reduceDIte]
        by_cases hjeq : j = r
        · subst hjeq; simp only [↓reduceDIte]; exact evalJump_dvd_of_le N hkle
        · simp only [hjeq, ↓reduceDIte]; exact evalJump_dvd_of_le N (fun e => by dsimp [c_in]; omega)
    rcases hdvd_vp with ⟨q_ext, hq_ext⟩
    have hdec_pos := vStateDec_pos hvOut_pos c_in r hist e₀
    have hq_pos : 1 ≤ q_ext := by
      by_contra h0; push Not at h0; have : q_ext = 0 := by omega
      rw [this, mul_zero] at hq_ext; omega
    have hq_gt : ∀ p ∈ q_ext.primeFactors, Y < p := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdiv_all : q_ext ∣ ∏ j : Fin s, evalJump (blockPrimes X τ (j.val + 1)) N (d ⟨j.val, by omega⟩) := by
        have hd1 : vPrime * q_ext ∣ vPrime * ∏ j : Fin s, evalJump (blockPrimes X τ (j.val + 1)) N (d ⟨j.val, by omega⟩) := by
          rw [← hq_ext, ← hvOut_eval_cin]; unfold vStateDec evalBlocks
          refine mul_dvd_mul_left vOut (Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ?_)
          by_cases hjr : j.val < r.val
          · simp only [hjr, ↓reduceDIte]; exact evalJump_dvd_of_le N (fun e => by dsimp [c_in]; omega)
          · simp only [hjr, ↓reduceDIte]
            by_cases hjeq : j = r
            · subst hjeq; simp only [↓reduceDIte]
              exact evalJump_dvd_of_le N (fun e => by
                unfold decJump; by_cases he : e = e₀ <;> simp [he])
            · simp only [hjeq, ↓reduceDIte]; exact dvd_rfl
        exact (Nat.mul_dvd_mul_iff_left hvPrime_pos).mp hd1
      have hall_gt := hprod_d_gt_Y (fun _ => True)
      simp only [ite_true] at hall_gt
      exact hall_gt p
        (Nat.mem_primeFactors.mpr ⟨hpr, (Nat.dvd_of_mem_primeFactors hp).trans hdiv_all,
          (Finset.prod_pos fun j _ => evalJump_pos (fun _ hq => blockPrimes_prime hq) N _).ne'⟩)
    have htf := testF_mul_blocks_gt_Y hQ₀_le hQ₀_pos hvPrime_pos hq_pos hq_gt htest_vp
    rw [← hq_ext] at htf
    have hfalse := he₀_spec.2
    rw [htf] at hfalse; exact Bool.noConfusion hfalse
  -- Part 3: Every usable `r < s` triggers a demand at `r`
  · have hdem_of_usable : ∀ r : Fin s, isUsable X τ (r.val + 1) m n c →
        demAt X s N τ Q Q₀ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true := by
      intro r ⟨hreg, ⟨p₀, hp₀B, hsing⟩⟩
      unfold demAt; rw [decide_eq_true_eq]
      have hstate_eq_vp : vState X s N τ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) =
          vPrime * ∏ j : Fin s, if r.val ≤ j.val then evalJump (blockPrimes X τ (j.val + 1)) N (d ⟨j.val, by omega⟩) else 1 := by
        rw [hvPrime_eq]; unfold vState
        have : (∏ j : Fin s, if h : j.val < r.val
            then evalJump (blockPrimes X τ (j.val + 1)) N (fun e => (ω ⟨j.val, by omega⟩ e).val)
            else evalJump (blockPrimes X τ (j.val + 1)) N (c_in j)) =
            (∏ j : Fin s, evalJump (blockPrimes X τ (j.val + 1)) N (k ⟨j.val, by omega⟩)) *
            (∏ j : Fin s, if r.val ≤ j.val then evalJump (blockPrimes X τ (j.val + 1)) N (d ⟨j.val, by omega⟩) else 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hlt : j.val < r.val
          · simp [hlt, show ¬ r.val ≤ j.val by omega, ω]
          · simp only [hlt, ↓reduceDIte, show r.val ≤ j.val by omega, ↓reduceIte, c_in]
            exact evalJump_add _ N _ _
        rw [this]; ring
      have hstate_eq_v : vState X s N τ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) =
          v * ∏ l : Fin K, if r.val ≤ l.val ∧ useD l = true then evalJump (blockPrimes X τ (l.val + 1)) N (d l) else 1 := by
        rw [hstate_eq_vp]; unfold vPrime
        rw [mul_assoc, prod_fin_split hs (fun l : Fin K => if r.val ≤ l.val ∧ useD l = true then evalJump (blockPrimes X τ (l.val + 1)) N (d l) else 1)]
        congr 1
        rw [mul_comm]; congr 1
        · refine Finset.prod_congr rfl fun j _ => by simp [huseD ⟨j.val, by omega⟩ j.isLt]
        · rw [prod_fin_split hs (fun l : Fin K => if s ≤ l.val ∧ useD l = true then evalJump (blockPrimes X τ (l.val + 1)) N (d l) else 1)]
          have h0 : (∏ j : Fin s, if s ≤ j.val ∧ useD ⟨j.val, by omega⟩ = true then evalJump (blockPrimes X τ (j.val + 1)) N (d ⟨j.val, by omega⟩) else 1) = 1 :=
            Finset.prod_eq_one fun j _ => by simp [show ¬ s ≤ j.val by omega]
          rw [h0, one_mul]
          refine Finset.prod_congr rfl fun l _ => by
            have hge : s ≤ l.1.val := by have := l.2; omega
            have hrge : r.val ≤ l.1.val := by omega
            simp [hge, hrge]
      refine ⟨?_, ?_⟩
      · rw [hstate_eq_vp]
        exact testF_mul_blocks_gt_Y hQ₀_le hQ₀_pos hvPrime_pos
          (Finset.prod_pos (f := fun j : Fin s => if r.val ≤ j.val then evalJump (blockPrimes X τ (j.val + 1)) N (d ⟨j.val, by omega⟩) else 1) fun j _ => by split_ifs; exact evalJump_pos (fun _ hq => blockPrimes_prime hq) N _; exact Nat.one_pos)
          (hprod_d_gt_Y (fun j => r.val ≤ j.val)) htest_vp
      · let e₀ : ↥(blockPrimes X τ (r.val + 1)) × Fin N := (⟨p₀, hp₀B⟩, ⟨0, hN⟩)
        have hkr_eq : evalJump (blockPrimes X τ (r.val + 1)) N (k ⟨r.val, by omega⟩) = p₀ := by
          rw [hmk ⟨r.val, by omega⟩ (huseK ⟨r.val, by omega⟩ r.isLt), ← hsing]
          unfold restrictSmooth
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpr := blockPrimes_prime hp
          have hpX := blockPrimes_subset_primesLE hX1 hτ0' hτ1' _ hp
          have hgt : ⌊yScale X τ s⌋₊ < p := by
            have hnot := (Finset.mem_sdiff.mp hp).2
            have hle : ⌊yScale X τ s⌋₊ ≤ ⌊yScale X τ (r.val + 1)⌋₊ :=
              Nat.floor_mono (yScale_anti hX1 hτ0' (by omega))
            by_contra hc; push Not at hc
            exact hnot (Nat.mem_primesLE.mpr ⟨hc.trans hle, hpr⟩)
          rw [hv_high p hpr hpX hgt]
        have hk_one := evalJump_singleton_zero_eq_one (fun _ hq => blockPrimes_prime hq) hN hp₀B hkr_eq
        refine ⟨e₀, by dsimp [c_in, e₀]; omega, ?_⟩
        rw [testF_eq_false_iff]
        rintro ⟨⟨q, hqQ, hqw⟩, _⟩
        apply hfail r
        refine ⟨hreg, (testF_eq_true_iff _ _ _).mpr ⟨⟨q, hqQ, hqw.trans ?_⟩,
          primeFactors_zVec_mul_dTail hK hX1 hY hτ0' hQ₀_le hQ₀_pos (by omega) hm_dvd hnc htail.2.2 d _⟩⟩
        have hw_pos := vStateDec_pos hvOut_pos c_in r (fun j => ω ⟨j.val, by omega⟩) e₀
        have hz_pos : 0 < zVec X τ (r.val + 1) m (n + c) :=
          Nat.mul_pos (restrictSmooth_pos (fun _ hq => highPrimes_prime hq) m) (smoothPart_pos _ _)
        have hd_pos : 0 < dTailFrom d r.val := Finset.prod_pos fun l _ => by
          split_ifs; exact evalJump_pos (fun _ hq => blockPrimes_prime hq) N _; exact Nat.one_pos
        rw [Nat.add_sub_cancel, ← Nat.factorization_le_iff_dvd hw_pos.ne' (Nat.mul_pos hz_pos hd_pos).ne']
        intro p
        by_cases hpr : Nat.Prime p
        · have hmul := vStateDec_mul_eq vOut c_in r (fun j => ω ⟨j.val, by omega⟩) e₀
            (by dsimp [c_in, e₀]; omega)
          have hp₀_pos : 0 < p₀ := (blockPrimes_prime hp₀B).pos
          have hfac_eq : p₀.factorization p +
              (vStateDec X s N τ vOut c_in r (fun j => ω ⟨j.val, by omega⟩) e₀).factorization p =
              v.factorization p +
              (∏ l : Fin K, if r.val ≤ l.val ∧ useD l = true
                then evalJump (blockPrimes X τ (l.val + 1)) N (d l) else 1).factorization p := by
            have h1 := congrArg (fun t => t.factorization p) hmul
            simp only [e₀, Nat.zero_add, pow_one, hstate_eq_v] at h1
            rw [Nat.factorization_mul hp₀_pos.ne' hw_pos.ne',
              Nat.factorization_mul hv_sm.1.ne' (Finset.prod_pos fun l _ => by
                split_ifs; exact evalJump_pos (fun _ hq => blockPrimes_prime hq) N _; exact Nat.one_pos).ne',
              add_apply, add_apply] at h1
            exact h1
          have hd_le : (∏ l : Fin K, if r.val ≤ l.val ∧ useD l = true
                then evalJump (blockPrimes X τ (l.val + 1)) N (d l) else 1).factorization p ≤
              (dTailFrom d r.val).factorization p := by
            unfold dTailFrom
            rw [factorization_prod_evalJump, factorization_prod_evalJump]
            refine Finset.sum_le_sum fun l _ => ?_
            split_ifs <;> omega
          rw [Nat.factorization_mul hz_pos.ne' hd_pos.ne', add_apply,
            factorization_zVec_eq hpr, Nat.add_sub_cancel]
          by_cases hpX : p ∈ Nat.primesLE X
          · by_cases hhigh : ⌊yScale X τ r.val⌋₊ < p
            · have hp_h : p ∈ highPrimes X τ r.val :=
                Finset.mem_sdiff.mpr ⟨hpX, fun h => by linarith [(Nat.mem_primesLE.mp h).1]⟩
              have hgt_s : ⌊yScale X τ s⌋₊ < p :=
                lt_of_le_of_lt (Nat.floor_mono (yScale_anti hX1 hτ0' r.isLt.le)) hhigh
              rw [hv_high p hpr hpX hgt_s] at hfac_eq
              simp only [hp_h, ↓reduceIte]; omega
            · by_cases hmid : ⌊yScale X τ (r.val + 1)⌋₊ < p
              · have hpB : p ∈ blockPrimes X τ (r.val + 1) := by
                  unfold blockPrimes; simp only [Nat.add_sub_cancel]
                  exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hpr⟩,
                    fun h => by linarith [(Nat.mem_primesLE.mp h).1]⟩
                have hgt_s : ⌊yScale X τ s⌋₊ < p :=
                  lt_of_le_of_lt (Nat.floor_mono (yScale_anti hX1 hτ0' (by omega))) hmid
                have hmf : m.factorization p = p₀.factorization p := by
                  have h1 := congrArg (fun t => t.factorization p) hsing
                  rw [factorization_restrictSmooth (fun _ hq => blockPrimes_prime hq)] at h1
                  simpa [hpB] using h1
                rw [hv_high p hpr hpX hgt_s, hmf] at hfac_eq
                omega
              · have hvp := hv_dvd p hpr
                have hle : p ≤ ⌊yScale X τ (r.val + 1)⌋₊ := by omega
                simp only [hle, ↓reduceIte]; omega
          · have hv0 : v.factorization p = 0 := factorization_eq_zero_of_not_mem hv_sm fun hmem => by
              rcases Finset.mem_union.mp hmem with h | h
              · exact hpX (Finset.mem_sdiff.mp h).1
              · rcases Finset.mem_biUnion.mp h with ⟨l, _, hpl⟩
                exact hpX (blockPrimes_subset_primesLE hX1 hτ0' hτ1' _ hpl)
            omega
        · rw [Nat.factorization_eq_zero_of_not_prime _ hpr]; exact Nat.zero_le _
    intro k' hk0k hks
    have hge : gammaConst * (k' : ℝ) ≤
        ((Finset.Icc 1 k').filter (fun i => isUsable X τ i m n c)).card := by
      unfold badSec4 at hnbad; push Not at hnbad
      exact hnbad k' (Finset.mem_Icc.mpr ⟨hk0k, hks.trans hs_j⟩)
    refine hge.trans ?_
    by_cases hs0 : s = 0
    · subst hs0; have hk0' : k' = 0 := by omega
      subst hk0'; simp
    have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun i : ℕ => if hi : i - 1 < s then (⟨i - 1, hi⟩ : Fin s) else ⟨0, hs_pos⟩)
      (fun i hi => by
        rcases Finset.mem_filter.mp hi with ⟨hiI, hus⟩
        rcases Finset.mem_Icc.mp hiI with ⟨hi1, hik⟩
        have hi_lt : i - 1 < s := by omega
        simp only [hi_lt, ↓reduceDIte]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩
        have hdem_i := hdem_of_usable ⟨i - 1, hi_lt⟩ (by simpa [Nat.sub_add_cancel hi1] using hus)
        exact hdem_i)
      (fun i₁ hi₁ i₂ hi₂ heq => by
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi₁).1).1
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi₂).1).1
        have hlt1 : i₁ - 1 < s := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi₁).1); omega
        have hlt2 : i₂ - 1 < s := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi₂).1); omega
        simp only [hlt1, hlt2, ↓reduceDIte] at heq
        have hv : i₁ - 1 = i₂ - 1 := congrArg (Fin.val (n := s)) heq
        omega))

/-! ### 6. Elementary summation of `decayFactor` and main finite estimate `(1)` -/

lemma sum_inv_succ_mul_le {P : ℝ} (hP : 0 < P) (k₀ K : ℕ) :
    ∑ s ∈ Finset.Icc k₀ K, ((P + (s : ℝ) + 1) ^ 2)⁻¹ ≤ (P + (k₀ : ℝ))⁻¹ := by
  have hterm : ∀ s ∈ Finset.Icc k₀ K,
      ((P + (s : ℝ) + 1) ^ 2)⁻¹ ≤ (P + (s : ℝ))⁻¹ - (P + (s : ℝ) + 1)⁻¹ := by
    intro s _
    have h1 : 0 < P + (s : ℝ) := by positivity
    have h2 : 0 < P + (s : ℝ) + 1 := by positivity
    rw [show (P + (s : ℝ))⁻¹ - (P + (s : ℝ) + 1)⁻¹ = ((P + (s : ℝ)) * (P + (s : ℝ) + 1))⁻¹ by
      field_simp; ring]
    exact inv_anti₀ (mul_pos h1 h2) (by nlinarith)
  refine (Finset.sum_le_sum hterm).trans ?_
  by_cases hle : k₀ ≤ K
  · have htel : ∀ n : ℕ,
        ∑ t ∈ Finset.range n, ((P + ((k₀ + t : ℕ) : ℝ))⁻¹ - (P + ((k₀ + t : ℕ) : ℝ) + 1)⁻¹) =
        (P + (k₀ : ℝ))⁻¹ - (P + ((k₀ + n : ℕ) : ℝ))⁻¹ := by
      intro n; induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    have hbij : ∑ s ∈ Finset.Icc k₀ K, ((P + (s : ℝ))⁻¹ - (P + (s : ℝ) + 1)⁻¹) =
        ∑ t ∈ Finset.range (K + 1 - k₀), ((P + ((k₀ + t : ℕ) : ℝ))⁻¹ - (P + ((k₀ + t : ℕ) : ℝ) + 1)⁻¹) := by
      refine Finset.sum_bij (fun s _ => s - k₀)
        (fun s hs => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
        (fun a ha b hb h => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
        (fun t ht => ⟨k₀ + t, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp ht; omega), by omega⟩)
        (fun s hs => by have := (Finset.mem_Icc.mp hs).1; simp [Nat.add_sub_cancel' this])
    rw [hbij, htel]
    have : 0 ≤ (P + ((k₀ + (K + 1 - k₀) : ℕ) : ℝ))⁻¹ := by positivity
    linarith
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]; positivity

lemma sum_decayFactor_le {P : ℝ} (hP : 0 < P) (k₀ K : ℕ) :
    ∑ s ∈ Finset.range (K + 1), decayFactor P k₀ s ≤ P + 2 * (k₀ : ℝ) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (K + 1)) (fun s => s < k₀)
    (decayFactor P k₀)).symm
  rw [hsplit]
  have hlow : ∑ s ∈ (Finset.range (K + 1)).filter (fun s => s < k₀), decayFactor P k₀ s ≤ (k₀ : ℝ) := by
    calc _ ≤ ∑ _s ∈ (Finset.range (K + 1)).filter (fun s => s < k₀), (1 : ℝ) :=
          Finset.sum_le_sum fun s _ => decayFactor_le_one hP k₀ s
      _ = (((Finset.range (K + 1)).filter (fun s => s < k₀)).card : ℝ) := by simp
      _ ≤ (k₀ : ℝ) := by
          exact_mod_cast (Finset.card_le_card (show _ ⊆ Finset.range k₀ from fun s hs =>
            Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)).trans (by simp)
  have hhigh : ∑ s ∈ (Finset.range (K + 1)).filter (fun s => ¬ s < k₀), decayFactor P k₀ s ≤ P + (k₀ : ℝ) := by
    have hfilt : (Finset.range (K + 1)).filter (fun s => ¬ s < k₀) = Finset.Icc k₀ K := by
      ext s; simp; omega
    rw [hfilt]
    calc ∑ s ∈ Finset.Icc k₀ K, decayFactor P k₀ s
        ≤ ∑ s ∈ Finset.Icc k₀ K, (P + (k₀ : ℝ)) ^ 2 * ((P + (s : ℝ) + 1) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hks := (Finset.mem_Icc.mp hs).1
          simp only [decayFactor, hks, ↓reduceIte]
          have hq_le : (P + (k₀ : ℝ)) / (P + (s : ℝ) + 1) ≤ 1 := by
            have : (k₀ : ℝ) ≤ s := by exact_mod_cast hks
            exact (div_le_one (by positivity)).mpr (by linarith)
          have hq_nn : 0 ≤ (P + (k₀ : ℝ)) / (P + (s : ℝ) + 1) := by positivity
          calc ((P + (k₀ : ℝ)) / (P + (s : ℝ) + 1)) ^ 3
              = ((P + (k₀ : ℝ)) / (P + (s : ℝ) + 1)) ^ 2 * ((P + (k₀ : ℝ)) / (P + (s : ℝ) + 1)) := by ring
            _ ≤ ((P + (k₀ : ℝ)) / (P + (s : ℝ) + 1)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hq_le (sq_nonneg _)
            _ = (P + (k₀ : ℝ)) ^ 2 * ((P + (s : ℝ) + 1) ^ 2)⁻¹ := by rw [mul_one, div_pow, div_eq_mul_inv]
      _ = (P + (k₀ : ℝ)) ^ 2 * ∑ s ∈ Finset.Icc k₀ K, ((P + (s : ℝ) + 1) ^ 2)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (P + (k₀ : ℝ)) ^ 2 * (P + (k₀ : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_inv_succ_mul_le hP k₀ K) (sq_nonneg _)
      _ = P + (k₀ : ℝ) := by field_simp [show P + (k₀ : ℝ) ≠ 0 by positivity]
  linarith

lemma last_decayFactor_le {P : ℝ} (hP : 0 < P) (k₀ K : ℕ) :
    ((K : ℝ) + P) * decayFactor P k₀ K ≤ P + (k₀ : ℝ) := by
  unfold decayFactor
  split_ifs with h
  · have hK : (k₀ : ℝ) ≤ K := by exact_mod_cast h
    have hq_le : (P + (k₀ : ℝ)) / (P + (K : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hq_nn : 0 ≤ (P + (k₀ : ℝ)) / (P + (K : ℝ) + 1) := by positivity
    have h3 : ((P + (k₀ : ℝ)) / (P + (K : ℝ) + 1)) ^ 3 ≤ (P + (k₀ : ℝ)) / (P + (K : ℝ) + 1) :=
      pow_le_of_le_one hq_nn hq_le (by norm_num)
    calc ((K : ℝ) + P) * ((P + (k₀ : ℝ)) / (P + (K : ℝ) + 1)) ^ 3
        ≤ ((K : ℝ) + P) * ((P + (k₀ : ℝ)) / (P + (K : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ (P + (K : ℝ) + 1) * ((P + (k₀ : ℝ)) / (P + (K : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) hq_nn
      _ = P + (k₀ : ℝ) := mul_div_cancel₀ _ (by positivity)
  · have : (K : ℝ) ≤ k₀ := by exact_mod_cast (show K ≤ k₀ by omega)
    linarith

lemma log_exp_div_ge_one {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    1 ≤ Real.log (Real.exp 1 / τ) := by
  rw [Real.log_div (Real.exp_pos 1).ne' hτ0.ne', Real.log_exp]
  have : Real.log τ ≤ 0 := Real.log_nonpos hτ0.le hτ1
  linarith

/-- Explicit absolute constant for equation `(1)`. -/
noncomputable def cMainConst : ℝ :=
  max 300 (max (737280 * (10 + 2 * logR))
    (2949120 + 2 * c4Sec4 +
      (48 * (RConst : ℝ) * 12288 ^ 2 + 737280 * (2 + logR)) * (7 / c1Sec4) * (AConst + 1) * c6Sec5 +
      737280 * (4 + 4 * logR) * (4 / c1Sec4) * (AConst + 1) * c6Sec5))

lemma cMainConst_pos : 0 < cMainConst := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- Finite quantitative estimate `(1)` for a non-positive common center `b = -c` (`c : ℕ`).
When `tauENN X Q Q₀ = 0` the LHS is `0` as well (since `Real.log (e / 0) = 0`, `0 * 0 = 0`). -/
theorem main_finite_estimate_c {X Y c : ℕ} {Q Q₀ : Finset ℕ}
    (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (hYX : (Real.log (Y : ℝ)) ^ 2 ≤ Real.log (X : ℝ))
    (hQ₀_le : ∀ r ∈ Q₀, r ≤ Y) (hQ₀_pos : ∀ r ∈ Q₀, 1 ≤ r) :
    nuX X (inTail Q Q₀ c) ≤
      ENNReal.ofReal (cMainConst * (tauENN X Q Q₀).toReal *
        Real.log (Real.exp 1 / (tauENN X Q Q₀).toReal)) := by
  classical
  set τE := tauENN X Q Q₀
  have hτE_le : τE ≤ 1 := by
    unfold τE tauENN
    have h1 := tsum_geoWeight_le_one (S := Nat.primesLE X) (fun _ hp => (Nat.mem_primesLE.mp hp).2)
      (fun m => testF Q Q₀ m = true)
    exact h1
  have hτE_ne_top : τE ≠ ⊤ := (lt_of_le_of_lt hτE_le ENNReal.one_lt_top).ne
  set τ : ℝ := τE.toReal
  have hτ_eq : τE = ENNReal.ofReal τ := (ENNReal.ofReal_toReal hτE_ne_top).symm
  have hτ_nn : 0 ≤ τ := ENNReal.toReal_nonneg
  have hτ1 : τ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hτE_le)
  have hX1 : 1 ≤ X := by omega
  by_cases hτ0 : τ = 0
  · simp only [hτ0, mul_zero, zero_mul, ENNReal.ofReal_zero]
    rw [nuX_eq_zero]
    intro n hn1 hnX ht
    have hsp := maxMatch_spec ht
    set m := maxMatch Q c n
    have hm_sm : IsSmooth (Nat.primesLE X) m := isSmooth_of_le hsp.1 (hsp.2.1.trans hnX)
    have hgw_pos : 0 < geoWeight (Nat.primesLE X) m := by
      rw [geoWeight_eq_inv_mul_prod (fun _ hp => (Nat.mem_primesLE.mp hp).2) hm_sm]
      refine ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr (by exact_mod_cast hsp.1)) ?_)
      refine Finset.prod_pos fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hterm_le : geoWeight (Nat.primesLE X) m ≤ τE := by
      calc geoWeight (Nat.primesLE X) m
          = if testF Q Q₀ m = true then geoWeight (Nat.primesLE X) m else 0 := by simp [hsp.2.2.2.1]
        _ ≤ τE := le_tsum (fun m => if testF Q Q₀ m = true then geoWeight (Nat.primesLE X) m else 0) m
    rw [hτ_eq, hτ0, ENNReal.ofReal_zero] at hterm_le
    exact (not_lt_of_ge hterm_le hgw_pos).elim
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_nn (Ne.symm hτ0)
  have hL_ge : 1 ≤ Real.log (Real.exp 1 / τ) := log_exp_div_ge_one hτ_pos hτ1
  set L : ℝ := Real.log (Real.exp 1 / τ)
  by_cases hτ_big : τ ≤ 1 / 100
  · set K := KBlocks X Y τ
    by_cases hK0 : K = 0
    · refine (nuX_K_zero_le hX hY hτ_pos hτ_big hYX hK0).trans ?_
      change _ * τE ≤ _; rw [hτ_eq, ← ENNReal.ofReal_mul (by linarith [logR_pos]), ← ENNReal.ofReal_mul (by have := logR_pos; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hC : 737280 * (10 + 2 * logR) ≤ cMainConst :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hτL : 0 ≤ τ * L := by positivity
      calc 737280 * (10 + 2 * logR) * L * τ = (737280 * (10 + 2 * logR)) * (τ * L) := by ring
        _ ≤ cMainConst * (τ * L) := mul_le_mul_of_nonneg_right hC hτL
        _ = cMainConst * τ * L := by ring
    · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
      set N := X + 1
      set P := PConst τ
      set k₀ := Nat.ceil ((2 / c1Sec4) * P)
      set δ : Fin K → ℝ := fun l => deltaVal P (l.val + 1)
      have hP_gtA := PConst_gt_AConst hτ_pos hτ1
      have hP_gt2 := PConst_gt_two hτ_pos hτ1
      have hP0 : 0 < P := by linarith
      have hc1_pos := c1Sec4_pos
      have hc1_le := c1Sec4_le_one
      have hδ0 : ∀ l, 0 ≤ δ l := fun l => (deltaVal_bounds hP_gtA l.val).1.le
      have hk0_ge_real : (2 / c1Sec4) * P ≤ (k₀ : ℝ) := Nat.le_ceil _
      have hk0_pos : 1 ≤ k₀ := by
        have h1 : (1 : ℝ) < (2 / c1Sec4) * P := by
          have h2 : 1 ≤ 2 / c1Sec4 := by rw [le_div_iff₀ hc1_pos]; linarith
          nlinarith
        exact_mod_cast (show (1 : ℝ) < k₀ by linarith).le
      have hk0_le_real : (k₀ : ℝ) ≤ (3 / c1Sec4) * P := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ (2 / c1Sec4) * P by positivity)
        have h1 : 1 ≤ (1 / c1Sec4) * P := by
          have h2 : 1 ≤ 1 / c1Sec4 := one_le_one_div hc1_pos hc1_le
          nlinarith
        have hsum : 2 / c1Sec4 * P + 1 / c1Sec4 * P = 3 / c1Sec4 * P := by ring
        linarith
      have hP_le_AL : P ≤ (AConst + 1) * L := by
        unfold P PConst L; nlinarith [AConst_ge_one]
      have hexp_k0 : Real.exp (-c1Sec4 * (k₀ : ℝ)) ≤ τ := by
        calc Real.exp (-c1Sec4 * (k₀ : ℝ))
            ≤ Real.exp (-P) := Real.exp_le_exp.mpr (by
              have : 2 * P ≤ c1Sec4 * (k₀ : ℝ) := by
                have := mul_le_mul_of_nonneg_left hk0_ge_real hc1_pos.le
                rwa [show c1Sec4 * (2 / c1Sec4 * P) = 2 * P by field_simp [hc1_pos.ne']] at this
              linarith)
          _ ≤ τ := exp_neg_PConst_le hτ_pos
      -- Step 1: peel off `marker = 0` and `badSec4`
      have hpeel : nuX X (inTail Q Q₀ c) ≤
          nuX X (fun n => inTail Q Q₀ c n ∧ marker X Y τ (maxMatch Q c n) n = 0) +
          nuX X (fun n => inTail Q Q₀ c n ∧ badSec4 X Y c k₀ Q τ n) +
          nuX X (fun n => inTail Q Q₀ c n ∧ 1 ≤ marker X Y τ (maxMatch Q c n) n ∧
            ¬ badSec4 X Y c k₀ Q τ n) := by
        have hm : nuX X (inTail Q Q₀ c) ≤ nuX X (fun n =>
            ((inTail Q Q₀ c n ∧ marker X Y τ (maxMatch Q c n) n = 0) ∨
              (inTail Q Q₀ c n ∧ badSec4 X Y c k₀ Q τ n)) ∨
            (inTail Q Q₀ c n ∧ 1 ≤ marker X Y τ (maxMatch Q c n) n ∧ ¬ badSec4 X Y c k₀ Q τ n)) :=
          nuX_mono fun n _ _ ht => by
            by_cases hm0 : marker X Y τ (maxMatch Q c n) n = 0
            · exact Or.inl (Or.inl ⟨ht, hm0⟩)
            · by_cases hb : badSec4 X Y c k₀ Q τ n
              · exact Or.inl (Or.inr ⟨ht, hb⟩)
              · exact Or.inr ⟨ht, by omega, hb⟩
        exact hm.trans ((nuX_or_le _ _).trans (add_le_add_left (nuX_or_le _ _) _))
      -- Step 2: introduce `d : BlockCfg X K N τ` averaged over `blockPMF δ`
      set useA : ℕ → Fin K → Bool := fun s l => decide (l.val ≠ s)
      set useB_D : ℕ → Fin K → Bool := fun s l => decide (l.val < s)
      let goodCore : ℕ → Prop := fun n =>
        inTail Q Q₀ c n ∧ 1 ≤ marker X Y τ (maxMatch Q c n) n ∧ ¬ badSec4 X Y c k₀ Q τ n
      let massOf : (s : ℕ) → (s ≤ K) → (Fin K → Bool) → (Fin K → Bool) → BlockCfg X K N τ → ℝ≥0∞ :=
        fun s hs uK uD d =>
          ∑' u₀ : ℕ, ∑' k : BlockCfg X K N τ,
            geoWeight (restPrimes X K τ) u₀ * blockPMF X K N τ (fun _ => 1) k *
              if demandOKPair s hs k₀ Q Q₀ uK uD u₀ k d then 1 else 0
      set CA : ℝ := 48 * (RConst : ℝ) * 12288 ^ 2
      set CBmid : ℝ := 737280 * (2 + logR)
      set CBlast : ℝ := 737280 * (4 + 4 * logR) * ((K : ℝ) + P)
      have hcore_d : ∀ d : BlockCfg X K N τ,
          nuX X goodCore ≤
            ENNReal.ofReal CA * (∑ s : Fin K, massOf s.val s.isLt.le (useA s.val) (fun _ => true) d) +
            ENNReal.ofReal CBmid * (∑ s : Fin K, massOf s.val s.isLt.le (fun _ => true) (useB_D s.val) d) +
            ENNReal.ofReal CBlast * massOf K le_rfl (fun _ => true) (useB_D K) d := by
        intro d
        have hcov : nuX X goodCore ≤
            nuX X (fun n => ∃ s ∈ (Finset.univ : Finset (Fin K)),
              goodCore n ∧ s.val + 1 ≤ marker X Y τ (maxMatch Q c n) n ∧
                isSuccess Q Q₀ c d (s.val + 1) n ∧
                ∀ r : Fin s.val, ¬ isSuccess Q Q₀ c d (r.val + 1) n) +
            nuX X (fun n => ∃ s ∈ (Finset.univ : Finset (Fin K)),
              goodCore n ∧ marker X Y τ (maxMatch Q c n) n = s.val ∧
                ∀ r : Fin s.val, ¬ isSuccess Q Q₀ c d (r.val + 1) n) +
            nuX X (fun n => goodCore n ∧ marker X Y τ (maxMatch Q c n) n = K ∧
                ∀ r : Fin K, ¬ isSuccess Q Q₀ c d (r.val + 1) n) := by
          refine (nuX_mono fun n _ _ hgc => ?_).trans
            ((nuX_or_le _ _).trans (add_le_add_left (nuX_or_le _ _) _))
          set j := marker X Y τ (maxMatch Q c n) n
          have hjK : j ≤ K := marker_le_K X Y τ (maxMatch Q c n) n
          by_cases hex : ∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ isSuccess Q Q₀ c d i n
          · left; left
            obtain ⟨hi1, hij, hisuc⟩ := Nat.find_spec hex
            set i₀ := Nat.find hex
            have hi_sub : i₀ - 1 + 1 = i₀ := Nat.sub_add_cancel hi1
            refine ⟨⟨i₀ - 1, by omega⟩, Finset.mem_univ _, hgc, by dsimp; omega,
              by dsimp; rwa [hi_sub], fun r hr => ?_⟩
            have hrlt : r.val < i₀ - 1 := r.isLt
            exact Nat.find_min hex (show r.val + 1 < i₀ by omega) ⟨by omega, by omega, hr⟩
          · push Not at hex
            have hfail : ∀ r : Fin j, ¬ isSuccess Q Q₀ c d (r.val + 1) n :=
              fun r => hex (r.val + 1) (by omega) (by omega)
            by_cases hj_eq : j = K
            · right
              refine ⟨hgc, hj_eq, fun r => hex (r.val + 1) (by omega) (by omega)⟩
            · left; right
              exact ⟨⟨j, by omega⟩, Finset.mem_univ _, hgc, rfl, hfail⟩
        refine hcov.trans (add_le_add (add_le_add ?_ ?_) ?_)
        -- Case A: first success at `s + 1` (`s : Fin K`)
        · refine (nuX_exists_le _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s _ => ?_
          let predA : ℕ → ℕ → Prop := fun v n =>
            goodCore n ∧ s.val + 1 ≤ marker X Y τ (maxMatch Q c n) n ∧
              isSuccess Q Q₀ c d (s.val + 1) n ∧
              (∀ r : Fin s.val, ¬ isSuccess Q Q₀ c d (r.val + 1) n) ∧
              zVec X τ (s.val + 1) (maxMatch Q c n) (n + c) = v
          have hv_cov : nuX X (fun n => goodCore n ∧ s.val + 1 ≤ marker X Y τ (maxMatch Q c n) n ∧
                isSuccess Q Q₀ c d (s.val + 1) n ∧
                ∀ r : Fin s.val, ¬ isSuccess Q Q₀ c d (r.val + 1) n) ≤
              nuX X (fun n => ∃ v ∈ Finset.Icc 1 X, predA v n) := by
            refine nuX_mono fun n hn1 hnX ⟨hgc, hsj, hsuc, hfail⟩ => ?_
            set m := maxMatch Q c n
            have hsp := maxMatch_spec hgc.1
            set v := zVec X τ (s.val + 1) m (n + c)
            have hv1 : 1 ≤ v := Nat.mul_pos
              (restrictSmooth_pos (fun _ hp => highPrimes_prime hp) m) (smoothPart_pos _ _)
            have hvX : v ≤ X := by
              unfold v zVec; simp only [Nat.add_sub_cancel]
              set dd := restrictSmooth (highPrimes X τ s.val) m
              set ee := smoothPart ⌊yScale X τ (s.val + 1)⌋₊ (n + c)
              have hreg_e : ee ^ 2 ≤ n / dd := hsuc.1.2.2
              have hee : ee ≤ n / dd := le_trans (by nlinarith) hreg_e
              exact (Nat.mul_le_mul_left dd hee).trans ((Nat.mul_div_le n dd).trans hnX)
            exact ⟨v, Finset.mem_Icc.mpr ⟨hv1, hvX⟩, hgc, hsj, hsuc, hfail, rfl⟩
          refine hv_cov.trans ((nuX_exists_le _ _).trans ?_)
          let goodV : ℕ → Prop := fun v => ∃ n, 1 ≤ n ∧ n ≤ X ∧ predA v n
          have hpt : ∀ v ∈ Finset.Icc 1 X,
              nuX X (predA v) ≤ ENNReal.ofReal CA *
                if goodV v then geoWeight (usePrimes X K τ (useA s.val)) v else 0 := by
            intro v _
            by_cases hgv : goodV v
            · simp only [hgv, ↓reduceIte]
              rw [usePrimes_ne_eq_erasePrimes hX1 hτ_pos.le hτ1 s.isLt]
              exact (nuX_mono fun n _ _ h => ⟨h.1.1, h.2.2.1.1, h.2.2.2.2⟩).trans
                (nuX_zVec_le hX hY hτ_pos hτ_big (by omega) s.isLt)
            · rw [nuX_eq_zero fun n hn1 hnX hp => hgv ⟨n, hn1, hnX, hp⟩]; exact bot_le
          refine (Finset.sum_le_sum hpt).trans ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_right (sum_geoWeight_goodV_le hX1 le_rfl hτ_pos.le hτ1 s.isLt.le
            Q Q₀ (useA s.val) (fun _ => true) d goodV fun v _ ⟨n, hn1, hnX, hgc, hsj, hsuc, hfail, hv_eq⟩ => ?_) _
          have hsp := maxMatch_spec hgc.1
          have hnc : 1 ≤ n + c := by omega
          have hm1 : maxMatch Q c n ≠ 0 := by have := hsp.1; omega
          have hv_sm : IsSmooth (usePrimes X K τ (useA s.val)) v := by
            rw [usePrimes_ne_eq_erasePrimes hX1 hτ_pos.le hτ1 s.isLt, ← hv_eq]
            unfold zVec erasePrimes
            exact isSmooth_mul (restrictSmooth_isSmooth (fun _ hp => highPrimes_prime hp) _)
              (smoothPart_isSmooth _ _)
          refine ⟨hv_sm, fun k hmk => ?_⟩
          have htvp : testF Q Q₀ (v * ∏ l : Fin K,
              if s.val ≤ l.val ∧ true = true then evalJump (blockPrimes X τ (l.val + 1)) N (d l) else 1) = true := by
            simpa [hv_eq, dTailFrom, Nat.add_sub_cancel] using hsuc.2
          exact mk_demandOKPair hX hY (by omega) rfl hτ_pos hτ_big hQ₀_le hQ₀_pos s.isLt.le
            (useA s.val) (fun _ => true)
            (fun l hl => by simp [useA]; omega) (fun _ _ => rfl) d k
            hgc.1 hgc.2.2 (by omega) hv_sm
            (fun p hpr => by
              rw [← hv_eq, factorization_zVec_eq hpr, Nat.add_sub_cancel]
              by_cases hph : p ∈ highPrimes X τ s.val
              · have hnot : ¬ p ≤ ⌊yScale X τ (s.val + 1)⌋₊ := fun h =>
                  Finset.disjoint_left.mp (disjoint_high_low hX1 hτ_pos.le (i := s.val + 1) (by omega))
                    (by simpa using hph) (Nat.mem_primesLE.mpr ⟨h, hpr⟩)
                simp only [hph, ↓reduceIte, hnot, add_zero]
                exact (Nat.factorization_le_iff_dvd hm1 (by omega)).mpr hsp.2.2.1 p
              · simp only [hph, ↓reduceIte, zero_add]; split_ifs <;> omega)
            (fun p hpr hpX hgt => by
              rw [← hv_eq, factorization_zVec_eq hpr, Nat.add_sub_cancel]
              have hph : p ∈ highPrimes X τ s.val :=
                Finset.mem_sdiff.mpr ⟨hpX, fun h => by linarith [(Nat.mem_primesLE.mp h).1]⟩
              have hnot : ¬ p ≤ ⌊yScale X τ (s.val + 1)⌋₊ := by
                have := Nat.floor_mono (yScale_anti hX1 hτ_pos.le (show s.val ≤ s.val + 1 by omega))
                omega
              simp [hph, hnot])
            hmk hfail htvp
        -- Case B (mid): no success, marker `j = s.val < K`
        · refine (nuX_exists_le _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hs0 : s.val = 0
          · rw [nuX_eq_zero fun n _ _ h => by have := h.1.2.1; omega]; exact bot_le
          have hs1 : 1 ≤ s.val := Nat.pos_of_ne_zero hs0
          let predB : ℕ → ℕ → Prop := fun m n =>
            goodCore n ∧ marker X Y τ m n = s.val ∧
              (∀ r : Fin s.val, ¬ isSuccess Q Q₀ c d (r.val + 1) n) ∧ maxMatch Q c n = m
          have hm_cov : nuX X (fun n => goodCore n ∧ marker X Y τ (maxMatch Q c n) n = s.val ∧
                ∀ r : Fin s.val, ¬ isSuccess Q Q₀ c d (r.val + 1) n) ≤
              nuX X (fun n => ∃ m ∈ Finset.Icc 1 X, predB m n) :=
            nuX_mono fun n _ hnX ⟨hgc, hm_eq, hfail⟩ => by
              have hsp := maxMatch_spec hgc.1
              exact ⟨maxMatch Q c n, Finset.mem_Icc.mpr ⟨hsp.1, hsp.2.1.trans hnX⟩, hgc, hm_eq, hfail, rfl⟩
          refine hm_cov.trans ((nuX_exists_le _ _).trans ?_)
          let goodV : ℕ → Prop := fun m => ∃ n, 1 ≤ n ∧ n ≤ X ∧ predB m n
          have hpt : ∀ m ∈ Finset.Icc 1 X,
              nuX X (predB m) ≤ ENNReal.ofReal CBmid *
                if goodV m then geoWeight (usePrimes X K τ (fun _ => true)) m else 0 := by
            intro m hmI
            rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmX⟩
            by_cases hgv : goodV m
            · simp only [hgv, ↓reduceIte]
              rw [usePrimes_all_true hX1 hτ_pos.le hτ1]
              exact (nuX_mono fun n _ _ h => ⟨h.1.1, h.2.2.2, h.2.1⟩).trans
                (nuX_marker_mid_le hX hY hτ_pos hs1 s.isLt hm1 hmX)
            · rw [nuX_eq_zero fun n hn1 hnX hp => hgv ⟨n, hn1, hnX, hp⟩]; exact bot_le
          refine (Finset.sum_le_sum hpt).trans ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_right (sum_geoWeight_goodV_le hX1 le_rfl hτ_pos.le hτ1 s.isLt.le
            Q Q₀ (fun _ => true) (useB_D s.val) d goodV fun m hmI ⟨n, _, hnX, hgc, hm_eq, hfail, hmm⟩ => ?_) _
          have hsp := maxMatch_spec hgc.1
          rw [hmm] at hsp
          have hsm : IsSmooth (usePrimes X K τ (fun _ => true)) m := by
            rw [usePrimes_all_true hX1 hτ_pos.le hτ1]
            exact isSmooth_of_le (Finset.mem_Icc.mp hmI).1 (Finset.mem_Icc.mp hmI).2
          refine ⟨hsm, fun k hmk => ?_⟩
          have hprod1 : (∏ l : Fin K, if s.val ≤ l.val ∧ useB_D s.val l = true
              then evalJump (blockPrimes X τ (l.val + 1)) N (d l) else 1) = 1 :=
            Finset.prod_eq_one fun l _ => by simp only [useB_D, decide_eq_true_eq, ite_eq_right_iff]; intro h; omega
          exact mk_demandOKPair hX hY (by omega) rfl hτ_pos hτ_big hQ₀_le hQ₀_pos s.isLt.le
            (fun _ => true) (useB_D s.val)
            (fun _ _ => rfl) (fun l hl => by simp [useB_D, hl]) d k
            hgc.1 hgc.2.2 (by rw [hmm, hm_eq]) hsm
            (fun p _ => (Nat.factorization_le_iff_dvd (by omega) (by have := hgc.1.1; omega)).mpr hsp.2.2.1 p)
            (fun _ _ _ _ => by rw [hmm]) hmk hfail (by rw [hprod1, mul_one]; exact hsp.2.2.2.1)
        -- Case B (last): no success, marker `j = K`
        · let predL : ℕ → ℕ → Prop := fun m n =>
            goodCore n ∧ marker X Y τ m n = K ∧
              (∀ r : Fin K, ¬ isSuccess Q Q₀ c d (r.val + 1) n) ∧ maxMatch Q c n = m
          have hm_cov : nuX X (fun n => goodCore n ∧ marker X Y τ (maxMatch Q c n) n = K ∧
                ∀ r : Fin K, ¬ isSuccess Q Q₀ c d (r.val + 1) n) ≤
              nuX X (fun n => ∃ m ∈ Finset.Icc 1 X, predL m n) :=
            nuX_mono fun n _ hnX ⟨hgc, hm_eq, hfail⟩ => by
              have hsp := maxMatch_spec hgc.1
              exact ⟨maxMatch Q c n, Finset.mem_Icc.mpr ⟨hsp.1, hsp.2.1.trans hnX⟩, hgc, hm_eq, hfail, rfl⟩
          refine hm_cov.trans ((nuX_exists_le _ _).trans ?_)
          let goodV : ℕ → Prop := fun m => ∃ n, 1 ≤ n ∧ n ≤ X ∧ predL m n
          have hpt : ∀ m ∈ Finset.Icc 1 X,
              nuX X (predL m) ≤ ENNReal.ofReal CBlast *
                if goodV m then geoWeight (usePrimes X K τ (fun _ => true)) m else 0 := by
            intro m hmI
            rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmX⟩
            by_cases hgv : goodV m
            · simp only [hgv, ↓reduceIte]
              rw [usePrimes_all_true hX1 hτ_pos.le hτ1]
              exact (nuX_mono fun n _ _ h => ⟨h.1.1, h.2.2.2, h.2.1⟩).trans
                (nuX_marker_last_le hX hY hτ_pos hτ_big hYX hK1 hm1 hmX)
            · rw [nuX_eq_zero fun n hn1 hnX hp => hgv ⟨n, hn1, hnX, hp⟩]; exact bot_le
          refine (Finset.sum_le_sum hpt).trans ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_right (sum_geoWeight_goodV_le hX1 le_rfl hτ_pos.le hτ1 le_rfl
            Q Q₀ (fun _ => true) (useB_D K) d goodV fun m hmI ⟨n, _, _, hgc, hm_eq, hfail, hmm⟩ => ?_) _
          have hsp := maxMatch_spec hgc.1
          rw [hmm] at hsp
          have hsm : IsSmooth (usePrimes X K τ (fun _ => true)) m := by
            rw [usePrimes_all_true hX1 hτ_pos.le hτ1]
            exact isSmooth_of_le (Finset.mem_Icc.mp hmI).1 (Finset.mem_Icc.mp hmI).2
          refine ⟨hsm, fun k hmk => ?_⟩
          have hprod1 : (∏ l : Fin K, if K ≤ l.val ∧ useB_D K l = true
              then evalJump (blockPrimes X τ (l.val + 1)) N (d l) else 1) = 1 :=
            Finset.prod_eq_one fun l _ => by simp only [useB_D, decide_eq_true_eq, ite_eq_right_iff]; intro h; omega
          exact mk_demandOKPair hX hY (by omega) rfl hτ_pos hτ_big hQ₀_le hQ₀_pos le_rfl
            (fun _ => true) (useB_D K)
            (fun _ _ => rfl) (fun l _ => by simp [useB_D]) d k
            hgc.1 hgc.2.2 (by rw [hmm, hm_eq]) hsm
            (fun p _ => (Nat.factorization_le_iff_dvd (by omega) (by have := hgc.1.1; omega)).mpr hsp.2.2.1 p)
            (fun _ _ _ _ => by rw [hmm]) hmk hfail (by rw [hprod1, mul_one]; exact hsp.2.2.2.1)
      -- Average `hcore_d` against `blockPMF δ` and apply `eq7_of_vout`
      have havg_mass : ∀ (s : ℕ) (hs : s ≤ K) (uK uD : Fin K → Bool),
          (∑' d : BlockCfg X K N τ, blockPMF X K N τ δ d * massOf s hs uK uD d) ≤
            ENNReal.ofReal (decayFactor P k₀ s * (c6Sec5 * τ)) := by
        intro s hs uK uD
        have hrew : (∑' d : BlockCfg X K N τ, blockPMF X K N τ δ d * massOf s hs uK uD d) =
            ∑' u₀ : ℕ, ∑' k : BlockCfg X K N τ, ∑' d : BlockCfg X K N τ,
              geoWeight (restPrimes X K τ) u₀ * blockPMF X K N τ (fun _ => 1) k *
                blockPMF X K N τ δ d *
                if demandOKPair s hs k₀ Q Q₀ uK uD u₀ k d then 1 else 0 := by
          unfold massOf
          simp_rw [← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          refine tsum_congr fun u₀ => ?_
          rw [tsum_comm]
          exact tsum_congr fun k => tsum_congr fun d => by ring
        rw [hrew, ENNReal.ofReal_mul (decayFactor_nonneg hP0 k₀ s)]
        exact eq7_of_vout hX hY le_rfl rfl hQ₀_le hQ₀_pos hτ_eq hτ_pos hτ1 hs hk0_pos uK uD
      have hcore_le : nuX X goodCore ≤
          ENNReal.ofReal ((CA + CBmid) * (P + 2 * (k₀ : ℝ)) * (c6Sec5 * τ) +
            CBlast * decayFactor P k₀ K * (c6Sec5 * τ)) := by
        have h1 : nuX X goodCore = ∑' d : BlockCfg X K N τ, blockPMF X K N τ δ d * nuX X goodCore := by
          rw [ENNReal.tsum_mul_right, tsum_blockPMF_eq_one X K N τ hδ0, one_mul]
        rw [h1]
        have h2 := tsum_le_tsum (fun d => mul_le_mul_right (hcore_d d) (blockPMF X K N τ δ d))
          
        refine h2.trans ?_
        simp_rw [mul_add, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, ← mul_assoc, Finset.mul_sum]
        have hsum_fin : ∀ (C : ℝ) (f : Fin K → BlockCfg X K N τ → ℝ≥0∞),
            (∑' d, ∑ s : Fin K, blockPMF X K N τ δ d * ENNReal.ofReal C * f s d) =
            ENNReal.ofReal C * ∑ s : Fin K, ∑' d, blockPMF X K N τ δ d * f s d := by
          intro C f
          rw [tsum_finset_sum_ennreal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun d => by ring
        rw [hsum_fin, hsum_fin]
        have hlast_rw : (∑' d, blockPMF X K N τ δ d * ENNReal.ofReal CBlast *
              massOf K le_rfl (fun _ => true) (useB_D K) d) =
            ENNReal.ofReal CBlast * ∑' d, blockPMF X K N τ δ d *
              massOf K le_rfl (fun _ => true) (useB_D K) d := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun d => by ring
        rw [hlast_rw]
        have hsd_fin : ∑ s : Fin K, ENNReal.ofReal (decayFactor P k₀ s.val * (c6Sec5 * τ)) ≤
            ENNReal.ofReal ((P + 2 * (k₀ : ℝ)) * (c6Sec5 * τ)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => mul_nonneg (decayFactor_nonneg hP0 k₀ s.val)
            (mul_nonneg c6Sec5_pos.le hτ_pos.le)), ← Finset.sum_mul,
            Fin.sum_univ_eq_sum_range (fun s => decayFactor P k₀ s)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (mul_nonneg c6Sec5_pos.le hτ_pos.le))
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ K))
            (fun s _ _ => decayFactor_nonneg hP0 k₀ s)).trans (sum_decayFactor_le hP0 k₀ K)
        have hA_b : ENNReal.ofReal CA * ∑ s : Fin K, ∑' d, blockPMF X K N τ δ d *
              massOf s.val s.isLt.le (useA s.val) (fun _ => true) d ≤
            ENNReal.ofReal (CA * (P + 2 * (k₀ : ℝ)) * (c6Sec5 * τ)) := by
          refine (mul_le_mul_right ((Finset.sum_le_sum fun s _ => havg_mass s.val s.isLt.le _ _).trans hsd_fin) _).trans ?_
          rw [← ENNReal.ofReal_mul (by unfold CA; positivity)]; exact le_of_eq (congrArg ENNReal.ofReal (by ring))
        have hB_b : ENNReal.ofReal CBmid * ∑ s : Fin K, ∑' d, blockPMF X K N τ δ d *
              massOf s.val s.isLt.le (fun _ => true) (useB_D s.val) d ≤
            ENNReal.ofReal (CBmid * (P + 2 * (k₀ : ℝ)) * (c6Sec5 * τ)) := by
          refine (mul_le_mul_right ((Finset.sum_le_sum fun s _ => havg_mass s.val s.isLt.le _ _).trans hsd_fin) _).trans ?_
          rw [← ENNReal.ofReal_mul (by unfold CBmid; linarith [logR_pos])]; exact le_of_eq (congrArg ENNReal.ofReal (by ring))
        have hL_b : ENNReal.ofReal CBlast * ∑' d, blockPMF X K N τ δ d *
              massOf K le_rfl (fun _ => true) (useB_D K) d ≤
            ENNReal.ofReal (CBlast * decayFactor P k₀ K * (c6Sec5 * τ)) := by
          refine (mul_le_mul_right (havg_mass K le_rfl _ _) _).trans ?_
          rw [← ENNReal.ofReal_mul (by unfold CBlast; have := logR_pos; positivity)]; exact le_of_eq (congrArg ENNReal.ofReal (by ring))
        refine (add_le_add (add_le_add hA_b hB_b) hL_b).trans ?_
        rw [← ENNReal.ofReal_add (by unfold CA; have := c6Sec5_pos; positivity)
            (by unfold CBmid; have := logR_pos; have := c6Sec5_pos; positivity),
          ← ENNReal.ofReal_add (by unfold CA CBmid; have := logR_pos; have := c6Sec5_pos; positivity)
            (by unfold CBlast; have := logR_pos; have := c6Sec5_pos; have := decayFactor_nonneg hP0 k₀ K; positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
      -- Combine peeled terms + core bound
      have hm0_b : nuX X (fun n => inTail Q Q₀ c n ∧ marker X Y τ (maxMatch Q c n) n = 0) ≤
          ENNReal.ofReal (2949120 * τ * L) := by
        refine (nuX_marker_zero_le hX hY hτ_pos hτ_big hK1).trans ?_
        change _ * τE ≤ _; rw [hτ_eq, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by linarith)]
        exact le_of_eq (congrArg ENNReal.ofReal (by ring))
      have hb4_b : nuX X (fun n => inTail Q Q₀ c n ∧ badSec4 X Y c k₀ Q τ n) ≤
          ENNReal.ofReal (2 * c4Sec4 * τ * L) := by
        refine (nuX_badSec4_le hX hY hτ_pos hτ_big hk0_pos hK1).trans ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have hc4_nn : 0 ≤ c4Sec4 := by unfold c4Sec4 cHighConst; positivity
        have h1 : c4Sec4 * (τ + Real.exp (-c1Sec4 * (k₀ : ℝ))) ≤ 2 * c4Sec4 * τ := by nlinarith
        have h2 : 2 * c4Sec4 * τ ≤ 2 * c4Sec4 * τ * L := le_mul_of_one_le_right (by positivity) hL_ge
        exact h1.trans h2
      refine hpeel.trans ((add_le_add (add_le_add hm0_b hb4_b) hcore_le).trans ?_)
      have hCA_nn : 0 ≤ CA := by unfold CA; positivity
      have hCB_nn : 0 ≤ CBmid := by unfold CBmid; linarith [logR_pos]
      have hCBl_nn : 0 ≤ CBlast := by unfold CBlast; have := logR_pos; positivity
      have hc4_nn : 0 ≤ c4Sec4 := by unfold c4Sec4 cHighConst; positivity
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by
          have := c6Sec5_pos; have := decayFactor_nonneg hP0 k₀ K; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum_k0 : P + 2 * (k₀ : ℝ) ≤ (7 / c1Sec4) * ((AConst + 1) * L) := by
        have h1 : P + 2 * (k₀ : ℝ) ≤ (7 / c1Sec4) * P := by
          have h1c : 1 ≤ 1 / c1Sec4 := one_le_one_div hc1_pos hc1_le
          have hP1 : P ≤ (1 / c1Sec4) * P := by nlinarith
          have hadd : (1 / c1Sec4) * P + 2 * ((3 / c1Sec4) * P) = (7 / c1Sec4) * P := by ring
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hP_le_AL (by positivity))
      have hlast_k0 : CBlast * decayFactor P k₀ K ≤
          737280 * (4 + 4 * logR) * ((4 / c1Sec4) * ((AConst + 1) * L)) := by
        unfold CBlast
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith [logR_pos])
        refine (last_decayFactor_le hP0 k₀ K).trans ?_
        have h1 : P + (k₀ : ℝ) ≤ (4 / c1Sec4) * P := by
          have h1c : 1 ≤ 1 / c1Sec4 := one_le_one_div hc1_pos hc1_le
          have hP1 : P ≤ (1 / c1Sec4) * P := by nlinarith
          have hadd : (1 / c1Sec4) * P + (3 / c1Sec4) * P = (4 / c1Sec4) * P := by ring
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hP_le_AL (by positivity))
      have hterm1 : (CA + CBmid) * (P + 2 * (k₀ : ℝ)) * (c6Sec5 * τ) ≤
          (CA + CBmid) * (7 / c1Sec4) * (AConst + 1) * c6Sec5 * (τ * L) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_k0 (add_nonneg hCA_nn hCB_nn))
          (mul_nonneg c6Sec5_pos.le hτ_pos.le)
        linarith
      have hterm2 : CBlast * decayFactor P k₀ K * (c6Sec5 * τ) ≤
          737280 * (4 + 4 * logR) * (4 / c1Sec4) * (AConst + 1) * c6Sec5 * (τ * L) := by
        have := mul_le_mul_of_nonneg_right hlast_k0 (mul_nonneg c6Sec5_pos.le hτ_pos.le)
        linarith
      have hC_ge : 2949120 + 2 * c4Sec4 +
          (CA + CBmid) * (7 / c1Sec4) * (AConst + 1) * c6Sec5 +
          737280 * (4 + 4 * logR) * (4 / c1Sec4) * (AConst + 1) * c6Sec5 ≤ cMainConst :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hτL : 0 ≤ τ * L := by positivity
      nlinarith
  · push Not at hτ_big
    refine (nuX_le_three hX _).trans ?_
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    have hC : 300 ≤ cMainConst := le_max_left _ _
    have h1 : 3 ≤ 300 * τ := by linarith
    have h2 : 300 * τ ≤ cMainConst * τ := by nlinarith
    have h3 : cMainConst * τ ≤ cMainConst * τ * L := by nlinarith
    exact h1.trans (h2.trans h3)

end Erdos25Sec6
