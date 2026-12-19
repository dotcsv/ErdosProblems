/-
Copyright 2026 Formalization of Erdős Problem 25 Submission 9sdnbe (Section 5: Poisson Thinning).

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
public import Erdos25Sdnbe.Prob
public import Erdos25Sdnbe.Geo
public import Erdos25Sdnbe.Model
public import Erdos25Sdnbe.Regularity
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 & 6 Infrastructure: Poisson Jumps, `L²` Cauchy–Schwarz `(8)`, and Splitting

Truncated Poisson jump configurations (Gap 5), `δ_l = l^{-3/4}` (`deltaVal9`), `L²` likelihood
ratio bound `exp(3 * lambdaMax)`, AM-GM Cauchy–Schwarz inequality `(8)`, stretched-exponential
decay `decayFactor9 s = exp(-γ s^{1/4} / 2)` (with `s^{-m}` bounds), predicate-generic
supermartingale splitting bound `eq7_split_step`, and `tsum_fewHS_le`.
-/

@[expose] public section

open scoped BigOperators ENNReal Classical
open Erdos25Arith Erdos25Smooth Erdos25Prob Erdos25Geo Erdos25SdnbeSieve Erdos25SdnbeModel Erdos25SdnbeRegularity

namespace Erdos25SdnbePoisson

set_option maxHeartbeats 800000

lemma tsum_finset_pi {ι : Type} [DecidableEq ι] {α : ι → Type} (I : Finset ι)
    (f : ∀ i : ι, α i → ℝ≥0∞) :
    (∑' κ : (∀ i : I, α i), ∏ i : I, f i (κ i)) = ∏ i ∈ I, ∑' x : α i, f i x := by
  induction I using Finset.induction_on with
  | empty =>
    let d : ∀ i : (∅ : Finset ι), α i := fun i => absurd i.prop (Finset.notMem_empty _)
    rw [tsum_eq_single d (fun κ hκ => absurd (funext fun i => absurd i.prop (Finset.notMem_empty _)) hκ)]
    simp
  | insert a s ha ih =>
    let e : (α a × (∀ i : (s : Finset ι), α i)) ≃ (∀ i : (insert a s : Finset ι), α i) :=
      { toFun := fun p i =>
          if h : i.val = a then cast (congrArg α h.symm) p.1
          else p.2 ⟨i.val, (Finset.mem_insert.mp i.prop).resolve_left h⟩
        invFun := fun κ =>
          (κ ⟨a, Finset.mem_insert_self a s⟩, fun i => κ ⟨i.val, Finset.mem_insert_of_mem i.prop⟩)
        left_inv := fun ⟨x, g⟩ => by
          ext
          · simp
          · rename_i i
            have hne : i.val ≠ a := fun h => ha (h ▸ i.prop)
            simp [hne]
        right_inv := fun κ => by
          funext i
          by_cases h : i.val = a
          · rcases i with ⟨v, hv⟩; dsimp only at h; subst h; simp
          · simp [h] }
    rw [← e.tsum_eq, tsum_prod', Finset.prod_insert ha, ← ih]
    have hprod : ∀ (x : α a) (g : ∀ i : (s : Finset ι), α i),
        (∏ i : (insert a s : Finset ι), f i (e (x, g) i)) = f a x * ∏ i : (s : Finset ι), f i (g i) := by
      intro x g
      let a' : (insert a s : Finset ι) := ⟨a, Finset.mem_insert_self a s⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a')]
      congr 1
      · simp [e, a']
      · refine Finset.prod_bij (fun i _ => ⟨i.val, Finset.mem_insert_of_mem i.prop⟩) ?_ ?_ ?_ ?_ |>.symm
        · intro i _
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro heq
          have hv : i.val = a := congrArg (fun z : (insert a s : Finset ι) => z.val) heq
          exact ha (hv ▸ i.prop)
        · intro i _ j _ heq
          exact Subtype.ext (congrArg (fun z : (insert a s : Finset ι) => z.val) heq)
        · intro j hj
          rcases Finset.mem_erase.mp hj with ⟨hne, _⟩
          have hne' : j.val ≠ a := fun h => hne (Subtype.ext h)
          exact ⟨⟨j.val, (Finset.mem_insert.mp j.prop).resolve_left hne'⟩, Finset.mem_univ _, Subtype.ext rfl⟩
        · intro i _
          have hne : i.val ≠ a := fun h => ha (h ▸ i.prop)
          simp [e, hne]
    simp_rw [hprod, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

lemma tsum_fintype_pi {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type}
    (f : ∀ i : ι, α i → ℝ≥0∞) :
    (∑' κ : ∀ i : ι, α i, ∏ i : ι, f i (κ i)) = ∏ i : ι, ∑' x : α i, f i x := by
  let e : (∀ i : (Finset.univ : Finset ι), α i) ≃ (∀ i : ι, α i) :=
    { toFun := fun κ i => κ ⟨i, Finset.mem_univ i⟩
      invFun := fun κ i => κ i.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq]
  have h1 : ∀ κ : (∀ i : (Finset.univ : Finset ι), α i),
      (∏ i : ι, f i (e κ i)) = ∏ i : (Finset.univ : Finset ι), f i.val (κ i) := fun κ => by
    refine Finset.prod_bij (fun i _ => ⟨i, Finset.mem_univ i⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro j _; exact ⟨j.val, Finset.mem_univ _, Subtype.ext rfl⟩
    · intro _ _; rfl
  simp_rw [h1]
  exact tsum_finset_pi Finset.univ f

lemma tsum_pi_subtype {ι : Type} {α : ι → Type} (p : ι → Prop) [DecidablePred p]
    (g : (∀ i, α i) → ℝ≥0∞) :
    (∑' κ : ∀ i, α i, g κ) =
      ∑' κ₁ : (∀ i : {i // p i}, α i), ∑' κ₂ : (∀ i : {i // ¬ p i}, α i),
        g (fun i => if h : p i then κ₁ ⟨i, h⟩ else κ₂ ⟨i, h⟩) := by
  let e := Equiv.piEquivPiSubtypeProd p α
  rw [← e.symm.tsum_eq, tsum_prod']
  rfl

lemma tsum_conv_pi {ι : Type} [Fintype ι] [DecidableEq ι] (g : (ι → ℕ) → (ι → ℕ) → ℝ≥0∞) :
    (∑' k : ι → ℕ, ∑' d : ι → ℕ, g k d) =
      ∑' c : ι → ℕ, ∑ ω : (∀ i : ι, Fin (c i + 1)),
        g (fun i => (ω i).val) (fun i => c i - (ω i).val) := by
  let e : ((ι → ℕ) × (ι → ℕ)) ≃ (Σ c : ι → ℕ, ∀ i : ι, Fin (c i + 1)) :=
    { toFun := fun p => ⟨fun i => p.1 i + p.2 i, fun i => ⟨p.1 i, by dsimp; omega⟩⟩
      invFun := fun q => (fun i => (q.2 i).val, fun i => q.1 i - (q.2 i).val)
      left_inv := fun ⟨k, d⟩ => by
        ext i <;> simp
      right_inv := fun ⟨c, ω⟩ => by
        have hc : (fun i => (ω i).val + (c i - (ω i).val)) = c :=
          funext fun i => Nat.add_sub_of_le (Nat.lt_succ_iff.mp (ω i).isLt)
        refine Sigma.ext hc ?_
        refine Function.hfunext rfl fun i₁ i₂ hi => ?_
        subst hi
        exact (Fin.heq_ext_iff (congrArg (· + 1) (congrFun hc i₁))).mpr rfl }
  rw [← tsum_prod' (f := fun p : (ι → ℕ) × (ι → ℕ) => g p.1 p.2),
    ← e.symm.tsum_eq, tsum_sigma']
  refine tsum_congr fun c => ?_
  exact tsum_fintype _

lemma tsum_conv_blocks {s : ℕ} {ι : Fin s → Type} [∀ r, Fintype (ι r)] [∀ r, DecidableEq (ι r)]
    (g : (∀ r, ι r → ℕ) → (∀ r, ι r → ℕ) → ℝ≥0∞) :
    (∑' k : (∀ r, ι r → ℕ), ∑' d : (∀ r, ι r → ℕ), g k d) =
      ∑' c : (∀ r, ι r → ℕ), ∑ ω : (∀ r, ∀ e : ι r, Fin (c r e + 1)),
        g (fun r e => (ω r e).val) (fun r e => c r e - (ω r e).val) := by
  let e : ((∀ r, ι r → ℕ) × (∀ r, ι r → ℕ)) ≃
      (Σ c : (∀ r, ι r → ℕ), ∀ r, ∀ x : ι r, Fin (c r x + 1)) :=
    { toFun := fun p => ⟨fun r x => p.1 r x + p.2 r x, fun r x => ⟨p.1 r x, by dsimp; omega⟩⟩
      invFun := fun q => (fun r x => (q.2 r x).val, fun r x => q.1 r x - (q.2 r x).val)
      left_inv := fun ⟨k, d⟩ => by
        ext r x <;> simp
      right_inv := fun ⟨c, ω⟩ => by
        have hc : (fun r x => (ω r x).val + (c r x - (ω r x).val)) = c :=
          funext fun r => funext fun x => Nat.add_sub_of_le (Nat.lt_succ_iff.mp (ω r x).isLt)
        refine Sigma.ext hc ?_
        refine Function.hfunext rfl fun r₁ r₂ hr => ?_
        subst hr
        refine Function.hfunext rfl fun x₁ x₂ hx => ?_
        subst hx
        exact (Fin.heq_ext_iff (congrArg (· + 1) (congrFun (congrFun hc r₁) x₁))).mpr rfl }
  rw [← tsum_prod' (f := fun p : (∀ r, ι r → ℕ) × (∀ r, ι r → ℕ) => g p.1 p.2),
    ← e.symm.tsum_eq, tsum_sigma']
  refine tsum_congr fun c => ?_
  exact tsum_fintype _

lemma tsum_eval_split {α : Type} (F : α → ℕ) (g : α → ℝ≥0∞) (h : ℕ → ℝ≥0∞) :
    (∑' x : α, g x * h (F x)) = ∑' v : ℕ, (∑' x : α, if F x = v then g x else 0) * h v := by
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (F x)]
  · simp
  · intro v hv; simp [Ne.symm hv]

lemma tsum_fin_prod_eq_fintype {s : ℕ} {α : Fin s → Type} (f : ∀ r : Fin s, α r → ℝ≥0∞) :
    (∑' κ : ∀ r : Fin s, α r, ∏ r : Fin s, f r (κ r)) = ∏ r : Fin s, ∑' x : α r, f r x :=
  tsum_fintype_pi f

/-! ### 2. Truncated Poisson jump-count model and comparison with `geoWeight` -/

noncomputable def jumpRate {N : ℕ} (p : ℕ) (a : Fin N) : ℝ :=
  (((a.val + 1 : ℕ) : ℝ) * (p : ℝ) ^ (a.val + 1))⁻¹

lemma jumpRate_nonneg {N : ℕ} (p : ℕ) (a : Fin N) : 0 ≤ jumpRate p a := by
  unfold jumpRate; positivity

abbrev JumpCfg (S : Finset ℕ) (N : ℕ) : Type := ↥S × Fin N → ℕ

def evalJump (S : Finset ℕ) (N : ℕ) (κ : JumpCfg S N) : ℕ :=
  ∏ p : S, p.val ^ jumpSum N (fun a => κ (p, a))

noncomputable def jumpPMF (S : Finset ℕ) (N : ℕ) (δ : ℕ → ℝ) (κ : JumpCfg S N) : ℝ≥0∞ :=
  ∏ e : ↥S × Fin N, ENNReal.ofReal (poisPMF (δ e.1.val * jumpRate e.1.val e.2) (κ e))

noncomputable def primeJumpPMF (p N : ℕ) (k : Fin N → ℕ) : ℝ≥0∞ :=
  ∏ a : Fin N, ENNReal.ofReal (poisPMF (jumpRate p a) (k a))

noncomputable def jumpMarg (S : Finset ℕ) (N v : ℕ) : ℝ≥0∞ :=
  ∑' κ : JumpCfg S N, if evalJump S N κ = v then jumpPMF S N (fun _ => 1) κ else 0

lemma evalJump_pos {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (N : ℕ) (κ : JumpCfg S N) :
    0 < evalJump S N κ :=
  Finset.prod_pos fun p _ => pow_pos (hS p.val p.prop).pos _

lemma evalJump_add (S : Finset ℕ) (N : ℕ) (κ₁ κ₂ : JumpCfg S N) :
    evalJump S N (fun e => κ₁ e + κ₂ e) = evalJump S N κ₁ * evalJump S N κ₂ := by
  unfold evalJump
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_add]; congr 1
  unfold jumpSum; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma factorization_evalJump {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (N : ℕ)
    (κ : JumpCfg S N) (q : ℕ) :
    (evalJump S N κ).factorization q =
      if h : q ∈ S then jumpSum N (fun a => κ (⟨q, h⟩, a)) else 0 := by
  unfold evalJump
  rw [Nat.factorization_prod (fun p _ => (pow_pos (hS p.val p.prop).pos _).ne')]
  change (FunLike.evalAddMonoidHom (ℕ →₀ ℕ) q) (∑ x : S, (x.val ^ jumpSum N fun a => κ (x, a)).factorization) = _
  rw [map_sum]
  simp only [FunLike.evalAddMonoidHom_apply]
  by_cases hq : q ∈ S
  · simp only [hq, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨q, hq⟩]
    · simp [(hS q hq).factorization]
    · intro p _ hpne
      have hne : q ≠ p.val := fun h => hpne (Subtype.ext h.symm)
      simp [(hS p.val p.prop).factorization, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hq, ↓reduceDIte]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hne : q ≠ p.val := fun h => hq (h ▸ p.prop)
    simp [(hS p.val p.prop).factorization, hne]

lemma evalJump_isSmooth {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (N : ℕ) (κ : JumpCfg S N) :
    IsSmooth S (evalJump S N κ) := by
  refine ⟨evalJump_pos hS N κ, fun q hq => ?_⟩
  by_contra hnot
  have h0 : (evalJump S N κ).factorization q = 0 := by
    simp only [factorization_evalJump hS, hnot, ↓reduceDIte]
  have hpos := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
    (evalJump_pos hS N κ).ne' (Nat.dvd_of_mem_primeFactors hq)
  omega

lemma evalJump_eq_iff {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (N : ℕ)
    (κ : JumpCfg S N) (v : ℕ) :
    evalJump S N κ = v ↔ IsSmooth S v ∧ ∀ p : S, jumpSum N (fun a => κ (p, a)) = v.factorization p.val := by
  constructor
  · rintro rfl
    refine ⟨evalJump_isSmooth hS N κ, fun p => ?_⟩
    simp only [factorization_evalJump hS, p.prop, ↓reduceDIte]
  · rintro ⟨hv, hfac⟩
    rw [← Nat.factorization_inj (evalJump_pos hS N κ).ne' hv.1.ne']
    ext q
    rw [factorization_evalJump hS]
    by_cases hq : q ∈ S
    · simp only [hq, ↓reduceDIte]; exact hfac ⟨q, hq⟩
    · simp only [hq, ↓reduceDIte]; exact (factorization_eq_zero_of_not_mem hv hq).symm

lemma evalJump_singleton_zero_eq_one {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {N p₀ : ℕ} (hN : 0 < N) (hp₀ : p₀ ∈ S) {κ : JumpCfg S N}
    (heq : evalJump S N κ = p₀) :
    κ (⟨p₀, hp₀⟩, ⟨0, hN⟩) = 1 := by
  have hfac := ((evalJump_eq_iff hS N κ p₀).mp heq).2 ⟨p₀, hp₀⟩
  rw [(hS p₀ hp₀).factorization, Finsupp.single_eq_same] at hfac
  unfold jumpSum at hfac; dsimp only at hfac
  have hle : 1 * κ (⟨p₀, hp₀⟩, ⟨0, hN⟩) ≤
      ∑ a : Fin N, (a.val + 1) * κ (⟨p₀, hp₀⟩, a) :=
    Finset.single_le_sum (f := fun a : Fin N => (a.val + 1) * κ (⟨p₀, hp₀⟩, a))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, hN⟩)
  have hge : 1 ≤ κ (⟨p₀, hp₀⟩, ⟨0, hN⟩) := by
    by_contra h0; push Not at h0
    have hz : κ (⟨p₀, hp₀⟩, ⟨0, hN⟩) = 0 := by omega
    have h2dvd : 2 ∣ ∑ a : Fin N, (a.val + 1) * κ (⟨p₀, hp₀⟩, a) ∨
        ∃ a : Fin N, a.val ≥ 1 ∧ κ (⟨p₀, hp₀⟩, a) ≥ 1 := by
      by_cases hex : ∃ a : Fin N, a.val ≥ 1 ∧ κ (⟨p₀, hp₀⟩, a) ≥ 1
      · exact Or.inr hex
      · left; push Not at hex
        have : ∑ a : Fin N, (a.val + 1) * κ (⟨p₀, hp₀⟩, a) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          by_cases ha : a.val = 0
          · have ha0 : a = ⟨0, hN⟩ := Fin.ext ha
            rw [ha0, hz, mul_zero]
          · have ha_lt := hex a (by omega)
            have ha_z : κ (⟨p₀, hp₀⟩, a) = 0 := by omega
            rw [ha_z, mul_zero]
        rw [this]; exact dvd_zero 2
    rcases h2dvd with h2 | ⟨a, ha1, hka⟩
    · rw [hfac] at h2; omega
    · have hle2 : (a.val + 1) * κ (⟨p₀, hp₀⟩, a) ≤ ∑ b : Fin N, (b.val + 1) * κ (⟨p₀, hp₀⟩, b) :=
        Finset.single_le_sum (f := fun b : Fin N => (b.val + 1) * κ (⟨p₀, hp₀⟩, b))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      have : 2 ≤ (a.val + 1) * κ (⟨p₀, hp₀⟩, a) := by nlinarith
      omega
  omega

lemma primeJumpPMF_eq_real (p N : ℕ) (k : Fin N → ℕ) :
    primeJumpPMF p N k =
      ENNReal.ofReal (Real.exp (-primeRateSum p N) * ((p : ℝ)⁻¹) ^ jumpSum N k * jumpCoeff N k) := by
  unfold primeJumpPMF
  rw [← ENNReal.ofReal_prod_of_nonneg (fun a _ => poisPMF_nonneg (jumpRate_nonneg p a) (k a))]
  congr 1
  unfold poisPMF primeRateSum jumpSum jumpCoeff jumpRate
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Finset.sum_neg_distrib, Real.exp_sum,
    ← Finset.prod_pow_eq_pow_sum]
  have hpow : ∀ a : Fin N, ((((a.val + 1 : ℕ) : ℝ) * (p : ℝ) ^ (a.val + 1))⁻¹) ^ k a =
      (((a.val + 1 : ℕ) : ℝ)⁻¹ ^ k a) * ((p : ℝ)⁻¹) ^ ((a.val + 1) * k a) := fun a => by
    rw [mul_inv, mul_pow, ← inv_pow (p : ℝ) (a.val + 1), ← pow_mul]
  simp_rw [hpow, Finset.prod_mul_distrib, Finset.prod_div_distrib]
  ring

lemma tsum_primeJumpPMF_eq_cycleWeight (p N v : ℕ) :
    (∑' k : Fin N → ℕ, if jumpSum N k = v then primeJumpPMF p N k else 0) =
      ENNReal.ofReal (Real.exp (-primeRateSum p N) * ((p : ℝ)⁻¹) ^ v * cycleWeight N v) := by
  let S_fin : Finset (Fin N → ℕ) :=
    (Finset.univ : Finset (Fin N → Fin (v + 1))).image (fun f a => (f a).val)
  rw [tsum_eq_sum (s := S_fin)]
  · rw [Finset.sum_image]
    · simp_rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, primeJumpPMF_eq_real]
      unfold cycleWeight
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (jumpCoeff_nonneg N _))]
      congr 1
      rw [Finset.mul_sum]
      simp_rw [mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    · intro f _ g _ hfg; funext a; exact Fin.ext (congrFun hfg a)
  · intro k hk
    split_ifs with hsum
    · exfalso; apply hk
      refine Finset.mem_image.mpr ⟨fun a => ⟨k a, ?_⟩, Finset.mem_univ _, rfl⟩
      have hle : (a.val + 1) * k a ≤ jumpSum N k :=
        Finset.single_le_sum (f := fun b : Fin N => (b.val + 1) * k b)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      have : k a ≤ (a.val + 1) * k a := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · rfl

lemma tsum_primeJumpPMF_bounds {p N v : ℕ} (hp : Nat.Prime p) :
    (v ≤ N → geoProb p v ≤ ∑' k : Fin N → ℕ, if jumpSum N k = v then primeJumpPMF p N k else 0) ∧
    (∑' k : Fin N → ℕ, if jumpSum N k = v then primeJumpPMF p N k else 0) ≤
      ENNReal.ofReal (Real.exp (2 * ((p : ℝ)⁻¹) ^ (N + 1))) * geoProb p v := by
  rw [tsum_primeJumpPMF_eq_cycleWeight]
  have hb := exp_neg_primeRateSum_bounds p N hp.two_le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1mp : 0 ≤ 1 - (p : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have hpk : 0 ≤ ((p : ℝ)⁻¹) ^ v := by positivity
  unfold geoProb
  constructor
  · intro hv
    rw [cycleWeight_eq_one N v hv, mul_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb.1 hpk)
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcw := cycleWeight_le_one N v
    have h1 : Real.exp (-primeRateSum p N) * ((p : ℝ)⁻¹) ^ v * cycleWeight N v ≤
        Real.exp (-primeRateSum p N) * ((p : ℝ)⁻¹) ^ v * 1 :=
      mul_le_mul_of_nonneg_left hcw (mul_nonneg (Real.exp_pos _).le hpk)
    have h2 : Real.exp (-primeRateSum p N) * ((p : ℝ)⁻¹) ^ v ≤
        Real.exp (2 * ((p : ℝ)⁻¹) ^ (N + 1)) * ((1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ v) := by
      have := mul_le_mul_of_nonneg_right hb.2 hpk
      linarith
    linarith

lemma jumpMarg_eq_prod {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (N v : ℕ) (hv : IsSmooth S v) :
    jumpMarg S N v =
      ∏ p : S, ∑' k : Fin N → ℕ, if jumpSum N k = v.factorization p.val then primeJumpPMF p.val N k else 0 := by
  unfold jumpMarg
  let e : (∀ p : S, Fin N → ℕ) ≃ JumpCfg S N :=
    { toFun := fun f x => f x.1 x.2
      invFun := fun κ p a => κ (p, a)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq]
  have hrew : ∀ f : (∀ p : S, Fin N → ℕ),
      (if evalJump S N (e f) = v then jumpPMF S N (fun _ => 1) (e f) else 0) =
        ∏ p : S, if jumpSum N (f p) = v.factorization p.val then primeJumpPMF p.val N (f p) else 0 := by
    intro f
    by_cases hall : ∀ p : S, jumpSum N (f p) = v.factorization p.val
    · have heq : evalJump S N (e f) = v := (evalJump_eq_iff hS N (e f) v).mpr ⟨hv, hall⟩
      simp only [heq, hall, ↓reduceIte]
      unfold jumpPMF primeJumpPMF
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun a _ => by simp [e]
    · have hne : evalJump S N (e f) ≠ v := fun h => hall ((evalJump_eq_iff hS N (e f) v).mp h).2
      simp only [hne, ↓reduceIte]
      push Not at hall
      rcases hall with ⟨p, hp⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp])).symm
  simp_rw [hrew]
  exact tsum_fintype_pi (α := fun _ : S => Fin N → ℕ)
    (fun p k => if jumpSum N k = v.factorization p.val then primeJumpPMF p.val N k else 0)

lemma tsum_jumpPMF {S : Finset ℕ} (N : ℕ) {δ : ℕ → ℝ} (hδ : ∀ p ∈ S, 0 ≤ δ p) :
    ∑' κ : JumpCfg S N, jumpPMF S N δ κ = 1 := by
  unfold jumpPMF
  rw [tsum_fintype_pi (α := fun _ : ↥S × Fin N => ℕ)
    (fun e k => ENNReal.ofReal (poisPMF (δ e.1.val * jumpRate e.1.val e.2) k))]
  refine Finset.prod_eq_one fun e _ => ?_
  have hr : 0 ≤ δ e.1.val * jumpRate e.1.val e.2 := mul_nonneg (hδ _ e.1.prop) (jumpRate_nonneg _ _)
  have hhs := hasSum_poisPMF (δ e.1.val * jumpRate e.1.val e.2)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => poisPMF_nonneg hr k) hhs.summable, hhs.tsum_eq,
    ENNReal.ofReal_one]

lemma geoWeight_le_jumpMarg {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {N v : ℕ}
    (hvN : ∀ p ∈ S, v.factorization p ≤ N) :
    geoWeight S v ≤ jumpMarg S N v := by
  classical
  unfold geoWeight
  by_cases hv : IsSmooth S v
  · simp only [hv, ↓reduceIte]
    rw [jumpMarg_eq_prod hS N v hv, ← Finset.prod_coe_sort S]
    exact Finset.prod_le_prod fun p _ => (tsum_primeJumpPMF_bounds (hS p.val p.prop)).1 (hvN p.val p.prop)
  · simp only [hv, ↓reduceIte]; exact bot_le

lemma jumpMarg_le_geoWeight {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (N v : ℕ) :
    jumpMarg S N v ≤
      ENNReal.ofReal (Real.exp (∑ p ∈ S, 2 * ((p : ℝ)⁻¹) ^ (N + 1))) * geoWeight S v := by
  classical
  by_cases hv : IsSmooth S v
  · rw [jumpMarg_eq_prod hS N v hv, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    unfold geoWeight; simp only [hv, ↓reduceIte]
    rw [← Finset.prod_coe_sort S (fun p => ENNReal.ofReal (Real.exp (2 * ((p : ℝ)⁻¹) ^ (N + 1)))),
      ← Finset.prod_coe_sort S (fun p => geoProb p (v.factorization p)), ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun p _ => (tsum_primeJumpPMF_bounds (hS p.val p.prop)).2
  · unfold jumpMarg
    have h0 : (∑' κ : JumpCfg S N, if evalJump S N κ = v then jumpPMF S N (fun _ => 1) κ else 0) = 0 :=
      tsum_eq_zero_iff.mpr fun κ => by
        have hne : evalJump S N κ ≠ v := by rintro rfl; exact hv (evalJump_isSmooth hS N κ)
        simp [hne]
    rw [h0]; exact bot_le

lemma sum_tail_rate_le_one {S : Finset ℕ} {X N : ℕ} (hSX : S ⊆ Nat.primesLE X) (hXN : X + 1 ≤ N) :
    ∑ p ∈ S, 2 * ((p : ℝ)⁻¹) ^ (N + 1) ≤ 1 := by
  have hcard : S.card ≤ X + 1 := by
    have hsub : S ⊆ Finset.range (X + 1) := fun p hp =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (hSX hp)).1)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hterm : ∀ p ∈ S, 2 * ((p : ℝ)⁻¹) ^ (N + 1) ≤ ((2 ^ (X + 1) : ℕ) : ℝ)⁻¹ := fun p hp => by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp (hSX hp)).2.two_le
    have h1 : ((p : ℝ)⁻¹) ^ (N + 1) ≤ ((2 : ℝ)⁻¹) ^ (N + 1) :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hp2) _
    have h2 : 2 * ((2 : ℝ)⁻¹) ^ (N + 1) = ((2 : ℝ) ^ N)⁻¹ := by
      rw [inv_pow, pow_succ']; field_simp
    have h3 : ((2 : ℝ) ^ N)⁻¹ ≤ ((2 ^ (X + 1) : ℕ) : ℝ)⁻¹ := by
      push_cast; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hXN)
    linarith
  calc ∑ p ∈ S, 2 * ((p : ℝ)⁻¹) ^ (N + 1)
      ≤ ∑ _p ∈ S, ((2 ^ (X + 1) : ℕ) : ℝ)⁻¹ := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * ((2 ^ (X + 1) : ℕ) : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((X + 1 : ℕ) : ℝ) * ((2 ^ (X + 1) : ℕ) : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ 1 := by
        rw [mul_inv_le_iff₀ (by positivity), one_mul]
        exact_mod_cast (Nat.lt_two_pow_self (n := X + 1)).le

lemma geoWeight_blocks_le_jump {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → Finset ℕ) (hBp : ∀ i, ∀ p ∈ B i, Nat.Prime p)
    (hBd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (N : ℕ) (u : ℕ) (hu : ∀ i, ∀ p ∈ B i, u.factorization p ≤ N) :
    geoWeight (Finset.univ.biUnion B) u ≤
      ∑' κ : (∀ i : ι, JumpCfg (B i) N),
        if ∀ i, evalJump (B i) N (κ i) = restrictSmooth (B i) u
        then ∏ i : ι, jumpPMF (B i) N (fun _ => 1) (κ i) else 0 := by
  classical
  have hS : ∀ p ∈ Finset.univ.biUnion B, Nat.Prime p := fun p hp => by
    rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩; exact hBp i p hpi
  by_cases hsm : IsSmooth (Finset.univ.biUnion B) u
  · have hgw : geoWeight (Finset.univ.biUnion B) u =
        ∏ i : ι, geoWeight (B i) (restrictSmooth (B i) u) := by
      unfold geoWeight
      simp only [hsm, ↓reduceIte, restrictSmooth_isSmooth (hBp _)]
      rw [Finset.prod_biUnion (fun i _ j _ hij => hBd hij)]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun p hp => by
        rw [factorization_restrictSmooth (hBp i)]; simp [hp]
    rw [hgw]
    calc ∏ i : ι, geoWeight (B i) (restrictSmooth (B i) u)
        ≤ ∏ i : ι, jumpMarg (B i) N (restrictSmooth (B i) u) :=
          Finset.prod_le_prod fun i _ => geoWeight_le_jumpMarg (hBp i) fun p hp => by
            rw [factorization_restrictSmooth (hBp i)]; simp only [hp, ↓reduceIte]; exact hu i p hp
      _ = ∑' κ : (∀ i : ι, JumpCfg (B i) N),
            ∏ i : ι, (if evalJump (B i) N (κ i) = restrictSmooth (B i) u
              then jumpPMF (B i) N (fun _ => 1) (κ i) else 0) :=
          (tsum_fintype_pi _).symm
      _ = _ := by
          refine tsum_congr fun κ => ?_
          by_cases hall : ∀ i, evalJump (B i) N (κ i) = restrictSmooth (B i) u
          · simp [hall]
          · simp only [hall, ↓reduceIte]; push Not at hall
            rcases hall with ⟨i, hi⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · unfold geoWeight; simp only [hsm, ↓reduceIte]; exact bot_le

lemma tsum_geoWeight_fin_blocks {s : ℕ} (B : Fin s → Finset ℕ)
    (hBp : ∀ r, ∀ p ∈ B r, Nat.Prime p)
    (hBd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (g : ℕ → ℝ≥0∞) :
    (∑' u : ℕ, geoWeight (Finset.univ.biUnion B) u * g u) =
      ∑' us : (Fin s → ℕ), (∏ r : Fin s, geoWeight (B r) (us r)) * g (∏ r : Fin s, us r) := by
  induction s generalizing g with
  | zero =>
    rw [tsum_eq_single (fun r : Fin 0 => r.elim0) (fun f hf => absurd (funext fun r => r.elim0) hf)]
    simp [geoWeight_empty]
  | succ m ih =>
    let B' : Fin m → Finset ℕ := fun r => B r.castSucc
    let last := Fin.last m
    have hun : (Finset.univ.biUnion B) = (Finset.univ.biUnion B') ∪ B last := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨r, hr⟩
        exact Fin.lastCases (fun hr => Or.inr hr) (fun j hr => Or.inl ⟨j, hr⟩) r hr
      · rintro (⟨j, hj⟩ | hl)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨last, hl⟩
    have hdisj : Disjoint (Finset.univ.biUnion B') (B last) :=
      Finset.disjoint_left.mpr fun p hp1 hp2 => by
        rcases Finset.mem_biUnion.mp hp1 with ⟨j, _, hj⟩
        exact Finset.disjoint_left.mp (hBd (Fin.castSucc_lt_last j).ne) hj hp2
    have hBp' : ∀ p ∈ Finset.univ.biUnion B', Nat.Prime p := fun p hp => by
      rcases Finset.mem_biUnion.mp hp with ⟨j, _, hj⟩; exact hBp _ p hj
    rw [hun, tsum_geoWeight_union hBp' (hBp last) hdisj]
    simp_rw [show ∀ a b : ℕ, geoWeight (Finset.univ.biUnion B') a * geoWeight (B last) b * g (a * b) =
        geoWeight (Finset.univ.biUnion B') a * (geoWeight (B last) b * g (a * b)) by intros; ring]
    rw [tsum_comm]
    have hih := fun b : ℕ => ih B' (fun j => hBp j.castSucc)
      (fun i j hij => hBd (fun h => hij (Fin.castSucc_injective m h)))
      (fun a => geoWeight (B last) b * g (a * b))
    rw [show (∑' b : ℕ, ∑' a : ℕ, geoWeight (Finset.univ.biUnion B') a * (geoWeight (B last) b * g (a * b))) =
        ∑' b : ℕ, ∑' us : (Fin m → ℕ), (∏ r : Fin m, geoWeight (B' r) (us r)) * (geoWeight (B last) b * g ((∏ r : Fin m, us r) * b)) from
      tsum_congr hih]
    let e : (Fin m → ℕ) × ℕ ≃ (Fin (m + 1) → ℕ) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (fun j => f j.castSucc, f last)
        left_inv := fun ⟨us, b⟩ => by
          ext
          · simp
          · simp [last]
        right_inv := fun f => by
          funext r; refine Fin.lastCases (by simp [last]) (fun j => by simp) r }
    rw [tsum_comm, ← tsum_prod' (f := fun p : (Fin m → ℕ) × ℕ =>
      (∏ r : Fin m, geoWeight (B' r) (p.1 r)) * (geoWeight (B last) p.2 * g ((∏ r : Fin m, p.1 r) * p.2))),
      ← e.tsum_eq]
    refine tsum_congr fun ⟨us, b⟩ => ?_
    simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, B', last]
    ring

lemma tsum_blocks_jump_le_geo {s N : ℕ} (B : Fin s → Finset ℕ)
    (hBp : ∀ r, ∀ p ∈ B r, Nat.Prime p)
    (hBd : Pairwise (fun i j => Disjoint (B i) (B j)))
    {X : ℕ} (hBX : ∀ r, B r ⊆ Nat.primesLE X) (hXN : X + 1 ≤ N)
    (g : ℕ → ℝ≥0∞) :
    (∑' κ : (∀ r : Fin s, JumpCfg (B r) N),
      (∏ r : Fin s, jumpPMF (B r) N (fun _ => 1) (κ r)) * g (∏ r : Fin s, evalJump (B r) N (κ r))) ≤
      ENNReal.ofReal (Real.exp 1) * ∑' u : ℕ, geoWeight (Finset.univ.biUnion B) u * g u := by
  have hpush : ∀ (m : ℕ) (B : Fin m → Finset ℕ) (hBp : ∀ r, ∀ p ∈ B r, Nat.Prime p)
      (h : (Fin m → ℕ) → ℝ≥0∞),
      (∑' κ : (∀ r : Fin m, JumpCfg (B r) N),
        (∏ r : Fin m, jumpPMF (B r) N (fun _ => 1) (κ r)) * h (fun r => evalJump (B r) N (κ r))) =
      ∑' us : (Fin m → ℕ), (∏ r : Fin m, jumpMarg (B r) N (us r)) * h us := by
    intro m; induction m with
    | zero =>
      intro B _ h
      rw [tsum_eq_single (fun r : Fin 0 => r.elim0) (fun f hf => absurd (funext fun r => r.elim0) hf),
        tsum_eq_single (fun r : Fin 0 => r.elim0) (fun f hf => absurd (funext fun r => r.elim0) hf)]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      congr 1; funext r; exact r.elim0
    | succ m ih =>
      intro B hBp h
      let eK : (∀ j : Fin m, JumpCfg (B j.castSucc) N) × JumpCfg (B (Fin.last m)) N ≃
          (∀ r : Fin (m + 1), JumpCfg (B r) N) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (fun j => f j.castSucc, f (Fin.last m))
          left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun j => by simp) (by simp)
          right_inv := fun f => funext fun r => Fin.lastCases (by simp) (fun j => by simp) r }
      let eU : (Fin m → ℕ) × ℕ ≃ (Fin (m + 1) → ℕ) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (fun j => f j.castSucc, f (Fin.last m))
          left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun j => by simp) (by simp)
          right_inv := fun f => funext fun r => Fin.lastCases (by simp) (fun j => by simp) r }
      rw [← eK.tsum_eq, tsum_prod', ← eU.tsum_eq, tsum_prod']
      have hL : ∀ p : (∀ j : Fin m, JumpCfg (B j.castSucc) N) × JumpCfg (B (Fin.last m)) N,
          (∏ r : Fin (m + 1), jumpPMF (B r) N (fun _ => 1) (eK p r)) *
            h (fun r => evalJump (B r) N (eK p r)) =
          (∏ j : Fin m, jumpPMF (B j.castSucc) N (fun _ => 1) (p.1 j)) *
            (jumpPMF (B (Fin.last m)) N (fun _ => 1) p.2 *
              h (Fin.snoc (fun j => evalJump (B j.castSucc) N (p.1 j))
                (evalJump (B (Fin.last m)) N p.2))) := fun ⟨k', kl⟩ => by
        have hsn : (fun r => evalJump (B r) N (eK (k', kl) r)) =
            Fin.snoc (fun j => evalJump (B j.castSucc) N (k' j))
              (evalJump (B (Fin.last m)) N kl) := by
          funext r; refine Fin.lastCases ?_ ?_ r <;> simp [eK]
        rw [hsn]
        simp only [eK, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
        ring
      simp_rw [hL, ENNReal.tsum_mul_left]
      have hsp : ∀ k' : (∀ j : Fin m, JumpCfg (B j.castSucc) N),
          (∑' kl : JumpCfg (B (Fin.last m)) N,
            jumpPMF (B (Fin.last m)) N (fun _ => 1) kl *
              h (Fin.snoc (fun j => evalJump (B j.castSucc) N (k' j)) (evalJump (B (Fin.last m)) N kl))) =
          ∑' b : ℕ, jumpMarg (B (Fin.last m)) N b *
            h (Fin.snoc (fun j => evalJump (B j.castSucc) N (k' j)) b) := fun k' =>
        tsum_eval_split (evalJump (B (Fin.last m)) N) (jumpPMF (B (Fin.last m)) N (fun _ => 1))
          (fun b => h (Fin.snoc (fun j => evalJump (B j.castSucc) N (k' j)) b))
      simp_rw [hsp, ← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      have hih := fun b : ℕ => ih (fun j => B j.castSucc) (fun j => hBp j.castSucc)
        (fun us => jumpMarg (B (Fin.last m)) N b * h (Fin.snoc us b))
      rw [show (∑' b : ℕ, ∑' k' : (∀ j : Fin m, JumpCfg (B j.castSucc) N),
            (∏ j : Fin m, jumpPMF (B j.castSucc) N (fun _ => 1) (k' j)) *
              (jumpMarg (B (Fin.last m)) N b * h (Fin.snoc (fun j => evalJump (B j.castSucc) N (k' j)) b))) =
          ∑' b : ℕ, ∑' us : (Fin m → ℕ),
            (∏ j : Fin m, jumpMarg (B j.castSucc) N (us j)) * (jumpMarg (B (Fin.last m)) N b * h (Fin.snoc us b)) from
        tsum_congr hih]
      rw [tsum_comm]
      refine tsum_congr fun us => tsum_congr fun b => ?_
      simp only [eU, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      ring
  rw [hpush s B hBp (fun us => g (∏ r : Fin s, us r)), tsum_geoWeight_fin_blocks B hBp hBd,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun us => ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hprod_le : (∏ r : Fin s, jumpMarg (B r) N (us r)) ≤
      ∏ r : Fin s, (ENNReal.ofReal (Real.exp (∑ p ∈ B r, 2 * ((p : ℝ)⁻¹) ^ (N + 1))) *
        geoWeight (B r) (us r)) :=
    Finset.prod_le_prod fun r _ => jumpMarg_le_geoWeight (hBp r) N (us r)
  rw [Finset.prod_mul_distrib,
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    ← Real.exp_sum, ← Finset.sum_biUnion (fun i _ j _ hij => hBd hij)] at hprod_le
  refine hprod_le.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _)
  exact sum_tail_rate_le_one (Finset.biUnion_subset.mpr fun r _ => hBX r) hXN

/-! ### 3. Block Poisson addition and equation `(6)` via Young's inequality -/

/-! ### 3. Block rate bound, `δ_l = l^{-3/4}`, `L²` likelihood, and Cauchy–Schwarz `(8)` -/

noncomputable def lambdaMax : ℝ := Real.log (12288 * (RConst : ℝ))

lemma lambdaMax_pos : 0 < lambdaMax := by
  unfold lambdaMax
  have hR : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
  exact Real.log_pos (by linarith only [hR])

noncomputable def deltaVal9 (l : ℕ) : ℝ :=
  if l = 0 then 1 else Real.exp (-(3 : ℝ) / 4 * Real.log (l : ℝ))

lemma deltaVal9_pos (l : ℕ) : 0 < deltaVal9 l := by
  unfold deltaVal9; split_ifs <;> [norm_num; exact Real.exp_pos _]

lemma deltaVal9_le_one (l : ℕ) : deltaVal9 l ≤ 1 := by
  unfold deltaVal9; split_ifs with h
  · exact le_rfl
  · refine Real.exp_le_one_iff.mpr ?_
    have hl : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l))
    linarith only [hl]

lemma deltaVal9_anti {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : deltaVal9 b ≤ deltaVal9 a := by
  unfold deltaVal9
  rw [if_neg (by omega), if_neg (by omega)]
  refine Real.exp_le_exp.mpr ?_
  have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (Nat.cast_le.mpr hab)
  linarith only [hl]

lemma deltaVal9_mul_self_eq {s : ℕ} (hs : 1 ≤ s) :
    (s : ℝ) * deltaVal9 s = Real.exp (Real.log (s : ℝ) / 4) := by
  unfold deltaVal9; rw [if_neg (by omega)]
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  conv_lhs => arg 1; rw [← Real.exp_log hs_pos]
  rw [← Real.exp_add]; congr 1; ring

lemma sum_deltaVal9_sq_le (K : ℕ) :
    ∑ l : Fin K, (deltaVal9 (l.val + 1)) ^ 2 ≤ 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun l => (deltaVal9 (l + 1)) ^ 2)]
  cases K with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    have h0 : (deltaVal9 1) ^ 2 = 1 := by simp [deltaVal9]
    rw [h0]
    set g : ℕ → ℝ := fun n => 2 * Real.exp (-(Real.log ((n + 1 : ℕ) : ℝ) / 2))
    have hstep : ∀ l : ℕ, (deltaVal9 (l + 2)) ^ 2 ≤ g l - g (l + 1) := by
      intro l
      set a : ℝ := Real.exp (Real.log ((l + 1 : ℕ) : ℝ) / 2)
      set b : ℝ := Real.exp (Real.log ((l + 2 : ℕ) : ℝ) / 2)
      have ha_pos : 0 < a := Real.exp_pos _
      have hb_pos : 0 < b := Real.exp_pos _
      have hab : a ≤ b := Real.exp_le_exp.mpr (by
        have := Real.log_le_log (show (0 : ℝ) < ((l + 1 : ℕ) : ℝ) by positivity) (show ((l + 1 : ℕ) : ℝ) ≤ ((l + 2 : ℕ) : ℝ) by exact_mod_cast (by omega : l + 1 ≤ l + 2))
        linarith only [this])
      have ha2 : a ^ 2 = ((l + 1 : ℕ) : ℝ) := by
        dsimp [a]; rw [sq, ← Real.exp_add, add_halves, Real.exp_log (by exact_mod_cast Nat.succ_pos l)]
      have hb2 : b ^ 2 = ((l + 2 : ℕ) : ℝ) := by
        dsimp [b]; rw [sq, ← Real.exp_add, add_halves, Real.exp_log (by exact_mod_cast Nat.succ_pos (l + 1))]
      have hdiff : b ^ 2 - a ^ 2 = 1 := by rw [ha2, hb2]; push_cast; ring
      have hgl : g l = 2 * a⁻¹ := by dsimp [g, a]; rw [Real.exp_neg]
      have hgl1 : g (l + 1) = 2 * b⁻¹ := by dsimp [g, b]; rw [Real.exp_neg]
      have hlhs : (deltaVal9 (l + 2)) ^ 2 = (b ^ 3)⁻¹ := by
        unfold deltaVal9; rw [if_neg (by omega), sq, ← Real.exp_add]
        dsimp [b]; rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring
      rw [hlhs, hgl, hgl1]
      have hrhs : 2 * a⁻¹ - 2 * b⁻¹ = 2 / (a * b * (a + b)) := by
        field_simp [ha_pos.ne', hb_pos.ne', (show a + b ≠ 0 by linarith only [ha_pos, hb_pos])]
        linarith only [hdiff]
      rw [hrhs, inv_eq_one_div, div_le_div_iff₀ (pow_pos hb_pos 3) (by positivity)]
      have hab2 : a * b ≤ b ^ 2 := by nlinarith only [hab, hb_pos]
      nlinarith only [hab2, ha_pos, hb_pos, hab]
    have htele : ∑ l ∈ Finset.range m, (g l - g (l + 1)) = g 0 - g m := by
      induction m with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih]; ring
    have hg0 : g 0 = 2 := by simp [g]
    have hgm_nn : 0 ≤ g m := by dsimp [g]; positivity
    have hsum := (Finset.sum_le_sum fun l _ => hstep l).trans (le_of_eq htele)
    linarith only [hsum, hg0, hgm_nn]

lemma block_rate_sum_le {k C s₀ X N i : ℕ} {α θ : ℝ}
    (hGood : GoodX k C α θ s₀ X) (hi1 : 1 ≤ i) (hiJ : i ≤ JBlocks X θ) :
    ∑ p ∈ blockPrimes X θ i, primeRateSum p N ≤ lambdaMax := by
  set y := yScale X θ (i - 1)
  set z := yScale X θ i
  have hX1 : 1 ≤ X := by have := hGood.hX; omega
  have hz2 : (2 : ℝ) ≤ z := yScale_ge_two_of_le_J hGood hiJ
  have hy2 : (2 : ℝ) ≤ y := yScale_ge_two_of_le_J hGood (by omega)
  have hzy : z ≤ y := yScale_anti (X := X) hX1 hGood.hθ0.le (by omega)
  have h1 : ∀ p ∈ blockPrimes X θ i, primeRateSum p N ≤ -Real.log (1 - (p : ℝ)⁻¹) :=
    fun p hp => (primeRateSum_bounds p N (blockPrimes_prime hp).two_le).1
  have hpos : ∀ p ∈ blockPrimes X θ i, 0 < 1 - (p : ℝ)⁻¹ := fun p hp => by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (blockPrimes_prime hp).two_le
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [← one_div, div_le_div_iff₀ (by linarith only [hp2]) (by norm_num)]; linarith only [hp2]
    linarith only [this]
  have hprod : ∏ p ∈ blockPrimes X θ i, (1 - (p : ℝ)⁻¹) = eulerProd ⌊z⌋₊ / eulerProd ⌊y⌋₊ :=
    prod_one_sub_inv_sdiff (Nat.floor_mono hzy)
  calc ∑ p ∈ blockPrimes X θ i, primeRateSum p N
      ≤ ∑ p ∈ blockPrimes X θ i, -Real.log (1 - (p : ℝ)⁻¹) := Finset.sum_le_sum h1
    _ = -Real.log (∏ p ∈ blockPrimes X θ i, (1 - (p : ℝ)⁻¹)) := by
        rw [Finset.sum_neg_distrib, Real.log_prod (fun p hp => (hpos p hp).ne')]
    _ = Real.log (eulerProd ⌊y⌋₊ / eulerProd ⌊z⌋₊) := by
        rw [hprod, Real.log_div (eulerProd_pos _).ne' (eulerProd_pos _).ne',
          Real.log_div (eulerProd_pos _).ne' (eulerProd_pos _).ne']; ring
    _ ≤ lambdaMax := by
        unfold lambdaMax
        refine Real.log_le_log (div_pos (eulerProd_pos _) (eulerProd_pos _)) ?_
        rw [div_le_iff₀ (eulerProd_pos _)]
        have hepz := (eulerProd_floor_bounds hz2).1
        have hepy := (eulerProd_floor_bounds hy2).2
        have hly : Real.log y = (RConst : ℝ) * Real.log z := by
          have := log_yScale_succ X θ (i - 1); rwa [show i - 1 + 1 = i by omega] at this
        have hR_nn : (0 : ℝ) ≤ RConst := Nat.cast_nonneg _
        nlinarith only [hepz, hepy, hly, hR_nn]

abbrev BlockCfg (X K N : ℕ) (τ : ℝ) : Type :=
  ∀ l : Fin K, JumpCfg (blockPrimes X τ (l.val + 1)) N

noncomputable def allBlockPrimes (X K : ℕ) (τ : ℝ) : Finset ℕ :=
  (Finset.univ : Finset (Fin K)).biUnion (fun l => blockPrimes X τ (l.val + 1))

noncomputable def restPrimes (X K : ℕ) (τ : ℝ) : Finset ℕ :=
  Nat.primesLE X \ allBlockPrimes X K τ

noncomputable def evalBlocks (X K N : ℕ) (τ : ℝ) (κ : BlockCfg X K N τ) : ℕ :=
  ∏ l : Fin K, evalJump (blockPrimes X τ (l.val + 1)) N (κ l)

noncomputable def blockPMF (X K N : ℕ) (τ : ℝ) (δ : Fin K → ℝ) (κ : BlockCfg X K N τ) : ℝ≥0∞ :=
  ∏ l : Fin K, jumpPMF (blockPrimes X τ (l.val + 1)) N (fun _ => δ l) (κ l)


noncomputable def blockLik9 (X K N : ℕ) (θ : ℝ) (κ : BlockCfg X K N θ) : ℝ :=
  ∏ l : Fin K, ∏ e : ↥(blockPrimes X θ (l.val + 1)) × Fin N,
    Real.exp (-deltaVal9 (l.val + 1) * jumpRate e.1.val e.2) *
      (1 + deltaVal9 (l.val + 1)) ^ (κ l e)

lemma blockLik9_nonneg (X K N : ℕ) (θ : ℝ) (κ : BlockCfg X K N θ) :
    0 ≤ blockLik9 X K N θ κ := by
  unfold blockLik9
  exact Finset.prod_nonneg fun l _ => Finset.prod_nonneg fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith only [deltaVal9_pos (l.val + 1)]) _)

lemma poisPMF_mul_lik (r δ : ℝ) (k : ℕ) :
    poisPMF ((1 + δ) * r) k = poisPMF r k * (Real.exp (-δ * r) * (1 + δ) ^ k) := by
  unfold poisPMF
  rw [show -((1 + δ) * r) = -r + -δ * r by ring, Real.exp_add, mul_pow]
  ring

lemma blockPMF_enlarged_eq_lik9 (X K N : ℕ) (θ : ℝ) (κ : BlockCfg X K N θ) :
    blockPMF X K N θ (fun l => 1 + deltaVal9 (l.val + 1)) κ =
      blockPMF X K N θ (fun _ => 1) κ * ENNReal.ofReal (blockLik9 X K N θ κ) := by
  unfold blockPMF jumpPMF blockLik9
  rw [ENNReal.ofReal_prod_of_nonneg (fun l _ => Finset.prod_nonneg fun _ _ =>
        mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith only [deltaVal9_pos (l.val + 1)]) _)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hd := deltaVal9_pos (l.val + 1)
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith only [hd]) _)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← ENNReal.ofReal_mul (poisPMF_nonneg (by simp [jumpRate_nonneg]) _)]
  congr 1; simp only [one_mul]; exact poisPMF_mul_lik _ _ _

lemma tsum_blockLik9_sq_le {k C s₀ X N : ℕ} {α θ : ℝ}
    (hGood : GoodX k C α θ s₀ X) :
    (∑' κ : BlockCfg X (JBlocks X θ) N θ,
      blockPMF X (JBlocks X θ) N θ (fun _ => 1) κ *
        ENNReal.ofReal ((blockLik9 X (JBlocks X θ) N θ κ) ^ 2)) ≤
      ENNReal.ofReal (Real.exp (3 * lambdaMax)) := by
  set K := JBlocks X θ
  have hterm : ∀ κ : BlockCfg X K N θ,
      blockPMF X K N θ (fun _ => 1) κ * ENNReal.ofReal ((blockLik9 X K N θ κ) ^ 2) =
        ∏ l : Fin K, ∏ e : ↥(blockPrimes X θ (l.val + 1)) × Fin N,
          ENNReal.ofReal (poisPMF (jumpRate e.1.val e.2) (κ l e) *
            (Real.exp (-2 * deltaVal9 (l.val + 1) * jumpRate e.1.val e.2) *
              ((1 + deltaVal9 (l.val + 1)) ^ 2) ^ (κ l e))) := by
    intro κ; unfold blockPMF jumpPMF blockLik9
    rw [← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← ENNReal.ofReal_mul (poisPMF_nonneg (by simp [jumpRate_nonneg]) _)]
    congr 1; simp only [one_mul]; congr 1
    rw [mul_pow, ← Real.exp_natCast_mul, ← pow_mul, ← pow_mul, mul_comm (κ l e) 2]
    congr 2; push_cast; ring
  simp_rw [hterm]
  change (∑' κ : (∀ l : Fin K, JumpCfg (blockPrimes X θ (l.val + 1)) N), ∏ l : Fin K, _) ≤ _
  rw [tsum_fintype_pi (α := fun l : Fin K => JumpCfg (blockPrimes X θ (l.val + 1)) N)
    (fun l κ => ∏ e : ↥(blockPrimes X θ (l.val + 1)) × Fin N,
      ENNReal.ofReal (poisPMF (jumpRate e.1.val e.2) (κ e) *
        (Real.exp (-2 * deltaVal9 (l.val + 1) * jumpRate e.1.val e.2) *
          ((1 + deltaVal9 (l.val + 1)) ^ 2) ^ (κ e))))]
  have hsingle : ∀ l : Fin K,
      (∑' κ : JumpCfg (blockPrimes X θ (l.val + 1)) N,
        ∏ e : ↥(blockPrimes X θ (l.val + 1)) × Fin N,
          ENNReal.ofReal (poisPMF (jumpRate e.1.val e.2) (κ e) *
            (Real.exp (-2 * deltaVal9 (l.val + 1) * jumpRate e.1.val e.2) *
              ((1 + deltaVal9 (l.val + 1)) ^ 2) ^ (κ e)))) =
      ENNReal.ofReal (Real.exp ((∑ p ∈ blockPrimes X θ (l.val + 1), primeRateSum p N) *
        (deltaVal9 (l.val + 1)) ^ 2)) := by
    intro l
    change (∑' κ : (∀ _ : ↥(blockPrimes X θ (l.val + 1)) × Fin N, ℕ), ∏ e, _) = _
    rw [tsum_fintype_pi (α := fun _ : ↥(blockPrimes X θ (l.val + 1)) × Fin N => ℕ)
      (fun e c => ENNReal.ofReal (poisPMF (jumpRate e.1.val e.2) c *
        (Real.exp (-2 * deltaVal9 (l.val + 1) * jumpRate e.1.val e.2) *
          ((1 + deltaVal9 (l.val + 1)) ^ 2) ^ c)))]
    have hinner : ∀ e : ↥(blockPrimes X θ (l.val + 1)) × Fin N,
        (∑' c : ℕ, ENNReal.ofReal (poisPMF (jumpRate e.1.val e.2) c *
          (Real.exp (-2 * deltaVal9 (l.val + 1) * jumpRate e.1.val e.2) *
            ((1 + deltaVal9 (l.val + 1)) ^ 2) ^ c))) =
        ENNReal.ofReal (Real.exp (jumpRate e.1.val e.2 * (deltaVal9 (l.val + 1)) ^ 2)) := by
      intro e
      set r := jumpRate e.1.val e.2; set δ := deltaVal9 (l.val + 1)
      have hhs := (hasSum_poisPMF_exp_moment r ((1 + δ) ^ 2)).mul_left (Real.exp (-2 * δ * r))
      have hrew : ∀ c : ℕ, poisPMF r c * (Real.exp (-2 * δ * r) * ((1 + δ) ^ 2) ^ c) =
          Real.exp (-2 * δ * r) * (poisPMF r c * ((1 + δ) ^ 2) ^ c) := fun _ => by ring
      simp_rw [hrew]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun c => mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (poisPMF_nonneg (jumpRate_nonneg _ _) c) (pow_nonneg (sq_nonneg _) c))) hhs.summable,
        hhs.tsum_eq, ← Real.exp_add]
      congr 2; ring
    simp_rw [hinner]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
      Fintype.sum_prod_type]
    simp only [← Finset.sum_mul]
    congr 3
    exact Finset.sum_coe_sort (blockPrimes X θ (l.val + 1)) (fun p => primeRateSum p N)
  simp_rw [hsingle]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  calc ∑ l : Fin K, (∑ p ∈ blockPrimes X θ (l.val + 1), primeRateSum p N) * (deltaVal9 (l.val + 1)) ^ 2
      ≤ ∑ l : Fin K, lambdaMax * (deltaVal9 (l.val + 1)) ^ 2 :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
          (block_rate_sum_le hGood (by omega) l.isLt) (sq_nonneg _)
    _ = lambdaMax * ∑ l : Fin K, (deltaVal9 (l.val + 1)) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ lambdaMax * 3 := mul_le_mul_of_nonneg_left (sum_deltaVal9_sq_le K) lambdaMax_pos.le
    _ = 3 * lambdaMax := mul_comm _ _

lemma tsum_blockPMF_eq_one (X K N : ℕ) (τ : ℝ) {δ : Fin K → ℝ} (hδ : ∀ l, 0 ≤ δ l) :
    ∑' κ : BlockCfg X K N τ, blockPMF X K N τ δ κ = 1 := by
  unfold blockPMF
  rw [tsum_fintype_pi]
  exact Finset.prod_eq_one fun l _ => tsum_jumpPMF N (fun _ _ => hδ l)

lemma blockPMF_conv (X K N : ℕ) (τ : ℝ) {δ₁ δ₂ : Fin K → ℝ}
    (hδ₁ : ∀ l, 0 ≤ δ₁ l) (hδ₂ : ∀ l, 0 ≤ δ₂ l)
    (g : BlockCfg X K N τ → ℝ≥0∞) :
    (∑' k : BlockCfg X K N τ, ∑' d : BlockCfg X K N τ,
      blockPMF X K N τ δ₁ k * blockPMF X K N τ δ₂ d *
        g (fun l e => k l e + d l e)) =
      ∑' c : BlockCfg X K N τ, blockPMF X K N τ (fun l => δ₁ l + δ₂ l) c * g c := by
  rw [tsum_conv_blocks]
  refine tsum_congr fun c => ?_
  have hrew : ∀ ω : (∀ l : Fin K, ∀ e : ↥(blockPrimes X τ (l.val + 1)) × Fin N, Fin (c l e + 1)),
      (fun l e => (ω l e).val + (c l e - (ω l e).val)) = c := fun ω =>
    funext fun l => funext fun e => Nat.add_sub_of_le (Nat.lt_succ_iff.mp (ω l e).isLt)
  simp_rw [hrew, ← Finset.sum_mul]
  congr 1
  unfold blockPMF jumpPMF
  simp_rw [← Finset.prod_mul_distrib]
  rw [show (∏ l : Fin K, ∏ e : ↥(blockPrimes X τ (l.val + 1)) × Fin N,
        ENNReal.ofReal (poisPMF ((δ₁ l + δ₂ l) * jumpRate e.1.val e.2) (c l e))) =
      ∏ l : Fin K, ∏ e : ↥(blockPrimes X τ (l.val + 1)) × Fin N,
        ∑ a : Fin (c l e + 1),
          ENNReal.ofReal (poisPMF (δ₁ l * jumpRate e.1.val e.2) a.val) *
            ENNReal.ofReal (poisPMF (δ₂ l * jumpRate e.1.val e.2) (c l e - a.val)) by
    refine Finset.prod_congr rfl fun l _ => Finset.prod_congr rfl fun e _ => ?_
    set r := jumpRate e.1.val e.2
    have h1 : ∀ a : Fin (c l e + 1),
        ENNReal.ofReal (poisPMF (δ₁ l * r) a.val) * ENNReal.ofReal (poisPMF (δ₂ l * r) (c l e - a.val)) =
        ENNReal.ofReal (poisPMF (δ₁ l * r) a.val * poisPMF (δ₂ l * r) (c l e - a.val)) := fun a =>
      (ENNReal.ofReal_mul (poisPMF_nonneg (mul_nonneg (hδ₁ l) (jumpRate_nonneg _ _)) _)).symm
    simp_rw [h1]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg
      (poisPMF_nonneg (mul_nonneg (hδ₁ l) (jumpRate_nonneg _ _)) _)
      (poisPMF_nonneg (mul_nonneg (hδ₂ l) (jumpRate_nonneg _ _)) _)),
      Fin.sum_univ_eq_sum_range (fun k => poisPMF (δ₁ l * r) k * poisPMF (δ₂ l * r) (c l e - k)),
      sum_poisPMF_conv, ← add_mul]]
  symm
  simp_rw [Fintype.prod_sum]


noncomputable def c8Const : ℝ := Real.exp ((3 * lambdaMax + 1) / 2)
noncomputable def sqrtR (x : ℝ) : ℝ := Real.exp (Real.log x / 2)

lemma c8Const_pos : 0 < c8Const := Real.exp_pos _
lemma sqrtR_pos (x : ℝ) : 0 < sqrtR x := Real.exp_pos _

lemma sqrtR_sq {x : ℝ} (hx : 0 < x) : (sqrtR x) ^ 2 = x := by
  unfold sqrtR; rw [sq, ← Real.exp_add, add_halves, Real.exp_log hx]

lemma sqrtR_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : sqrtR x ≤ sqrtR y :=
  Real.exp_le_exp.mpr (by linarith only [Real.log_le_log hx hxy])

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


/-! ### 4. Predicate-generic demand & stretched-exponential decay -/

/-- Whether a demand is triggered at block `r` given history `hist` for boolean test `pred`. -/
noncomputable def demAt9 (X s N : ℕ) (θ : ℝ) (pred : ℕ → Bool) (vOut : ℕ)
    (c_in : BlockCfg X s N θ) (r : Fin s)
    (hist : ∀ j : Fin r.val, SplitΩ X s N θ c_in ⟨j.val, by omega⟩) : Bool :=
  open Classical in
  decide (pred (vState X s N θ vOut c_in r hist) = true ∧
    ∃ e : ↥(blockPrimes X θ (r.val + 1)) × Fin N,
      1 ≤ c_in r e ∧ pred (vStateDec X s N θ vOut c_in r hist e) = false)

/-- Whether outcome `x` at block `r` keeps all copies of the chosen critical jump original. -/
noncomputable def badAt9 (X s N : ℕ) (θ : ℝ) (pred : ℕ → Bool) (vOut : ℕ)
    (c_in : BlockCfg X s N θ) (r : Fin s)
    (hist : ∀ j : Fin r.val, SplitΩ X s N θ c_in ⟨j.val, by omega⟩)
    (x : SplitΩ X s N θ c_in r) : Bool :=
  open Classical in
  if h : ∃ e : ↥(blockPrimes X θ (r.val + 1)) × Fin N,
      1 ≤ c_in r e ∧ pred (vStateDec X s N θ vOut c_in r hist e) = false
  then decide ((x (Classical.choose h)).val = c_in r (Classical.choose h))
  else false

/-- Binomial splitting PMF on block `r` with `deltaVal9 (r + 1)`. -/
noncomputable def splitPMF9 (X s N : ℕ) (θ : ℝ) (c_in : BlockCfg X s N θ) (r : Fin s)
    (x : SplitΩ X s N θ c_in r) : ℝ :=
  ∏ e : ↥(blockPrimes X θ (r.val + 1)) × Fin N,
    binomTerm (deltaVal9 (r.val + 1)) (c_in r e) (x e).val

lemma splitPMF9_nonneg (X s N : ℕ) (θ : ℝ) (c_in : BlockCfg X s N θ)
    (r : Fin s) (x : SplitΩ X s N θ c_in r) : 0 ≤ splitPMF9 X s N θ c_in r x :=
  Finset.prod_nonneg fun _ _ => binomTerm_nonneg (deltaVal9_pos _).le _ _

lemma sum_splitPMF9_eq_one (X s N : ℕ) (θ : ℝ) (c_in : BlockCfg X s N θ)
    (r : Fin s) : ∑ x : SplitΩ X s N θ c_in r, splitPMF9 X s N θ c_in r x = 1 := by
  unfold splitPMF9
  rw [← Fintype.prod_sum (fun e (k : Fin (c_in r e + 1)) =>
    binomTerm (deltaVal9 (r.val + 1)) (c_in r e) k.val)]
  exact Finset.prod_eq_one fun e _ => sum_binomTerm_eq_one (deltaVal9_pos _).le (c_in r e)

lemma sum_splitPMF9_bad_le (X s N : ℕ) (θ : ℝ) (pred : ℕ → Bool)
    (vOut : ℕ) (c_in : BlockCfg X s N θ) (r : Fin s)
    (hist : ∀ j : Fin r.val, SplitΩ X s N θ c_in ⟨j.val, by omega⟩)
    (hdem : demAt9 X s N θ pred vOut c_in r hist = true) :
    ∑ x : SplitΩ X s N θ c_in r,
      (if badAt9 X s N θ pred vOut c_in r hist x then splitPMF9 X s N θ c_in r x else 0) ≤
    (1 + deltaVal9 (r.val + 1))⁻¹ := by
  classical
  have hex : ∃ e : ↥(blockPrimes X θ (r.val + 1)) × Fin N,
      1 ≤ c_in r e ∧ pred (vStateDec X s N θ vOut c_in r hist e) = false := by
    unfold demAt9 at hdem; exact (of_decide_eq_true hdem).2
  set e₀ := Classical.choose hex
  have he₀ : 1 ≤ c_in r e₀ := (Classical.choose_spec hex).1
  set δ := deltaVal9 (r.val + 1)
  have hδ0 : 0 ≤ δ := (deltaVal9_pos _).le
  let f : ∀ e : ↥(blockPrimes X θ (r.val + 1)) × Fin N, Fin (c_in r e + 1) → ℝ :=
    fun e k => if e = e₀ then (if k.val = c_in r e then binomTerm δ (c_in r e) k.val else 0)
      else binomTerm δ (c_in r e) k.val
  have hrew : ∀ x : SplitΩ X s N θ c_in r,
      (if badAt9 X s N θ pred vOut c_in r hist x = true then splitPMF9 X s N θ c_in r x else 0) =
      ∏ e, f e (x e) := by
    intro x
    have hbad_eq : badAt9 X s N θ pred vOut c_in r hist x =
        decide ((x e₀).val = c_in r e₀) := by
      unfold badAt9; simp only [hex, ↓reduceDIte]; rfl
    rw [hbad_eq]
    by_cases hx : (x e₀).val = c_in r e₀
    · simp only [hx, decide_true, ↓reduceIte, splitPMF9]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e = e₀
      · subst he; simp [f, hx, δ]
      · simp [f, he, δ]
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
      symm; exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [f, hx])
  simp_rw [hrew]
  rw [← Fintype.prod_sum f, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
  have hrest : ∏ e ∈ Finset.univ.erase e₀, ∑ k : Fin (c_in r e + 1), f e k = 1 := by
    refine Finset.prod_eq_one fun e he => ?_
    simp only [f, (Finset.mem_erase.mp he).1, ↓reduceIte]
    exact sum_binomTerm_eq_one hδ0 (c_in r e)
  have hmain : ∑ k : Fin (c_in r e₀ + 1), f e₀ k = ((1 + δ)⁻¹) ^ (c_in r e₀) := by
    rw [Finset.sum_eq_single (Fin.last (c_in r e₀))]
    · simp [f, binomTerm_self]
    · intro k _ hkne; simp [f, show k.val ≠ c_in r e₀ from fun h => hkne (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrest, mul_one, hmain]
  exact pow_le_of_le_one (inv_nonneg.mpr (by linarith only [hδ0])) (inv_le_one_of_one_le₀ (by linarith only [hδ0])) (by omega)

/-- Predicate-generic demand condition: `pred` holds on combined state, every demand is met,
and at least `γ * s` demands occur across blocks `0..s-1`. -/
def demandOK9 (X s N : ℕ) (θ : ℝ) (pred : ℕ → Bool) (vOut : ℕ)
    (c_in : BlockCfg X s N θ) (ω : ∀ r : Fin s, SplitΩ X s N θ c_in r) : Prop :=
  open Classical in
  pred (vOut * evalBlocks X s N θ c_in) = true ∧
  (∀ r : Fin s,
    let hist : ∀ j : Fin r.val, SplitΩ X s N θ c_in ⟨j.val, by omega⟩ := fun j => ω ⟨j.val, by omega⟩
    demAt9 X s N θ pred vOut c_in r hist = true →
      badAt9 X s N θ pred vOut c_in r hist (ω r) = true) ∧
  gammaConst * (s : ℝ) ≤
    ((Finset.univ.filter (fun r : Fin s =>
      demAt9 X s N θ pred vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true)).card : ℝ)

private lemma demandOK9_congr {X s N : ℕ} {θ : ℝ} {pred : ℕ → Bool} {vOut : ℕ}
    {c₁ c₂ : BlockCfg X s N θ} (hc : c₁ = c₂)
    (ω₁ : ∀ r : Fin s, SplitΩ X s N θ c₁ r) (ω₂ : ∀ r : Fin s, SplitΩ X s N θ c₂ r)
    (hω : ∀ r e, (ω₁ r e).val = (ω₂ r e).val) :
    demandOK9 X s N θ pred vOut c₁ ω₁ = demandOK9 X s N θ pred vOut c₂ ω₂ := by
  subst hc; congr 1; funext r e; exact Fin.ext (hω r e)

/-- Stretched-exponential decay factor `exp(-γ s^{1/4} / 2)` (with `1` at `s = 0`). -/
noncomputable def decayFactor9 (s : ℕ) : ℝ :=
  if s = 0 then 1 else Real.exp (-gammaConst * Real.exp (Real.log (s : ℝ) / 4) / 2)

lemma decayFactor9_pos (s : ℕ) : 0 < decayFactor9 s := by
  unfold decayFactor9; split_ifs <;> [norm_num; exact Real.exp_pos _]

lemma decayFactor9_le_one (s : ℕ) : decayFactor9 s ≤ 1 := by
  unfold decayFactor9; split_ifs
  · exact le_rfl
  · refine Real.exp_le_one_iff.mpr ?_
    have := mul_nonneg gammaConst_pos.le (Real.exp_pos (Real.log (s : ℝ) / 4)).le; linarith only [this]

lemma decayFactor9_le_inv_pow (m s : ℕ) (hs : 1 ≤ s) :
    decayFactor9 s ≤ (Nat.factorial (4 * m) : ℝ) * (2 / gammaConst) ^ (4 * m) * ((s : ℝ) ^ m)⁻¹ := by
  unfold decayFactor9; rw [if_neg (by omega)]
  set x : ℝ := gammaConst * Real.exp (Real.log (s : ℝ) / 4) / 2
  have hx_pos : 0 < x := by have := gammaConst_pos; positivity
  have h1 := Real.pow_div_factorial_le_exp x hx_pos.le (4 * m)
  have hfac_pos : (0 : ℝ) < Nat.factorial (4 * m) := by exact_mod_cast Nat.factorial_pos _
  have hinv : Real.exp (-x) ≤ (Nat.factorial (4 * m) : ℝ) / x ^ (4 * m) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx_pos _), one_mul]
    exact ((div_le_iff₀ hfac_pos).mp h1).trans (le_of_eq (mul_comm _ _))
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hx_pow : x ^ (4 * m) = (gammaConst / 2) ^ (4 * m) * (s : ℝ) ^ m := by
    dsimp [x]
    rw [show gammaConst * Real.exp (Real.log (s : ℝ) / 4) / 2 = (gammaConst / 2) * Real.exp (Real.log (s : ℝ) / 4) by ring,
      mul_pow, ← Real.exp_natCast_mul]
    congr 1
    rw [show ((4 * m : ℕ) : ℝ) * (Real.log (s : ℝ) / 4) = (m : ℝ) * Real.log (s : ℝ) by push_cast; ring,
      Real.exp_natCast_mul, Real.exp_log hs_pos]
  rw [show -gammaConst * Real.exp (Real.log (s : ℝ) / 4) / 2 = -x by dsimp [x]; ring]
  refine hinv.trans (le_of_eq ?_)
  rw [hx_pow]
  have hg := gammaConst_pos.ne'
  field_simp [hg, hs_pos.ne']
  rw [← mul_pow]; field_simp [hg]; simp

/-- Conditional supermartingale bound on `demandOK9` for fixed `(pred, vOut, c_in)`. -/
theorem cond_demand_bound9 {X s N : ℕ} {θ : ℝ} (pred : ℕ → Bool)
    (vOut : ℕ) (c_in : BlockCfg X s N θ) :
    (∑ ω : (∀ r : Fin s, SplitΩ X s N θ c_in r),
      if demandOK9 X s N θ pred vOut c_in ω then ∏ r : Fin s, splitPMF9 X s N θ c_in r (ω r) else 0) ≤
    if pred (vOut * evalBlocks X s N θ c_in) = true then decayFactor9 s else 0 := by
  classical
  by_cases htest : pred (vOut * evalBlocks X s N θ c_in) = true
  · simp only [htest, ↓reduceIte]
    cases s with
    | zero =>
      simp only [decayFactor9, ↓reduceIte]
      calc ∑ ω : (∀ r : Fin 0, SplitΩ X 0 N θ c_in r),
            (if demandOK9 X 0 N θ pred vOut c_in ω then ∏ r : Fin 0, splitPMF9 X 0 N θ c_in r (ω r) else 0)
          ≤ ∑ ω : (∀ r : Fin 0, SplitΩ X 0 N θ c_in r), 1 :=
            Finset.sum_le_sum fun ω _ => by split_ifs <;> simp
        _ = 1 := by simp
    | succ s' =>
      let s := s' + 1
      change (∑ ω : (∀ r : Fin s, SplitΩ X s N θ c_in r),
        if demandOK9 X s N θ pred vOut c_in ω then ∏ r : Fin s, splitPMF9 X s N θ c_in r (ω r) else 0) ≤
        decayFactor9 s
      have hs1 : 1 ≤ s := Nat.succ_pos s'
      have hsm := fin_supermartingale_le_one s (SplitΩ X s N θ c_in)
        (splitPMF9 X s N θ c_in) (splitPMF9_nonneg X s N θ c_in) (sum_splitPMF9_eq_one X s N θ c_in)
        (fun r => deltaVal9 (r.val + 1)) (fun r => (deltaVal9_pos _).le)
        (demAt9 X s N θ pred vOut c_in) (badAt9 X s N θ pred vOut c_in)
        (sum_splitPMF9_bad_le X s N θ pred vOut c_in)
      set E : ℝ := gammaConst * Real.exp (Real.log (s : ℝ) / 4) / 2
      have hdec : decayFactor9 s = 1 / Real.exp E := by
        unfold decayFactor9; rw [if_neg (by omega), one_div, ← Real.exp_neg]; congr 1; dsimp [E]; ring
      rw [hdec, le_div_iff₀ (Real.exp_pos E), Finset.sum_mul]
      refine (Finset.sum_le_sum fun ω _ => ?_).trans hsm
      by_cases hok : demandOK9 X s N θ pred vOut c_in ω
      · simp only [hok, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun r _ => splitPMF9_nonneg X s N θ c_in r (ω r))
        have hprod_eq : (∏ r : Fin s,
            if demAt9 X s N θ pred vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true then
              (if badAt9 X s N θ pred vOut c_in r (fun j => ω ⟨j.val, by omega⟩) (ω r) = true
               then 1 + deltaVal9 (r.val + 1) else 0)
            else 1) =
            ∏ r : Fin s, Real.exp (if demAt9 X s N θ pred vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true
              then Real.log (1 + deltaVal9 (r.val + 1)) else 0) := by
          refine Finset.prod_congr rfl fun r _ => ?_
          by_cases hd : demAt9 X s N θ pred vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true
          · simp only [hd, hok.2.1 r hd, ↓reduceIte]
            exact (Real.exp_log (by linarith only [deltaVal9_pos (r.val + 1)])).symm
          · simp [hd]
        rw [hprod_eq, ← Real.exp_sum]
        refine Real.exp_le_exp.mpr ?_
        have hstep : ∀ r : Fin s,
            (if demAt9 X s N θ pred vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true then deltaVal9 s / 2 else 0) ≤
            (if demAt9 X s N θ pred vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true then Real.log (1 + deltaVal9 (r.val + 1)) else 0) := by
          intro r; split_ifs
          · have h1 := log_one_add_ge_half (deltaVal9_pos (r.val + 1)).le (deltaVal9_le_one (r.val + 1))
            have h2 := deltaVal9_anti (by omega : 1 ≤ r.val + 1) r.isLt
            linarith only [h1, h2]
          · exact le_rfl
        calc E = (gammaConst * (s : ℝ)) * (deltaVal9 s / 2) := by
                dsimp [E]; rw [show gammaConst * (s : ℝ) * (deltaVal9 s / 2) = gammaConst * ((s : ℝ) * deltaVal9 s) / 2 by ring,
                  deltaVal9_mul_self_eq hs1]
          _ ≤ ((Finset.univ.filter fun r : Fin s =>
                demAt9 X s N θ pred vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true).card : ℝ) * (deltaVal9 s / 2) :=
              mul_le_mul_of_nonneg_right hok.2.2 (by linarith only [deltaVal9_pos s])
          _ = ∑ r : Fin s, if demAt9 X s N θ pred vOut c_in r (fun j => ω ⟨j.val, by omega⟩) = true then deltaVal9 s / 2 else 0 := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun r _ => hstep r
      · simp only [hok, ↓reduceIte, zero_mul]
        exact mul_nonneg (Finset.prod_nonneg fun r _ => splitPMF9_nonneg X s N θ c_in r (ω r))
          (Finset.prod_nonneg fun r _ => by have := (deltaVal9_pos (r.val + 1)).le; split_ifs <;> linarith only [this])
  · simp only [htest, Bool.false_eq_true, ↓reduceIte]
    have h0 : ∀ ω, ¬ demandOK9 X s N θ pred vOut c_in ω := fun ω h => absurd h.1 (by simp [htest])
    simp [h0]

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


lemma tsum_blockTailPMF_eq_one (X K N s : ℕ) (θ : ℝ) {δ : Fin K → ℝ} (hδ : ∀ l, 0 ≤ δ l) :
    ∑' κ : BlockTailCfg X K N s θ, blockTailPMF X K N s θ δ κ = 1 := by
  unfold blockTailPMF
  rw [tsum_fintype_pi]
  exact Finset.prod_eq_one fun l _ => tsum_jumpPMF N (fun _ _ => hδ l.1)

lemma restPrimes_prime {X K p : ℕ} {θ : ℝ} (hp : p ∈ restPrimes X K θ) : Nat.Prime p :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2

/-- Unified `demandOK9` lift for a full pair `(k, d)`. -/
def demandOKPair9 {X K N : ℕ} {θ : ℝ} (s : ℕ) (hs : s ≤ K) (pred : ℕ → Bool)
    (useK useD : Fin K → Bool) (u₀ : ℕ) (k d : BlockCfg X K N θ) : Prop :=
  demandOK9 X s N θ pred (vOutOf X K N s θ useK useD u₀ k d)
    (fun r e => k ⟨r.val, by omega⟩ e + d ⟨r.val, by omega⟩ e)
    (fun r e => ⟨k ⟨r.val, by omega⟩ e, by dsimp; omega⟩)

/-- Enlarged product `V_1 = V' * A_{[1,s]}` formed from `(u₀, k, d)`. -/
noncomputable def v1Of {X K N : ℕ} {θ : ℝ} (s : ℕ) (hs : s ≤ K)
    (useK useD : Fin K → Bool) (u₀ : ℕ) (k d : BlockCfg X K N θ) : ℕ :=
  vOutOf X K N s θ useK useD u₀ k d *
    evalBlocks X s N θ (fun r e => k ⟨r.val, by omega⟩ e + d ⟨r.val, by omega⟩ e)

lemma v1Of_dvd_full {X K N s : ℕ} {θ : ℝ} (hs : s ≤ K)
    (useK useD : Fin K → Bool) (u₀ : ℕ) (k d : BlockCfg X K N θ) :
    v1Of s hs useK useD u₀ k d ∣
      u₀ * evalBlocks X K N θ (fun l e => k l e + d l e) := by
  unfold v1Of vOutOf evalBlocks
  rw [prod_fin_split hs (fun l : Fin K => evalJump (blockPrimes X θ (l.val + 1)) N (fun e => k l e + d l e)),
    prod_fin_split hs (fun l : Fin K => if s ≤ l.val then
      (if useK l then evalJump (blockPrimes X θ (l.val + 1)) N (k l) else 1) *
      (if useD l then evalJump (blockPrimes X θ (l.val + 1)) N (d l) else 1) else 1)]
  have hp1 : ∏ r : Fin s, (if s ≤ r.val then
      (if useK ⟨r.val, by omega⟩ then evalJump (blockPrimes X θ (r.val + 1)) N (k ⟨r.val, by omega⟩) else 1) *
      (if useD ⟨r.val, by omega⟩ then evalJump (blockPrimes X θ (r.val + 1)) N (d ⟨r.val, by omega⟩) else 1) else 1) = 1 :=
    Finset.prod_eq_one fun r _ => by simp [show ¬ s ≤ r.val by omega]
  rw [hp1, one_mul, mul_right_comm, mul_assoc]
  refine Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ ?_)
  refine Finset.prod_dvd_prod_of_dvd _ _ fun l _ => ?_
  have hge : s ≤ l.1.val := by have := l.2; omega
  simp only [hge, ↓reduceIte]
  rw [evalJump_add]
  cases useK l.1 <;> cases useD l.1 <;> simp [dvd_mul_left, dvd_mul_right]

/-- Splitting inequality: integrates out `(k₁, d₁)` conditional on `c₁ = k₁ + d₁` and keeps
any `elig` predicate that depends only on `V₁` outside the split so unit averaging applies cleanly. -/
theorem eq7_split_step {X K N s : ℕ} {θ : ℝ} (hs : s ≤ K)
    (pred : ℕ → Bool) (elig : ℕ → Prop)
    (useK useD : Fin K → Bool) :
    (∑' u₀ : ℕ, ∑' k : BlockCfg X K N θ, ∑' d : BlockCfg X K N θ,
      geoWeight (restPrimes X K θ) u₀ *
        blockPMF X K N θ (fun _ => 1) k *
        blockPMF X K N θ (fun l => deltaVal9 (l.val + 1)) d *
        if demandOKPair9 s hs pred useK useD u₀ k d ∧ elig (v1Of s hs useK useD u₀ k d) then 1 else 0) ≤
      ENNReal.ofReal (decayFactor9 s) *
        ∑' u₀ : ℕ, ∑' k₂ : BlockTailCfg X K N s θ, ∑' d₂ : BlockTailCfg X K N s θ,
          ∑' c₁ : BlockCfg X s N θ,
            geoWeight (restPrimes X K θ) u₀ *
              blockTailPMF X K N s θ (fun _ => 1) k₂ *
              blockTailPMF X K N s θ (fun l => deltaVal9 (l.val + 1)) d₂ *
              blockPMF X s N θ (fun r => 1 + deltaVal9 (r.val + 1)) c₁ *
              if elig (vOutTail X K N s θ useK useD u₀ k₂ d₂ * evalBlocks X s N θ c₁) then 1 else 0 := by
  classical
  set δ : Fin K → ℝ := fun l => deltaVal9 (l.val + 1)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun u₀ => ?_
  rw [tsum_split_blocks hs, ← ENNReal.tsum_mul_left]
  have hsplit_d : ∀ (k₁ : BlockCfg X s N θ) (k₂ : BlockTailCfg X K N s θ),
      (∑' d : BlockCfg X K N θ,
        geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) (joinBlockCfg k₁ k₂) *
          blockPMF X K N θ δ d *
          if demandOKPair9 s hs pred useK useD u₀ (joinBlockCfg k₁ k₂) d ∧
              elig (v1Of s hs useK useD u₀ (joinBlockCfg k₁ k₂) d) then 1 else 0) =
      ∑' (d₁ : BlockCfg X s N θ), ∑' (d₂ : BlockTailCfg X K N s θ),
        geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) (joinBlockCfg k₁ k₂) *
          blockPMF X K N θ δ (joinBlockCfg d₁ d₂) *
          if demandOKPair9 s hs pred useK useD u₀ (joinBlockCfg k₁ k₂) (joinBlockCfg d₁ d₂) ∧
              elig (v1Of s hs useK useD u₀ (joinBlockCfg k₁ k₂) (joinBlockCfg d₁ d₂)) then 1 else 0 :=
    fun k₁ k₂ => tsum_split_blocks hs (fun d =>
      geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) (joinBlockCfg k₁ k₂) *
        blockPMF X K N θ δ d *
        if demandOKPair9 s hs pred useK useD u₀ (joinBlockCfg k₁ k₂) d ∧
            elig (v1Of s hs useK useD u₀ (joinBlockCfg k₁ k₂) d) then 1 else 0)
  simp_rw [hsplit_d]
  rw [tsum_comm]
  refine tsum_le_tsum fun k₂ => ?_
  have hswap3 : ∀ F : BlockCfg X s N θ → BlockCfg X s N θ → BlockTailCfg X K N s θ → ℝ≥0∞,
      (∑' a, ∑' b, ∑' c, F a b c) = ∑' c, ∑' a, ∑' b, F a b c :=
    fun F => (tsum_congr fun _ => tsum_comm).trans tsum_comm
  rw [hswap3, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun d₂ => ?_
  set vOut := vOutTail X K N s θ useK useD u₀ k₂ d₂
  set outer := geoWeight (restPrimes X K θ) u₀ *
    blockTailPMF X K N s θ (fun _ => 1) k₂ * blockTailPMF X K N s θ δ d₂
  have hrew : ∀ k₁ d₁,
      geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) (joinBlockCfg k₁ k₂) *
        blockPMF X K N θ δ (joinBlockCfg d₁ d₂) *
        (if demandOKPair9 s hs pred useK useD u₀ (joinBlockCfg k₁ k₂) (joinBlockCfg d₁ d₂) ∧
            elig (v1Of s hs useK useD u₀ (joinBlockCfg k₁ k₂) (joinBlockCfg d₁ d₂)) then (1 : ℝ≥0∞) else 0) =
      outer * (blockPMF X s N θ (fun _ => 1) k₁ * blockPMF X s N θ (fun r => δ ⟨r.val, by omega⟩) d₁ *
        if demandOK9 X s N θ pred vOut (fun r e => k₁ r e + d₁ r e)
            (fun r e => ⟨k₁ r e, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩) ∧
          elig (vOut * evalBlocks X s N θ (fun r e => k₁ r e + d₁ r e)) then 1 else 0) := by
    intro k₁ d₁
    rw [blockPMF_join hs, blockPMF_join hs]
    have hdok : demandOKPair9 s hs pred useK useD u₀ (joinBlockCfg k₁ k₂) (joinBlockCfg d₁ d₂) ↔
        demandOK9 X s N θ pred vOut (fun r e => k₁ r e + d₁ r e)
          (fun r e => ⟨k₁ r e, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩) := by
      unfold demandOKPair9; rw [vOutOf_join hs]
      simp only [demandOK9, vState, vStateDec, demAt9, badAt9, joinBlockCfg, Fin.is_lt, ↓reduceDIte, vOut]
    have hv1 : v1Of s hs useK useD u₀ (joinBlockCfg k₁ k₂) (joinBlockCfg d₁ d₂) =
        vOut * evalBlocks X s N θ (fun r e => k₁ r e + d₁ r e) := by
      unfold v1Of; rw [vOutOf_join hs]
      simp only [joinBlockCfg, Fin.is_lt, ↓reduceDIte, vOut]
    simp only [hdok, hv1, outer]; ring
  simp_rw [hrew]
  simp_rw [ENNReal.tsum_mul_left]
  have hmid :
      (∑' k₁ : BlockCfg X s N θ, ∑' d₁ : BlockCfg X s N θ,
        blockPMF X s N θ (fun _ => 1) k₁ *
          blockPMF X s N θ (fun r => δ ⟨r.val, by omega⟩) d₁ *
          (if demandOK9 X s N θ pred vOut (fun r e => k₁ r e + d₁ r e)
              (fun r e => ⟨k₁ r e, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩) ∧
            elig (vOut * evalBlocks X s N θ (fun r e => k₁ r e + d₁ r e)) then (1 : ℝ≥0∞) else 0)) ≤
      ∑' c₁ : BlockCfg X s N θ,
        blockPMF X s N θ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
          (if elig (vOut * evalBlocks X s N θ c₁) then 1 else 0) *
          ENNReal.ofReal (decayFactor9 s) := by
    exact (le_of_eq (tsum_conv_blocks _)).trans (tsum_le_tsum fun c₁ => by
      have hterm : ∀ ω : (∀ r : Fin s, SplitΩ X s N θ c₁ r),
          blockPMF X s N θ (fun _ => 1) (fun r e => (ω r e).val) *
            blockPMF X s N θ (fun r => δ ⟨r.val, by omega⟩) (fun r e => c₁ r e - (ω r e).val) *
            (if demandOK9 X s N θ pred vOut (fun r e => (ω r e).val + (c₁ r e - (ω r e).val))
                (fun r e => ⟨(ω r e).val, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩) ∧
              elig (vOut * evalBlocks X s N θ (fun r e => (ω r e).val + (c₁ r e - (ω r e).val))) then (1 : ℝ≥0∞) else 0) =
          blockPMF X s N θ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
            (if elig (vOut * evalBlocks X s N θ c₁) then 1 else 0) *
            ENNReal.ofReal (if demandOK9 X s N θ pred vOut c₁ ω
              then ∏ r : Fin s, splitPMF9 X s N θ c₁ r (ω r) else 0) := by
        intro ω
        have hc_eq : (fun r e => (ω r e).val + (c₁ r e - (ω r e).val)) = c₁ :=
          funext fun r => funext fun e => Nat.add_sub_of_le (Nat.lt_succ_iff.mp (ω r e).isLt)
        rw [demandOK9_congr hc_eq _ _ (fun _ _ => rfl), hc_eq]
        have hpmf_split :
            blockPMF X s N θ (fun _ => 1) (fun r e => (ω r e).val) *
              blockPMF X s N θ (fun r => δ ⟨r.val, by omega⟩) (fun r e => c₁ r e - (ω r e).val) =
            blockPMF X s N θ (fun r => 1 + δ ⟨r.val, by omega⟩) c₁ *
              ENNReal.ofReal (∏ r : Fin s, splitPMF9 X s N θ c₁ r (ω r)) := by
          unfold blockPMF jumpPMF splitPMF9
          rw [ENNReal.ofReal_prod_of_nonneg (fun r _ => Finset.prod_nonneg fun _ _ => binomTerm_nonneg (deltaVal9_pos _).le _ _),
            ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => binomTerm_nonneg (deltaVal9_pos _).le _ _),
            ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun e _ => ?_
          simp only [one_mul]
          have hle : (ω r e).val ≤ c₁ r e := Nat.lt_succ_iff.mp (ω r e).isLt
          have hsp := poisPMF_split (jumpRate e.1.val e.2) (deltaVal9 (r.val + 1)) (deltaVal9_pos _).le (c₁ r e) (ω r e).val hle
          rw [← ENNReal.ofReal_mul (poisPMF_nonneg (jumpRate_nonneg _ _) _),
            ← ENNReal.ofReal_mul (poisPMF_nonneg (mul_nonneg (by linarith only [deltaVal9_pos (r.val + 1)]) (jumpRate_nonneg _ _)) _)]
          exact congrArg ENNReal.ofReal hsp
        rw [hpmf_split]
        by_cases he : elig (vOut * evalBlocks X s N θ c₁) <;> by_cases hok : demandOK9 X s N θ pred vOut c₁ ω <;> simp [he, hok]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => by
        split_ifs
        · exact Finset.prod_nonneg fun r _ => splitPMF9_nonneg X s N θ c₁ r (ω r)
        · exact le_rfl)]
      have hcb := (cond_demand_bound9 pred vOut c₁).trans (by split_ifs; exact le_rfl; exact (decayFactor9_pos s).le)
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hcb) _)
  refine (mul_le_mul_right hmid outer).trans (le_of_eq ?_)
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun c₁ => by dsimp [outer, vOut, δ]; ring

/-- Cauchy–Schwarz bound `(8)` for any `[0, 1]`-valued function `h` via AM-GM. -/
noncomputable def usePrimes (X K : ℕ) (τ : ℝ) (useK : Fin K → Bool) : Finset ℕ :=
  restPrimes X K τ ∪ (Finset.univ.filter (fun l : Fin K => useK l = true)).biUnion
    (fun l => blockPrimes X τ (l.val + 1))

lemma allBlockPrimes_subset_primesLE {X K : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    allBlockPrimes X K τ ⊆ Nat.primesLE X :=
  Finset.biUnion_subset.mpr fun _ _ => blockPrimes_subset_primesLE hX hτ0 hτ1

lemma blockPrimes_fin_disjoint {X K : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ) :
    Pairwise (fun i j : Fin K => Disjoint (blockPrimes X τ (i.val + 1)) (blockPrimes X τ (j.val + 1))) := by
  intro i j hij
  exact Erdos25SdnbeModel.blockPrimes_pairwise_disjoint hX hτ0 (i.val + 1) (j.val + 1) (by omega) (by omega) (fun h => hij (Fin.ext (by omega)))

lemma usePrimes_all_true {X K : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    usePrimes X K τ (fun _ => true) = Nat.primesLE X := by
  unfold usePrimes restPrimes allBlockPrimes
  simp only [Finset.filter_true]
  exact Finset.sdiff_union_of_subset (allBlockPrimes_subset_primesLE hX hτ0 hτ1)


lemma usePrimes_ne_eq_sdiff {X K s : ℕ} {θ : ℝ} (hX : 1 ≤ X) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hs : s < K) :
    usePrimes X K θ (fun l => decide (l.val ≠ s)) = Nat.primesLE X \ blockPrimes X θ (s + 1) := by
  ext p
  simp only [usePrimes, restPrimes, allBlockPrimes, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, decide_eq_true_eq]
  constructor
  · rintro (⟨hpX, hnot⟩ | ⟨l, hlne, hpl⟩)
    · exact ⟨hpX, fun h => hnot ⟨⟨s, hs⟩, h⟩⟩
    · exact ⟨blockPrimes_subset_primesLE hX hθ0 hθ1 hpl,
        Finset.disjoint_left.mp (Erdos25SdnbeModel.blockPrimes_pairwise_disjoint hX hθ0 (l.val + 1) (s + 1) (by omega) (by omega) (by omega)) hpl⟩
  · rintro ⟨hpX, hns⟩
    by_cases hall : ∃ l : Fin K, p ∈ blockPrimes X θ (l.val + 1)
    · rcases hall with ⟨l, hpl⟩; exact Or.inr ⟨l, fun h => hns (h ▸ hpl), hpl⟩
    · exact Or.inl ⟨hpX, hall⟩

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
  rw [Finset.prod_biUnion (fun i _ j _ hij => blockPrimes_fin_disjoint hX hτ0 hij),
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
      (fun a b hab => blockPrimes_fin_disjoint hX hτ0 (fun h => hab (Subtype.ext h)))
      N (restrictSmooth BJ v) (fun l p hp => by
        rw [factorization_restrictSmooth hBJ_p]
        have hpBJ : p ∈ BJ := Finset.mem_biUnion.mpr ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, hp⟩
        simp only [hpBJ, ↓reduceIte]
        exact hv_le p (blockPrimes_subset_primesLE hX hτ0 hτ1 hp))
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

/-- Cauchy–Schwarz bound `(8)`: for `h : ℕ → ℝ` with `0 ≤ h ≤ 1` and `E_geo[h] ≤ β`,
under the enlarged Poisson law `E_{1+δ}[h(u₀ * eval c)] ≤ c8Const * sqrtR β`. -/
theorem eq8_cauchy_schwarz {k C s₀ X N : ℕ} {α θ β : ℝ}
    (hGood : GoodX k C α θ s₀ X) (hXN : X + 1 ≤ N) (hβ0 : 0 < β)
    (h : ℕ → ℝ) (h01 : ∀ u, 0 ≤ h u ∧ h u ≤ 1)
    (hmean : (∑' u : ℕ, geoWeight (Nat.primesLE X) u * ENNReal.ofReal (h u)) ≤ ENNReal.ofReal β) :
    (∑' u₀ : ℕ, ∑' c : BlockCfg X (JBlocks X θ) N θ,
      geoWeight (restPrimes X (JBlocks X θ) θ) u₀ *
        blockPMF X (JBlocks X θ) N θ (fun l => 1 + deltaVal9 (l.val + 1)) c *
        ENNReal.ofReal (h (u₀ * evalBlocks X (JBlocks X θ) N θ c))) ≤
      ENNReal.ofReal (c8Const * sqrtR β) := by
  set K := JBlocks X θ
  have hX1 : 1 ≤ X := by have := hGood.hX; omega
  have hθ0 := hGood.hθ0.le
  have hθ1 : θ ≤ 1 := by
    have h1 := (lt_div_iff₀ (by unfold B1Const; norm_num)).mp hGood.hθ
    have hB : (4 * (B1Const : ℝ)) = 2560 := by unfold B1Const; norm_num
    rw [hB] at h1; linarith only [h1, hGood.hθ0, hGood.hα1]
  -- Base expectation under `geoWeight * blockPMF(1)` is at most `exp 1 * β`
  have hbase : (∑' u₀ : ℕ, ∑' c : BlockCfg X K N θ,
      geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) c *
        ENNReal.ofReal (h (u₀ * evalBlocks X K N θ c))) ≤
      ENNReal.ofReal (Real.exp 1 * β) := by
    have hdisj : Disjoint (restPrimes X K θ) (allBlockPrimes X K θ) := Finset.sdiff_disjoint
    have hunion : restPrimes X K θ ∪ allBlockPrimes X K θ = Nat.primesLE X :=
      Finset.sdiff_union_of_subset (allBlockPrimes_subset_primesLE hX1 hθ0 hθ1)
    calc _ ≤ ∑' u₀ : ℕ, geoWeight (restPrimes X K θ) u₀ *
              (ENNReal.ofReal (Real.exp 1) * ∑' u : ℕ, geoWeight (allBlockPrimes X K θ) u * ENNReal.ofReal (h (u₀ * u))) := by
            refine tsum_le_tsum fun u₀ => ?_
            simp_rw [mul_assoc, ENNReal.tsum_mul_left]
            exact mul_le_mul_right (tsum_blocks_jump_le_geo
              (fun l : Fin K => blockPrimes X θ (l.val + 1))
              (fun _ _ hp => blockPrimes_prime hp)
              (blockPrimes_fin_disjoint hX1 hθ0)
              (fun _ => blockPrimes_subset_primesLE hX1 hθ0 hθ1) hXN
              (fun u => ENNReal.ofReal (h (u₀ * u)))) _
      _ = ENNReal.ofReal (Real.exp 1) * ∑' u : ℕ, geoWeight (Nat.primesLE X) u * ENNReal.ofReal (h u) := by
            have hsw : ∀ u₀ : ℕ, geoWeight (restPrimes X K θ) u₀ *
                (ENNReal.ofReal (Real.exp 1) * ∑' u : ℕ, geoWeight (allBlockPrimes X K θ) u * ENNReal.ofReal (h (u₀ * u))) =
                ENNReal.ofReal (Real.exp 1) * (geoWeight (restPrimes X K θ) u₀ *
                  ∑' u : ℕ, geoWeight (allBlockPrimes X K θ) u * ENNReal.ofReal (h (u₀ * u))) := fun _ => by ring
            simp_rw [hsw, ENNReal.tsum_mul_left]
            congr 1; rw [← hunion]
            simp_rw [← ENNReal.tsum_mul_left, ← mul_assoc]
            exact (tsum_geoWeight_union (S := restPrimes X K θ) (T := allBlockPrimes X K θ)
              (fun _ hp => restPrimes_prime hp)
              (fun _ hp => blockPrimes_prime (Finset.mem_biUnion.mp hp).choose_spec.2) hdisj
              (fun u => ENNReal.ofReal (h u))).symm
      _ ≤ ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal β := mul_le_mul_right hmean _
      _ = ENNReal.ofReal (Real.exp 1 * β) := (ENNReal.ofReal_mul (Real.exp_pos 1).le).symm
  -- AM-GM: `h * L ≤ h / (2 t) + (t / 2) * L^2`
  set t : ℝ := Real.exp ((Real.log β + 1 - 3 * lambdaMax) / 2)
  have ht_pos : 0 < t := Real.exp_pos _
  have hpw : ∀ u₀ c,
      blockPMF X K N θ (fun l => 1 + deltaVal9 (l.val + 1)) c * ENNReal.ofReal (h (u₀ * evalBlocks X K N θ c)) ≤
      blockPMF X K N θ (fun _ => 1) c *
        (ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal (h (u₀ * evalBlocks X K N θ c)) +
         ENNReal.ofReal (t / 2) * ENNReal.ofReal ((blockLik9 X K N θ c) ^ 2)) := by
    intro u₀ c
    rw [blockPMF_enlarged_eq_lik9, mul_assoc]
    refine mul_le_mul_right ?_ _
    have hL_nn := blockLik9_nonneg X K N θ c
    have hh := h01 (u₀ * evalBlocks X K N θ c)
    have hh0 : 0 ≤ h (u₀ * evalBlocks X K N θ c) := hh.1
    rw [← ENNReal.ofReal_mul hL_nn, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) hh0) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have ham : 0 ≤ (h (u₀ * evalBlocks X K N θ c) - t * blockLik9 X K N θ c) ^ 2 := sq_nonneg _
    have hsq : h (u₀ * evalBlocks X K N θ c) ^ 2 ≤ h (u₀ * evalBlocks X K N θ c) := by nlinarith only [hh]
    have hdiv : 0 ≤ 1 / (2 * t) := by positivity
    rw [show 1 / (2 * t) * h (u₀ * evalBlocks X K N θ c) + t / 2 * blockLik9 X K N θ c ^ 2 =
      (h (u₀ * evalBlocks X K N θ c) + (t * blockLik9 X K N θ c) ^ 2) / (2 * t) by field_simp [ht_pos.ne']]
    rw [le_div_iff₀ (by linarith only [ht_pos])]
    nlinarith only [ham, hsq]
  have hsum_L2 : (∑' u₀ : ℕ, ∑' c : BlockCfg X K N θ,
      geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) c *
        ENNReal.ofReal ((blockLik9 X K N θ c) ^ 2)) ≤ ENNReal.ofReal (Real.exp (3 * lambdaMax)) := by
    simp_rw [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
      tsum_geoWeight (fun _ hp => restPrimes_prime hp), one_mul]
    exact tsum_blockLik9_sq_le hGood
  calc _ ≤ (∑' u₀ : ℕ, ∑' c : BlockCfg X K N θ,
            (ENNReal.ofReal (1 / (2 * t)) * (geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) c *
                ENNReal.ofReal (h (u₀ * evalBlocks X K N θ c))) +
             ENNReal.ofReal (t / 2) * (geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) c *
                ENNReal.ofReal ((blockLik9 X K N θ c) ^ 2)))) := by
          refine tsum_le_tsum fun u₀ => tsum_le_tsum fun c => ?_
          rw [mul_assoc]
          exact (mul_le_mul_right (hpw u₀ c) _).trans (le_of_eq (by ring))
    _ = ENNReal.ofReal (1 / (2 * t)) * (∑' u₀ : ℕ, ∑' c : BlockCfg X K N θ,
            geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) c *
              ENNReal.ofReal (h (u₀ * evalBlocks X K N θ c))) +
        ENNReal.ofReal (t / 2) * (∑' u₀ : ℕ, ∑' c : BlockCfg X K N θ,
            geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) c *
              ENNReal.ofReal ((blockLik9 X K N θ c) ^ 2)) := by
          simp_rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal (Real.exp 1 * β) +
        ENNReal.ofReal (t / 2) * ENNReal.ofReal (Real.exp (3 * lambdaMax)) :=
          add_le_add (mul_le_mul_right hbase _) (mul_le_mul_right hsum_L2 _)
    _ = ENNReal.ofReal (c8Const * sqrtR β) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          have h1 : 1 / (2 * t) * (Real.exp 1 * β) = (c8Const * sqrtR β) / 2 := by
            unfold c8Const sqrtR t
            rw [show Real.exp 1 * β = Real.exp (Real.log β + 1) by rw [Real.exp_add, Real.exp_log hβ0]; ring,
              show 1 / (2 * Real.exp ((Real.log β + 1 - 3 * lambdaMax) / 2)) * Real.exp (Real.log β + 1) =
                (Real.exp (-((Real.log β + 1 - 3 * lambdaMax) / 2)) * Real.exp (Real.log β + 1)) / 2 by
                rw [Real.exp_neg]; ring,
              ← Real.exp_add, ← Real.exp_add]
            congr 2; ring
          have h2 : t / 2 * Real.exp (3 * lambdaMax) = (c8Const * sqrtR β) / 2 := by
            unfold c8Const sqrtR t
            rw [div_eq_mul_inv, mul_right_comm, ← Real.exp_add, ← Real.exp_add]
            congr 2; ring
          linarith only [h1, h2]

/-- General lift from `Finset.Icc 1 M` (for `M + 1 ≤ N`) to the `(u₀, k)` Poisson sum. -/
lemma sum_geoWeight_goodV_le9 {X K N M : ℕ} {θ : ℝ} (hX : 1 ≤ X) (hMN : M + 1 ≤ N)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (useK : Fin K → Bool)
    (goodV : ℕ → Prop) (Pkd : ℕ → BlockCfg X K N θ → Prop)
    (hgood : ∀ v ∈ Finset.Icc 1 M, goodV v →
      IsSmooth (usePrimes X K θ useK) v ∧
      ∀ k : BlockCfg X K N θ, matchesUseK useK v k →
        Pkd (restrictSmooth (restPrimes X K θ) v) k) :
    (∑ v ∈ Finset.Icc 1 M, if goodV v then geoWeight (usePrimes X K θ useK) v else 0) ≤
      ∑' u₀ : ℕ, ∑' k : BlockCfg X K N θ,
        geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) k *
          if Pkd u₀ k then 1 else 0 := by
  classical
  have hstep : ∀ v ∈ Finset.Icc 1 M,
      (if goodV v then geoWeight (usePrimes X K θ useK) v else 0) ≤
      ∑' k : BlockCfg X K N θ,
        if goodV v ∧ matchesUseK useK v k then
          geoWeight (restPrimes X K θ) (restrictSmooth (restPrimes X K θ) v) *
            blockPMF X K N θ (fun _ => 1) k
        else 0 := by
    intro v hvI
    by_cases hgv : goodV v
    · simp only [hgv, ↓reduceIte, true_and]
      rcases hgood v hvI hgv with ⟨hsm, _⟩
      have hvM : v ≤ M := (Finset.mem_Icc.mp hvI).2
      have hfac_le : ∀ p ∈ Nat.primesLE X, v.factorization p ≤ N := fun p hp => by
        have hpr := (Nat.mem_primesLE.mp hp).2
        have hpow : 2 ^ v.factorization p ≤ p ^ v.factorization p := Nat.pow_le_pow_left hpr.two_le _
        have hdvd : p ^ v.factorization p ≤ v := Nat.le_of_dvd (Finset.mem_Icc.mp hvI).1 (Nat.ordProj_dvd v p)
        exact (Nat.lt_two_pow_self (n := v.factorization p)).le.trans (hpow.trans (hdvd.trans (by omega)))
      have hgb := geoWeight_usePrimes_le_jump hX hθ0 useK hfac_le hθ1
      simp only [hsm, ↓reduceIte] at hgb
      refine hgb.trans (le_of_eq ?_)
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun k => by split_ifs <;> simp
    · simp [hgv]
  calc ∑ v ∈ Finset.Icc 1 M, (if goodV v then geoWeight (usePrimes X K θ useK) v else 0)
      ≤ ∑ v ∈ Finset.Icc 1 M, ∑' k : BlockCfg X K N θ,
          if goodV v ∧ matchesUseK useK v k then
            geoWeight (restPrimes X K θ) (restrictSmooth (restPrimes X K θ) v) *
              blockPMF X K N θ (fun _ => 1) k
          else 0 := Finset.sum_le_sum hstep
    _ = ∑' k : BlockCfg X K N θ, ∑ v ∈ Finset.Icc 1 M,
          if goodV v ∧ matchesUseK useK v k then
            geoWeight (restPrimes X K θ) (restrictSmooth (restPrimes X K θ) v) *
              blockPMF X K N θ (fun _ => 1) k
          else 0 := (tsum_finset_sum_ennreal _ _).symm
    _ ≤ ∑' k : BlockCfg X K N θ, ∑' u₀ : ℕ,
          geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) k *
            if Pkd u₀ k then 1 else 0 := by
        refine tsum_le_tsum fun k => ?_
        let S := (Finset.Icc 1 M).filter (fun v => goodV v ∧ matchesUseK useK v k)
        let img := S.image (restrictSmooth (restPrimes X K θ))
        have hfilt : (∑ v ∈ Finset.Icc 1 M, if goodV v ∧ matchesUseK useK v k then
              geoWeight (restPrimes X K θ) (restrictSmooth (restPrimes X K θ) v) *
                blockPMF X K N θ (fun _ => 1) k else 0) =
            ∑ v ∈ S, geoWeight (restPrimes X K θ) (restrictSmooth (restPrimes X K θ) v) *
              blockPMF X K N θ (fun _ => 1) k := by
          dsimp only [S]; rw [Finset.sum_filter]
        rw [hfilt]
        have hinj : Set.InjOn (restrictSmooth (restPrimes X K θ)) (S : Set ℕ) := by
          intro v₁ hv₁ v₂ hv₂ heq
          rcases Finset.mem_filter.mp hv₁ with ⟨hv₁I, hg₁, hm₁⟩
          rcases Finset.mem_filter.mp hv₂ with ⟨hv₂I, hg₂, hm₂⟩
          rw [isSmooth_usePrimes_eq_mul hX hθ0 useK (hgood v₁ hv₁I hg₁).1 hm₁,
            isSmooth_usePrimes_eq_mul hX hθ0 useK (hgood v₂ hv₂I hg₂).1 hm₂, heq]
        calc ∑ v ∈ S, geoWeight (restPrimes X K θ) (restrictSmooth (restPrimes X K θ) v) *
              blockPMF X K N θ (fun _ => 1) k
            ≤ ∑ u₀ ∈ img, geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) k *
                if Pkd u₀ k then 1 else 0 := by
              rw [Finset.sum_image hinj]
              refine Finset.sum_le_sum fun v hvS => ?_
              rcases Finset.mem_filter.mp hvS with ⟨hvI, hgv, hmk⟩
              simp [(hgood v hvI hgv).2 k hmk]
          _ ≤ _ := sum_le_tsum img
    _ = _ := tsum_comm

/-- Few high singletons under the original Poisson block law `k`. -/
theorem tsum_fewHS_le {k C s₀ X N s : ℕ} {α θ : ℝ}
    (hGood : GoodX k C α θ s₀ X) (hXN : X + 1 ≤ N) (hsJ : s ≤ JBlocks X θ) :
    (∑' kcfg : BlockCfg X (JBlocks X θ) N θ,
      blockPMF X (JBlocks X θ) N θ (fun _ => 1) kcfg *
        if fewHighSingletons X θ s (evalBlocks X (JBlocks X θ) N θ kcfg) then 1 else 0) ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-(kappaConst * (s : ℝ) / 8))) := by
  classical
  set K := JBlocks X θ
  have hX1 : 1 ≤ X := by have := hGood.hX; omega
  have hθ0 := hGood.hθ0.le
  have hθ1 : θ ≤ 1 := by
    have h1 := (lt_div_iff₀ (by unfold B1Const; norm_num)).mp hGood.hθ
    have hB : (4 * (B1Const : ℝ)) = 2560 := by unfold B1Const; norm_num
    rw [hB] at h1; linarith only [h1, hGood.hθ0, hGood.hα1]
  have hiff : ∀ (k₁ : BlockCfg X s N θ) (k₂ : BlockTailCfg X K N s θ),
      fewHighSingletons X θ s (evalBlocks X K N θ (joinBlockCfg k₁ k₂)) ↔
      fewHighSingletons X θ s (evalBlocks X s N θ k₁) := by
    intro k₁ k₂
    unfold fewHighSingletons
    have hfeq : (Finset.Icc 1 s).filter (fun i => isHighSingleton X θ i (evalBlocks X K N θ (joinBlockCfg k₁ k₂))) =
        (Finset.Icc 1 s).filter (fun i => isHighSingleton X θ i (evalBlocks X s N θ k₁)) := by
      ext i; simp only [Finset.mem_filter]
      refine and_congr_right fun hi => ?_
      rcases Finset.mem_Icc.mp hi with ⟨hi1, his⟩
      rw [evalBlocks_join hsJ]
      have hrest_eq : restrictSmooth (blockPrimes X θ i)
          (evalBlocks X s N θ k₁ * ∏ l : {l : Fin K // ¬ l.val < s},
            evalJump (blockPrimes X θ (l.1.val + 1)) N (k₂ l)) =
          restrictSmooth (blockPrimes X θ i) (evalBlocks X s N θ k₁) := by
        unfold restrictSmooth
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [Nat.factorization_mul (evalBlocks_pos k₁).ne'
          (Finset.prod_pos fun _ _ => evalJump_pos (fun _ hq => blockPrimes_prime hq) N _).ne',
          add_apply]
        have hfac_zero : ∀ (T : Finset {l : Fin K // ¬ l.val < s}),
            (∏ l ∈ T, evalJump (blockPrimes X θ (l.1.val + 1)) N (k₂ l)).factorization p = 0 := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp
          | insert l T' hlT ih =>
            rw [Finset.prod_insert hlT, Nat.factorization_mul
              (evalJump_pos (fun _ hq => blockPrimes_prime hq) N _).ne'
              (Finset.prod_pos fun _ _ => evalJump_pos (fun _ hq => blockPrimes_prime hq) N _).ne',
              add_apply, ih, add_zero, factorization_evalJump (fun _ hq => blockPrimes_prime hq), dite_eq_right_iff]
            intro hpl
            exact absurd hpl (Finset.disjoint_left.mp (Erdos25SdnbeModel.blockPrimes_pairwise_disjoint hX1 hθ0 i (l.1.val + 1)
              hi1 (by omega) (by have := l.2; omega)) hp)
        rw [hfac_zero, add_zero]
      simp [isHighSingleton, hrest_eq]
    rw [hfeq]
  rw [tsum_split_blocks hsJ]
  have hcol : ∀ k₁ : BlockCfg X s N θ,
      (∑' k₂ : BlockTailCfg X K N s θ,
        blockPMF X K N θ (fun _ => 1) (joinBlockCfg k₁ k₂) *
          if fewHighSingletons X θ s (evalBlocks X K N θ (joinBlockCfg k₁ k₂)) then 1 else 0) =
      blockPMF X s N θ (fun _ => 1) k₁ *
        if fewHighSingletons X θ s (evalBlocks X s N θ k₁) then 1 else 0 := by
    intro k₁
    simp_rw [blockPMF_join hsJ, hiff k₁, mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
      tsum_blockTailPMF_eq_one X K N s θ (fun _ => zero_le_one), one_mul]
  simp_rw [hcol]
  have h1 := tsum_blocks_jump_le_geo
    (fun l : Fin s => blockPrimes X θ (l.val + 1))
    (fun _ _ hp => blockPrimes_prime hp)
    (blockPrimes_fin_disjoint hX1 hθ0)
    (fun _ => blockPrimes_subset_primesLE hX1 hθ0 hθ1) hXN
    (fun u => if fewHighSingletons X θ s u then 1 else 0)
  have hbi : (Finset.univ : Finset (Fin s)).biUnion (fun l => blockPrimes X θ (l.val + 1)) =
      (Finset.Icc 1 s).biUnion (blockPrimes X θ) := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
    exact ⟨fun ⟨l, h⟩ => ⟨l.val + 1, ⟨by omega, l.isLt⟩, h⟩, fun ⟨i, ⟨h1, h2⟩, h⟩ => ⟨⟨i - 1, by omega⟩, by rwa [show i - 1 + 1 = i by omega]⟩⟩
  rw [hbi] at h1
  have hrew : (∑' u : ℕ, geoWeight ((Finset.Icc 1 s).biUnion (blockPrimes X θ)) u *
      if fewHighSingletons X θ s u then 1 else 0) =
      ∑' u : ℕ, if fewHighSingletons X θ s u then geoWeight ((Finset.Icc 1 s).biUnion (blockPrimes X θ)) u else 0 :=
    tsum_congr fun u => by split_ifs <;> simp
  rw [hrew] at h1
  exact h1.trans ((mul_le_mul_right (geoWeight_fewHighSingletons_le hGood hsJ) _).trans
    (le_of_eq (ENNReal.ofReal_mul (Real.exp_pos 1).le).symm))

end Erdos25SdnbePoisson
