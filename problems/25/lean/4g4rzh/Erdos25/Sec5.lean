/-
Copyright 2026 Formalization of Erdős Problem 25 (Section 5: Adding Random Prime Powers).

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

@[expose] public section

open scoped BigOperators ENNReal
open Erdos25Arith Erdos25Smooth Erdos25Prob Erdos25Geo Erdos25Sec3 Erdos25Sec4

namespace Erdos25Sec5

/-! ### 1. Generic `tsum` product and convolution combinators -/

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

noncomputable def PConst (τ : ℝ) : ℝ := AConst + Real.log (Real.exp 1 / τ)

noncomputable def deltaVal (P : ℝ) (l : ℕ) : ℝ := AConst / (P + (l : ℝ))

noncomputable def lambdaMax : ℝ := Real.log (12288 * (RConst : ℝ))

noncomputable def cExpSec5 : ℝ := 2 * lambdaMax * Real.exp AConst * AConst ^ 2

noncomputable def c6Sec5 : ℝ := Real.exp (cExpSec5 + 1) * (1 + Real.exp 1)

lemma PConst_ge_log {τ : ℝ} : Real.log (Real.exp 1 / τ) ≤ PConst τ := by
  unfold PConst; linarith [AConst_ge_one]

lemma PConst_gt_AConst {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) : AConst < PConst τ := by
  unfold PConst
  have h1 : Real.exp 1 ≤ Real.exp 1 / τ := by
    rw [le_div_iff₀ hτ0]; nlinarith [Real.exp_pos 1]
  have h2 : (1 : ℝ) ≤ Real.log (Real.exp 1 / τ) := by
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  linarith

lemma PConst_gt_two {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) : 2 < PConst τ := by
  have hR : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
  have hA : (2 : ℝ) ≤ AConst := by unfold AConst; linarith
  linarith [PConst_gt_AConst hτ0 hτ1]

lemma exp_neg_PConst_le {τ : ℝ} (hτ0 : 0 < τ) : Real.exp (-PConst τ) ≤ τ := by
  calc Real.exp (-PConst τ)
      ≤ Real.exp (-Real.log (Real.exp 1 / τ)) := Real.exp_le_exp.mpr (by linarith [PConst_ge_log (τ := τ)])
    _ = (Real.exp 1 / τ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos (Real.exp_pos 1) hτ0)]
    _ = τ / Real.exp 1 := by field_simp
    _ ≤ τ := by rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith [Real.add_one_le_exp (1 : ℝ)]

lemma deltaVal_bounds {P : ℝ} (hP : AConst < P) (l : ℕ) :
    0 < deltaVal P (l + 1) ∧ deltaVal P (l + 1) ≤ 1 ∧ P * deltaVal P (l + 1) ≤ AConst := by
  have hA : (1 : ℝ) ≤ AConst := AConst_ge_one
  have hl : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
  unfold deltaVal
  refine ⟨div_pos (by linarith) (by linarith), ?_, ?_⟩
  · rw [div_le_one (by linarith)]; linarith
  · rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

lemma lambdaMax_pos : 0 < lambdaMax := by
  unfold lambdaMax
  have hR : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
  exact Real.log_pos (by linarith)

lemma cExpSec5_nonneg : 0 ≤ cExpSec5 := by
  unfold cExpSec5; have := lambdaMax_pos; positivity

lemma c6Sec5_pos : 0 < c6Sec5 := by
  unfold c6Sec5; positivity

lemma block_rate_sum_le {X Y N : ℕ} {τ : ℝ} (hX : 1 ≤ X) (hY : 2 ≤ Y) (hτ0 : 0 ≤ τ)
    {i : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ KBlocks X Y τ) :
    ∑ p ∈ blockPrimes X τ i, primeRateSum p N ≤ lambdaMax := by
  have hK1 : 1 ≤ KBlocks X Y τ := hi1.trans hiK
  set y := yScale X τ (i - 1)
  set z := yScale X τ i
  have hz2 : (2 : ℝ) ≤ z := yScale_ge_two_of_le_KBlocks hY hX hτ0 hK1 hiK
  have hy2 : (2 : ℝ) ≤ y := yScale_ge_two_of_le_KBlocks hY hX hτ0 hK1 (by omega)
  have hzy : z ≤ y := yScale_anti hX hτ0 (by omega)
  have h1 : ∀ p ∈ blockPrimes X τ i, primeRateSum p N ≤ -Real.log (1 - (p : ℝ)⁻¹) :=
    fun p hp => (primeRateSum_bounds p N (blockPrimes_prime hp).two_le).1
  have hpos : ∀ p ∈ blockPrimes X τ i, 0 < 1 - (p : ℝ)⁻¹ := fun p hp => by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (blockPrimes_prime hp).two_le
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [← one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hprod : ∏ p ∈ blockPrimes X τ i, (1 - (p : ℝ)⁻¹) = eulerProd ⌊z⌋₊ / eulerProd ⌊y⌋₊ :=
    prod_one_sub_inv_sdiff (Nat.floor_mono hzy)
  calc ∑ p ∈ blockPrimes X τ i, primeRateSum p N
      ≤ ∑ p ∈ blockPrimes X τ i, -Real.log (1 - (p : ℝ)⁻¹) := Finset.sum_le_sum h1
    _ = -Real.log (∏ p ∈ blockPrimes X τ i, (1 - (p : ℝ)⁻¹)) := by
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
          have := log_yScale_succ X τ (i - 1); rwa [show i - 1 + 1 = i by omega] at this
        have hR_nn : (0 : ℝ) ≤ RConst := Nat.cast_nonneg _
        nlinarith

lemma sum_delta_sq_le {P : ℝ} (hP : 2 ≤ P) (K : ℕ) :
    ∑ l : Fin K, (P * deltaVal P (l.val + 1)) ^ 2 ≤ 2 * AConst ^ 2 * P := by
  let a₀ : ℕ := ⌊P⌋₊ + 1
  have ha₀1 : 1 ≤ a₀ := by omega
  have hPa : P < (a₀ : ℝ) := by dsimp [a₀]; push_cast; exact Nat.lt_floor_add_one P
  have haP : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le (by linarith)
  have hsum : ∑ l : Fin K, ((P + ((l.val + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤
      ∑ m ∈ Finset.Icc a₀ (a₀ + K), ((m : ℝ) ^ 2)⁻¹ := by
    calc ∑ l : Fin K, ((P + ((l.val + 1 : ℕ) : ℝ)) ^ 2)⁻¹
        ≤ ∑ l : Fin K, (((a₀ + l.val : ℕ) : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun l _ => inv_anti₀ (by positivity) ?_
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          dsimp [a₀]; push_cast; linarith
      _ = ∑ m ∈ Finset.image (fun l : Fin K => a₀ + l.val) Finset.univ, ((m : ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_image (fun i _ j _ h => Fin.ext (by omega))]
      _ ≤ ∑ m ∈ Finset.Icc a₀ (a₀ + K), ((m : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro m hm; rcases Finset.mem_image.mp hm with ⟨l, _, rfl⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinv := (sum_inv_sq_Icc_le (B := a₀ + K) ha₀1)
  have h2a : 2 / (a₀ : ℝ) ≤ 2 / P := div_le_div_of_nonneg_left (by norm_num) (by linarith) hPa.le
  have hrew : ∑ l : Fin K, (P * deltaVal P (l.val + 1)) ^ 2 =
      (AConst ^ 2 * P ^ 2) * ∑ l : Fin K, ((P + ((l.val + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
    unfold deltaVal; push_cast; rw [mul_pow, div_pow, div_eq_mul_inv]; ring
  rw [hrew]
  calc (AConst ^ 2 * P ^ 2) * ∑ l : Fin K, ((P + ((l.val + 1 : ℕ) : ℝ)) ^ 2)⁻¹
      ≤ (AConst ^ 2 * P ^ 2) * (2 / P) := mul_le_mul_of_nonneg_left (hsum.trans (hinv.trans h2a)) (by positivity)
    _ = 2 * AConst ^ 2 * P := by field_simp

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

noncomputable def blockLik (X K N : ℕ) (τ P : ℝ) (κ : BlockCfg X K N τ) : ℝ :=
  ∏ l : Fin K, ∏ e : ↥(blockPrimes X τ (l.val + 1)) × Fin N,
    Real.exp (-deltaVal P (l.val + 1) * jumpRate e.1.val e.2) *
      (1 + deltaVal P (l.val + 1)) ^ (κ l e)

lemma blockLik_nonneg (X K N : ℕ) (τ P : ℝ) (hP : AConst < P) (κ : BlockCfg X K N τ) :
    0 ≤ blockLik X K N τ P κ := by
  unfold blockLik
  refine Finset.prod_nonneg fun l _ => Finset.prod_nonneg fun e _ => ?_
  have hd := (deltaVal_bounds hP l.val).1
  positivity

lemma poisPMF_mul_lik (r δ : ℝ) (k : ℕ) :
    poisPMF ((1 + δ) * r) k = poisPMF r k * (Real.exp (-δ * r) * (1 + δ) ^ k) := by
  unfold poisPMF
  rw [show -((1 + δ) * r) = -r + -δ * r by ring, Real.exp_add, mul_pow]
  ring

lemma blockPMF_enlarged_eq_lik (X K N : ℕ) (τ P : ℝ) (hP : AConst < P) (κ : BlockCfg X K N τ) :
    blockPMF X K N τ (fun l => 1 + deltaVal P (l.val + 1)) κ =
      blockPMF X K N τ (fun _ => 1) κ * ENNReal.ofReal (blockLik X K N τ P κ) := by
  unfold blockPMF jumpPMF blockLik
  rw [ENNReal.ofReal_prod_of_nonneg (fun l _ => Finset.prod_nonneg fun e _ => by
        have := (deltaVal_bounds hP l.val).1; positivity),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hd := (deltaVal_bounds hP l.val).1
  rw [ENNReal.ofReal_prod_of_nonneg (fun e _ => by positivity), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← ENNReal.ofReal_mul (poisPMF_nonneg (by simp [jumpRate_nonneg]) _)]
  congr 1; simp only [one_mul]; exact poisPMF_mul_lik _ _ _

private lemma finset_prod_rpow_aux {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (P : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ P = ∏ i ∈ s, (f i) ^ P := by
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma tsum_blockLik_rpow_le {X Y N : ℕ} {τ P : ℝ}
    (hX : 1 ≤ X) (hY : 2 ≤ Y) (hτ0 : 0 ≤ τ) (hP : AConst < P) :
    (∑' κ : BlockCfg X (KBlocks X Y τ) N τ,
      blockPMF X (KBlocks X Y τ) N τ (fun _ => 1) κ *
        ENNReal.ofReal ((blockLik X (KBlocks X Y τ) N τ P κ) ^ P)) ≤
      ENNReal.ofReal (Real.exp (cExpSec5 * P)) := by
  set K := KBlocks X Y τ
  have hP0 : 0 < P := lt_trans (by linarith [AConst_ge_one]) hP
  have hP2 : 2 ≤ P := by
    have : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
    have : (2 : ℝ) ≤ AConst := by unfold AConst; linarith
    linarith
  have hterm : ∀ κ : BlockCfg X K N τ,
      blockPMF X K N τ (fun _ => 1) κ * ENNReal.ofReal ((blockLik X K N τ P κ) ^ P) =
        ∏ l : Fin K, ∏ e : ↥(blockPrimes X τ (l.val + 1)) × Fin N,
          ENNReal.ofReal (poisPMF (jumpRate e.1.val e.2) (κ l e) *
            (Real.exp (-P * deltaVal P (l.val + 1) * jumpRate e.1.val e.2) *
              ((1 + deltaVal P (l.val + 1)) ^ P) ^ (κ l e))) := by
    intro κ
    unfold blockPMF jumpPMF blockLik
    rw [finset_prod_rpow_aux _ _ _ (fun l _ => Finset.prod_nonneg fun e _ => by
          have := (deltaVal_bounds hP l.val).1; positivity),
      ENNReal.ofReal_prod_of_nonneg (fun l _ => Real.rpow_nonneg (Finset.prod_nonneg fun e _ => by
          have := (deltaVal_bounds hP l.val).1; positivity) _),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    have hd := (deltaVal_bounds hP l.val).1
    rw [finset_prod_rpow_aux _ _ _ (fun e _ => by positivity),
      ENNReal.ofReal_prod_of_nonneg (fun e _ => Real.rpow_nonneg (by positivity) _),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← ENNReal.ofReal_mul (poisPMF_nonneg (by simp [jumpRate_nonneg]) _)]
    congr 1; simp only [one_mul]; congr 1
    rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
      ← Real.rpow_natCast (1 + deltaVal P (l.val + 1)), ← Real.rpow_mul (by linarith),
      ← Real.rpow_natCast ((1 + deltaVal P (l.val + 1)) ^ P), ← Real.rpow_mul (by linarith),
      mul_comm P (κ l e : ℝ)]
    congr 2; ring
  simp_rw [hterm]
  rw [tsum_fintype_pi (α := fun l : Fin K => JumpCfg (blockPrimes X τ (l.val + 1)) N)
    (fun l k => ∏ e : ↥(blockPrimes X τ (l.val + 1)) × Fin N,
      ENNReal.ofReal (poisPMF (jumpRate e.1.val e.2) (k e) *
        (Real.exp (-P * deltaVal P (l.val + 1) * jumpRate e.1.val e.2) *
          ((1 + deltaVal P (l.val + 1)) ^ P) ^ (k e))))]
  have hsingle : ∀ l : Fin K,
      (∑' k : JumpCfg (blockPrimes X τ (l.val + 1)) N,
        ∏ e : ↥(blockPrimes X τ (l.val + 1)) × Fin N,
          ENNReal.ofReal (poisPMF (jumpRate e.1.val e.2) (k e) *
            (Real.exp (-P * deltaVal P (l.val + 1) * jumpRate e.1.val e.2) *
              ((1 + deltaVal P (l.val + 1)) ^ P) ^ (k e)))) =
      ENNReal.ofReal (Real.exp ((∑ p ∈ blockPrimes X τ (l.val + 1), primeRateSum p N) *
        ((1 + deltaVal P (l.val + 1)) ^ P - 1 - P * deltaVal P (l.val + 1)))) := by
    intro l
    have hd := (deltaVal_bounds hP l.val).1
    rw [tsum_fintype_pi (α := fun _ : ↥(blockPrimes X τ (l.val + 1)) × Fin N => ℕ)
      (fun e c => ENNReal.ofReal (poisPMF (jumpRate e.1.val e.2) c *
        (Real.exp (-P * deltaVal P (l.val + 1) * jumpRate e.1.val e.2) *
          ((1 + deltaVal P (l.val + 1)) ^ P) ^ c)))]
    have hinner : ∀ e : ↥(blockPrimes X τ (l.val + 1)) × Fin N,
        (∑' c : ℕ, ENNReal.ofReal (poisPMF (jumpRate e.1.val e.2) c *
          (Real.exp (-P * deltaVal P (l.val + 1) * jumpRate e.1.val e.2) *
            ((1 + deltaVal P (l.val + 1)) ^ P) ^ c))) =
        ENNReal.ofReal (Real.exp (jumpRate e.1.val e.2 *
          ((1 + deltaVal P (l.val + 1)) ^ P - 1 - P * deltaVal P (l.val + 1)))) := by
      intro e
      set r := jumpRate e.1.val e.2
      set δ := deltaVal P (l.val + 1)
      have hhs := (hasSum_poisPMF_exp_moment r ((1 + δ) ^ P)).mul_left (Real.exp (-P * δ * r))
      have hrew : ∀ c : ℕ, poisPMF r c * (Real.exp (-P * δ * r) * ((1 + δ) ^ P) ^ c) =
          Real.exp (-P * δ * r) * (poisPMF r c * ((1 + δ) ^ P) ^ c) := fun _ => by ring
      simp_rw [hrew]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun c => mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (poisPMF_nonneg (jumpRate_nonneg _ _) c) (by positivity))) hhs.summable,
        hhs.tsum_eq, ← Real.exp_add]
      congr 2; ring
    simp_rw [hinner]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
      Fintype.sum_prod_type]
    simp only [← Finset.sum_mul]
    congr 3
    exact Finset.sum_coe_sort (blockPrimes X τ (l.val + 1)) (fun p => primeRateSum p N)
  simp_rw [hsingle]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h1 : ∀ l : Fin K,
      (∑ p ∈ blockPrimes X τ (l.val + 1), primeRateSum p N) *
        ((1 + deltaVal P (l.val + 1)) ^ P - 1 - P * deltaVal P (l.val + 1)) ≤
      (lambdaMax * Real.exp AConst) * (P * deltaVal P (l.val + 1)) ^ 2 := by
    intro l
    have hdb := deltaVal_bounds hP l.val
    have hΛ_nn : 0 ≤ ∑ p ∈ blockPrimes X τ (l.val + 1), primeRateSum p N :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun a _ => jumpRate_nonneg p a
    have hΛ_le := block_rate_sum_le (N := N) hX hY hτ0 (i := l.val + 1) (by omega) l.isLt
    have hrp := rpow_one_add_sub_one_sub_le hP0.le hdb.1.le hdb.2.2
    have hle1 := mul_le_mul_of_nonneg_left hrp hΛ_nn
    have hle2 := mul_le_mul_of_nonneg_right hΛ_le (by positivity : 0 ≤ Real.exp AConst * (P * deltaVal P (l.val + 1)) ^ 2)
    linarith
  calc ∑ l : Fin K, _ ≤ ∑ l : Fin K, (lambdaMax * Real.exp AConst) * (P * deltaVal P (l.val + 1)) ^ 2 :=
        Finset.sum_le_sum fun l _ => h1 l
    _ = (lambdaMax * Real.exp AConst) * ∑ l : Fin K, (P * deltaVal P (l.val + 1)) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (lambdaMax * Real.exp AConst) * (2 * AConst ^ 2 * P) :=
        mul_le_mul_of_nonneg_left (sum_delta_sq_le hP2 K) (mul_nonneg lambdaMax_pos.le (Real.exp_pos _).le)
    _ = cExpSec5 * P := by unfold cExpSec5; ring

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


/-- Equation `(6)`: the enlarged reference law hits `testF Q Q₀ = true` with probability `≤ c6Sec5 * τ`. -/
theorem eq6_bound {X Y N : ℕ} {Q Q₀ : Finset ℕ} {τ : ℝ}
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hXN : X + 1 ≤ N)
    (hτ_eq : tauENN X Q Q₀ = ENNReal.ofReal τ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    (∑' u₀ : ℕ, ∑' c : BlockCfg X (KBlocks X Y τ) N τ,
      geoWeight (restPrimes X (KBlocks X Y τ) τ) u₀ *
        blockPMF X (KBlocks X Y τ) N τ (fun l => 1 + deltaVal (PConst τ) (l.val + 1)) c *
        if testF Q Q₀ (u₀ * evalBlocks X (KBlocks X Y τ) N τ c) = true then 1 else 0) ≤
      ENNReal.ofReal (c6Sec5 * τ) := by
  set K := KBlocks X Y τ
  set P := PConst τ
  have hP_gtA := PConst_gt_AConst hτ0 hτ1
  have hP_gt2 := PConst_gt_two hτ0 hτ1
  have hP1 : 1 < P := by linarith
  -- Pointwise Young bound
  have hpt : ∀ (u₀ : ℕ) (c : BlockCfg X K N τ),
      blockPMF X K N τ (fun l => 1 + deltaVal P (l.val + 1)) c *
        (if testF Q Q₀ (u₀ * evalBlocks X K N τ c) = true then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (Real.exp (cExpSec5 + 1)) *
        (blockPMF X K N τ (fun _ => 1) c *
          ENNReal.ofReal ((blockLik X K N τ P c) ^ P) * ENNReal.ofReal (Real.exp (-(cExpSec5 + 1) * P)) +
        blockPMF X K N τ (fun _ => 1) c *
          if testF Q Q₀ (u₀ * evalBlocks X K N τ c) = true then 1 else 0) := by
    intro u₀ c
    rw [blockPMF_enlarged_eq_lik X K N τ P hP_gtA c]
    set L := blockLik X K N τ P c
    have hL_nn : 0 ≤ L := blockLik_nonneg X K N τ P hP_gtA c
    by_cases hf : testF Q Q₀ (u₀ * evalBlocks X K N τ c) = true
    · simp only [hf, ↓reduceIte, mul_one]
      have hy := young_rpow_le hP1 (x := L / Real.exp (cExpSec5 + 1)) (y := 1) (by positivity) zero_le_one
      rw [Real.one_rpow, mul_one] at hy
      have hQ1 : 1 ≤ P / (P - 1) := by rw [one_le_div (by linarith)]; linarith
      have hy1 : (L / Real.exp (cExpSec5 + 1)) ^ P / P ≤ (L / Real.exp (cExpSec5 + 1)) ^ P :=
        div_le_self (Real.rpow_nonneg (by positivity) _) hP1.le
      have hy2 : 1 / (P / (P - 1)) ≤ 1 := div_le_self zero_le_one hQ1
      have hdivP : (L / Real.exp (cExpSec5 + 1)) ^ P = L ^ P * Real.exp (-(cExpSec5 + 1) * P) := by
        rw [Real.div_rpow hL_nn (Real.exp_pos _).le, ← Real.exp_mul, div_eq_mul_inv, ← Real.exp_neg]
        congr 2; ring
      have hL_le : L ≤ Real.exp (cExpSec5 + 1) * (L ^ P * Real.exp (-(cExpSec5 + 1) * P) + 1) := by
        have hsum : L / Real.exp (cExpSec5 + 1) ≤ L ^ P * Real.exp (-(cExpSec5 + 1) * P) + 1 := by linarith
        rwa [div_le_iff₀' (Real.exp_pos _)] at hsum
      calc blockPMF X K N τ (fun _ => 1) c * ENNReal.ofReal L
          ≤ blockPMF X K N τ (fun _ => 1) c *
              ENNReal.ofReal (Real.exp (cExpSec5 + 1) * (L ^ P * Real.exp (-(cExpSec5 + 1) * P) + 1)) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal hL_le) _
        _ = _ := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
              ENNReal.ofReal_add (by positivity) zero_le_one,
              ENNReal.ofReal_mul (Real.rpow_nonneg hL_nn _), ENNReal.ofReal_one]
            ring
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, mul_zero]; exact bot_le
  -- Sum over `(u₀, c)`
  have hstep1 : (∑' u₀ : ℕ, ∑' c : BlockCfg X K N τ,
      geoWeight (restPrimes X K τ) u₀ *
        blockPMF X K N τ (fun l => 1 + deltaVal P (l.val + 1)) c *
        if testF Q Q₀ (u₀ * evalBlocks X K N τ c) = true then 1 else 0) ≤
      ENNReal.ofReal (Real.exp (cExpSec5 + 1)) *
        ((∑' u₀ : ℕ, geoWeight (restPrimes X K τ) u₀) *
          (∑' c : BlockCfg X K N τ, blockPMF X K N τ (fun _ => 1) c *
            ENNReal.ofReal ((blockLik X K N τ P c) ^ P)) *
          ENNReal.ofReal (Real.exp (-(cExpSec5 + 1) * P)) +
        ∑' u₀ : ℕ, geoWeight (restPrimes X K τ) u₀ *
          ∑' c : BlockCfg X K N τ, blockPMF X K N τ (fun _ => 1) c *
            if testF Q Q₀ (u₀ * evalBlocks X K N τ c) = true then 1 else 0) := by
    calc _ ≤ ∑' u₀ : ℕ, ∑' c : BlockCfg X K N τ,
            ENNReal.ofReal (Real.exp (cExpSec5 + 1)) *
              (geoWeight (restPrimes X K τ) u₀ *
                (blockPMF X K N τ (fun _ => 1) c *
                  ENNReal.ofReal ((blockLik X K N τ P c) ^ P) * ENNReal.ofReal (Real.exp (-(cExpSec5 + 1) * P))) +
              geoWeight (restPrimes X K τ) u₀ *
                (blockPMF X K N τ (fun _ => 1) c *
                  if testF Q Q₀ (u₀ * evalBlocks X K N τ c) = true then 1 else 0)) := by
          refine tsum_le_tsum fun u₀ => tsum_le_tsum fun c => ?_
          rw [mul_assoc, ← mul_add]
          exact (mul_le_mul_right (hpt u₀ c) _).trans_eq (by ring)
      _ = _ := by
          simp_rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, mul_assoc]
  -- Bound Term 1 by `ENNReal.ofReal τ`
  have hRp : ∀ p ∈ restPrimes X K τ, Nat.Prime p := fun p hp =>
    (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hT1 : (∑' u₀ : ℕ, geoWeight (restPrimes X K τ) u₀) *
        (∑' c : BlockCfg X K N τ, blockPMF X K N τ (fun _ => 1) c *
          ENNReal.ofReal ((blockLik X K N τ P c) ^ P)) *
        ENNReal.ofReal (Real.exp (-(cExpSec5 + 1) * P)) ≤ ENNReal.ofReal τ := by
    rw [tsum_geoWeight hRp, one_mul]
    calc _ ≤ ENNReal.ofReal (Real.exp (cExpSec5 * P)) * ENNReal.ofReal (Real.exp (-(cExpSec5 + 1) * P)) :=
          mul_le_mul_left (tsum_blockLik_rpow_le (by omega) hY hτ0.le hP_gtA) _
      _ = ENNReal.ofReal (Real.exp (-P)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      _ ≤ ENNReal.ofReal τ := ENNReal.ofReal_le_ofReal (exp_neg_PConst_le hτ0)
  -- Bound Term 2 by `ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal τ`
  have hT2 : (∑' u₀ : ℕ, geoWeight (restPrimes X K τ) u₀ *
        ∑' c : BlockCfg X K N τ, blockPMF X K N τ (fun _ => 1) c *
          if testF Q Q₀ (u₀ * evalBlocks X K N τ c) = true then 1 else 0) ≤
      ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal τ := by
    have hBp : ∀ l : Fin K, ∀ p ∈ blockPrimes X τ (l.val + 1), Nat.Prime p :=
      fun _ _ hp => blockPrimes_prime hp
    have hBd : Pairwise (fun i j : Fin K => Disjoint (blockPrimes X τ (i.val + 1)) (blockPrimes X τ (j.val + 1))) :=
      fun i j hij => blockPrimes_disjoint (by omega) hτ0.le (by omega) (by omega) (by intro h; exact hij (Fin.ext (by omega)))
    have hBX : ∀ l : Fin K, blockPrimes X τ (l.val + 1) ⊆ Nat.primesLE X :=
      fun l => blockPrimes_subset_primesLE (by omega) hτ0.le hτ1 _
    have hAb_p : ∀ p ∈ allBlockPrimes X K τ, Nat.Prime p := fun p hp => by
      rcases Finset.mem_biUnion.mp hp with ⟨l, _, hpl⟩; exact blockPrimes_prime hpl
    have hAb_sub : allBlockPrimes X K τ ⊆ Nat.primesLE X :=
      Finset.biUnion_subset.mpr fun l _ => hBX l
    calc _ ≤ ∑' u₀ : ℕ, geoWeight (restPrimes X K τ) u₀ *
            (ENNReal.ofReal (Real.exp 1) * ∑' u_b : ℕ, geoWeight (allBlockPrimes X K τ) u_b *
              if testF Q Q₀ (u₀ * u_b) = true then 1 else 0) :=
          tsum_le_tsum fun u₀ => mul_le_mul_right
            (tsum_blocks_jump_le_geo _ hBp hBd hBX hXN _) _
      _ = ENNReal.ofReal (Real.exp 1) *
            ∑' u₀ : ℕ, ∑' u_b : ℕ, geoWeight (restPrimes X K τ) u₀ * geoWeight (allBlockPrimes X K τ) u_b *
              if testF Q Q₀ (u₀ * u_b) = true then 1 else 0 := by
          simp_rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun u₀ => tsum_congr fun u_b => by ring
      _ = ENNReal.ofReal (Real.exp 1) * tauENN X Q Q₀ := by
          congr 1
          have hdisjR : Disjoint (restPrimes X K τ) (allBlockPrimes X K τ) := Finset.sdiff_disjoint
          rw [← tsum_geoWeight_union hRp hAb_p hdisjR (fun m => if testF Q Q₀ m = true then 1 else 0),
            show restPrimes X K τ ∪ allBlockPrimes X K τ = Nat.primesLE X from Finset.sdiff_union_of_subset hAb_sub]
          unfold tauENN
          refine tsum_congr fun m => by split_ifs <;> simp
      _ = ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal τ := by rw [hτ_eq]
  refine hstep1.trans ((mul_le_mul_right (add_le_add hT1 hT2) _).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add hτ0.le (by positivity),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold c6Sec5; linarith

end Erdos25Sec5
