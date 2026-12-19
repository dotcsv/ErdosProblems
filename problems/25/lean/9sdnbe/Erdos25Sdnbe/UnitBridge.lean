/-
Copyright 2026 Formalization of Erdős Problem 25 Submission 9sdnbe (Unit Bridge & Inductive Truncation).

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

public import Erdos25Sdnbe.Model
public import Erdos25Sdnbe.Units
public import Erdos25Sdnbe.Poisson
public import Erdos25Sdnbe.Compare

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit Bridge and Inductive Truncation `(9)`

Connects the abstract `TreeFilt` maximal inequalities in `Erdos25Sdnbe.Units` to `UnitTuple`,
`condHD`, `tupleGroup`, `bGroup`, and `IsLight` (`sum_elig_long_le`, `sum_elig_short_le`),
and sets up the inductive heavy-projection tests `gTest` and their Markov expectation bound `(9)`.
-/

@[expose] public section

open scoped BigOperators ENNReal Classical
open Finset Erdos25Arith Erdos25Smooth Erdos25Geo Erdos25SdnbeSieve Erdos25SdnbeDensity
  Erdos25SdnbeUnits Erdos25SdnbeModel Erdos25SdnbeRegularity Erdos25SdnbePoisson Erdos25SdnbeCompare

namespace Erdos25SdnbeUnitBridge

/-! ### 1. Lifting prime sets and bridging `condHD` to `condBox` -/

noncomputable def liftPrimes (X : ℕ) (E : Finset ℕ) : Finset (PrimeX X) :=
  Finset.univ.filter fun p : PrimeX X => p.val ∈ E

lemma mem_liftPrimes {X : ℕ} {E : Finset ℕ} {p : PrimeX X} :
    p ∈ liftPrimes X E ↔ p.val ∈ E := by
  simp [liftPrimes]

lemma card_liftPrimes {X : ℕ} {E : Finset ℕ} (hEX : E ⊆ Nat.primesLE X) :
    (liftPrimes X E).card = E.card := by
  refine Finset.card_bij (fun p _ => p.val) (fun _ hp => mem_liftPrimes.mp hp)
    (fun _ _ _ _ h => Subtype.ext h) fun p hp =>
      ⟨⟨p, hEX hp⟩, mem_liftPrimes.mpr hp, rfl⟩

lemma lowPrimes_subset_primesLE {k C s₀ X : ℕ} {α θ : ℝ} (hGood : GoodX k C α θ s₀ X) :
    lowPrimes X ⊆ Nat.primesLE X := fun p hp => by
  rcases Nat.mem_primesLE.mp hp with ⟨hpw, hpr⟩
  have h1 : (p : ℝ) ≤ (wScale X : ℝ) := by exact_mod_cast hpw
  have h2 : (wScale X : ℝ) < yScale X θ (JBlocks X θ) := by linarith only [hGood.hw_lt_yJ]
  have h3 : yScale X θ (JBlocks X θ) ≤ (X : ℝ) :=
    (yScale_anti (by have := hGood.hX; omega) hGood.hθ0.le (Nat.zero_le _)).trans
      (yScale_zero_le (by have := hGood.hX; omega) hGood.θ_lt_one.le)
  exact Nat.mem_primesLE.mpr ⟨by exact_mod_cast (h1.trans h2.le).trans h3, hpr⟩

lemma prod_inv_totient_lift {X : ℕ} {E : Finset ℕ} (hEX : E ⊆ Nat.primesLE X)
    (f : ℕ → ℝ) :
    ∏ p ∈ liftPrimes X E, f p.val = ∏ p ∈ E, f p :=
  Finset.prod_bij (fun p _ => p.val) (fun _ hp => mem_liftPrimes.mp hp)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun p hp => ⟨⟨p, hEX hp⟩, mem_liftPrimes.mpr hp, rfl⟩)
    (fun _ _ => rfl)

lemma boxSet_eq_unitMatches {X k₁ : ℕ} {D : UnitTuple} (_hD : IsValidTuple X k₁ D)
    {ξ₀ : UType X} (hξ₀ : unitMatches X D ξ₀) :
    boxSet (uFilt X) (liftPrimes X D.supp) (fun p => D.dOf p.val) ξ₀ =
      (Finset.univ : Finset (UType X)).filter (unitMatches X D) := by
  ext ξ
  simp only [mem_boxSet_iff, mem_liftPrimes, uFilt, unitFilt, Finset.mem_filter,
    Finset.mem_univ, true_and, unitMatches]
  refine forall_congr' fun p => imp_congr_right fun hp => ?_
  rw [hξ₀ p hp]

lemma condHD_eq_condBox {X k₁ k₂ : ℕ} {D : UnitTuple} (hD : IsValidTuple X k₁ D)
    (b : UnitTuple → ℕ → Bool) (T : ℕ) {ξ₀ : UType X} (hξ₀ : unitMatches X D ξ₀) :
    condHD X k₂ b D T =
      condBox (uFilt X) (liftPrimes X D.supp) (fun p => D.dOf p.val) (fTestReal X k₂ b T) ξ₀ := by
  have hbx : boxSet (uFilt X) (liftPrimes X D.supp) (fun p => D.dOf p.val) ξ₀ =
      (Finset.univ : Finset (UType X)).filter (unitMatches X D) :=
    boxSet_eq_unitMatches hD hξ₀
  unfold condHD condBox genBoxAvg
  change (∑ ξ ∈ Finset.univ.filter (unitMatches X D), fTestReal X k₂ b T ξ) /
      ((Finset.univ.filter (unitMatches X D)).card : ℝ) =
    (∑ ξ ∈ boxSet (uFilt X) (liftPrimes X D.supp) (fun p => D.dOf p.val) ξ₀, fTestReal X k₂ b T ξ) /
      ((boxSet (uFilt X) (liftPrimes X D.supp) (fun p => D.dOf p.val) ξ₀).card : ℝ)
  rw [hbx]

lemma fTestReal_zero_or_one (X k : ℕ) (b : UnitTuple → ℕ → Bool) (T : ℕ) (ξ : UType X) :
    fTestReal X k b T ξ = 0 ∨ fTestReal X k b T ξ = 1 := by
  unfold fTestReal; split_ifs <;> simp

lemma prodAvg_fTestReal_bounds (X k : ℕ) (b : UnitTuple → ℕ → Bool) (T : ℕ) :
    0 ≤ prodAvg (fTestReal X k b T) ∧ prodAvg (fTestReal X k b T) ≤ 1 := by
  constructor
  · exact prodAvg_nonneg fun ξ => by rcases fTestReal_zero_or_one X k b T ξ with h | h <;> linarith
  · calc prodAvg (fTestReal X k b T)
        ≤ prodAvg (fun _ : UType X => (1 : ℝ)) := prodAvg_mono fun ξ => by
            rcases fTestReal_zero_or_one X k b T ξ with h | h <;> linarith
      _ = 1 := prodAvg_const 1

lemma prodAvg_fTestReal_mono {X k : ℕ} {b : UnitTuple → ℕ → Bool} (hb : IsValidTest X k b)
    {T₁ T₂ : ℕ} (h1 : 1 ≤ T₁) (h2 : 1 ≤ T₂) (hdvd : T₁ ∣ T₂) :
    prodAvg (fTestReal X k b T₁) ≤ prodAvg (fTestReal X k b T₂) := by
  refine prodAvg_mono fun ξ => ?_
  unfold fTestReal
  by_cases h : fTest X k b T₁ ξ
  · simp [h, fTest_mono hb h1 h2 hdvd h]
  · simp only [h, ↓reduceIte]; split_ifs <;> norm_num

/-- Heavy-tuple event on unit space `UType X`. -/
def heavyTuple (X k' k : ℕ) (b : UnitTuple → ℕ → Bool) (η : ℝ) (T : ℕ) (ξ : UType X) : Prop :=
  ∃ D ∈ validTuples X k', unitMatches X D ξ ∧ η ≤ condHD X k b D T

lemma heavy_tuple_prob_le {X k' k : ℕ} (hL : 1 ≤ logX X)
    (b : UnitTuple → ℕ → Bool) {η : ℝ} (hη : 0 < η) (T : ℕ) :
    prodAvg (fun ξ => if heavyTuple X k' k b η T ξ then (1 : ℝ) else 0) ≤
      (16 : ℝ) ^ k' / η ^ 2 * prodAvg (fTestReal X k b T) := by
  have hgen := heavy_unit_prob_le_gen (uFilt X) (fTestReal_zero_or_one X k b T) k' hη
  refine (prodAvg_mono fun ξ => ?_).trans hgen
  by_cases hh : heavyTuple X k' k b η T ξ
  · rcases hh with ⟨D, hDm, hξ, hηD⟩
    have hD := mem_validTuples_iff.mp hDm
    have himp : ∃ E : Finset (PrimeX X), E.card ≤ k' ∧
        ∃ d : PrimeX X → ℕ, (∀ p ∈ E, d p ≤ (uFilt X p).depth) ∧
          η ≤ condBox (uFilt X) E d (fTestReal X k b T) ξ := by
      refine ⟨liftPrimes X D.supp, ?_, fun p => D.dOf p.val, ?_, ?_⟩
      · rw [card_liftPrimes hD.supp_subset]; exact hD.supp_card_le
      · intro p hp; exact hD.dOf_le_precMax (mem_liftPrimes.mp hp) hL
      · rwa [← condHD_eq_condBox hD b T hξ]
    have h1 : (if heavyTuple X k' k b η T ξ then (1 : ℝ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun hn => absurd ⟨D, hDm, hξ, hηD⟩ hn
    have h2 : (if ∃ D, D.card ≤ k' ∧ ∃ d, (∀ i ∈ D, d i ≤ (uFilt X i).depth) ∧
        η ≤ condBox (uFilt X) D d (fTestReal X k b T) ξ then (1 : ℝ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun hn => absurd himp hn
    dsimp only; rw [h1, h2]
  · simp only [hh, ↓reduceIte]; split_ifs <;> norm_num

/-! ### 2. Precision bounds, tuple groups, and lightness -/

lemma dOf_le_20_of_gt_w {k C s₀ X p : ℕ} {α θ : ℝ} {e : UnitTuple}
    (hGood : GoodX k C α θ s₀ X) (he : IsValidTuple X k e)
    (hp : p ∈ e.supp) (hpw : wScale X < p) : e.dOf p ≤ 20 := by
  rcases he.spec_of_mem hp with ⟨hpX, _, _, h1 | h5⟩
  · omega
  · by_contra hgt
    have hd21 : 21 ≤ e.rOf p + e.dOf p := by omega
    have hpr := (Nat.mem_primesLE.mp hpX).2
    have hK_pos : 0 < loglogX X := by linarith only [hGood.hK_ge]
    have hL_pos : 0 < logX X := by linarith only [hGood.hL_ge]
    have hexp_lt_p : Real.exp (loglogX X / 4) < (p : ℝ) := by
      have h1 : Real.exp (loglogX X / 4) < (wScale X : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (wScale X : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpw
      linarith only [h1, h2]
    have hp21 : (logX X) ^ 5 < (p : ℝ) ^ 21 := by
      calc (logX X) ^ 5 = (Real.exp (loglogX X)) ^ 5 := by rw [loglogX, Real.exp_log hL_pos]
        _ = Real.exp (5 * loglogX X) := by rw [← Real.exp_natCast_mul]; norm_num
        _ < Real.exp (21 * (loglogX X / 4)) := Real.exp_lt_exp.mpr (by linarith only [hK_pos])
        _ = (Real.exp (loglogX X / 4)) ^ 21 := by rw [← Real.exp_natCast_mul]; norm_num
        _ < (p : ℝ) ^ 21 := pow_lt_pow_left₀ hexp_lt_p (Real.exp_pos _).le (by norm_num)
    have hp_le : (p : ℝ) ^ 21 ≤ ((p ^ (e.rOf p + e.dOf p) : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by exact_mod_cast hpr.one_lt.le) hd21
    linarith only [hp21, hp_le, h5]

lemma dOf_le_precMax_bound {k C s₀ X p : ℕ} {α θ : ℝ} {e : UnitTuple}
    (hGood : GoodX k C α θ s₀ X) (he : IsValidTuple X k e) (hp : p ∈ e.supp) :
    e.dOf p ≤ 1 + ⌊10 * loglogX X⌋₊ := by
  have h1 := he.dOf_le_precMax hp (by linarith only [hGood.hL_ge])
  have hpr := (Nat.mem_primesLE.mp (he.supp_subset hp)).2
  have hlp : (1 : ℝ) / 2 ≤ Real.log (p : ℝ) :=
    Erdos25SdnbeModel.half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hpr.two_le))
  have hdiv : 5 * loglogX X / Real.log (p : ℝ) ≤ 10 * loglogX X := by
    rw [div_le_iff₀ (by linarith only [hlp])]
    nlinarith only [hlp, hGood.hK_ge]
  have hfl : ⌊5 * loglogX X / Real.log (p : ℝ)⌋₊ ≤ ⌊10 * loglogX X⌋₊ := Nat.floor_mono hdiv
  unfold Erdos25SdnbeModel.precMax at h1; omega

/-- Group `𝒢(σ, ζ)` of all valid tuples sharing fixed data `σ` and agreeing with low units `ζ`. -/
noncomputable def tupleGroup (X k : ℕ) (σ : UnitTuple) (ζ : LowUnit X) : Finset UnitTuple :=
  (validTuples X k).filter fun e =>
    sigmaOf X e = σ ∧
    ∀ p : LowPrimeX X, p.val ∈ e.supp → (ζ p).val % p.val ^ e.dOf p.val = e.cOf p.val

/-- Group test `b_𝒢(T) = max_{e' ∈ 𝒢(σ, ζ)} b_{e'}(T)`. -/
noncomputable def bGroup (X k : ℕ) (b : UnitTuple → ℕ → Bool) (σ : UnitTuple) (ζ : LowUnit X)
    (T : ℕ) : Bool :=
  decide (∃ e' ∈ tupleGroup X k σ ζ, b e' T = true)

lemma bGroup_mono {X k : ℕ} {b : UnitTuple → ℕ → Bool} (hb : IsValidTest X k b)
    (σ : UnitTuple) (ζ : LowUnit X) {T₁ T₂ : ℕ} (h1 : 1 ≤ T₁) (h2 : 1 ≤ T₂) (hdvd : T₁ ∣ T₂)
    (ht : bGroup X k b σ ζ T₁ = true) : bGroup X k b σ ζ T₂ = true := by
  simp only [bGroup, decide_eq_true_eq] at ht ⊢
  rcases ht with ⟨e', he', hbt⟩
  exact ⟨e', he', hb.1 e' (mem_validTuples_iff.mp (Finset.mem_filter.mp he').1) T₁ T₂ h1 h2 hdvd hbt⟩

/-- Lightness: every proper subtuple `e.restrict D` has conditional expectation `< η_k`. -/
def IsLight (X k : ℕ) (b : UnitTuple → ℕ → Bool) (e : UnitTuple) (T : ℕ) : Prop :=
  ∀ D ∈ e.supp.ssubsets, condHD X k b (e.restrict D) T < etaConst k

lemma isLight_mono_dvd {X k : ℕ} {b : UnitTuple → ℕ → Bool} (hb : IsValidTest X k b)
    {e : UnitTuple} {T₁ T₂ : ℕ} (h1 : 1 ≤ T₁) (h2 : 1 ≤ T₂) (hdvd : T₁ ∣ T₂)
    (hl : IsLight X k b e T₂) : IsLight X k b e T₁ :=
  fun D hD => (condHD_mono hb (e.restrict D) h1 h2 hdvd).trans_lt (hl D hD)

lemma isLight_zero {X : ℕ} (b : UnitTuple → ℕ → Bool) {e : UnitTuple}
    (he : IsValidTuple X 0 e) (T : ℕ) : IsLight X 0 b e T := by
  intro D hD
  have h1 := Finset.card_lt_card (Finset.mem_ssubsets.mp hD)
  have h2 := he.supp_card_le
  omega

/-- Eligibility predicate for `(6a)`/`(6b)` (depends only on `V`, with `v_p(V) = 0` dropped above `y_J`). -/
def eligLong (X k : ℕ) (θ : ℝ) (b : UnitTuple → ℕ → Bool) (σ : UnitTuple) (ζ : LowUnit X)
    (V : ℕ) : Prop :=
  1 ≤ V ∧ σ ∈ sigmaSet X k ∧
  (∀ p ∈ σ.supp, p ≤ ⌊yScale X θ (JBlocks X θ)⌋₊ → V.factorization p = σ.rOf p) ∧
  ∃ e' ∈ tupleGroup X k σ ζ, b e' V = true ∧ IsLight X k b e' V

/-- Eligibility predicate for `(7)` (depends only on `V`, with `v_p(V) = 0` dropped above `y_J`). -/
def eligShort (X k : ℕ) (θ : ℝ) (b : UnitTuple → ℕ → Bool) (e : UnitTuple) (V : ℕ) : Prop :=
  1 ≤ V ∧ IsValidTuple X k e ∧
  (∀ p ∈ e.supp, p ≤ ⌊yScale X θ (JBlocks X θ)⌋₊ → V.factorization p = e.rOf p) ∧
  b e V = true ∧ IsLight X k b e V

private lemma rOf_eq_of_le_yJ {k C s₀ X p V : ℕ} {α θ : ℝ} {e : UnitTuple}
    (hGood : GoodX k C α θ s₀ X) (he : IsValidTuple X k e) (hp : p ∈ e.supp)
    (hV : ∀ q ∈ e.supp, q ≤ ⌊yScale X θ (JBlocks X θ)⌋₊ → V.factorization q = e.rOf q) :
    e.rOf p = if p ≤ ⌊yScale X θ (JBlocks X θ)⌋₊ then V.factorization p else 0 := by
  by_cases hle : p ≤ ⌊yScale X θ (JBlocks X θ)⌋₊
  · simp only [hle, ↓reduceIte]; exact (hV p hp hle).symm
  · simp only [hle, ↓reduceIte]
    have hgt : yScale X θ (JBlocks X θ) < (p : ℝ) := by
      have : ⌊yScale X θ (JBlocks X θ)⌋₊ < p := by omega
      exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast this)
    exact (he.rOf_eq_zero_of_gt_L5 hp (hGood.hL5_lt_yJ.trans hgt)).1

private lemma Be_dvd_of_le_yJ {k C s₀ X V : ℕ} {α θ : ℝ} {e : UnitTuple}
    (hGood : GoodX k C α θ s₀ X) (he : IsValidTuple X k e) (hV1 : 1 ≤ V)
    (hV : ∀ q ∈ e.supp, q ≤ ⌊yScale X θ (JBlocks X θ)⌋₊ → V.factorization q = e.rOf q) :
    e.Be ∣ V := by
  rw [← Nat.factorization_le_iff_dvd he.Be_pos.ne' (by omega)]
  intro p
  rw [factorization_Be he]
  by_cases hp : p ∈ e.supp
  · simp only [hp, ↓reduceIte]
    rw [rOf_eq_of_le_yJ hGood he hp hV]
    split_ifs <;> omega
  · simp only [hp, ↓reduceIte, Nat.zero_le]

private lemma restrict_supp_eq {X k : ℕ} {e : UnitTuple} (he : IsValidTuple X k e)
    {D : Finset ℕ} (hD : D ⊆ e.supp) : (e.restrict D).supp = D := by
  ext p
  simp only [UnitTuple.restrict, UnitTuple.supp, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨q, ⟨_, hqD⟩, rfl⟩; exact hqD
  · intro hpD; exact ⟨_, ⟨he.entries_eq_of_mem_supp (hD hpD), hpD⟩, rfl⟩

private lemma light_gives_Q {k C s₀ X V : ℕ} {α θ : ℝ} {b : UnitTuple → ℕ → Bool}
    {e' : UnitTuple} {ξ : UType X}
    (hGood : GoodX k C α θ s₀ X) (he' : IsValidTuple X k e')
    (hV1 : 1 ≤ V)
    (hV : ∀ p ∈ e'.supp, p ≤ ⌊yScale X θ (JBlocks X θ)⌋₊ → V.factorization p = e'.rOf p)
    (hbV : b e' V = true) (hl : IsLight X k b e' V) (hξ : unitMatches X e' ξ) :
    ∃ d : PrimeX X → ℕ, (∀ p ∈ liftPrimes X e'.supp, d p ≤ (uFilt X p).depth) ∧
      condBox (uFilt X) (liftPrimes X e'.supp) d (fTestReal X k b V) ξ = 1 ∧
      ∀ D ∈ (liftPrimes X e'.supp).ssubsets,
        condBox (uFilt X) D d (fTestReal X k b V) ξ < etaConst k := by
  have hL1 : 1 ≤ logX X := by linarith only [hGood.hL_ge]
  refine ⟨fun p => e'.dOf p.val, fun p hp => he'.dOf_le_precMax (mem_liftPrimes.mp hp) hL1, ?_, ?_⟩
  · rw [← condHD_eq_condBox he' b V hξ]
    unfold condHD
    set S := (Finset.univ : Finset (UType X)).filter (unitMatches X e')
    have hBe := Be_dvd_of_le_yJ hGood he' hV1 hV
    have hsum : ∑ ξ' ∈ S, fTestReal X k b V ξ' = (S.card : ℝ) := by
      calc ∑ ξ' ∈ S, fTestReal X k b V ξ' = ∑ _ξ' ∈ S, (1 : ℝ) :=
            Finset.sum_congr rfl fun ξ' hξ' => by
              have hm := (Finset.mem_filter.mp hξ').2
              simp only [fTestReal]
              exact ite_eq_left_iff.mpr fun hn => absurd ⟨e', mem_validTuples_iff.mpr he', hBe, hbV, hm⟩ hn
        _ = (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hSne : S.Nonempty := ⟨ξ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ⟩⟩
    have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSne.card_pos.ne'
    exact (div_eq_one_iff_eq hcard).mpr hsum
  · intro D hD
    set Dn := D.image Subtype.val
    have hDsub : D ⊂ liftPrimes X e'.supp := Finset.mem_ssubsets.mp hD
    have hDn_sub : Dn ⊆ e'.supp := fun p hp => by
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      exact mem_liftPrimes.mp (hDsub.1 hq)
    have hDn_ssub : Dn ∈ e'.supp.ssubsets := by
      rw [Finset.mem_ssubsets, Finset.ssubset_iff_of_subset hDn_sub]
      obtain ⟨q, hq1, hq2⟩ := Finset.exists_of_ssubset hDsub
      exact ⟨q.val, mem_liftPrimes.mp hq1, fun h => by
        rcases Finset.mem_image.mp h with ⟨r, hr, hrq⟩
        exact hq2 (Subtype.ext hrq ▸ hr)⟩
    have heD := he'.restrict_valid hDn_sub ((Finset.card_le_card hDn_sub).trans he'.supp_card_le)
    have hsuppD : (e'.restrict Dn).supp = Dn := restrict_supp_eq he' hDn_sub
    have hliftD : liftPrimes X (e'.restrict Dn).supp = D := by
      rw [hsuppD]; ext q; simp only [mem_liftPrimes, Dn, Finset.mem_image]
      constructor
      · rintro ⟨r, hr, hrq⟩; exact Subtype.ext hrq ▸ hr
      · intro hq; exact ⟨q, hq, rfl⟩
    have hξD : unitMatches X (e'.restrict Dn) ξ := by
      intro p hp
      rw [hsuppD] at hp
      have hrf := he'.restrict_fields Dn hp (hDn_sub hp)
      rw [hrf.2.1, hrf.2.2]
      exact hξ p (hDn_sub hp)
    have hbox_eq : boxSet (uFilt X) D (fun p => e'.dOf p.val) ξ =
        boxSet (uFilt X) (liftPrimes X (e'.restrict Dn).supp)
          (fun p => (e'.restrict Dn).dOf p.val) ξ := by
      rw [hliftD]; ext ξ'; simp only [mem_boxSet_iff]
      refine forall_congr' fun p => imp_congr_right fun hp => ?_
      have hpDn : p.val ∈ Dn := Finset.mem_image_of_mem Subtype.val hp
      rw [(he'.restrict_fields Dn hpDn (hDn_sub hpDn)).2.1]
    have hcb : condBox (uFilt X) D (fun p => e'.dOf p.val) (fTestReal X k b V) ξ =
        condHD X k b (e'.restrict Dn) V := by
      rw [condHD_eq_condBox heD b V hξD]
      unfold condBox genBoxAvg
      change (∑ ξ' ∈ boxSet (uFilt X) D (fun p => e'.dOf p.val) ξ, fTestReal X k b V ξ') /
          ((boxSet (uFilt X) D (fun p => e'.dOf p.val) ξ).card : ℝ) =
        (∑ ξ' ∈ boxSet (uFilt X) (liftPrimes X (e'.restrict Dn).supp)
            (fun p => (e'.restrict Dn).dOf p.val) ξ, fTestReal X k b V ξ') /
          ((boxSet (uFilt X) (liftPrimes X (e'.restrict Dn).supp)
            (fun p => (e'.restrict Dn).dOf p.val) ξ).card : ℝ)
      rw [hbox_eq]
    rw [hcb]
    exact hl Dn hDn_ssub

private lemma sigma_entries_eq {X k : ℕ} {e : UnitTuple} (he : IsValidTuple X k e) :
    (sigmaOf X e).entries =
      e.supp.image fun p => if p ≤ wScale X then (p, e.rOf p, 0, 0) else (p, e.rOf p, e.dOf p, e.cOf p) := by
  ext q
  simp only [sigmaOf, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx1 : x.1 ∈ e.supp := Finset.mem_image_of_mem Prod.fst hx
    have hxeq := he.2.1 hx (he.entries_eq_of_mem_supp hx1) rfl
    refine ⟨x.1, hx1, ?_⟩
    have h2 : x.2.1 = e.rOf x.1 := by rw [hxeq]
    have h3 : x.2.2.1 = e.dOf x.1 := by rw [hxeq]
    have h4 : x.2.2.2 = e.cOf x.1 := by rw [hxeq]
    cases x with | mk p rdc =>
    rcases rdc with ⟨r, d, c⟩
    dsimp only at h2 h3 h4 ⊢
    rw [h2, h3, h4]
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p, e.rOf p, e.dOf p, e.cOf p), he.entries_eq_of_mem_supp hp, rfl⟩

/-- Bound on weighted sum of eligible `(σ, ζ)` pairs at fixed `V` for `(6a)`/`(6b)`. -/
theorem sum_elig_long_le {k C s₀ X : ℕ} {α θ : ℝ} {b : UnitTuple → ℕ → Bool}
    (hGood : GoodX k C α θ s₀ X) (V : ℕ) :
    ∑ σ ∈ sigmaSet X k, ∑ ζ : LowUnit X,
      (if eligLong X k θ b σ ζ V then ((Nat.totient (GMod X) : ℝ) * (σ.Dplus X : ℝ))⁻¹ else 0) ≤
      (20 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * prodAvg (fTestReal X k b V) := by
  have hlow_sub := lowPrimes_subset_primesLE hGood
  have hL1 : 1 ≤ logX X := by linarith only [hGood.hL_ge]
  let Q (E : Finset (PrimeX X)) (ξ : UType X) : Prop :=
    ∃ d : PrimeX X → ℕ, (∀ p ∈ E, d p ≤ (uFilt X p).depth) ∧
      condBox (uFilt X) E d (fTestReal X k b V) ξ = 1 ∧
      ∀ D ∈ E.ssubsets, condBox (uFilt X) D d (fTestReal X k b V) ξ < etaConst k
  let pairs := (sigmaSet X k) ×ˢ (Finset.univ : Finset (LowUnit X))
  let w : UnitTuple × LowUnit X → ℝ := fun z =>
    if eligLong X k θ b z.1 z.2 V then ((Nat.totient (GMod X) : ℝ) * (z.1.Dplus X : ℝ))⁻¹ else 0
  have hw_nn : ∀ z, 0 ≤ w z := fun z => by dsimp [w]; split_ifs <;> positivity
  let Es : Finset (Finset (PrimeX X)) :=
    (Finset.univ : Finset (Finset (PrimeX X))).filter fun E => E.card ≤ k
  let mapE : UnitTuple × LowUnit X → Finset (PrimeX X) := fun z => liftPrimes X z.1.supp
  have hpart : ∑ z ∈ pairs, w z = ∑ E ∈ Es, ∑ z ∈ pairs.filter (fun z => mapE z = E), w z := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := pairs) (t := Es) (g := mapE)]
    intro z hz
    rcases Finset.mem_image.mp (Finset.mem_product.mp hz).1 with ⟨e, he, hsig⟩
    have hev := mem_validTuples_iff.mp he
    have hsf := sigmaOf_fields hev
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp [mapE]; rw [← hsig, hsf.1, card_liftPrimes hev.supp_subset]; exact hev.supp_card_le
  have hfixed_E : ∀ E ∈ Es,
      ∑ z ∈ pairs.filter (fun z => mapE z = E), w z ≤
        (20 : ℝ) ^ k * prodAvg (fun ξ => if Q E ξ then (1 : ℝ) else 0) := by
    intro E hE
    have hEk : E.card ≤ k := (Finset.mem_filter.mp hE).2
    let Ehi : Finset (PrimeX X) := E.filter fun p => wScale X < p.val
    let mapD : UnitTuple × LowUnit X → (↥Ehi → Fin 20) := fun z p =>
      ⟨min 19 (z.1.dOf p.val.val - 1), by omega⟩
    have hpartD : ∑ z ∈ pairs.filter (fun z => mapE z = E), w z =
        ∑ dHi : (↥Ehi → Fin 20),
          ∑ z ∈ (pairs.filter (fun z => mapE z = E)).filter (fun z => mapD z = dHi), w z :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    rw [hpartD]
    have hfixed_D : ∀ dHi : (↥Ehi → Fin 20),
        ∑ z ∈ (pairs.filter (fun z => mapE z = E)).filter (fun z => mapD z = dHi), w z ≤
          prodAvg (fun ξ => if Q E ξ then (1 : ℝ) else 0) := by
      intro dHi
      set T := (pairs.filter (fun z => mapE z = E)).filter (fun z => mapD z = dHi)
      let inBox (z : UnitTuple × LowUnit X) (ξ : UType X) : Prop :=
        (∀ p : LowPrimeX X, (ξ ⟨p.val, hlow_sub p.prop⟩).val = (z.2 p).val) ∧
        (∀ p ∈ Ehi, (ξ p).val % p.val ^ z.1.dOf p.val = z.1.cOf p.val)
      have hterm : ∀ z ∈ T,
          w z ≤ prodAvg (fun ξ => if eligLong X k θ b z.1 z.2 V ∧ inBox z ξ then (1 : ℝ) else 0) := by
        intro ⟨σ, ζ⟩ hz
        by_cases hel : eligLong X k θ b σ ζ V
        · dsimp [w]; simp only [hel, ↓reduceIte, true_and]
          have hmemP := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
          have hmapE : liftPrimes X σ.supp = E := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
          rcases Finset.mem_image.mp (Finset.mem_product.mp hmemP).1 with ⟨e₀, he₀m, hsig₀⟩
          dsimp only at hsig₀
          have he₀ := mem_validTuples_iff.mp he₀m
          have hsf₀ := sigmaOf_fields he₀
          have hsupp_sub : σ.supp ⊆ Nat.primesLE X := by rw [← hsig₀, hsf₀.1]; exact he₀.supp_subset
          set Sbox : Finset (PrimeX X) := liftPrimes X (lowPrimes X) ∪ Ehi
          let dep : PrimeX X → ℕ := fun p => if p.val ≤ wScale X then precMax X p.val else σ.dOf p.val
          let res : PrimeX X → ℕ := fun p =>
            if hp : p.val ≤ wScale X then
              (ζ ⟨p.val, Nat.mem_primesLE.mpr ⟨hp, (Nat.mem_primesLE.mp p.prop).2⟩⟩).val
            else σ.cOf p.val
          have hSbox_disj : Disjoint (liftPrimes X (lowPrimes X)) Ehi := by
            refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
            have := (Nat.mem_primesLE.mp (mem_liftPrimes.mp h1)).1
            have := (Finset.mem_filter.mp h2).2; omega
          have hhd : ∀ p ∈ Sbox, 1 ≤ dep p ∧ dep p ≤ precMax X p.val := by
            intro p hp
            rcases Finset.mem_union.mp hp with h1 | h2
            · have hle := (Nat.mem_primesLE.mp (mem_liftPrimes.mp h1)).1
              dsimp [dep]; simp only [hle, ↓reduceIte]; exact ⟨precMax_pos X p.val, le_rfl⟩
            · have hgt := (Finset.mem_filter.mp h2).2
              have hpE : p.val ∈ e₀.supp := by
                have : p.val ∈ σ.supp := mem_liftPrimes.mp (hmapE ▸ (Finset.mem_filter.mp h2).1)
                rwa [← hsig₀, hsf₀.1] at this
              dsimp [dep]; simp only [show ¬ p.val ≤ wScale X by omega, ↓reduceIte]
              rw [← hsig₀, (hsf₀.2.2.1 p.val hgt).1]
              exact ⟨(he₀.spec_of_mem hpE).2.1, he₀.dOf_le_precMax hpE hL1⟩
          have hhc : ∀ p ∈ Sbox, Nat.Coprime (res p) p.val := by
            intro p hp
            rcases Finset.mem_union.mp hp with h1 | h2
            · have hle := (Nat.mem_primesLE.mp (mem_liftPrimes.mp h1)).1
              dsimp [res]; simp only [hle, ↓reduceDIte]
              exact (Finset.mem_filter.mp (ζ _).prop).2
            · have hgt := (Finset.mem_filter.mp h2).2
              have hpE : p.val ∈ e₀.supp := by
                have : p.val ∈ σ.supp := mem_liftPrimes.mp (hmapE ▸ (Finset.mem_filter.mp h2).1)
                rwa [← hsig₀, hsf₀.1] at this
              dsimp [res]; simp only [show ¬ p.val ≤ wScale X by omega, ↓reduceDIte]
              rw [← hsig₀, (hsf₀.2.2.1 p.val hgt).2]
              exact (Finset.mem_filter.mp (he₀.spec_of_mem hpE).2.2.1).2
          obtain ⟨ξ₀, hξ₀⟩ := exists_lift_unit (fun p : PrimeX X => p.val)
            (fun p => precMax X p.val) (fun p => (Nat.mem_primesLE.mp p.prop).2)
            (fun p => precMax_pos X p.val) Sbox dep res hhd hhc
          have hprob := unitBox_prob_eq (fun p : PrimeX X => p.val)
            (fun p => precMax X p.val) (fun p => (Nat.mem_primesLE.mp p.prop).2)
            (fun p => precMax_pos X p.val) Sbox dep hhd ξ₀
          have hbox_sub : ∀ ξ ∈ boxSet (uFilt X) Sbox dep ξ₀, inBox (σ, ζ) ξ := by
            intro ξ hξ
            have hmem := (mem_boxSet_iff _ _ _ _ _).mp hξ
            constructor
            · intro p
              let p' : PrimeX X := ⟨p.val, hlow_sub p.prop⟩
              have hp' : p' ∈ Sbox := Finset.mem_union_left _ (mem_liftPrimes.mpr p.prop)
              have hle : p'.val ≤ wScale X := (Nat.mem_primesLE.mp p.prop).1
              have heq := (hmem p' hp').trans (hξ₀ p' hp')
              dsimp [uFilt, unitFilt, dep, res] at heq
              simp only [hle, ↓reduceIte, ↓reduceDIte] at heq
              have hlt1 := Finset.mem_range.mp (Finset.mem_filter.mp (ξ p').prop).1
              have hlt2 := Finset.mem_range.mp (Finset.mem_filter.mp (ζ p).prop).1
              rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq
              exact heq
            · intro p hp
              have hp' : p ∈ Sbox := Finset.mem_union_right _ hp
              have hgt := (Finset.mem_filter.mp hp).2
              have hpE : p.val ∈ e₀.supp := by
                have : p.val ∈ σ.supp := mem_liftPrimes.mp (hmapE ▸ (Finset.mem_filter.mp hp).1)
                rwa [← hsig₀, hsf₀.1] at this
              have heq := (hmem p hp').trans (hξ₀ p hp')
              dsimp [uFilt, unitFilt, dep, res] at heq
              simp only [show ¬ p.val ≤ wScale X by omega, ↓reduceIte, ↓reduceDIte] at heq
              have hlt : σ.cOf p.val < p.val ^ σ.dOf p.val := by
                rw [← hsig₀, (hsf₀.2.2.1 p.val hgt).1, (hsf₀.2.2.1 p.val hgt).2]
                exact Finset.mem_range.mp (Finset.mem_filter.mp (he₀.spec_of_mem hpE).2.2.1).1
              rwa [Nat.mod_eq_of_lt hlt] at heq
          have hprob_le : prodAvg (fun ξ => if inBox (σ, ζ) ξ then (1 : ℝ) else 0) ≥
              ∏ p ∈ Sbox, (Nat.totient (p.val ^ dep p) : ℝ)⁻¹ := by
            rw [← hprob]
            unfold prodAvg
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact Nat.cast_le.mpr (Finset.card_le_card fun ξ hξ =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbox_sub ξ hξ⟩)
          refine le_trans ?_ hprob_le
          rw [Finset.prod_union hSbox_disj, mul_inv]
          refine mul_le_mul ?_ ?_ (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
          · have hpeq : ∏ p ∈ liftPrimes X (lowPrimes X), (Nat.totient (p.val ^ dep p) : ℝ)⁻¹ =
                ∏ p ∈ liftPrimes X (lowPrimes X), (Nat.totient (p.val ^ precMax X p.val) : ℝ)⁻¹ :=
              Finset.prod_congr rfl fun p hp => by
                dsimp [dep]; simp only [(Nat.mem_primesLE.mp (mem_liftPrimes.mp hp)).1, ↓reduceIte]
            have hG : Nat.totient (GMod X) =
                ∏ p ∈ lowPrimes X, (p ^ Erdos25SdnbeModel.precMax X p).totient := by
              unfold GMod
              rw [totient_prod_prime_pow (S := lowPrimes X) (fun p hp => (Nat.mem_primesLE.mp hp).2)
                (Erdos25SdnbeModel.precMax X) (fun _ _ => precMax_pos X _)]
              exact Finset.prod_congr rfl fun p hp => by
                rw [Nat.totient_prime_pow (Nat.mem_primesLE.mp hp).2 (precMax_pos X p), mul_comm]
            rw [hpeq, prod_inv_totient_lift hlow_sub (fun p => (Nat.totient (p ^ Erdos25SdnbeModel.precMax X p) : ℝ)⁻¹),
              Finset.prod_inv_distrib, ← Nat.cast_prod, ← hG]
          · have hEhi_eq : ∏ p ∈ Ehi, (Nat.totient (p.val ^ dep p) : ℝ)⁻¹ =
                ∏ p ∈ liftPrimes X (σ.supp.filter (fun p => wScale X < p)),
                  (Nat.totient (p.val ^ σ.dOf p.val) : ℝ)⁻¹ := by
              have hset : Ehi = liftPrimes X (σ.supp.filter (fun p => wScale X < p)) := by
                ext p; simp only [Ehi, ← hmapE, mem_liftPrimes, Finset.mem_filter]
              refine Finset.prod_congr hset fun p hp => by
                dsimp [dep]; simp only [show ¬ p.val ≤ wScale X by rw [← hset] at hp; have := (Finset.mem_filter.mp hp).2; omega, ↓reduceIte]
            rw [hEhi_eq, prod_inv_totient_lift ((Finset.filter_subset _ _).trans hsupp_sub)
              (fun p => (Nat.totient (p ^ σ.dOf p) : ℝ)⁻¹)]
            unfold UnitTuple.Dplus
            rw [Nat.cast_prod, Finset.prod_inv_distrib]
            refine (inv_le_inv₀
              (Finset.prod_pos fun p hp => Nat.cast_pos.mpr (pow_pos (Nat.mem_primesLE.mp (hsupp_sub (Finset.mem_filter.mp hp).1)).2.pos _))
              (Finset.prod_pos fun p hp => Nat.cast_pos.mpr (Nat.totient_pos.mpr (pow_pos (Nat.mem_primesLE.mp (hsupp_sub (Finset.mem_filter.mp hp).1)).2.pos _)))).mpr ?_
            exact real_prod_le (fun _ _ => Nat.cast_nonneg _) fun p _ => Nat.cast_le.mpr (Nat.totient_le _)
        · dsimp [w]; simp only [hel, ↓reduceIte, false_and, prodAvg_const, le_rfl]
      calc ∑ z ∈ T, w z
          ≤ ∑ z ∈ T, prodAvg (fun ξ => if eligLong X k θ b z.1 z.2 V ∧ inBox z ξ then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hterm
        _ = prodAvg (fun ξ => ∑ z ∈ T, if eligLong X k θ b z.1 z.2 V ∧ inBox z ξ then (1 : ℝ) else 0) :=
            (prodAvg_sum T _).symm
        _ ≤ prodAvg (fun ξ => if Q E ξ then (1 : ℝ) else 0) := by
            refine prodAvg_mono fun ξ => ?_
            set Sξ := T.filter fun z => eligLong X k θ b z.1 z.2 V ∧ inBox z ξ
            rw [show (∑ z ∈ T, if eligLong X k θ b z.1 z.2 V ∧ inBox z ξ then (1 : ℝ) else 0) =
                (Sξ.card : ℝ) by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]]
            by_cases hne : Sξ.Nonempty
            · obtain ⟨⟨σ₁, ζ₁⟩, hz₁⟩ := hne
              rcases Finset.mem_filter.mp hz₁ with ⟨hz₁T, hel₁, hbox₁⟩
              rcases hel₁ with ⟨hV1, hsig₁, hVr₁, e', he'm, hbV, hl⟩
              have he'v := mem_validTuples_iff.mp (Finset.mem_filter.mp he'm).1
              have hsf' := sigmaOf_fields he'v
              have hsig' : sigmaOf X e' = σ₁ := (Finset.mem_filter.mp he'm).2.1
              have hmapE₁ : liftPrimes X σ₁.supp = E := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁T).1).2
              have hξe' : unitMatches X e' ξ := by
                intro p hp
                by_cases hpw : p.val ≤ wScale X
                · let p' : LowPrimeX X := ⟨p.val, Nat.mem_primesLE.mpr ⟨hpw, (Nat.mem_primesLE.mp p.prop).2⟩⟩
                  have h1 := hbox₁.1 p'
                  have h2 := (Finset.mem_filter.mp he'm).2.2 p' hp
                  rw [h1, h2]
                · have hpE : p ∈ Ehi := Finset.mem_filter.mpr
                    ⟨hmapE₁ ▸ mem_liftPrimes.mpr (by rwa [← hsig', hsf'.1]), by omega⟩
                  have h1 := hbox₁.2 p hpE
                  have h2 := hsf'.2.2.1 p.val (by omega)
                  rw [← hsig', h2.1, h2.2] at h1
                  exact h1
              have hQE : Q E ξ := by
                have hlift_eq : liftPrimes X e'.supp = E := by rw [← hsf'.1, hsig', hmapE₁]
                rw [← hlift_eq]
                exact light_gives_Q hGood he'v hV1
                  (fun p hp hpy => by rw [← hsf'.2.1 p, hsig']; exact hVr₁ p (hsig' ▸ hsf'.1 ▸ hp) hpy)
                  hbV hl hξe'
              simp only [hQE, ↓reduceIte]
              have hcard_le : Sξ.card ≤ 1 := Finset.card_le_one.mpr fun ⟨σ₂, ζ₂⟩ hz₂ ⟨σ₃, ζ₃⟩ hz₃ => by
                rcases Finset.mem_filter.mp hz₂ with ⟨hz₂T, hel₂, hbox₂⟩
                rcases Finset.mem_filter.mp hz₃ with ⟨hz₃T, hel₃, hbox₃⟩
                have hζ_eq : ζ₂ = ζ₃ := funext fun p => Subtype.ext ((hbox₂.1 p).symm.trans (hbox₃.1 p))
                have hmap2 : liftPrimes X σ₂.supp = E := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂T).1).2
                have hmap3 : liftPrimes X σ₃.supp = E := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₃T).1).2
                have hd2 : mapD (σ₂, ζ₂) = dHi := (Finset.mem_filter.mp hz₂T).2
                have hd3 : mapD (σ₃, ζ₃) = dHi := (Finset.mem_filter.mp hz₃T).2
                rcases Finset.mem_image.mp hel₂.2.1 with ⟨e₂, he₂m, hs₂⟩
                rcases Finset.mem_image.mp hel₃.2.1 with ⟨e₃, he₃m, hs₃⟩
                dsimp only at hs₂ hs₃
                have he₂ := mem_validTuples_iff.mp he₂m
                have he₃ := mem_validTuples_iff.mp he₃m
                have hf₂ := sigmaOf_fields he₂
                have hf₃ := sigmaOf_fields he₃
                have hsupp_eq : e₂.supp = e₃.supp := by
                  ext p; constructor <;> intro hp
                  · have : ⟨p, he₂.supp_subset hp⟩ ∈ E := hmap2 ▸ mem_liftPrimes.mpr (hs₂ ▸ hf₂.1 ▸ hp)
                    have : p ∈ σ₃.supp := mem_liftPrimes.mp (hmap3.symm ▸ this)
                    rwa [← hs₃, hf₃.1] at this
                  · have : ⟨p, he₃.supp_subset hp⟩ ∈ E := hmap3 ▸ mem_liftPrimes.mpr (hs₃ ▸ hf₃.1 ▸ hp)
                    have : p ∈ σ₂.supp := mem_liftPrimes.mp (hmap2.symm ▸ this)
                    rwa [← hs₂, hf₂.1] at this
                have hσ_eq : σ₂ = σ₃ := by
                  rw [← hs₂, ← hs₃]
                  have hent : (sigmaOf X e₂).entries = (sigmaOf X e₃).entries := by
                    rw [sigma_entries_eq he₂, sigma_entries_eq he₃, hsupp_eq]
                    refine Finset.image_congr fun p hp3 => ?_
                    have hp2 : p ∈ e₂.supp := hsupp_eq.symm ▸ hp3
                    have hr2 := rOf_eq_of_le_yJ hGood he₂ hp2 fun q hq hqy => by
                      rw [← hf₂.2.1 q, hs₂]; exact hel₂.2.2.1 q (hs₂ ▸ hf₂.1 ▸ hq) hqy
                    have hr3 := rOf_eq_of_le_yJ hGood he₃ hp3 fun q hq hqy => by
                      rw [← hf₃.2.1 q, hs₃]; exact hel₃.2.2.1 q (hs₃ ▸ hf₃.1 ▸ hq) hqy
                    by_cases hpw : p ≤ wScale X
                    · simp only [hpw, ↓reduceIte, hr2, hr3]
                    · simp only [hpw, ↓reduceIte, hr2, hr3]
                      let p' : PrimeX X := ⟨p, he₂.supp_subset hp2⟩
                      have hp'E : p' ∈ Ehi := Finset.mem_filter.mpr
                        ⟨hmap2 ▸ mem_liftPrimes.mpr (hs₂ ▸ hf₂.1 ▸ hp2), by dsimp [p']; omega⟩
                      have hdeq : mapD (σ₂, ζ₂) ⟨p', hp'E⟩ = mapD (σ₃, ζ₃) ⟨p', hp'E⟩ :=
                        congrFun (hd2.trans hd3.symm) ⟨p', hp'E⟩
                      have hdv : min 19 (σ₂.dOf p - 1) = min 19 (σ₃.dOf p - 1) :=
                        congrArg Fin.val hdeq
                      have hd2_1 := (he₂.spec_of_mem hp2).2.1
                      have hd3_1 := (he₃.spec_of_mem hp3).2.1
                      have hd2_20 := dOf_le_20_of_gt_w hGood he₂ hp2 (by omega)
                      have hd3_20 := dOf_le_20_of_gt_w hGood he₃ hp3 (by omega)
                      have hfd2 := hf₂.2.2.1 p (by omega)
                      have hfd3 := hf₃.2.2.1 p (by omega)
                      rw [← hs₂, hfd2.1, ← hs₃, hfd3.1] at hdv
                      have hd_eq : e₂.dOf p = e₃.dOf p := by omega
                      have hc2 := hbox₂.2 p' hp'E
                      have hc3 := hbox₃.2 p' hp'E
                      rw [← hs₂, hfd2.1, hfd2.2] at hc2
                      rw [← hs₃, hfd3.1, hfd3.2] at hc3
                      have hc_eq : e₂.cOf p = e₃.cOf p := by rw [← hc2, ← hc3, hd_eq]
                      rw [hd_eq, hc_eq]
                  cases h2 : sigmaOf X e₂; cases h3 : sigmaOf X e₃
                  rw [h2, h3] at hent; exact congrArg UnitTuple.mk hent
                exact Prod.ext hσ_eq hζ_eq
              exact_mod_cast hcard_le
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
              split_ifs <;> norm_num
    calc _ ≤ ∑ _dHi : (↥Ehi → Fin 20), prodAvg (fun ξ => if Q E ξ then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun dHi _ => hfixed_D dHi
      _ = ((Fintype.card (↥Ehi → Fin 20) : ℕ) : ℝ) * prodAvg (fun ξ => if Q E ξ then (1 : ℝ) else 0) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (20 : ℝ) ^ k * prodAvg (fun ξ => if Q E ξ then (1 : ℝ) else 0) := by
          refine mul_le_mul_of_nonneg_right ?_ (prodAvg_nonneg fun _ => by split_ifs <;> norm_num)
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat]
          exact pow_le_pow_right₀ (by norm_num) ((Finset.card_filter_le _ _).trans hEk)
  calc ∑ σ ∈ sigmaSet X k, ∑ ζ : LowUnit X,
        (if eligLong X k θ b σ ζ V then ((Nat.totient (GMod X) : ℝ) * (σ.Dplus X : ℝ))⁻¹ else 0)
      = ∑ z ∈ pairs, w z := (Finset.sum_product (sigmaSet X k) Finset.univ w).symm
    _ = ∑ E ∈ Es, ∑ z ∈ pairs.filter (fun z => mapE z = E), w z := hpart
    _ ≤ ∑ E ∈ Es, (20 : ℝ) ^ k * prodAvg (fun ξ => if Q E ξ then (1 : ℝ) else 0) :=
        Finset.sum_le_sum hfixed_E
    _ = (20 : ℝ) ^ k * ∑ E ∈ Es, prodAvg (fun ξ => if Q E ξ then (1 : ℝ) else 0) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (20 : ℝ) ^ k * ((4 : ℝ) ^ (k + 1) * prodAvg (fTestReal X k b V)) :=
        mul_le_mul_of_nonneg_left
          (light_unit_sum_le_gen (uFilt X) (fTestReal_zero_or_one X k b V) k (etaConst_le_half_pow k))
          (by positivity)
    _ = (20 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * prodAvg (fTestReal X k b V) := by ring

/-- Bound on weighted sum of eligible tuples `e` at fixed `V` for `(7)`. -/
theorem sum_elig_short_le {k C s₀ X : ℕ} {α θ : ℝ} {b : UnitTuple → ℕ → Bool}
    (hGood : GoodX k C α θ s₀ X) (V : ℕ) :
    ∑ e ∈ validTuples X k,
      (if eligShort X k θ b e V then ((e.De : ℕ) : ℝ)⁻¹ else 0) ≤
      ((1 + ⌊10 * loglogX X⌋₊ : ℕ) : ℝ) ^ k * (4 : ℝ) ^ (k + 1) *
        prodAvg (fTestReal X k b V) := by
  have hL1 : 1 ≤ logX X := by linarith only [hGood.hL_ge]
  set P : ℕ := 1 + ⌊10 * loglogX X⌋₊
  have hP1 : 1 ≤ P := Nat.le_add_right _ _
  let Q (E : Finset (PrimeX X)) (ξ : UType X) : Prop :=
    ∃ d : PrimeX X → ℕ, (∀ p ∈ E, d p ≤ (uFilt X p).depth) ∧
      condBox (uFilt X) E d (fTestReal X k b V) ξ = 1 ∧
      ∀ D ∈ E.ssubsets, condBox (uFilt X) D d (fTestReal X k b V) ξ < etaConst k
  let w : UnitTuple → ℝ := fun e =>
    if eligShort X k θ b e V then ((e.De : ℕ) : ℝ)⁻¹ else 0
  let Es : Finset (Finset (PrimeX X)) :=
    (Finset.univ : Finset (Finset (PrimeX X))).filter fun E => E.card ≤ k
  let mapE : UnitTuple → Finset (PrimeX X) := fun e => liftPrimes X e.supp
  have hpart : ∑ e ∈ validTuples X k, w e =
      ∑ E ∈ Es, ∑ e ∈ (validTuples X k).filter (fun e => mapE e = E), w e := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := validTuples X k) (t := Es) (g := mapE)]
    intro e he
    have hev := mem_validTuples_iff.mp he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp [mapE]; rw [card_liftPrimes hev.supp_subset]; exact hev.supp_card_le
  have hfixed_E : ∀ E ∈ Es,
      ∑ e ∈ (validTuples X k).filter (fun e => mapE e = E), w e ≤
        (P : ℝ) ^ k * prodAvg (fun ξ => if Q E ξ then (1 : ℝ) else 0) := by
    intro E hE
    have hEk : E.card ≤ k := (Finset.mem_filter.mp hE).2
    let mapD : UnitTuple → (↥E → Fin P) := fun e p =>
      ⟨min (P - 1) (e.dOf p.val.val - 1), by omega⟩
    have hpartD : ∑ e ∈ (validTuples X k).filter (fun e => mapE e = E), w e =
        ∑ dAll : (↥E → Fin P),
          ∑ e ∈ ((validTuples X k).filter (fun e => mapE e = E)).filter (fun e => mapD e = dAll),
            w e :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    rw [hpartD]
    have hfixed_D : ∀ dAll : (↥E → Fin P),
        ∑ e ∈ ((validTuples X k).filter (fun e => mapE e = E)).filter (fun e => mapD e = dAll),
          w e ≤ prodAvg (fun ξ => if Q E ξ then (1 : ℝ) else 0) := by
      intro dAll
      set T := ((validTuples X k).filter (fun e => mapE e = E)).filter (fun e => mapD e = dAll)
      have hterm : ∀ e ∈ T,
          w e ≤ prodAvg (fun ξ => if eligShort X k θ b e V ∧ unitMatches X e ξ then (1 : ℝ) else 0) := by
        intro e heT
        by_cases hel : eligShort X k θ b e V
        · dsimp [w]; simp only [hel, ↓reduceIte, true_and]
          have he := hel.2.1
          have hmapE : liftPrimes X e.supp = E := (Finset.mem_filter.mp (Finset.mem_filter.mp heT).1).2
          have hhd : ∀ p ∈ E, 1 ≤ e.dOf p.val ∧ e.dOf p.val ≤ precMax X p.val := fun p hp => by
            have hpe : p.val ∈ e.supp := mem_liftPrimes.mp (hmapE.symm ▸ hp)
            exact ⟨(he.spec_of_mem hpe).2.1, he.dOf_le_precMax hpe hL1⟩
          have hhc : ∀ p ∈ E, Nat.Coprime (e.cOf p.val) p.val := fun p hp => by
            have hpe : p.val ∈ e.supp := mem_liftPrimes.mp (hmapE.symm ▸ hp)
            exact (Finset.mem_filter.mp (he.spec_of_mem hpe).2.2.1).2
          obtain ⟨ξ₀, hξ₀⟩ := exists_lift_unit (fun p : PrimeX X => p.val)
            (fun p => precMax X p.val) (fun p => (Nat.mem_primesLE.mp p.prop).2)
            (fun p => precMax_pos X p.val) E (fun p => e.dOf p.val) (fun p => e.cOf p.val) hhd hhc
          have hprob := unitBox_prob_eq (fun p : PrimeX X => p.val)
            (fun p => precMax X p.val) (fun p => (Nat.mem_primesLE.mp p.prop).2)
            (fun p => precMax_pos X p.val) E (fun p => e.dOf p.val) hhd ξ₀
          have hbox_sub : ∀ ξ ∈ boxSet (uFilt X) E (fun p => e.dOf p.val) ξ₀, unitMatches X e ξ := by
            intro ξ hξ p hp
            have hpE : p ∈ E := hmapE ▸ mem_liftPrimes.mpr hp
            have heq := ((mem_boxSet_iff _ _ _ _ _).mp hξ p hpE).trans (hξ₀ p hpE)
            have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (he.spec_of_mem hp).2.2.1).1
            dsimp [uFilt, unitFilt] at heq
            rwa [Nat.mod_eq_of_lt hlt] at heq
          have hprob_le : ∏ p ∈ E, (Nat.totient (p.val ^ e.dOf p.val) : ℝ)⁻¹ ≤
              prodAvg (fun ξ => if unitMatches X e ξ then (1 : ℝ) else 0) := by
            rw [← hprob]; unfold prodAvg
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact Nat.cast_le.mpr (Finset.card_le_card fun ξ hξ =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbox_sub ξ hξ⟩)
          refine le_trans ?_ hprob_le
          rw [← hmapE, prod_inv_totient_lift he.supp_subset (fun p => (Nat.totient (p ^ e.dOf p) : ℝ)⁻¹)]
          unfold UnitTuple.De
          rw [Nat.cast_prod, Finset.prod_inv_distrib]
          refine (inv_le_inv₀
            (Finset.prod_pos fun p hp => Nat.cast_pos.mpr (pow_pos (Nat.mem_primesLE.mp (he.supp_subset hp)).2.pos _))
            (Finset.prod_pos fun p hp => Nat.cast_pos.mpr (Nat.totient_pos.mpr (pow_pos (Nat.mem_primesLE.mp (he.supp_subset hp)).2.pos _)))).mpr ?_
          exact real_prod_le (fun _ _ => Nat.cast_nonneg _) fun p _ => Nat.cast_le.mpr (Nat.totient_le _)
        · dsimp [w]; simp only [hel, ↓reduceIte, false_and, prodAvg_const, le_rfl]
      calc ∑ e ∈ T, w e
          ≤ ∑ e ∈ T, prodAvg (fun ξ => if eligShort X k θ b e V ∧ unitMatches X e ξ then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hterm
        _ = prodAvg (fun ξ => ∑ e ∈ T, if eligShort X k θ b e V ∧ unitMatches X e ξ then (1 : ℝ) else 0) :=
            (prodAvg_sum T _).symm
        _ ≤ prodAvg (fun ξ => if Q E ξ then (1 : ℝ) else 0) := by
            refine prodAvg_mono fun ξ => ?_
            set Sξ := T.filter fun e => eligShort X k θ b e V ∧ unitMatches X e ξ
            rw [show (∑ e ∈ T, if eligShort X k θ b e V ∧ unitMatches X e ξ then (1 : ℝ) else 0) =
                (Sξ.card : ℝ) by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]]
            by_cases hne : Sξ.Nonempty
            · obtain ⟨e₁, he₁⟩ := hne
              rcases Finset.mem_filter.mp he₁ with ⟨he₁T, hel₁, hξ₁⟩
              have hmapE₁ : liftPrimes X e₁.supp = E := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁T).1).2
              have hQE : Q E ξ := by
                rw [← hmapE₁]
                exact light_gives_Q hGood hel₁.2.1 hel₁.1 hel₁.2.2.1 hel₁.2.2.2.1 hel₁.2.2.2.2 hξ₁
              simp only [hQE, ↓reduceIte]
              have hcard_le : Sξ.card ≤ 1 := Finset.card_le_one.mpr fun e₂ h₂ e₃ h₃ => by
                rcases Finset.mem_filter.mp h₂ with ⟨h₂T, hel₂, hξ₂⟩
                rcases Finset.mem_filter.mp h₃ with ⟨h₃T, hel₃, hξ₃⟩
                have hmap2 : liftPrimes X e₂.supp = E := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂T).1).2
                have hmap3 : liftPrimes X e₃.supp = E := (Finset.mem_filter.mp (Finset.mem_filter.mp h₃T).1).2
                have hd2 : mapD e₂ = dAll := (Finset.mem_filter.mp h₂T).2
                have hd3 : mapD e₃ = dAll := (Finset.mem_filter.mp h₃T).2
                have hsupp : e₂.supp = e₃.supp := by
                  ext p; constructor <;> intro hp
                  · have h1 : (⟨p, hel₂.2.1.supp_subset hp⟩ : PrimeX X) ∈ liftPrimes X e₂.supp := mem_liftPrimes.mpr hp
                    exact mem_liftPrimes.mp (hmap3.symm ▸ hmap2 ▸ h1)
                  · have h1 : (⟨p, hel₃.2.1.supp_subset hp⟩ : PrimeX X) ∈ liftPrimes X e₃.supp := mem_liftPrimes.mpr hp
                    exact mem_liftPrimes.mp (hmap2.symm ▸ hmap3 ▸ h1)
                refine hel₂.2.1.ext_of_valid hel₃.2.1 hsupp ?_ ?_ ?_
                · intro p hp2
                  rw [rOf_eq_of_le_yJ hGood hel₂.2.1 hp2 hel₂.2.2.1,
                      rOf_eq_of_le_yJ hGood hel₃.2.1 (hsupp ▸ hp2) hel₃.2.2.1]
                · intro p hp2
                  let p' : PrimeX X := ⟨p, hel₂.2.1.supp_subset hp2⟩
                  have hp'E : p' ∈ E := hmap2 ▸ mem_liftPrimes.mpr hp2
                  have hdv : min (P - 1) (e₂.dOf p - 1) = min (P - 1) (e₃.dOf p - 1) :=
                    congrArg Fin.val (congrFun (hd2.trans hd3.symm) ⟨p', hp'E⟩)
                  have ha1 := (hel₂.2.1.spec_of_mem hp2).2.1
                  have hb1 := (hel₃.2.1.spec_of_mem (hsupp ▸ hp2)).2.1
                  have haP := dOf_le_precMax_bound hGood hel₂.2.1 hp2
                  have hbP := dOf_le_precMax_bound hGood hel₃.2.1 (hsupp ▸ hp2)
                  omega
                · intro p hp2
                  let p' : PrimeX X := ⟨p, hel₂.2.1.supp_subset hp2⟩
                  have hp'E : p' ∈ E := hmap2 ▸ mem_liftPrimes.mpr hp2
                  have hdv : min (P - 1) (e₂.dOf p - 1) = min (P - 1) (e₃.dOf p - 1) :=
                    congrArg Fin.val (congrFun (hd2.trans hd3.symm) ⟨p', hp'E⟩)
                  have ha1 := (hel₂.2.1.spec_of_mem hp2).2.1
                  have hb1 := (hel₃.2.1.spec_of_mem (hsupp ▸ hp2)).2.1
                  have haP := dOf_le_precMax_bound hGood hel₂.2.1 hp2
                  have hbP := dOf_le_precMax_bound hGood hel₃.2.1 (hsupp ▸ hp2)
                  have hd_eq : e₂.dOf p = e₃.dOf p := by omega
                  rw [← hξ₂ p' hp2, ← hξ₃ p' (hsupp ▸ hp2), hd_eq]
              exact_mod_cast hcard_le
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
              split_ifs <;> norm_num
    calc _ ≤ ∑ _dAll : (↥E → Fin P), prodAvg (fun ξ => if Q E ξ then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun dAll _ => hfixed_D dAll
      _ = ((Fintype.card (↥E → Fin P) : ℕ) : ℝ) * prodAvg (fun ξ => if Q E ξ then (1 : ℝ) else 0) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (P : ℝ) ^ k * prodAvg (fun ξ => if Q E ξ then (1 : ℝ) else 0) := by
          refine mul_le_mul_of_nonneg_right ?_ (prodAvg_nonneg fun _ => by split_ifs <;> norm_num)
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
          exact pow_le_pow_right₀ (by exact_mod_cast hP1) hEk
  calc ∑ e ∈ validTuples X k, w e
      = ∑ E ∈ Es, ∑ e ∈ (validTuples X k).filter (fun e => mapE e = E), w e := hpart
    _ ≤ ∑ E ∈ Es, (P : ℝ) ^ k * prodAvg (fun ξ => if Q E ξ then (1 : ℝ) else 0) :=
        Finset.sum_le_sum hfixed_E
    _ = (P : ℝ) ^ k * ∑ E ∈ Es, prodAvg (fun ξ => if Q E ξ then (1 : ℝ) else 0) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (P : ℝ) ^ k * ((4 : ℝ) ^ (k + 1) * prodAvg (fTestReal X k b V)) :=
        mul_le_mul_of_nonneg_left
          (light_unit_sum_le_gen (uFilt X) (fTestReal_zero_or_one X k b V) k (etaConst_le_half_pow k))
          (by positivity)
    _ = (P : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * prodAvg (fTestReal X k b V) := by ring

/-! ### 3. Tuple-group arithmetic helpers -/

lemma e_mem_tupleGroup {k C s₀ X nc : ℕ} {α θ : ℝ} {e : UnitTuple}
    (hGood : GoodX k C α θ s₀ X) (he : IsValidTuple X k e) (hnc : 1 ≤ nc)
    (hcong : ∀ p ∈ e.supp, nc % p ^ (e.rOf p + e.dOf p) = p ^ e.rOf p * e.cOf p) :
    e ∈ tupleGroup X k (sigmaOf X e) (zetaOf X nc hnc) := by
  refine Finset.mem_filter.mpr ⟨mem_validTuples_iff.mpr he, rfl, fun p hp => ?_⟩
  have hsp := he.spec_of_mem hp
  have hpr := (Nat.mem_primesLE.mp hsp.1).2
  have hcp := (cong_prime_pow_iff hpr hsp.2.1 hsp.2.2.1).mp (hcong p.val hp)
  have hdle := he.dOf_le_precMax hp (by linarith only [hGood.hL_ge])
  simp only [zetaOf, unitPartOf, hcp.2.1, Nat.mod_mod_of_dvd _ (pow_dvd_pow p.val hdle)]
  exact hcp.2.2

lemma tupleGroup_cong {k C s₀ X nc : ℕ} {α θ : ℝ} {e e' : UnitTuple}
    (hGood : GoodX k C α θ s₀ X) (he : IsValidTuple X k e) (hnc : 1 ≤ nc)
    (hcong : ∀ p ∈ e.supp, nc % p ^ (e.rOf p + e.dOf p) = p ^ e.rOf p * e.cOf p)
    (he'm : e' ∈ tupleGroup X k (sigmaOf X e) (zetaOf X nc hnc)) :
    ∀ p ∈ e'.supp, nc % p ^ (e'.rOf p + e'.dOf p) = p ^ e'.rOf p * e'.cOf p := by
  have he' := mem_validTuples_iff.mp (Finset.mem_filter.mp he'm).1
  have hsig : sigmaOf X e' = sigmaOf X e := (Finset.mem_filter.mp he'm).2.1
  have hsf := sigmaOf_fields he
  have hsf' := sigmaOf_fields he'
  intro p hp'
  have hp : p ∈ e.supp := by rw [← hsf.1, ← hsig, hsf'.1]; exact hp'
  have hr : e'.rOf p = e.rOf p := by rw [← hsf'.2.1 p, hsig, hsf.2.1 p]
  by_cases hpw : p ≤ wScale X
  · have hsp := he.spec_of_mem hp
    have hsp' := he'.spec_of_mem hp'
    have hpr := (Nat.mem_primesLE.mp hsp.1).2
    have hcp := (cong_prime_pow_iff hpr hsp.2.1 hsp.2.2.1).mp (hcong p hp)
    rw [cong_prime_pow_iff hpr hsp'.2.1 hsp'.2.2.1]
    refine ⟨hcp.1, by rw [hr]; exact hcp.2.1, ?_⟩
    let p' : LowPrimeX X := ⟨p, Nat.mem_primesLE.mpr ⟨hpw, hpr⟩⟩
    have hz := (Finset.mem_filter.mp he'm).2.2 p' hp'
    have hdle := he'.dOf_le_precMax hp' (by linarith only [hGood.hL_ge])
    simp only [zetaOf, unitPartOf, p', hcp.2.1, Nat.mod_mod_of_dvd _ (pow_dvd_pow p hdle)] at hz
    rwa [hr]
  · have hdc := hsf.2.2.1 p (by omega)
    have hdc' := hsf'.2.2.1 p (by omega)
    have hd : e'.dOf p = e.dOf p := by rw [← hdc'.1, hsig, hdc.1]
    have hc : e'.cOf p = e.cOf p := by rw [← hdc'.2, hsig, hdc.2]
    rw [hr, hd, hc]; exact hcong p hp

lemma tupleGroup_ue_le {k C s₀ X : ℕ} {α θ : ℝ} {e e' : UnitTuple} {ζ : LowUnit X}
    (hGood : GoodX k C α θ s₀ X) (he : IsValidTuple X k e)
    (he'm : e' ∈ tupleGroup X k (sigmaOf X e) ζ) :
    ((e'.ue : ℕ) : ℝ) ≤ ((e.ue : ℕ) : ℝ) * (logX X) ^ (5 * k) := by
  have he' := mem_validTuples_iff.mp (Finset.mem_filter.mp he'm).1
  have hsig : sigmaOf X e' = sigmaOf X e := (Finset.mem_filter.mp he'm).2.1
  have hsf := sigmaOf_fields he
  have hsf' := sigmaOf_fields he'
  have hBe : e'.Be = e.Be := by rw [← hsf'.2.2.2.1, hsig, hsf.2.2.2.1]
  have hDp : e'.Dplus X = e.Dplus X := by rw [← hsf'.2.2.2.2, hsig, hsf.2.2.2.2]
  have hDm_pos : 1 ≤ e.Dminus X :=
    Finset.prod_pos fun p hp => pow_pos (Nat.mem_primesLE.mp (he.supp_subset (Finset.mem_filter.mp hp).1)).2.pos _
  have hue_le : e'.ue ≤ e.ue * e'.Dminus X := by
    unfold UnitTuple.ue
    rw [e'.De_eq_Dminus_mul_Dplus X, e.De_eq_Dminus_mul_Dplus X, hBe, hDp]
    calc e.Be * (e'.Dminus X * e.Dplus X)
        = (e.Be * e.Dplus X) * e'.Dminus X := by ring
      _ ≤ (e.Be * (e.Dminus X * e.Dplus X)) * e'.Dminus X :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hDm_pos))
  calc ((e'.ue : ℕ) : ℝ) ≤ ((e.ue : ℕ) : ℝ) * ((e'.Dminus X : ℕ) : ℝ) := by
        exact_mod_cast hue_le
    _ ≤ ((e.ue : ℕ) : ℝ) * (logX X) ^ (5 * k) :=
        mul_le_mul_of_nonneg_left (he'.Dminus_le_L5k (by linarith only [hGood.hL_ge])) (Nat.cast_nonneg _)

/-! ### 4. Inductive heavy-projection test `gTest` and expectation bound `(9)` -/

/-- Test `g_D^A(v) = 1_{H_D(v^{\setminus D} B_D A) ≥ η}` from Section 5 of `25/9sdnbe`. -/
noncomputable def gTest (X k' : ℕ) (b : UnitTuple → ℕ → Bool) (η : ℝ) (A : ℕ)
    (D : UnitTuple) (v : ℕ) : Bool :=
  decide (η ≤ condHD X (k' + 1) b D (restrictSmooth (Nat.primesLE X \ D.supp) v * D.Be * A))

lemma gTest_valid {X k' : ℕ} {b : UnitTuple → ℕ → Bool} (hb : IsValidTest X (k' + 1) b)
    (η : ℝ) {A : ℕ} (hA : 1 ≤ A) : IsValidTest X k' (gTest X k' b η A) := by
  have hSp : ∀ D : UnitTuple, ∀ p ∈ Nat.primesLE X \ D.supp, Nat.Prime p :=
    fun _ _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  constructor
  · intro D hD m₁ m₂ hm1 hm2 hdvd ht
    simp only [gTest, decide_eq_true_eq] at ht ⊢
    have hrs_pos1 := restrictSmooth_pos (hSp D) m₁
    have hrs_pos2 := restrictSmooth_pos (hSp D) m₂
    have hrs_dvd : restrictSmooth (Nat.primesLE X \ D.supp) m₁ ∣
        restrictSmooth (Nat.primesLE X \ D.supp) m₂ := by
      rw [← Nat.factorization_le_iff_dvd hrs_pos1.ne' hrs_pos2.ne']
      intro p
      rw [factorization_restrictSmooth (hSp D), factorization_restrictSmooth (hSp D)]
      split_ifs
      · exact (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hdvd p
      · exact Nat.zero_le _
    exact ht.trans (condHD_mono hb D
      (Nat.mul_pos (Nat.mul_pos hrs_pos1 hD.Be_pos) hA)
      (Nat.mul_pos (Nat.mul_pos hrs_pos2 hD.Be_pos) hA)
      (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hrs_dvd _) _))
  · intro D _ m _
    simp only [gTest]
    congr 1; congr 1; congr 1
    rw [restrictSmooth_eq_self (hSp D) (restrictSmooth_isSmooth (hSp D) m)]

lemma expF_gTest_le {X k' : ℕ} {b : UnitTuple → ℕ → Bool} (hb : IsValidTest X (k' + 1) b)
    (hL : 1 ≤ logX X) {η : ℝ} (hη : 0 < η) {A : ℕ} (hA : 1 ≤ A) :
    expF X k' (gTest X k' b η A) ≤
      ENNReal.ofReal ((16 : ℝ) ^ k' / η ^ 2) *
        ∑' T : ℕ, geoWeight (Nat.primesLE X) T *
          ENNReal.ofReal (prodAvg (fTestReal X (k' + 1) b (T * A))) := by
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun T => ?_
  by_cases hT0 : T = 0
  · subst hT0; simp [geoWeight, IsSmooth]
  · have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr hT0
    have hpt : prodAvg (fTestReal X k' (gTest X k' b η A) T) ≤
        (16 : ℝ) ^ k' / η ^ 2 * prodAvg (fTestReal X (k' + 1) b (T * A)) := by
      refine (prodAvg_mono fun ξ => ?_).trans (heavy_tuple_prob_le hL b hη (T * A))
      unfold fTestReal
      by_cases hf : fTest X k' (gTest X k' b η A) T ξ
      · rcases hf with ⟨D, hDm, hBe, hg, hξ⟩
        have hf' : fTest X k' (gTest X k' b η A) T ξ := ⟨D, hDm, hBe, hg, hξ⟩
        have hD := mem_validTuples_iff.mp hDm
        simp only [gTest, decide_eq_true_eq] at hg
        have hSp : ∀ p ∈ Nat.primesLE X \ D.supp, Nat.Prime p :=
          fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
        have hprod_dvd : restrictSmooth (Nat.primesLE X \ D.supp) T * D.Be ∣ T := by
          rw [← Nat.factorization_le_iff_dvd
            (Nat.mul_pos (restrictSmooth_pos hSp T) hD.Be_pos).ne' hT0]
          intro p
          rw [Nat.factorization_mul (restrictSmooth_pos hSp T).ne' hD.Be_pos.ne',
            add_apply, factorization_restrictSmooth hSp, factorization_Be hD]
          by_cases hpD : p ∈ D.supp
          · have hnot : p ∉ Nat.primesLE X \ D.supp := fun h => (Finset.mem_sdiff.mp h).2 hpD
            simp only [hnot, hpD, ↓reduceIte, zero_add]
            have := (Nat.factorization_le_iff_dvd hD.Be_pos.ne' hT0).mpr hBe p
            rwa [factorization_Be hD, ite_eq_left_iff.mpr (fun h => absurd hpD h)] at this
          · simp only [hpD, ↓reduceIte, add_zero]; split_ifs <;> omega
        have hcond := hg.trans (condHD_mono hb D
          (Nat.mul_pos (Nat.mul_pos (restrictSmooth_pos hSp T) hD.Be_pos) hA)
          (Nat.mul_pos hT1 hA) (Nat.mul_dvd_mul_right hprod_dvd A))
        have hh : heavyTuple X k' (k' + 1) b η (T * A) ξ := ⟨D, hDm, hξ, hcond⟩
        simp only [hf', hh, ↓reduceIte]; exact le_rfl
      · simp only [hf, ↓reduceIte]; split_ifs <;> norm_num
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hpt) _

/-- Tail of `geoWeight (Nat.primesLE X)` where some prime has valuation `> N` (with `2 X ≤ N + 1`). -/
lemma geoWeight_big_fac_le {X N : ℕ} (hX : 1 ≤ X) (hXN : 2 * X ≤ N + 1) :
    (∑' T : ℕ, if ∃ p ∈ Nat.primesLE X, N < T.factorization p then
      geoWeight (Nat.primesLE X) T else 0) ≤ ENNReal.ofReal ((X : ℝ)⁻¹) := by
  have hsingle : ∀ p ∈ Nat.primesLE X,
      (∑' T : ℕ, if N < T.factorization p then geoWeight (Nat.primesLE X) T else 0) ≤
        ENNReal.ofReal (((p : ℝ)⁻¹) ^ (N + 1)) := by
    intro p hp
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hins : insert p (Nat.primesLE X \ {p}) = Nat.primesLE X := by
      rw [Finset.sdiff_singleton_eq_erase]; exact Finset.insert_erase hp
    rw [← hins]
    have hS : ∀ q ∈ Nat.primesLE X \ {p}, Nat.Prime q :=
      fun _ hq => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hq).1).2
    have hrew : (∑' T : ℕ, if N < T.factorization p then
          geoWeight (insert p (Nat.primesLE X \ {p})) T else 0) =
        ∑' T : ℕ, geoWeight (insert p (Nat.primesLE X \ {p})) T *
          (if N < T.factorization p then 1 else 0) :=
      tsum_congr fun T => by split_ifs <;> simp
    rw [hrew, tsum_geoWeight_insert hpr (by simp) hS]
    have hle : ∀ r : ℕ,
        geoProb p r * (∑' m : ℕ, geoWeight (Nat.primesLE X \ {p}) m *
          (if N < (p ^ r * m).factorization p then 1 else 0)) ≤
        if N + 1 ≤ r then geoProb p r else 0 := by
      intro r
      by_cases hr : N + 1 ≤ r
      · simp only [hr, ↓reduceIte]
        calc _ ≤ geoProb p r * ∑' m : ℕ, geoWeight (Nat.primesLE X \ {p}) m :=
              mul_le_mul_right (tsum_le_tsum fun m => by split_ifs <;> simp) _
          _ = geoProb p r := by rw [tsum_geoWeight hS, mul_one]
      · simp only [hr, ↓reduceIte, nonpos_iff_eq_zero, mul_eq_zero]
        right; rw [tsum_eq_zero_iff]; intro m
        by_cases hm : IsSmooth (Nat.primesLE X \ {p}) m
        · have hmp : m.factorization p = 0 := factorization_eq_zero_of_not_mem hm (by simp)
          rw [Nat.factorization_mul (pow_pos hpr.pos r).ne' hm.1.ne', add_apply,
            hpr.factorization_pow, Finsupp.single_eq_same, hmp, add_zero]
          simp [show ¬ N < r by omega]
        · simp [geoWeight, hm]
    exact (tsum_le_tsum hle).trans (le_of_eq (tsum_geoProb_tail hpr.two_le (N + 1)))
  calc _ ≤ ∑' T : ℕ, ∑ p ∈ Nat.primesLE X,
          (if N < T.factorization p then geoWeight (Nat.primesLE X) T else 0) :=
        tsum_le_tsum fun T => by
          by_cases h : ∃ p ∈ Nat.primesLE X, N < T.factorization p
          · rcases h with ⟨p, hp, hlt⟩
            simp only [show ∃ q ∈ Nat.primesLE X, N < T.factorization q from ⟨p, hp, hlt⟩, ↓reduceIte]
            exact le_trans (le_of_eq (by simp [hlt]))
              (Finset.single_le_sum (fun _ _ => bot_le) hp)
          · simp [h]
    _ = ∑ p ∈ Nat.primesLE X, ∑' T : ℕ,
          (if N < T.factorization p then geoWeight (Nat.primesLE X) T else 0) :=
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ ≤ ∑ p ∈ Nat.primesLE X, ENNReal.ofReal (((p : ℝ)⁻¹) ^ (N + 1)) :=
        Finset.sum_le_sum hsingle
    _ ≤ ∑ _p ∈ Nat.primesLE X, ENNReal.ofReal (((X : ℝ) ^ 2)⁻¹) := by
        refine Finset.sum_le_sum fun p hp => ENNReal.ofReal_le_ofReal ?_
        have hpr := (Nat.mem_primesLE.mp hp).2
        have hXlt : X < 2 ^ X := Nat.lt_two_pow_self
        have hX2 : (X : ℝ) ^ 2 ≤ (p : ℝ) ^ (N + 1) := by
          calc (X : ℝ) ^ 2 ≤ ((2 ^ X : ℕ) : ℝ) ^ 2 := by
                exact_mod_cast Nat.pow_le_pow_left hXlt.le 2
            _ = (2 : ℝ) ^ (2 * X) := by rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]
            _ ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) hXN
            _ ≤ (p : ℝ) ^ (N + 1) := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hpr.two_le) _
        rw [inv_pow]
        exact (inv_le_inv₀ (pow_pos (by exact_mod_cast hpr.pos) _)
          (pow_pos (by exact_mod_cast hX) 2)).mpr hX2
    _ = ((Nat.primesLE X).card : ℝ≥0∞) * ENNReal.ofReal (((X : ℝ) ^ 2)⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (X : ℝ) * ENNReal.ofReal (((X : ℝ) ^ 2)⁻¹) := by
        refine mul_le_mul_left ?_ _
        rw [ENNReal.ofReal_natCast]
        have hsub : Nat.primesLE X ⊆ Finset.Icc 1 X := fun p hp =>
          Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos, (Nat.mem_primesLE.mp hp).1⟩
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    _ = ENNReal.ofReal ((X : ℝ)⁻¹) := by
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
        field_simp

/-- Expected `expF X k' (gTest ...)` averaged over Poisson additions `d`. -/
theorem tsum_expF_gTest_le {k' C s₀ X N : ℕ} {α θ β : ℝ} {b : UnitTuple → ℕ → Bool}
    (hGood : GoodX (k' + 1) C α θ s₀ X) (hb : IsValidTest X (k' + 1) b)
    (hN2 : 2 * X ≤ N + 1) (hXN : X + 1 ≤ N) (hβ0 : 0 < β)
    (hmean : expF X (k' + 1) b ≤ ENNReal.ofReal β) :
    let K := JBlocks X θ
    let δ : Fin K → ℝ := fun l => deltaVal9 (l.val + 1)
    (∑' d : BlockCfg X K N θ, blockPMF X K N θ δ d *
      expF X k' (gTest X k' b (etaConst (k' + 1)) (evalBlocks X K N θ d))) ≤
      ENNReal.ofReal ((16 : ℝ) ^ k' / (etaConst (k' + 1)) ^ 2 * (c8Const * sqrtR β + (X : ℝ)⁻¹)) := by
  intro K δ
  have hX1 : 1 ≤ X := by have := hGood.hX; omega
  have hθ0 := hGood.hθ0.le
  have hθ1 := hGood.θ_lt_one.le
  set η : ℝ := etaConst (k' + 1)
  have hη : 0 < η := etaConst_pos _
  set h : ℕ → ℝ := fun T => prodAvg (fTestReal X (k' + 1) b T)
  have h01 : ∀ T, 0 ≤ h T ∧ h T ≤ 1 := prodAvg_fTestReal_bounds X (k' + 1) b
  have hcore :
      (∑' d : BlockCfg X K N θ, blockPMF X K N θ δ d *
        ∑' T : ℕ, geoWeight (Nat.primesLE X) T * ENNReal.ofReal (h (T * evalBlocks X K N θ d))) ≤
      ENNReal.ofReal (c8Const * sqrtR β + (X : ℝ)⁻¹) := by
    have hsplit : ∀ (d : BlockCfg X K N θ) (T : ℕ),
        geoWeight (Nat.primesLE X) T * ENNReal.ofReal (h (T * evalBlocks X K N θ d)) ≤
        (if ∀ p ∈ Nat.primesLE X, T.factorization p ≤ N then
          geoWeight (Nat.primesLE X) T * ENNReal.ofReal (h (T * evalBlocks X K N θ d)) else 0) +
        (if ∃ p ∈ Nat.primesLE X, N < T.factorization p then
          geoWeight (Nat.primesLE X) T else 0) := by
      intro d T
      by_cases hall : ∀ p ∈ Nat.primesLE X, T.factorization p ≤ N
      · rw [ite_eq_left_iff.mpr fun h => absurd hall h]; exact le_self_add
      · have hex : ∃ p ∈ Nat.primesLE X, N < T.factorization p := by
          push Not at hall; exact hall
        simp only [hall, hex, ↓reduceIte, zero_add]
        calc _ ≤ geoWeight (Nat.primesLE X) T * 1 :=
              mul_le_mul_right (ENNReal.ofReal_le_one.mpr (h01 _).2) _
          _ = _ := mul_one _
    have hsmall :
        (∑' d : BlockCfg X K N θ, blockPMF X K N θ δ d *
          ∑' T : ℕ, if ∀ p ∈ Nat.primesLE X, T.factorization p ≤ N then
            geoWeight (Nat.primesLE X) T * ENNReal.ofReal (h (T * evalBlocks X K N θ d)) else 0) ≤
        ENNReal.ofReal (c8Const * sqrtR β) := by
      have hterm : ∀ d : BlockCfg X K N θ,
          (∑' T : ℕ, if ∀ p ∈ Nat.primesLE X, T.factorization p ≤ N then
            geoWeight (Nat.primesLE X) T * ENNReal.ofReal (h (T * evalBlocks X K N θ d)) else 0) ≤
          ∑' u₀ : ℕ, ∑' kcfg : BlockCfg X K N θ,
            geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) kcfg *
              ENNReal.ofReal (h (u₀ * evalBlocks X K N θ (fun l e => kcfg l e + d l e))) := by
        intro d
        have hlift : ∀ T : ℕ,
            (if ∀ p ∈ Nat.primesLE X, T.factorization p ≤ N then
              geoWeight (Nat.primesLE X) T * ENNReal.ofReal (h (T * evalBlocks X K N θ d)) else 0) ≤
            ∑' kcfg : BlockCfg X K N θ,
              if IsSmooth (Nat.primesLE X) T ∧ matchesUseK (fun _ : Fin K => true) T kcfg then
                geoWeight (restPrimes X K θ) (restrictSmooth (restPrimes X K θ) T) *
                  blockPMF X K N θ (fun _ => 1) kcfg *
                  ENNReal.ofReal (h (restrictSmooth (restPrimes X K θ) T *
                    evalBlocks X K N θ (fun l e => kcfg l e + d l e)))
              else 0 := by
          intro T
          by_cases hle : ∀ p ∈ Nat.primesLE X, T.factorization p ≤ N
          · rw [ite_eq_left_iff.mpr fun h => absurd hle h]
            by_cases hsm : IsSmooth (Nat.primesLE X) T
            · simp only [hsm, true_and]
              have hup := usePrimes_all_true (X := X) (K := K) (τ := θ) hX1 hθ0 hθ1
              have hgj := geoWeight_usePrimes_le_jump (K := K) (N := N) hX1 hθ0
                (fun _ => true) hle hθ1
              rw [hup] at hgj; simp only [hsm, ↓reduceIte] at hgj
              refine (mul_le_mul_left hgj _).trans (le_of_eq ?_)
              rw [mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
              refine tsum_congr fun kcfg => ?_
              by_cases hmk : matchesUseK (fun _ : Fin K => true) T kcfg
              · simp only [hmk, ↓reduceIte]
                have hTeq := isSmooth_usePrimes_eq_mul hX1 hθ0 (fun _ => true) (hup.symm ▸ hsm) hmk
                change T = restrictSmooth (restPrimes X K θ) T * evalBlocks X K N θ kcfg at hTeq
                have heval : evalBlocks X K N θ (fun l e => kcfg l e + d l e) =
                    evalBlocks X K N θ kcfg * evalBlocks X K N θ d := by
                  unfold evalBlocks
                  rw [← Finset.prod_mul_distrib]
                  exact Finset.prod_congr rfl fun l _ =>
                    evalJump_add (blockPrimes X θ (l.val + 1)) N (kcfg l) (d l)
                rw [heval, ← Nat.mul_assoc, ← hTeq, ← mul_assoc]
              · simp [hmk]
            · simp [geoWeight, hsm]
          · simp [hle]
        refine (tsum_le_tsum hlift).trans ?_
        rw [tsum_comm]
        calc _ ≤ ∑' kcfg : BlockCfg X K N θ, ∑' u₀ : ℕ,
              geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) kcfg *
                ENNReal.ofReal (h (u₀ * evalBlocks X K N θ (fun l e => kcfg l e + d l e))) := by
              refine tsum_le_tsum fun kcfg => ?_
              have hsp := tsum_eval_split (fun T => restrictSmooth (restPrimes X K θ) T)
                (fun T => if IsSmooth (Nat.primesLE X) T ∧ matchesUseK (fun _ : Fin K => true) T kcfg then
                  geoWeight (restPrimes X K θ) (restrictSmooth (restPrimes X K θ) T) *
                    blockPMF X K N θ (fun _ => 1) kcfg *
                    ENNReal.ofReal (h (restrictSmooth (restPrimes X K θ) T *
                      evalBlocks X K N θ (fun l e => kcfg l e + d l e))) else 0)
                (fun _ => 1)
              simp_rw [mul_one] at hsp
              rw [hsp]
              refine tsum_le_tsum fun u₀ => ?_
              set T₀ := u₀ * evalBlocks X K N θ kcfg
              have hle1 : ∀ T : ℕ,
                  (if restrictSmooth (restPrimes X K θ) T = u₀ then
                    if IsSmooth (Nat.primesLE X) T ∧ matchesUseK (fun _ : Fin K => true) T kcfg then
                      geoWeight (restPrimes X K θ) (restrictSmooth (restPrimes X K θ) T) *
                        blockPMF X K N θ (fun _ => 1) kcfg *
                        ENNReal.ofReal (h (restrictSmooth (restPrimes X K θ) T *
                          evalBlocks X K N θ (fun l e => kcfg l e + d l e)))
                    else 0
                  else 0) ≤
                  if T = T₀ then
                    geoWeight (restPrimes X K θ) u₀ * blockPMF X K N θ (fun _ => 1) kcfg *
                      ENNReal.ofReal (h (u₀ * evalBlocks X K N θ (fun l e => kcfg l e + d l e)))
                  else 0 := by
                intro T
                split_ifs with h1 h2 h3
                · rw [h1]
                · exfalso
                  have hup := usePrimes_all_true (X := X) (K := K) (τ := θ) hX1 hθ0 hθ1
                  have hTeq := isSmooth_usePrimes_eq_mul hX1 hθ0 (fun _ => true) (hup.symm ▸ h2.1) h2.2
                  change T = restrictSmooth (restPrimes X K θ) T * evalBlocks X K N θ kcfg at hTeq
                  rw [h1] at hTeq
                  exact h3 hTeq
                · exact zero_le
                · exact zero_le
                · exact zero_le
                · exact zero_le
              exact (tsum_le_tsum hle1).trans (le_of_eq (tsum_ite_eq T₀ _))
          _ = _ := tsum_comm
      calc _ ≤ ∑' d : BlockCfg X K N θ, ∑' u₀ : ℕ, ∑' kcfg : BlockCfg X K N θ,
            geoWeight (restPrimes X K θ) u₀ *
              (blockPMF X K N θ (fun _ => 1) kcfg * blockPMF X K N θ δ d) *
              ENNReal.ofReal (h (u₀ * evalBlocks X K N θ (fun l e => kcfg l e + d l e))) := by
            refine tsum_le_tsum fun d => (mul_le_mul_right (hterm d) _).trans (le_of_eq ?_)
            simp_rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun _ => tsum_congr fun _ => by ring
        _ = ∑' u₀ : ℕ, ∑' kcfg : BlockCfg X K N θ, ∑' d : BlockCfg X K N θ,
            geoWeight (restPrimes X K θ) u₀ *
              (blockPMF X K N θ (fun _ => 1) kcfg * blockPMF X K N θ δ d) *
              ENNReal.ofReal (h (u₀ * evalBlocks X K N θ (fun l e => kcfg l e + d l e))) := by
            rw [tsum_comm]
            exact tsum_congr fun _ => tsum_comm
        _ = ∑' u₀ : ℕ, ∑' c : BlockCfg X K N θ,
            geoWeight (restPrimes X K θ) u₀ *
              blockPMF X K N θ (fun l => 1 + deltaVal9 (l.val + 1)) c *
              ENNReal.ofReal (h (u₀ * evalBlocks X K N θ c)) := by
            refine tsum_congr fun u₀ => ?_
            exact blockPMF_conv X K N θ (δ₁ := fun _ => 1) (δ₂ := δ) (fun _ => by norm_num) (fun l => (deltaVal9_pos _).le)
              (fun c => geoWeight (restPrimes X K θ) u₀ * ENNReal.ofReal (h (u₀ * evalBlocks X K N θ c)))
              |> fun heq => by
                calc _ = ∑' kcfg, ∑' d, blockPMF X K N θ (fun _ => 1) kcfg * blockPMF X K N θ δ d *
                      (geoWeight (restPrimes X K θ) u₀ * ENNReal.ofReal (h (u₀ * evalBlocks X K N θ (fun l e => kcfg l e + d l e)))) :=
                    tsum_congr fun _ => tsum_congr fun _ => by ring
                  _ = _ := heq.trans (tsum_congr fun _ => by ring)
        _ ≤ ENNReal.ofReal (c8Const * sqrtR β) :=
            eq8_cauchy_schwarz hGood hXN hβ0 h h01 hmean
    have hbig :
        (∑' d : BlockCfg X K N θ, blockPMF X K N θ δ d *
          ∑' T : ℕ, if ∃ p ∈ Nat.primesLE X, N < T.factorization p then
            geoWeight (Nat.primesLE X) T else 0) ≤ ENNReal.ofReal ((X : ℝ)⁻¹) := by
      rw [ENNReal.tsum_mul_right, tsum_blockPMF_eq_one X K N θ (fun l => (deltaVal9_pos _).le), one_mul]
      exact geoWeight_big_fac_le hX1 hN2
    calc _ ≤ ∑' d : BlockCfg X K N θ,
          ((blockPMF X K N θ δ d *
            ∑' T : ℕ, if ∀ p ∈ Nat.primesLE X, T.factorization p ≤ N then
              geoWeight (Nat.primesLE X) T * ENNReal.ofReal (h (T * evalBlocks X K N θ d)) else 0) +
          (blockPMF X K N θ δ d *
            ∑' T : ℕ, if ∃ p ∈ Nat.primesLE X, N < T.factorization p then
              geoWeight (Nat.primesLE X) T else 0)) := by
          refine tsum_le_tsum fun d => ?_
          rw [← mul_add, ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
          exact mul_le_mul_right (tsum_le_tsum (hsplit d)) _
      _ = _ := Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
      _ ≤ ENNReal.ofReal (c8Const * sqrtR β) + ENNReal.ofReal ((X : ℝ)⁻¹) :=
          add_le_add hsmall hbig
      _ = ENNReal.ofReal (c8Const * sqrtR β + (X : ℝ)⁻¹) :=
          (ENNReal.ofReal_add (mul_nonneg c8Const_pos.le (sqrtR_pos β).le) (by positivity)).symm
  calc _ ≤ ∑' d : BlockCfg X K N θ,
        ENNReal.ofReal ((16 : ℝ) ^ k' / η ^ 2) *
          (blockPMF X K N θ δ d *
            ∑' T : ℕ, geoWeight (Nat.primesLE X) T * ENNReal.ofReal (h (T * evalBlocks X K N θ d))) := by
        refine tsum_le_tsum fun d => ?_
        rw [mul_left_comm]
        exact mul_le_mul_right
          (expF_gTest_le hb (by linarith only [hGood.hL_ge]) hη (evalBlocks_pos d)) _
    _ = ENNReal.ofReal ((16 : ℝ) ^ k' / η ^ 2) * _ := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal ((16 : ℝ) ^ k' / η ^ 2) * ENNReal.ofReal (c8Const * sqrtR β + (X : ℝ)⁻¹) :=
        mul_le_mul_right hcore _
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- Surviving `gTest` implies lightness of any tuple `e'` matching `n + c` with base `m'` at `m' * e'.Be * A`. -/
lemma isLight_of_not_hitsCond2_gTest {X k' C c A n m' : ℕ} {b : UnitTuple → ℕ → Bool} {e' : UnitTuple}
    (hn1 : 1 ≤ n) (hnX : n ≤ X) (_hA : 1 ≤ A) (hnc : 1 ≤ n + c)
    (he' : IsValidTuple X (k' + 1) e')
    (hm'sm : IsSmooth (Nat.primesLE X) m') (hm'cop : Nat.Coprime m' e'.ue)
    (hm'dvd : m' ∣ n + c) (hm'le : m' * e'.ue ≤ C * n)
    (hcong' : ∀ p ∈ e'.supp, (n + c) % p ^ (e'.rOf p + e'.dOf p) = p ^ e'.rOf p * e'.cOf p)
    (hnsurv : ¬ hitsCond2 X k' C c (gTest X k' b (etaConst (k' + 1)) A) n) :
    IsLight X (k' + 1) b e' (m' * e'.Be * A) := by
  intro D hD
  by_contra hge; push Not at hge
  have hDsub : D ⊆ e'.supp := (Finset.mem_ssubsets.mp hD).1
  have hDk : D.card ≤ k' := by
    have := Finset.card_lt_card (Finset.mem_ssubsets.mp hD)
    have := he'.supp_card_le; omega
  set eD := e'.restrict D
  have heD : IsValidTuple X k' eD := he'.restrict_valid hDsub hDk
  have hsuppD : eD.supp = D := restrict_supp_eq he' hDsub
  set rem := ∏ p ∈ e'.supp \ D, p ^ e'.rOf p
  set mD := m' * rem
  have hrem_pos : 1 ≤ rem :=
    Finset.prod_pos fun p hp => pow_pos (Nat.mem_primesLE.mp (he'.supp_subset (Finset.mem_sdiff.mp hp).1)).2.pos _
  have hBe_split : e'.Be = eD.Be * rem := by
    unfold UnitTuple.Be
    rw [← Finset.prod_sdiff hDsub, hsuppD, mul_comm]
    congr 1; exact Finset.prod_congr rfl fun p hp => by rw [(he'.restrict_fields D hp (hDsub hp)).1]
  have hmD_Be : mD * eD.Be = m' * e'.Be := by dsimp [mD]; rw [hBe_split]; ring
  have hDe_le : eD.De ≤ e'.De := by
    unfold UnitTuple.De
    rw [← Finset.prod_sdiff hDsub, hsuppD]
    have hpos : 1 ≤ ∏ p ∈ e'.supp \ D, p ^ e'.dOf p :=
      Finset.prod_pos fun p hp => pow_pos (Nat.mem_primesLE.mp (he'.supp_subset (Finset.mem_sdiff.mp hp).1)).2.pos _
    calc ∏ p ∈ D, p ^ eD.dOf p = ∏ p ∈ D, p ^ e'.dOf p :=
          Finset.prod_congr rfl fun p hp => by rw [(he'.restrict_fields D hp (hDsub hp)).2.1]
      _ ≤ (∏ p ∈ e'.supp \ D, p ^ e'.dOf p) * ∏ p ∈ D, p ^ e'.dOf p :=
          Nat.le_mul_of_pos_left _ hpos
  have hmD_le : mD * eD.ue ≤ C * n := by
    unfold UnitTuple.ue
    rw [← mul_assoc, hmD_Be]
    rw [UnitTuple.ue, ← mul_assoc] at hm'le
    exact (Nat.mul_le_mul_left _ hDe_le).trans hm'le
  have hrem_sm : IsSmooth (Nat.primesLE X) rem :=
    Finset.prod_induction _ (IsSmooth (Nat.primesLE X))
      (fun _ _ ha hb => by simpa [Finset.union_self] using isSmooth_mul ha hb) (isSmooth_one _)
      fun p hp => isSmooth_mono (Finset.singleton_subset_iff.mpr (he'.supp_subset (Finset.mem_sdiff.mp hp).1))
        (isSmooth_pow_prime (Nat.mem_primesLE.mp (he'.supp_subset (Finset.mem_sdiff.mp hp).1)).2 _)
  have hmD_sm : IsSmooth (Nat.primesLE X) mD := by
    simpa [Finset.union_self] using isSmooth_mul hm'sm hrem_sm
  have hmD_cop : Nat.Coprime mD eD.ue := by
    refine Nat.Coprime.mul_left ?_ ?_
    · refine Nat.coprime_of_dvd fun p hp hpm hpu => ?_
      have : p ∣ e'.ue := by
        have h1 : eD.Be ∣ e'.Be := by rw [hBe_split]; exact dvd_mul_right _ _
        have h2 : eD.De ∣ e'.De := by
          unfold UnitTuple.De; rw [← Finset.prod_sdiff hDsub, hsuppD]
          exact dvd_mul_of_dvd_right (dvd_of_eq (Finset.prod_congr rfl fun q hq => by
            rw [(he'.restrict_fields D hq (hDsub hq)).2.1])) _
        exact hpu.trans (Nat.mul_dvd_mul h1 h2)
      exact hp.not_dvd_one (hm'cop.gcd_eq_one ▸ Nat.dvd_gcd hpm this)
    · refine Nat.coprime_of_dvd fun p hp hpr hpu => ?_
      have hfac_rem : (rem).factorization p ≠ 0 :=
        Nat.one_le_iff_ne_zero.mp ((hp.dvd_iff_one_le_factorization (by omega)).mp hpr)
      rw [factorization_prod_primes _ (fun q hq => (Nat.mem_primesLE.mp (he'.supp_subset (Finset.mem_sdiff.mp hq).1)).2)] at hfac_rem
      have hp_sdiff : p ∈ e'.supp \ D := by by_contra hn; simp [hn] at hfac_rem
      have hnotD : p ∉ eD.supp := by rw [hsuppD]; exact (Finset.mem_sdiff.mp hp_sdiff).2
      have hcop := prime_coprime_ue heD hp hnotD
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpu)
  have hBe_dvd_nc : e'.Be ∣ n + c := by
    rw [← Nat.factorization_le_iff_dvd he'.Be_pos.ne' (by omega)]
    intro p; rw [factorization_Be he']
    by_cases hp : p ∈ e'.supp
    · simp only [hp, ↓reduceIte]
      have hsp := he'.spec_of_mem hp
      have hcp := (cong_prime_pow_iff (Nat.mem_primesLE.mp hsp.1).2 hsp.2.1 hsp.2.2.1).mp (hcong' p hp)
      rw [hcp.2.1]
    · simp [hp]
  have hmD_dvd : mD ∣ n + c := by
    have hrem_dvd : rem ∣ n + c := (by rw [hBe_split]; exact dvd_mul_left _ _ : rem ∣ e'.Be).trans hBe_dvd_nc
    have hcop_mr : Nat.Coprime m' rem :=
      hm'cop.coprime_dvd_right ((by rw [hBe_split]; exact dvd_mul_left _ _ : rem ∣ e'.Be).trans (dvd_mul_right _ _))
    exact hcop_mr.mul_dvd_of_dvd_of_dvd hm'dvd hrem_dvd
  have hSp : ∀ p ∈ Nat.primesLE X \ eD.supp, Nat.Prime p :=
    fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hrs_eq : restrictSmooth (Nat.primesLE X \ eD.supp) mD = mD := by
    refine restrictSmooth_eq_self hSp ⟨hmD_sm.1, fun p hp => ?_⟩
    refine Finset.mem_sdiff.mpr ⟨hmD_sm.2 p hp, fun hpD => ?_⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpm := Nat.dvd_of_mem_primeFactors hp
    have hpu : p ∣ eD.ue := by
      have hd1 := (heD.spec_of_mem hpD).2.1
      have h1 : p ∣ p ^ (eD.rOf p) * p ^ (eD.dOf p) := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
      unfold UnitTuple.ue UnitTuple.Be UnitTuple.De
      exact h1.trans (Nat.mul_dvd_mul (Finset.dvd_prod_of_mem _ hpD) (Finset.dvd_prod_of_mem _ hpD))
    exact hpr.not_dvd_one (hmD_cop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpu)
  have hg_true : gTest X k' b (etaConst (k' + 1)) A eD mD = true := by
    simp only [gTest, decide_eq_true_eq, hrs_eq, hmD_Be]; exact hge
  exact hnsurv ⟨hn1, hnX, eD, mem_validTuples_iff.mpr heD, mD, hmD_sm, hmD_cop, hmD_dvd, hmD_le,
    hg_true, fun p hpD => by
      rw [hsuppD] at hpD
      have hrf := he'.restrict_fields D hpD (hDsub hpD)
      rw [hrf.1, hrf.2.1, hrf.2.2]
      exact hcong' p (hDsub hpD)⟩

end Erdos25SdnbeUnitBridge
