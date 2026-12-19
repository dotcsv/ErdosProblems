/-
Copyright 2026 Formalization of Erdős Problem 25 Submission 9sdnbe (Section 3: Comparison).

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
public import Erdos25Sdnbe.Regularity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Deterministic Comparison Bounds `(6a)`, `(6b)`, and `(7)`

Defines the deterministic witness selection `(chooseTuple, maxMatch, markerJ)`, the fixed
comparison data `sigmaOf` and `zetaOf`, regular windows `(5)`, and the three pointwise
arithmetic-to-product comparison estimates `(6a)` (`j < J`), `(6b)` (regular window `1 ≤ i ≤ J`),
and `(7)` (terminal bound, using Gap 1 direct counting for `t < 2 * 4^B0Const`).
-/

@[expose] public section

open scoped BigOperators ENNReal Classical
open Finset Erdos25Arith Erdos25Smooth Erdos25Geo Erdos25SdnbeSieve Erdos25SdnbeDensity
  Erdos25SdnbeUnits Erdos25SdnbeModel Erdos25SdnbeRegularity

namespace Erdos25SdnbeCompare

private lemma prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ}
    {p : ℕ} (hp : Nat.Prime p) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at h; exact absurd h hp.ne_one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · rcases ih h2 with ⟨b, hb, hbp⟩
      exact ⟨b, Finset.mem_insert_of_mem hb, hbp⟩

/-! ### 1. Deterministic `sigma`, `zeta`, witness selection, and windows -/

/-- Prime subtype `p ≤ wScale X` and finite low-unit product `∏_{p ≤ w} (ℤ / p^{precMax X p} ℤ)ˣ`. -/
abbrev LowPrimeX (X : ℕ) := {p : ℕ // p ∈ lowPrimes X}
abbrev LowUnit (X : ℕ) := ∀ p : LowPrimeX X, {u : ℕ // u ∈ unitSet p.val (precMax X p.val)}

/-- Forget precision and unit digits on `p ≤ wScale X` while retaining `supp`, `rOf`,
and full `(r, d, c)` data on `p > wScale X`. -/
noncomputable def sigmaOf (X : ℕ) (e : UnitTuple) : UnitTuple :=
  ⟨e.entries.image fun q => if q.1 ≤ wScale X then (q.1, q.2.1, 0, 0) else q⟩

/-- Finite set of all `σ` arising from valid tuples of size `≤ k`. -/
noncomputable def sigmaSet (X k : ℕ) : Finset UnitTuple :=
  (validTuples X k).image (sigmaOf X)

/-- Extract the low-unit vector from `nc ≥ 1`. -/
noncomputable def zetaOf (X nc : ℕ) (hnc : 1 ≤ nc) : LowUnit X :=
  fun p => ⟨unitPartOf nc p.val (precMax X p.val),
    unitPartOf_mem (by omega) (Nat.mem_primesLE.mp p.property).2 (precMax_pos X p.val)⟩

/-- Primes through `X` with block `I_i` erased. -/
noncomputable def erasePrimes (X : ℕ) (θ : ℝ) (i : ℕ) : Finset ℕ :=
  Nat.primesLE X \ blockPrimes X θ i

lemma sigmaOf_fields {X k : ℕ} {e : UnitTuple} (he : IsValidTuple X k e) :
    (sigmaOf X e).supp = e.supp ∧
    (∀ p, (sigmaOf X e).rOf p = e.rOf p) ∧
    (∀ p, wScale X < p → (sigmaOf X e).dOf p = e.dOf p ∧ (sigmaOf X e).cOf p = e.cOf p) ∧
    (sigmaOf X e).Be = e.Be ∧
    (sigmaOf X e).Dplus X = e.Dplus X := by
  let f : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ :=
    fun q => if q.1 ≤ wScale X then (q.1, q.2.1, 0, 0) else q
  have hf1 : ∀ q, (f q).1 = q.1 := fun q => by dsimp [f]; split_ifs <;> rfl
  have hf2 : ∀ q, (f q).2.1 = q.2.1 := fun q => by dsimp [f]; split_ifs <;> rfl
  have hinj_f : Set.InjOn f (e.entries : Set _) := fun q₁ h₁ q₂ h₂ heq =>
    he.2.1 h₁ h₂ (by rw [← hf1 q₁, ← hf1 q₂, heq])
  have hsupp : (sigmaOf X e).supp = e.supp := by
    ext p; simp only [UnitTuple.supp, sigmaOf, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, by split_ifs <;> rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨f q, ⟨q, hq, rfl⟩, hf1 q⟩
  have hflt : ∀ p, (sigmaOf X e).entries.filter (fun q => q.1 = p) =
      (e.entries.filter (fun q => q.1 = p)).image f := by
    intro p; ext x; simp only [sigmaOf, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hxp⟩; exact ⟨q, ⟨hq, (hf1 q).symm.trans hxp⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hqp⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, (hf1 q).trans hqp⟩
  have hr : ∀ p, (sigmaOf X e).rOf p = e.rOf p := by
    intro p; unfold UnitTuple.rOf
    rw [hflt p, Finset.sum_image (hinj_f.mono (by exact_mod_cast Finset.filter_subset _ _))]
    exact Finset.sum_congr rfl fun q _ => hf2 q
  have hdc : ∀ p, wScale X < p → (sigmaOf X e).dOf p = e.dOf p ∧ (sigmaOf X e).cOf p = e.cOf p := by
    intro p hp; unfold UnitTuple.dOf UnitTuple.cOf
    rw [hflt p]
    constructor
    · rw [Finset.sum_image (hinj_f.mono (by exact_mod_cast Finset.filter_subset _ _))]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqp := (Finset.mem_filter.mp hq).2; dsimp [f]; simp only [show ¬ q.1 ≤ wScale X by omega, ↓reduceIte]
    · rw [Finset.sum_image (hinj_f.mono (by exact_mod_cast Finset.filter_subset _ _))]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqp := (Finset.mem_filter.mp hq).2; dsimp [f]; rw [if_neg (by omega)]
  have hBe : (sigmaOf X e).Be = e.Be := by
    unfold UnitTuple.Be; rw [hsupp]; exact Finset.prod_congr rfl fun p _ => by rw [hr p]
  have hDp : (sigmaOf X e).Dplus X = e.Dplus X := by
    unfold UnitTuple.Dplus; rw [hsupp]
    exact Finset.prod_congr rfl fun p hp => by rw [(hdc p (Finset.mem_filter.mp hp).2).1]
  exact ⟨hsupp, hr, hdc, hBe, hDp⟩

/-- Validity of a candidate multiplier `m` for tuple `e` at integer `n`. -/
def isWitnessM (X C c n : ℕ) (b : UnitTuple → ℕ → Bool) (e : UnitTuple) (m : ℕ) : Prop :=
  IsSmooth (Nat.primesLE X) m ∧
  Nat.Coprime m e.ue ∧
  m ∣ n + c ∧
  m * e.ue ≤ C * n ∧
  b e m = true

/-- Finset of all witnessing `m` for `(e, n)`. -/
noncomputable def witnessMSet (X C c n : ℕ) (b : UnitTuple → ℕ → Bool) (e : UnitTuple) : Finset ℕ :=
  (Finset.Icc 1 (C * X)).filter (isWitnessM X C c n b e)

/-- Chosen tuple `e(n)` for a hit `n` (defaults to `UnitTuple.empty` off hits). -/
noncomputable def chooseTuple (X k C c : ℕ) (b : UnitTuple → ℕ → Bool) (n : ℕ) : UnitTuple :=
  if h : hitsCond2 X k C c b n then Classical.choose h.2.2 else UnitTuple.empty

/-- Chosen maximal witnessing multiple `m(n)` for a hit `n` (defaults to `1` off hits). -/
noncomputable def maxMatch (X k C c : ℕ) (b : UnitTuple → ℕ → Bool) (n : ℕ) : ℕ :=
  if h : (witnessMSet X C c n b (chooseTuple X k C c b n)).Nonempty then
    (witnessMSet X C c n b (chooseTuple X k C c b n)).max' h
  else 1

lemma prime_coprime_ue {X k p : ℕ} {e : UnitTuple} (he : IsValidTuple X k e)
    (hp : Nat.Prime p) (hpE : p ∉ e.supp) : Nat.Coprime p e.ue := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hdvd
  unfold UnitTuple.ue UnitTuple.Be UnitTuple.De at hdvd
  rcases hp.dvd_mul.mp hdvd with h1 | h1
  · rcases prime_dvd_finset_prod hp h1 with ⟨q, hq, hqp⟩
    have hqr := (Nat.mem_primesLE.mp (he.supp_subset hq)).2
    exact hpE ((Nat.prime_dvd_prime_iff_eq hp hqr).mp (hp.dvd_of_dvd_pow hqp) ▸ hq)
  · rcases prime_dvd_finset_prod hp h1 with ⟨q, hq, hqp⟩
    have hqr := (Nat.mem_primesLE.mp (he.supp_subset hq)).2
    exact hpE ((Nat.prime_dvd_prime_iff_eq hp hqr).mp (hp.dvd_of_dvd_pow hqp) ▸ hq)

lemma chooseTuple_maxMatch_spec {X k C c n : ℕ} {b : UnitTuple → ℕ → Bool}
    (hb : IsValidTest X k b) (hn : hitsCond2 X k C c b n) :
    let e := chooseTuple X k C c b n
    let m := maxMatch X k C c b n
    IsValidTuple X k e ∧
    (∀ p ∈ e.supp, (n + c) % p ^ (e.rOf p + e.dOf p) = p ^ e.rOf p * e.cOf p) ∧
    isWitnessM X C c n b e m ∧
    (∀ p ∈ Nat.primesLE X, p ∉ e.supp → p * (m * e.ue) ≤ C * n → ¬ p * m ∣ n + c) := by
  intro e m
  have he_def : e = Classical.choose hn.2.2 := dif_pos hn
  have hspec := Classical.choose_spec hn.2.2
  rw [← he_def] at hspec
  rcases hspec with ⟨he_mem, m₀, hm0_sm, hm0_cop, hm0_dvd, hm0_le, hm0_b, hcong⟩
  have he : IsValidTuple X k e := mem_validTuples_iff.mp he_mem
  have hm0_in : m₀ ∈ witnessMSet X C c n b e := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm0_sm.1, ?_⟩, hm0_sm, hm0_cop, hm0_dvd, hm0_le, hm0_b⟩
    exact (Nat.le_mul_of_pos_right m₀ he.ue_pos).trans (hm0_le.trans (Nat.mul_le_mul_left C hn.2.1))
  have hne : (witnessMSet X C c n b e).Nonempty := ⟨m₀, hm0_in⟩
  have hm_def : m = (witnessMSet X C c n b e).max' hne := dif_pos hne
  have hm_in : m ∈ witnessMSet X C c n b e := hm_def ▸ Finset.max'_mem _ hne
  have hm_w : isWitnessM X C c n b e m := (Finset.mem_filter.mp hm_in).2
  refine ⟨he, hcong, hm_w, fun p hpX hpE hple hpdvd => ?_⟩
  have hpr := (Nat.mem_primesLE.mp hpX).2
  have hpm_sm : IsSmooth (Nat.primesLE X) (p * m) := by
    have hp1 : IsSmooth (Nat.primesLE X) p :=
      isSmooth_mono (Finset.singleton_subset_iff.mpr hpX) (by simpa using isSmooth_pow_prime hpr 1)
    simpa [Finset.union_self] using isSmooth_mul hp1 hm_w.1
  have hpm_cop : Nat.Coprime (p * m) e.ue :=
    (prime_coprime_ue he hpr hpE).mul_left hm_w.2.1
  have hpm_le : p * m * e.ue ≤ C * n := by rwa [mul_assoc]
  have hpm_b : b e (p * m) = true :=
    hb.1 e he m (p * m) hm_w.1.1 hpm_sm.1 (dvd_mul_left m p) hm_w.2.2.2.2
  have hpm_in : p * m ∈ witnessMSet X C c n b e := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpm_sm.1, ?_⟩, hpm_sm, hpm_cop, hpdvd, hpm_le, hpm_b⟩
    exact (Nat.le_mul_of_pos_right _ he.ue_pos).trans (hpm_le.trans (Nat.mul_le_mul_left C hn.2.1))
  have hle_max : p * m ≤ m := by
    have := Finset.le_max' _ (p * m) hpm_in
    rwa [← hm_def] at this
  have h2 := hpr.two_le
  have hm1 := hm_w.1.1
  nlinarith

/-- Index `j = max {1 ≤ i ≤ J : t ≤ y_{i-1}}` (0 if empty), where `t = n / (m * u_e)`. -/
noncomputable def markerJ (X k C c : ℕ) (θ : ℝ) (b : UnitTuple → ℕ → Bool) (n : ℕ) : ℕ :=
  let e := chooseTuple X k C c b n
  let m := maxMatch X k C c b n
  ((Finset.Icc 1 (JBlocks X θ)).filter fun i =>
    (n : ℝ) ≤ ((m * e.ue : ℕ) : ℝ) * yScale X θ (i - 1)).sup id

lemma markerJ_spec (X k C c : ℕ) (θ : ℝ) (b : UnitTuple → ℕ → Bool) (n : ℕ) :
    let e := chooseTuple X k C c b n
    let m := maxMatch X k C c b n
    let j := markerJ X k C c θ b n
    j ≤ JBlocks X θ ∧
    (1 ≤ j → (n : ℝ) ≤ ((m * e.ue : ℕ) : ℝ) * yScale X θ (j - 1)) ∧
    (j < JBlocks X θ → ((m * e.ue : ℕ) : ℝ) * yScale X θ j < (n : ℝ)) := by
  intro e m j
  set S := (Finset.Icc 1 (JBlocks X θ)).filter fun i =>
    (n : ℝ) ≤ ((m * e.ue : ℕ) : ℝ) * yScale X θ (i - 1)
  have hj_le : j ≤ JBlocks X θ := Finset.sup_le fun i hi => (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
  have hj_ge1 : 1 ≤ j → (n : ℝ) ≤ ((m * e.ue : ℕ) : ℝ) * yScale X θ (j - 1) := by
    intro hj1
    by_cases hS : S.Nonempty
    · have hj_mem : j ∈ S := by
        obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup S hS id
        change j = i₀ at hmax; exact hmax.symm ▸ hi₀
      exact (Finset.mem_filter.mp hj_mem).2
    · dsimp only [j, markerJ] at hj1; change 1 ≤ S.sup id at hj1
      rw [Finset.not_nonempty_iff_eq_empty.mp hS] at hj1; simp at hj1
  have hj_lt : j < JBlocks X θ → ((m * e.ue : ℕ) : ℝ) * yScale X θ j < (n : ℝ) := by
    intro hlt
    by_contra hle; push Not at hle
    have hmem : j + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simpa using hle⟩
    have : j + 1 ≤ j := Finset.le_sup (f := id) hmem
    omega
  exact ⟨hj_le, hj_ge1, hj_lt⟩

/-- Window components `c_i`, `L_i`, `Z_i` and regularity predicate `(5)`. -/
noncomputable def cWin (X : ℕ) (θ : ℝ) (i m : ℕ) : ℕ :=
  restrictSmooth (Nat.primesLE X \ Nat.primesLE ⌊yScale X θ (i - 1)⌋₊) m

noncomputable def LWin (X : ℕ) (θ : ℝ) (i : ℕ) (e : UnitTuple) (nc : ℕ) : ℕ :=
  restrictSmooth (Nat.primesLE ⌊yScale X θ i⌋₊ \ e.supp) nc

noncomputable def ZWin (X : ℕ) (θ : ℝ) (i : ℕ) (e : UnitTuple) (m nc : ℕ) : ℕ :=
  cWin X θ i m * LWin X θ i e nc

def isRegWin (X : ℕ) (θ : ℝ) (i : ℕ) (e : UnitTuple) (m nc n : ℕ) : Prop :=
  (yScale X θ i) ^ B1Const * ((cWin X θ i m * e.ue : ℕ) : ℝ) ≤ (n : ℝ) ∧
  (n : ℝ) ≤ (yScale X θ (i - 1)) ^ RConst * ((cWin X θ i m * e.ue : ℕ) : ℝ) ∧
  ((LWin X θ i e nc : ℕ) : ℝ) ^ 2 * ((cWin X θ i m * e.ue : ℕ) : ℝ) ≤ (n : ℝ)

/-! ### 2. Factorization & progression-step helpers -/

lemma coprime_pow_not_dvd {p r : ℕ} (hp : Nat.Prime p) (h : ¬ p ∣ r) (a : ℕ) :
    Nat.Coprime r (p ^ a) := (hp.coprime_iff_not_dvd.mpr h).symm.pow_right a

lemma factorization_Be {X k p : ℕ} {e : UnitTuple} (he : IsValidTuple X k e) :
    e.Be.factorization p = if p ∈ e.supp then e.rOf p else 0 := by
  unfold UnitTuple.Be
  exact factorization_prod_primes e.supp (fun _ hq => (Nat.mem_primesLE.mp (he.supp_subset hq)).2) e.rOf p

lemma factorization_Dplus {X k p : ℕ} {e : UnitTuple} (he : IsValidTuple X k e) :
    (e.Dplus X).factorization p = if p ∈ e.supp ∧ wScale X < p then e.dOf p else 0 := by
  unfold UnitTuple.Dplus
  rw [factorization_prod_primes _ (fun _ hq => (Nat.mem_primesLE.mp (he.supp_subset (Finset.mem_filter.mp hq).1)).2)]
  simp [Finset.mem_filter]

lemma factorization_De {X k p : ℕ} {e : UnitTuple} (he : IsValidTuple X k e) :
    e.De.factorization p = if p ∈ e.supp then e.dOf p else 0 := by
  unfold UnitTuple.De
  exact factorization_prod_primes e.supp (fun _ hq => (Nat.mem_primesLE.mp (he.supp_subset hq)).2) e.dOf p

lemma factorization_GMod (X p : ℕ) :
    (GMod X).factorization p = if p ∈ lowPrimes X then precMax X p else 0 := by
  unfold GMod
  exact factorization_prod_primes (lowPrimes X) (fun _ hq => (Nat.mem_primesLE.mp hq).2) (precMax X) p

lemma prime_pow_dvd_sub_of_unitPart {p r d x y : ℕ} (hp : Nat.Prime p)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≤ y)
    (hfx : x.factorization p = r) (hfy : y.factorization p = r)
    (hux : unitPartOf x p d = unitPartOf y p d) :
    p ^ (r + d) ∣ y - x := by
  have hx_dvd : p ^ r ∣ x := (hp.pow_dvd_iff_le_factorization hx0).mpr hfx.ge
  have hy_dvd : p ^ r ∣ y := (hp.pow_dvd_iff_le_factorization hy0).mpr hfy.ge
  unfold unitPartOf at hux; rw [hfx, hfy] at hux
  have hq_le : x / p ^ r ≤ y / p ^ r := Nat.div_le_div_right hxy
  have hq_dvd : p ^ d ∣ y / p ^ r - x / p ^ r := by
    have := (Nat.modEq_iff_dvd' hq_le).mp hux
    exact this
  rcases hq_dvd with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have h1 := Nat.mul_div_cancel' hx_dvd
  have h2 := Nat.mul_div_cancel' hy_dvd
  rw [pow_add, mul_assoc, ← ht, Nat.mul_sub_left_distrib, h2, h1]

lemma step_dvd_long {X k c m n₁ n₂ : ℕ} {e₁ e₂ : UnitTuple} {ζ : LowUnit X}
    (he₁ : IsValidTuple X k e₁) (he₂ : IsValidTuple X k e₂)
    (hsig : sigmaOf X e₁ = sigmaOf X e₂)
    (hm_pos : 1 ≤ m) (hm_cop : Nat.Coprime m e₁.ue)
    (hn12 : n₁ ≤ n₂) (hc : 1 ≤ c)
    (hm1 : m ∣ n₁ + c) (hm2 : m ∣ n₂ + c)
    (hc1 : ∀ p ∈ e₁.supp, (n₁ + c) % p ^ (e₁.rOf p + e₁.dOf p) = p ^ e₁.rOf p * e₁.cOf p)
    (hc2 : ∀ p ∈ e₂.supp, (n₂ + c) % p ^ (e₂.rOf p + e₂.dOf p) = p ^ e₂.rOf p * e₂.cOf p)
    (hf1 : ∀ p ∈ lowPrimes X, (n₁ + c).factorization p = (m * e₁.Be).factorization p)
    (hf2 : ∀ p ∈ lowPrimes X, (n₂ + c).factorization p = (m * e₁.Be).factorization p)
    (hz1 : zetaOf X (n₁ + c) (by omega) = ζ)
    (hz2 : zetaOf X (n₂ + c) (by omega) = ζ) :
    m * e₁.Be * e₁.Dplus X * GMod X ∣ n₂ - n₁ := by
  by_cases heq : n₁ = n₂
  · subst heq; simp
  have hs1 := sigmaOf_fields he₁
  have hs2 := sigmaOf_fields he₂
  have hsupp_eq : e₂.supp = e₁.supp := by rw [← hs2.1, ← hsig, hs1.1]
  have hr_eq : ∀ p, e₂.rOf p = e₁.rOf p := fun p => by rw [← hs2.2.1 p, ← hsig, hs1.2.1 p]
  have hdc_eq : ∀ p, wScale X < p → e₂.dOf p = e₁.dOf p ∧ e₂.cOf p = e₁.cOf p := fun p hp =>
    ⟨by rw [← (hs2.2.2.1 p hp).1, ← hsig, (hs1.2.2.1 p hp).1],
     by rw [← (hs2.2.2.1 p hp).2, ← hsig, (hs1.2.2.1 p hp).2]⟩
  have hDp_pos : 0 < e₁.Dplus X :=
    Finset.prod_pos fun _ hp => pow_pos (Nat.mem_primesLE.mp (he₁.supp_subset (Finset.mem_filter.mp hp).1)).2.pos _
  have hG_pos : 0 < GMod X := GMod_pos X
  have hBe_pos : 0 < e₁.Be := he₁.Be_pos
  have hq_ne : m * e₁.Be * e₁.Dplus X * GMod X ≠ 0 := by positivity
  have hd_ne : n₂ - n₁ ≠ 0 := by omega
  have hsub_eq : n₂ - n₁ = (n₂ + c) - (n₁ + c) := by omega
  rw [← Nat.factorization_le_iff_dvd hq_ne hd_ne]
  intro p
  by_cases hpr : Nat.Prime p
  · have hq_fac : (m * e₁.Be * e₁.Dplus X * GMod X).factorization p =
        m.factorization p + e₁.Be.factorization p + (e₁.Dplus X).factorization p + (GMod X).factorization p := by
      rw [Nat.factorization_mul (by positivity) hG_pos.ne', Nat.factorization_mul (by positivity) hDp_pos.ne',
        Nat.factorization_mul (by positivity) hBe_pos.ne']
      simp [add_apply]
    rw [hq_fac, ← hpr.pow_dvd_iff_le_factorization hd_ne, hsub_eq]
    by_cases hpw : p ≤ wScale X
    · have hpL : p ∈ lowPrimes X := Nat.mem_primesLE.mpr ⟨hpw, hpr⟩
      have hDp0 : (e₁.Dplus X).factorization p = 0 := by rw [factorization_Dplus he₁, if_neg (by omega)]
      have hG0 : (GMod X).factorization p = precMax X p := by rw [factorization_GMod, if_pos hpL]
      have hu : unitPartOf (n₁ + c) p (precMax X p) = unitPartOf (n₂ + c) p (precMax X p) := by
        have h1 := congrArg (fun f => (f ⟨p, hpL⟩).val) hz1
        have h2 := congrArg (fun f => (f ⟨p, hpL⟩).val) hz2
        exact h1.trans h2.symm
      rw [hDp0, add_zero, hG0, ← add_apply, ← Nat.factorization_mul (by positivity) hBe_pos.ne']
      exact prime_pow_dvd_sub_of_unitPart hpr (by omega) (by omega) (by omega) (hf1 p hpL) (hf2 p hpL) hu
    · have hG0 : (GMod X).factorization p = 0 := by
        rw [factorization_GMod, ite_eq_right_iff]
        intro h; exact absurd (Nat.mem_primesLE.mp h).1 hpw
      rw [hG0, add_zero]
      by_cases hpE : p ∈ e₁.supp
      · have hm0 : m.factorization p = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hdvd
          have hpd : p ∣ e₁.De := by
            unfold UnitTuple.De
            exact (dvd_pow_self p (by have := (he₁.spec_of_mem hpE).2.1; omega)).trans
              (Finset.dvd_prod_of_mem _ hpE)
          exact hpr.not_dvd_one (hm_cop.gcd_eq_one ▸ Nat.dvd_gcd hdvd (hpd.trans (dvd_mul_left _ _)))
        rw [hm0, zero_add, factorization_Be he₁, if_pos hpE, factorization_Dplus he₁, if_pos ⟨hpE, by omega⟩]
        have h1 := hc1 p hpE
        have h2 := hc2 p (hsupp_eq.symm ▸ hpE)
        rw [hr_eq p, (hdc_eq p (by omega)).1, (hdc_eq p (by omega)).2] at h2
        exact (Nat.modEq_iff_dvd' (by omega)).mp (h1.trans h2.symm)
      · rw [factorization_Be he₁, if_neg hpE, factorization_Dplus he₁, if_neg (by tauto), add_zero, add_zero]
        exact (Nat.ordProj_dvd m p).trans (Nat.dvd_sub hm2 hm1)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hpr]

lemma step_dvd_short {X k c m n₁ n₂ : ℕ} {e : UnitTuple}
    (he : IsValidTuple X k e) (hm_pos : 1 ≤ m) (hm_cop : Nat.Coprime m e.ue) (hn12 : n₁ ≤ n₂)
    (hm1 : m ∣ n₁ + c) (hm2 : m ∣ n₂ + c)
    (hc1 : ∀ p ∈ e.supp, (n₁ + c) % p ^ (e.rOf p + e.dOf p) = p ^ e.rOf p * e.cOf p)
    (hc2 : ∀ p ∈ e.supp, (n₂ + c) % p ^ (e.rOf p + e.dOf p) = p ^ e.rOf p * e.cOf p) :
    m * e.ue ∣ n₂ - n₁ := by
  by_cases heq : n₁ = n₂
  · subst heq; simp
  have hue_pos := he.ue_pos
  have hBe_pos := he.Be_pos
  have hDe_pos := he.De_pos
  have hq_ne : m * e.ue ≠ 0 := by positivity
  have hd_ne : n₂ - n₁ ≠ 0 := by omega
  have hsub_eq : n₂ - n₁ = (n₂ + c) - (n₁ + c) := by omega
  rw [← Nat.factorization_le_iff_dvd hq_ne hd_ne]
  intro p
  by_cases hpr : Nat.Prime p
  · rw [Nat.factorization_mul (by positivity) hue_pos.ne', show e.ue = e.Be * e.De from rfl,
      Nat.factorization_mul hBe_pos.ne' hDe_pos.ne', ← hpr.pow_dvd_iff_le_factorization hd_ne, hsub_eq]
    simp only [add_apply]
    by_cases hpE : p ∈ e.supp
    · have hm0 : m.factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd; intro hdvd
        have hpd : p ∣ e.De := (dvd_pow_self p (by have := (he.spec_of_mem hpE).2.1; omega)).trans
          (Finset.dvd_prod_of_mem _ hpE)
        exact hpr.not_dvd_one (hm_cop.gcd_eq_one ▸ Nat.dvd_gcd hdvd (hpd.trans (dvd_mul_left _ _)))
      rw [hm0, zero_add, factorization_Be he, if_pos hpE, factorization_De he, if_pos hpE]
      exact (Nat.modEq_iff_dvd' (by omega)).mp ((hc1 p hpE).trans (hc2 p hpE).symm)
    · rw [factorization_Be he, if_neg hpE, factorization_De he, if_neg hpE, add_zero]
      exact (Nat.ordProj_dvd m p).trans (Nat.dvd_sub hm2 hm1)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hpr]

/-- Counting a subset `S ⊆ [A, B)` contained in a single progression of step `m * step` whose
shifted quotients `(n + c) / m` avoid all primes in `P ⊆ primesLE Z`. -/
lemma card_prog_sieve_le {S P : Finset ℕ} {m step c A B H Z : ℕ}
    (_hm : 0 < m) (_hstep : 0 < step) (hZ : 2 ≤ Z)
    (hP : P ⊆ Nat.primesLE Z)
    (hcop : ∀ p ∈ P, Nat.Coprime step p)
    (hAB : ∀ n ∈ S, A ≤ n ∧ n < B)
    (hprog : ∀ n₁ ∈ S, ∀ n₂ ∈ S, n₁ ≤ n₂ → m * step ∣ n₂ - n₁)
    (hdvd : ∀ n ∈ S, m ∣ n + c)
    (hrough : ∀ n ∈ S, ∀ p ∈ P, ¬ p * m ∣ n + c)
    (hH_ge : (B - A) / (m * step) + 1 ≤ H)
    (hH_sieve : Z ^ B0Const ≤ H) :
    (S.card : ℝ) ≤ 3 * (H : ℝ) / eulerProdOf P := by
  by_cases hS : S.Nonempty
  · let n₀ := S.min' hS
    have hn₀ : n₀ ∈ S := Finset.min'_mem S hS
    have hle : ∀ n ∈ S, n₀ ≤ n := fun n hn => Finset.min'_le S n hn
    have hcard : S.card ≤ ((Finset.range H).filter fun s =>
        ∀ p ∈ P, ¬ p ∣ (n₀ + c) / m + step * s).card := by
      refine Finset.card_le_card_of_injOn (fun n => (n - n₀) / (m * step)) ?_ ?_
      · intro n hn
        have hnS : n ∈ S := hn
        have hdiv := hprog n₀ hn₀ n hnS (hle n hnS)
        have h1 := hAB n hnS; have h2 := hAB n₀ hn₀
        have hs_lt : (n - n₀) / (m * step) < H :=
          (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : n - n₀ ≤ B - A))).trans_le hH_ge
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_lt, fun p hp hpd => ?_⟩)
        refine hrough n hnS p hp ?_
        have hn_eq : n + c = (n₀ + c) + m * step * ((n - n₀) / (m * step)) := by
          have := Nat.mul_div_cancel' hdiv; have := hle n hnS; omega
        have hq_eq : n + c = m * ((n₀ + c) / m + step * ((n - n₀) / (m * step))) := by
          rw [mul_add, Nat.mul_div_cancel' (hdvd n₀ hn₀), ← mul_assoc]; exact hn_eq
        rcases hpd with ⟨t, ht⟩
        exact ⟨t, by rw [hq_eq, ht]; ring⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        dsimp only at heq
        have h1 := Nat.mul_div_cancel' (hprog n₀ hn₀ n₁ hn₁ (hle n₁ hn₁))
        have h2 := Nat.mul_div_cancel' (hprog n₀ hn₀ n₂ hn₂ (hle n₂ hn₂))
        rw [heq] at h1
        have := hle n₁ hn₁; have := hle n₂ hn₂; omega
    exact (Nat.cast_le.mpr hcard).trans
      (subset_selberg_sieve_range_prog ((n₀ + c) / m) step H Z hZ hP hcop hH_sieve)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (by positivity) (eulerProdOf_pos fun _ hp => (Nat.mem_primesLE.mp (hP hp)).2).le

lemma eulerProdOf_low_sdiff_inv {X Z : ℕ} {E : Finset ℕ}
    (hwZ : wScale X ≤ Z) (hZ : 2 ≤ Z) :
    (eulerProdOf ((Nat.primesLE Z \ lowPrimes X) \ E))⁻¹ ≤
      (2 : ℝ) ^ E.card * (eulerProd (wScale X) / Real.log (Z : ℝ)) := by
  set Q := Nat.primesLE Z \ lowPrimes X
  have hZp : ∀ p ∈ Nat.primesLE Z, Nat.Prime p := fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hQp : ∀ p ∈ Q, Nat.Prime p := fun _ hp => hZp _ (Finset.mem_sdiff.mp hp).1
  have hlow_sub : lowPrimes X ⊆ Nat.primesLE Z := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hwZ, (Nat.mem_primesLE.mp hp).2⟩
  have h1 := eulerProdOf_sdiff_ge hQp (E := E)
  have h2 : eulerProdOf Q = eulerProd Z / eulerProd (wScale X) := by
    rw [show eulerProd Z = eulerProdOf (Nat.primesLE Z) from rfl,
      show eulerProd (wScale X) = eulerProdOf (lowPrimes X) from rfl]
    exact eulerProdOf_sdiff hlow_sub (fun _ hp => (Nat.mem_primesLE.mp hp).2)
  have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
  have hepZ_ge : Real.log (Z : ℝ) ≤ eulerProd Z := by
    have := (eulerProd_floor_bounds (y := (Z : ℝ)) (by exact_mod_cast hZ)).1
    rwa [Nat.floor_natCast] at this
  have hepw_pos := eulerProd_pos (wScale X)
  have hepZ_pos := eulerProd_pos Z
  have hlow_pos : 0 < eulerProdOf Q / (2 : ℝ) ^ E.card := div_pos (eulerProdOf_pos hQp) (by positivity)
  calc (eulerProdOf (Q \ E))⁻¹
      ≤ (eulerProdOf Q / (2 : ℝ) ^ E.card)⁻¹ := inv_anti₀ hlow_pos h1
    _ = (2 : ℝ) ^ E.card * (eulerProd (wScale X) / eulerProd Z) := by rw [h2]; field_simp
    _ ≤ (2 : ℝ) ^ E.card * (eulerProd (wScale X) / Real.log (Z : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hepw_pos.le hlogZ_pos hepZ_ge) (by positivity)

lemma totient_GMod_eq (X : ℕ) :
    ((GMod X : ℝ))⁻¹ * eulerProd (wScale X) = ((Nat.totient (GMod X) : ℝ))⁻¹ := by
  unfold GMod
  rw [show eulerProd (wScale X) = eulerProdOf (lowPrimes X) from rfl]
  exact inv_prod_mul_eulerProdOf (fun _ hp => (Nat.mem_primesLE.mp hp).2) (precMax X) (fun _ _ => precMax_pos X _)

lemma GMod_pos_totient (X : ℕ) : 0 < Nat.totient (GMod X) := Nat.totient_pos.mpr (GMod_pos X)

lemma inv_logX_le_eulerProd {X : ℕ} (hX : 2 ≤ X) :
    (Real.log (X : ℝ))⁻¹ ≤ 12288 * (eulerProd X)⁻¹ := by
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hep := (eulerProd_floor_bounds (y := (X : ℝ)) (by exact_mod_cast hX)).2
  rw [Nat.floor_natCast] at hep
  have hep_pos := eulerProd_pos X
  rw [inv_eq_one_div, mul_comm, ← div_eq_inv_mul, div_le_div_iff₀ hlog_pos hep_pos]
  linarith

lemma log_two_pow_div_ge {a m : ℕ} (hm : 1 ≤ m) (ham : m ≤ a) :
    (a : ℝ) / (4 * (m : ℝ)) ≤ Real.log ((2 ^ (a / m) : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hq1 : 1 ≤ a / m := Nat.div_pos ham (by omega)
  have hmod := Nat.div_add_mod a m
  have hlt := Nat.mod_lt a (by omega : 0 < m)
  have ha_le : a ≤ 2 * m * (a / m) := by nlinarith
  have ha_r : (a : ℝ) ≤ 2 * (m : ℝ) * ((a / m : ℕ) : ℝ) := by exact_mod_cast ha_le
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog2 := Erdos25SdnbeModel.half_le_log_two
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma nat_two_pow_mul_le {a m : ℕ} : (2 ^ (a / m)) ^ m ≤ 2 ^ a := by
  rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self a m)

lemma _root_.Erdos25SdnbeModel.GoodX.yJ_ge_two {k C s₀ X : ℕ} {α θ : ℝ} (h : GoodX k C α θ s₀ X) :
    (2 : ℝ) ≤ yScale X θ (JBlocks X θ) := by
  have h0 : (0 : ℝ) ≤ ((2 : ℕ) * 4 ^ B0Const + C : ℝ) := by exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (Nat.cast_nonneg _)
  linarith only [h0, h.hyJ_ge]

lemma _root_.Erdos25SdnbeModel.GoodX.log_yJ_ge {k C s₀ X : ℕ} {α θ : ℝ} (h : GoodX k C α θ s₀ X) :
    (800000 : ℝ) ≤ Real.log (yScale X θ (JBlocks X θ)) := by
  have hB : (8 * (B0Const : ℝ)) = 800 := by unfold B0Const; norm_num
  have h1 := (le_div_iff₀ (by linarith only [hB] : (0 : ℝ) < 8 * (B0Const : ℝ))).mp h.hL5k_log
  rw [hB] at h1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hK0 : (0 : ℝ) ≤ loglogX X := by linarith only [h.hK_ge]
  have hkK : 0 ≤ (k : ℝ) * loglogX X := mul_nonneg hk0 hK0
  linarith only [h1, hkK, hK0, hC0]

lemma _root_.Erdos25SdnbeModel.GoodX.GMod_pow_four_le_yJ {k C s₀ X : ℕ} {α θ : ℝ} (h : GoodX k C α θ s₀ X) :
    ((GMod X : ℝ)) ^ 4 ≤ yScale X θ (JBlocks X θ) := by
  have h1 := Real.exp_le_exp.mpr h.hlogG_le
  have hGpos : (0 : ℝ) < GMod X := by exact_mod_cast GMod_pos X
  rw [show 4 * Real.log (GMod X : ℝ) = ((4 : ℕ) : ℝ) * Real.log (GMod X : ℝ) by norm_num,
    Real.exp_natCast_mul, Real.exp_log hGpos, Real.exp_log (yScale_pos _ _ _)] at h1
  exact h1

lemma _root_.Erdos25SdnbeModel.GoodX.θ_lt_one {k C s₀ X : ℕ} {α θ : ℝ} (h : GoodX k C α θ s₀ X) : θ < 1 := by
  have h1 := (lt_div_iff₀ (by unfold B1Const; norm_num)).mp h.hθ
  have hB : (4 * (B1Const : ℝ)) = 2560 := by unfold B1Const; norm_num
  rw [hB] at h1
  linarith only [h1, h.hθ0, h.hα1]

lemma _root_.Erdos25SdnbeModel.GoodX.logX_pos {k C s₀ X : ℕ} {α θ : ℝ} (h : GoodX k C α θ s₀ X) : 0 < Real.log (X : ℝ) := by
  change 0 < logX X; linarith only [h.hL_ge]

/-! ### 3. Comparison `(6a)` (`j < J`) -/

noncomputable def c6aConst (k : ℕ) (θ : ℝ) : ℝ :=
  884736 * (B0Const : ℝ) * (2 : ℝ) ^ k * (1 + Real.log (12 * (RConst : ℝ) + 12) + Real.log (12 / θ))

lemma c6aConst_pos (k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) : 0 < c6aConst k θ := by
  unfold c6aConst
  have hB : (0 : ℝ) < B0Const := by unfold B0Const; norm_num
  have hR : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
  have hl1 : 0 ≤ Real.log (12 * (RConst : ℝ) + 12) := Real.log_nonneg (by linarith only [hR])
  have hl2 : 0 ≤ Real.log (12 / θ) := Real.log_nonneg (by rw [one_le_div hθ0]; linarith only [hθ1])
  positivity

/-- Deterministic comparison `(6a)` for a fixed index `j < J`, `σ ∈ sigmaSet X k`, `ζ : LowUnit X`,
and value `v : ℕ` (Gap 6: no `A`-dependent conditions in the arithmetic event). -/
theorem compare_6a_pointwise {k C s₀ X c j v : ℕ} {α θ : ℝ} {b : UnitTuple → ℕ → Bool}
    {σ : UnitTuple} {ζ : LowUnit X}
    (hX : GoodX k C α θ s₀ X) (hc : 1 ≤ c) (hb : IsValidTest X k b)
    (hj : j < JBlocks X θ) :
    nuX X (fun n => ∃ hn : hitsCond2 X k C c b n,
      markerJ X k C c θ b n = j ∧
      sigmaOf X (chooseTuple X k C c b n) = σ ∧
      zetaOf X (n + c) (by omega) = ζ ∧
      maxMatch X k C c b n * (chooseTuple X k C c b n).Be = v) ≤
      if IsSmooth (Nat.primesLE X) v ∧ ∀ p ∈ σ.supp, v.factorization p = σ.rOf p then
        ENNReal.ofReal (c6aConst k θ / ((Nat.totient (GMod X) : ℝ) * (σ.Dplus X : ℝ))) *
          geoWeight (Nat.primesLE X) v
      else 0 := by
  set E_pred : ℕ → Prop := fun n => ∃ hn : hitsCond2 X k C c b n,
    markerJ X k C c θ b n = j ∧
    sigmaOf X (chooseTuple X k C c b n) = σ ∧
    zetaOf X (n + c) (by omega) = ζ ∧
    maxMatch X k C c b n * (chooseTuple X k C c b n).Be = v
  set S_all := (Finset.Icc 1 X).filter E_pred
  by_cases hSne : S_all.Nonempty
  · obtain ⟨n_s, hn_s⟩ := hSne
    obtain ⟨hn_s, hj_s, hsig_s, hζ_s, hv_s⟩ := (Finset.mem_filter.mp hn_s).2
    obtain ⟨he_s, hcong_s, hm_s, hmax_s⟩ := chooseTuple_maxMatch_spec hb hn_s
    set e_s := chooseTuple X k C c b n_s
    set m_s := maxMatch X k C c b n_s
    have hsf_s := sigmaOf_fields he_s
    have hBe_sm : IsSmooth (Nat.primesLE X) e_s.Be := by
      unfold UnitTuple.Be
      exact Finset.prod_induction _ (IsSmooth (Nat.primesLE X))
        (fun _ _ ha hb => by simpa [Finset.union_self] using isSmooth_mul ha hb) (isSmooth_one _)
        fun p hp => isSmooth_mono (Finset.singleton_subset_iff.mpr (he_s.supp_subset hp))
          (isSmooth_pow_prime (Nat.mem_primesLE.mp (he_s.supp_subset hp)).2 _)
    have hv_sm : IsSmooth (Nat.primesLE X) v := by
      rw [← hv_s]; simpa [Finset.union_self] using isSmooth_mul hm_s.1 hBe_sm
    have hm_fac0 : ∀ p ∈ e_s.supp, m_s.factorization p = 0 := fun p hp => by
      apply Nat.factorization_eq_zero_of_not_dvd; intro hdvd
      have hpr := (Nat.mem_primesLE.mp (he_s.supp_subset hp)).2
      have hpd : p ∣ e_s.De := (dvd_pow_self p (by have := (he_s.spec_of_mem hp).2.1; omega)).trans
        (Finset.dvd_prod_of_mem _ hp)
      exact hpr.not_dvd_one (hm_s.2.1.gcd_eq_one ▸ Nat.dvd_gcd hdvd (hpd.trans (dvd_mul_left _ _)))
    have hv_fac : ∀ p ∈ σ.supp, v.factorization p = σ.rOf p := fun p hp => by
      rw [← hsig_s, hsf_s.1] at hp
      rw [← hv_s, ← hsig_s, hsf_s.2.1 p, Nat.factorization_mul hm_s.1.1.ne' he_s.Be_pos.ne',
        add_apply, hm_fac0 p hp, zero_add, factorization_Be he_s, if_pos hp]
    rw [if_pos ⟨hv_sm, hv_fac⟩]
    have hDp_eq : σ.Dplus X = e_s.Dplus X := by rw [← hsig_s, hsf_s.2.2.2.2]
    have hDp_pos : 0 < e_s.Dplus X :=
      Finset.prod_pos fun _ hp => pow_pos (Nat.mem_primesLE.mp (he_s.supp_subset (Finset.mem_filter.mp hp).1)).2.pos _
    have hm_uniq : ∀ m' : ℕ, ∀ e' : UnitTuple, IsValidTuple X k e' → sigmaOf X e' = σ →
        Nat.Coprime m' e'.ue → m' * e'.Be = v → m' = m_s := fun m' e' he' hsig' hcop' hv' => by
      have hBe_eq : e'.Be = e_s.Be := by rw [← (sigmaOf_fields he').2.2.2.1, hsig', ← hsig_s, hsf_s.2.2.2.1]
      exact Nat.eq_of_mul_eq_mul_right he_s.Be_pos (by rw [← hBe_eq, hv', hBe_eq, hv_s])
    have hyj_ge_yJ : yScale X θ (JBlocks X θ) ≤ yScale X θ j := yScale_anti (X := X) (by have := hX.hX; omega) hX.hθ0.le hj.le
    have hyj_pos : 0 < yScale X θ j := yScale_pos X θ j
    have hyJ_log := hX.log_yJ_ge
    have hlyj_ge : (800000 : ℝ) ≤ Real.log (yScale X θ j) :=
      hyJ_log.trans (Real.log_le_log (yScale_pos _ _ _) hyj_ge_yJ)
    have hL_pos := hX.logX_pos
    have hL5k_le_yJ : (logX X) ^ (5 * k) ≤ yScale X θ (JBlocks X θ) := by
      have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hX.hC
      have hnn : 0 ≤ (logX X) ^ (5 * k) := pow_nonneg (le_of_lt (show 0 < logX X from hL_pos)) _
      nlinarith only [hC1, hnn, hX.hL5k_lt_yJ]
    -- Ratio `n / (v * D^+)` lies in `(y_j, upper]`
    let a_lo : ℕ := ⌊Real.log (yScale X θ j) / 2⌋₊
    let upperR : ℝ := if j = 0 then (X : ℝ) else (yScale X θ j) ^ (RConst + 1)
    let a_hi : ℕ := ⌊2 * Real.log upperR⌋₊ + 1
    have ha_lo_ge : 1 ≤ a_lo := Nat.le_floor (by norm_num; linarith only [hlyj_ge])
    have ha_lo_big : 3 * B0Const ≤ a_lo := by
      apply Nat.le_floor
      have : ((3 * B0Const : ℕ) : ℝ) = 300 := by unfold B0Const; norm_num
      linarith only [this, hlyj_ge]
    have ha_lo_gt : Real.log (yScale X θ j) / 4 ≤ (a_lo : ℝ) := by
      have hfl := Nat.lt_floor_add_one (Real.log (yScale X θ j) / 2)
      dsimp [a_lo]; linarith only [hfl, hlyj_ge]
    have hup_ge2 : (2 : ℝ) ≤ upperR := by
      dsimp [upperR]; split_ifs
      · exact_mod_cast (by have := hX.hX; omega : 2 ≤ X)
      · exact le_trans (hX.yJ_ge_two.trans hyj_ge_yJ) (le_self_pow₀ (by linarith only [hX.yJ_ge_two, hyj_ge_yJ]) (Nat.succ_ne_zero RConst))
    -- Dyadic decomposition on `n / (v * D^+)`
    set Qbase : ℕ := v * e_s.Dplus X
    have hQbase_pos : 0 < Qbase := Nat.mul_pos hv_sm.1 hDp_pos
    have hcov : nuX X E_pred ≤ ∑ a ∈ Finset.Icc a_lo a_hi,
        nuX X (fun n => E_pred n ∧ 2 ^ a * Qbase ≤ n ∧ n < 2 ^ (a + 1) * Qbase) := by
      refine (nuX_mono fun n hn1 hnX hEn => ?_).trans (nuX_exists_le _ _)
      rcases hEn with ⟨hn, hjn, hsign, hζn, hvn⟩
      obtain ⟨hen, _, hmn, _⟩ := chooseTuple_maxMatch_spec hb hn
      have hsfn := sigmaOf_fields hen
      have hmn_eq := hm_uniq _ _ hen hsign hmn.2.1 hvn
      have hDpn_eq : (chooseTuple X k C c b n).Dplus X = e_s.Dplus X := by
        rw [← hsfn.2.2.2.2, hsign, hDp_eq]
      have hmj := markerJ_spec X k C c θ b n
      have ht_gt : ((maxMatch X k C c b n * (chooseTuple X k C c b n).ue : ℕ) : ℝ) * yScale X θ j < (n : ℝ) :=
        hjn ▸ hmj.2.2 (hjn.symm ▸ hj)
      have hue_eq : (chooseTuple X k C c b n).ue = (chooseTuple X k C c b n).Be * (chooseTuple X k C c b n).Dminus X * (chooseTuple X k C c b n).Dplus X := by
        unfold UnitTuple.ue; rw [UnitTuple.De_eq_Dminus_mul_Dplus]; ring
      have hDm_pos : 1 ≤ (chooseTuple X k C c b n).Dminus X := Nat.one_le_iff_ne_zero.mpr (by
        have h := hen.De_pos; rw [UnitTuple.De_eq_Dminus_mul_Dplus] at h; exact (Nat.pos_of_mul_pos_right h).ne')
      have hQ_le_mu : Qbase ≤ maxMatch X k C c b n * (chooseTuple X k C c b n).ue := by
        dsimp [Qbase]; rw [← hvn, hue_eq, hDpn_eq]
        calc maxMatch X k C c b n * (chooseTuple X k C c b n).Be * e_s.Dplus X
            = maxMatch X k C c b n * (chooseTuple X k C c b n).Be * e_s.Dplus X * 1 := (mul_one _).symm
          _ ≤ maxMatch X k C c b n * (chooseTuple X k C c b n).Be * e_s.Dplus X * (chooseTuple X k C c b n).Dminus X :=
              Nat.mul_le_mul_left _ hDm_pos
          _ = _ := by ring
      have hratio_gt : yScale X θ j * (Qbase : ℝ) < (n : ℝ) :=
        lt_of_le_of_lt (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hQ_le_mu) hyj_pos.le) ht_gt
      have hq_ge1 : 1 ≤ n / Qbase := Nat.div_pos (by
        by_contra hlt; push Not at hlt
        have h1 : (n : ℝ) < (Qbase : ℝ) := by exact_mod_cast hlt
        have h2 : (2 : ℝ) * (Qbase : ℝ) ≤ yScale X θ j * (Qbase : ℝ) :=
          mul_le_mul_of_nonneg_right (hX.yJ_ge_two.trans hyj_ge_yJ) (Nat.cast_nonneg _)
        linarith only [h1, h2, hratio_gt, show (0 : ℝ) < Qbase by exact_mod_cast hQbase_pos]) hQbase_pos
      let a := Nat.log 2 (n / Qbase)
      have ha1 : 2 ^ a ≤ n / Qbase := Nat.pow_log_le_self 2 (by omega)
      have ha2 : n / Qbase < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have ha_lo_le : a_lo ≤ a := by
        have h2a_gt : yScale X θ j < ((2 ^ (a + 1) : ℕ) : ℝ) := by
          have hn_lt : (n : ℝ) < ((2 ^ (a + 1) : ℕ) : ℝ) * (Qbase : ℝ) := by
            exact_mod_cast (Nat.div_lt_iff_lt_mul hQbase_pos).mp ha2
          nlinarith only [hratio_gt, hn_lt, show (0 : ℝ) < Qbase by exact_mod_cast hQbase_pos]
        have hlog := Real.log_lt_log hyj_pos h2a_gt
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog
        have hfl := Nat.floor_le (by linarith only [hlyj_ge] : 0 ≤ Real.log (yScale X θ j) / 2)
        have hlt_r : (a_lo : ℝ) < (a : ℝ) + 1 := by
          push_cast at hlog
          have ha_nn : (0 : ℝ) ≤ a := Nat.cast_nonneg a
          nlinarith only [hlog, hfl, hlyj_ge, ha_nn, Erdos25SdnbeModel.log_two_le_one]
        have : a_lo < a + 1 := by exact_mod_cast hlt_r
        omega
      have ha_hi_le : a ≤ a_hi := by
        have h2a_le : ((2 ^ a : ℕ) : ℝ) ≤ upperR := by
          dsimp [upperR]; split_ifs with hj0
          · have : 2 ^ a ≤ n := ha1.trans (Nat.div_le_self _ _)
            exact_mod_cast this.trans hnX
          · have ht_le := hmj.2.1 (by omega)
            rw [hjn] at ht_le
            have hDm_le := hen.Dminus_le_L5k (by change 2 ≤ logX X; linarith only [hX.hL_ge])
            have hmu_eq : maxMatch X k C c b n * (chooseTuple X k C c b n).ue = Qbase * (chooseTuple X k C c b n).Dminus X := by
              dsimp [Qbase]; rw [← hvn, hue_eq, hDpn_eq]; ring
            rw [hmu_eq] at ht_le
            have hy_prev : yScale X θ (j - 1) = (yScale X θ j) ^ RConst := by
              have := yScale_eq_pow_R X θ (j - 1); rwa [Nat.sub_add_cancel (by omega)] at this
            have hn_ge : ((2 ^ a : ℕ) : ℝ) * (Qbase : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (Nat.le_div_iff_mul_le hQbase_pos).mp ha1
            have hstep : ((chooseTuple X k C c b n).Dminus X : ℝ) * yScale X θ (j - 1) ≤ (yScale X θ j) ^ (RConst + 1) := by
              rw [hy_prev, pow_succ']
              exact mul_le_mul_of_nonneg_right (hDm_le.trans (hL5k_le_yJ.trans hyj_ge_yJ)) (pow_nonneg hyj_pos.le _)
            push_cast at ht_le
            have hQpos_r : (0 : ℝ) < Qbase := by exact_mod_cast hQbase_pos
            nlinarith only [hn_ge, ht_le, hstep, hQpos_r]
        have hlog := Real.log_le_log (by exact_mod_cast pow_pos (by norm_num : 0 < 2) a) h2a_le
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog
        have ha_r : (a : ℝ) ≤ 2 * Real.log upperR := by
          have ha_nn : (0 : ℝ) ≤ a := Nat.cast_nonneg a
          nlinarith only [hlog, ha_nn, Erdos25SdnbeModel.half_le_log_two]
        exact (Nat.le_floor ha_r).trans (Nat.le_succ _)
      exact ⟨a, Finset.mem_Icc.mpr ⟨ha_lo_le, ha_hi_le⟩, ⟨hn, hjn, hsign, hζn, hvn⟩,
        (Nat.le_div_iff_mul_le hQbase_pos).mp ha1, (Nat.div_lt_iff_lt_mul hQbase_pos).mp ha2⟩
    -- Bound each dyadic block `a ∈ Icc a_lo a_hi`
    have hdyad : ∀ a ∈ Finset.Icc a_lo a_hi,
        nuX X (fun n => E_pred n ∧ 2 ^ a * Qbase ≤ n ∧ n < 2 ^ (a + 1) * Qbase) ≤
          ENNReal.ofReal ((72 * (B0Const : ℝ) * (2 : ℝ) ^ k /
            ((Nat.totient (GMod X) : ℝ) * (e_s.Dplus X : ℝ) * (v : ℝ) * Real.log (X : ℝ))) * ((a : ℝ))⁻¹) := by
      intro a ha
      rcases Finset.mem_Icc.mp ha with ⟨hal, _⟩
      set Da := (Finset.Icc 1 X).filter fun n => E_pred n ∧ 2 ^ a * Qbase ≤ n ∧ n < 2 ^ (a + 1) * Qbase
      by_cases hDne : Da.Nonempty
      · have hD_pos : 0 < 2 ^ a := pow_pos (by norm_num) a
        let Z := 2 ^ (a / (3 * B0Const))
        have ha_big : 3 * B0Const ≤ a := ha_lo_big.trans hal
        have ha_pos : 1 ≤ a := ha_lo_ge.trans hal
        have hZ2 : 2 ≤ Z := by
          dsimp [Z]; exact Nat.le_self_pow (Nat.div_pos ha_big (by unfold B0Const; omega)).ne' 2
        have h2a1_gt_yJ : yScale X θ (JBlocks X θ) < ((2 ^ (a + 1) : ℕ) : ℝ) := by
          obtain ⟨n₀, hn₀⟩ := hDne
          rcases (Finset.mem_filter.mp hn₀).2 with ⟨⟨hn, hjn, hsign, _, hvn⟩, _, hlt⟩
          obtain ⟨hen, _, _, _⟩ := chooseTuple_maxMatch_spec hb hn
          have hDpn_eq : (chooseTuple X k C c b n₀).Dplus X = e_s.Dplus X := by
            rw [← (sigmaOf_fields hen).2.2.2.2, hsign, hDp_eq]
          have ht_gt := hjn ▸ (markerJ_spec X k C c θ b n₀).2.2 (hjn.symm ▸ hj)
          have hDm_pos : 1 ≤ (chooseTuple X k C c b n₀).Dminus X := Nat.one_le_iff_ne_zero.mpr (by
            have h := hen.De_pos; rw [UnitTuple.De_eq_Dminus_mul_Dplus] at h; exact (Nat.pos_of_mul_pos_right h).ne')
          have hQ_le : Qbase ≤ maxMatch X k C c b n₀ * (chooseTuple X k C c b n₀).ue := by
            dsimp [Qbase]; rw [← hvn, show (chooseTuple X k C c b n₀).ue = (chooseTuple X k C c b n₀).Be * (chooseTuple X k C c b n₀).Dminus X * (chooseTuple X k C c b n₀).Dplus X by
              unfold UnitTuple.ue; rw [UnitTuple.De_eq_Dminus_mul_Dplus]; ring, hDpn_eq]
            calc _ = _ * 1 := (mul_one _).symm
              _ ≤ _ := Nat.mul_le_mul_left _ hDm_pos
              _ = _ := by ring
          have hlt_r : (n₀ : ℝ) < ((2 ^ (a + 1) : ℕ) : ℝ) * (Qbase : ℝ) := by exact_mod_cast hlt
          have hQpos_r : (0 : ℝ) < Qbase := by exact_mod_cast hQbase_pos
          have h1 : yScale X θ j * (Qbase : ℝ) < (n₀ : ℝ) :=
            lt_of_le_of_lt (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hQ_le) hyj_pos.le) ht_gt
          nlinarith only [hyj_ge_yJ, h1, hlt_r, hQpos_r]
        have hG4_le : (GMod X) ^ 4 < 2 ^ (a + 1) := by
          exact_mod_cast hX.GMod_pow_four_le_yJ.trans_lt h2a1_gt_yJ
        have hG_pos := GMod_pos X
        have hZB0_le : Z ^ B0Const ≤ 2 ^ (a / 3) := by
          dsimp [Z]; rw [← pow_mul]
          refine Nat.pow_le_pow_right (by norm_num) ?_
          rw [mul_comm]
          rw [mul_comm, ← Nat.div_div_eq_div_mul]
          exact Nat.div_mul_le_self (a / 3) B0Const
        have hG_mul_ZB0 : GMod X * Z ^ B0Const ≤ 2 ^ a := by
          have h1 : (GMod X * Z ^ B0Const) ^ 12 ≤ (2 ^ a) ^ 12 := by
            rw [mul_pow, show (GMod X) ^ 12 = ((GMod X) ^ 4) ^ 3 by ring]
            have hp1 : ((GMod X) ^ 4) ^ 3 ≤ (2 ^ (a + 1)) ^ 3 := Nat.pow_le_pow_left hG4_le.le 3
            have hp2 : (2 ^ (a / 3)) ^ 12 = (2 ^ (3 * (a / 3))) ^ 4 := by rw [← pow_mul, ← pow_mul]; ring_nf
            have hp3 : (2 ^ (3 * (a / 3))) ^ 4 ≤ (2 ^ a) ^ 4 :=
              Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le a 3)) 4
            calc ((GMod X) ^ 4) ^ 3 * (Z ^ B0Const) ^ 12
                ≤ (2 ^ (a + 1)) ^ 3 * (2 ^ (a / 3)) ^ 12 := Nat.mul_le_mul hp1 (Nat.pow_le_pow_left hZB0_le 12)
              _ ≤ (2 ^ (a + 1)) ^ 3 * (2 ^ a) ^ 4 := Nat.mul_le_mul_left _ (hp2 ▸ hp3)
              _ = 2 ^ (7 * a + 3) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
              _ ≤ 2 ^ (12 * a) := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ = (2 ^ a) ^ 12 := by rw [← pow_mul, mul_comm]
          exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.zero_le _) h1
        have hZ_log_ge := log_two_pow_div_ge (a := a) (m := 3 * B0Const) (by unfold B0Const; omega) ha_big
        have ha_ge_lyJ : Real.log (yScale X θ (JBlocks X θ)) / 2 ≤ (a : ℝ) := by
          have hl := Real.log_lt_log (yScale_pos _ _ _) h2a1_gt_yJ
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hl; push_cast at hl
          have ha_nn : (0 : ℝ) ≤ a := Nat.cast_nonneg a
          nlinarith only [hl, hyJ_log, Erdos25SdnbeModel.log_two_le_one, ha_nn]
        have hL5k_Z : (logX X) ^ (5 * k) * (Z : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by
          have hlog_lhs : Real.log ((logX X) ^ (5 * k)) + Real.log (Z : ℝ) ≤ Real.log ((2 ^ a : ℕ) : ℝ) := by
            rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
            have h1 := (le_div_iff₀ (by unfold B0Const; norm_num)).mp hX.hL5k_log
            have hB : (8 * (B0Const : ℝ)) = 800 := by unfold B0Const; norm_num
            rw [hB] at h1
            have hZ_le_log : Real.log (Z : ℝ) ≤ (a : ℝ) / 300 := by
              dsimp [Z]; rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
              have hd : ((a / (3 * B0Const) : ℕ) : ℝ) ≤ (a : ℝ) / 300 := by
                rw [le_div_iff₀ (by norm_num)]
                exact_mod_cast (by unfold B0Const; exact Nat.div_mul_le_self a 300)
              nlinarith only [hd, Erdos25SdnbeModel.log_two_le_one, Nat.cast_nonneg (α := ℝ) a]
            have h2a_log : (a : ℝ) / 2 ≤ Real.log ((2 ^ a : ℕ) : ℝ) := by
              rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
              nlinarith only [Erdos25SdnbeModel.half_le_log_two, Nat.cast_nonneg (α := ℝ) a]
            have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
            have hK0 : (0 : ℝ) ≤ loglogX X := by linarith only [hX.hK_ge]
            have h5k : 5 * (k : ℝ) * loglogX X ≤ (a : ℝ) / 100 := by linarith only [h1, hC0, hK0, ha_ge_lyJ]
            change 5 * (k : ℝ) * loglogX X + Real.log (Z : ℝ) ≤ Real.log ((2 ^ a : ℕ) : ℝ)
            have ha_nn : (0 : ℝ) ≤ a := Nat.cast_nonneg a
            linarith only [h5k, hZ_le_log, h2a_log, ha_nn]
          have hexp := Real.exp_le_exp.mpr hlog_lhs
          rw [Real.exp_add, Real.exp_log (pow_pos ((show 0 < logX X from hL_pos)) _),
            Real.exp_log (by exact_mod_cast (by omega : 0 < Z)),
            Real.exp_log (by exact_mod_cast hD_pos)] at hexp
          exact hexp
        have hwZ : wScale X ≤ Z := by
          have hlog_w : Real.log (wScale X : ℝ) ≤ loglogX X / 4 := by
            have := Real.log_le_log (by exact_mod_cast (by have := hX.hw_ge; omega : 0 < wScale X))
              (Nat.floor_le (Real.exp_pos _).le)
            rwa [Real.log_exp] at this
          have h1 := (le_div_iff₀ (by unfold B0Const; norm_num)).mp hX.hL5k_log
          have hB : (8 * (B0Const : ℝ)) = 800 := by unfold B0Const; norm_num
          have hB2 : (4 * ((3 * B0Const : ℕ) : ℝ)) = 1200 := by unfold B0Const; norm_num
          rw [hB] at h1; rw [hB2] at hZ_log_ge
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
          have hK0 : (0 : ℝ) ≤ loglogX X := by linarith only [hX.hK_ge]
          have hle_log : Real.log (wScale X : ℝ) ≤ Real.log (Z : ℝ) := by
            linarith only [hlog_w, h1, hZ_log_ge, ha_ge_lyJ, mul_nonneg hk0 hK0, hC0, hK0]
          have := Real.exp_le_exp.mpr hle_log
          rw [Real.exp_log (by exact_mod_cast (by have := hX.hw_ge; omega : 0 < wScale X)),
            Real.exp_log (by exact_mod_cast (by omega : 0 < Z))] at this
          exact_mod_cast this
        -- Apply `card_prog_sieve_le` with `m = m_s`, `step = e_s.Be * e_s.Dplus X * GMod X`
        set P := (Nat.primesLE Z \ lowPrimes X) \ e_s.supp
        set step := e_s.Be * e_s.Dplus X * GMod X
        let H := 2 ^ a / GMod X + 1
        have hstep_pos : 0 < step := by have := he_s.Be_pos; positivity
        have hP_sub : P ⊆ Nat.primesLE Z := (Finset.sdiff_subset).trans (Finset.sdiff_subset)
        have hcop_step : ∀ p ∈ P, Nat.Coprime step p := fun p hp => by
          rcases Finset.mem_sdiff.mp hp with ⟨hp1, hpE⟩
          rcases Finset.mem_sdiff.mp hp1 with ⟨hpZ, hpw⟩
          have hpr := (Nat.mem_primesLE.mp hpZ).2
          have h1 := (prime_coprime_ue he_s hpr hpE).symm.coprime_dvd_left (dvd_mul_right e_s.Be e_s.De)
          have h2 := (prime_coprime_ue he_s hpr hpE).symm.coprime_dvd_left
            (show e_s.Dplus X ∣ e_s.ue from (Finset.prod_dvd_prod_of_subset _ _ (fun q => q ^ e_s.dOf q) (Finset.filter_subset _ _)).trans (dvd_mul_left e_s.De e_s.Be))
          have h3 : Nat.Coprime (GMod X) p := by
            rw [Nat.coprime_comm, hpr.coprime_iff_not_dvd]; intro hd
            rcases prime_dvd_finset_prod hpr hd with ⟨q, hq, hqp⟩
            exact hpw ((Nat.prime_dvd_prime_iff_eq hpr (Nat.mem_primesLE.mp hq).2).mp (hpr.dvd_of_dvd_pow hqp) ▸ hq)
          exact (h1.mul_left h2).mul_left h3
        have hlow_fac : ∀ n ∈ Da, ∀ p ∈ lowPrimes X, (n + c).factorization p = v.factorization p := by
          intro n hn p hpL
          rcases (Finset.mem_filter.mp hn).2 with ⟨⟨hnn, _, hsign, _, hvn⟩, hge_n, _⟩
          obtain ⟨hen, hcongn, hmn, hmaxn⟩ := chooseTuple_maxMatch_spec hb hnn
          set en := chooseTuple X k C c b n
          set mn := maxMatch X k C c b n
          have hpr := (Nat.mem_primesLE.mp hpL).2
          rw [← hvn, Nat.factorization_mul hmn.1.1.ne' hen.Be_pos.ne', add_apply]
          by_cases hpE : p ∈ en.supp
          · have hsp := hen.spec_of_mem hpE
            have hcf := (cong_prime_pow_iff hpr hsp.2.1 hsp.2.2.1).mp (hcongn p hpE)
            have hmn0 : mn.factorization p = 0 := by
              apply Nat.factorization_eq_zero_of_not_dvd; intro hd
              have hpd : p ∣ en.De := (dvd_pow_self p (by omega)).trans (Finset.dvd_prod_of_mem _ hpE)
              exact hpr.not_dvd_one (hmn.2.1.gcd_eq_one ▸ Nat.dvd_gcd hd (hpd.trans (dvd_mul_left _ _)))
            rw [hmn0, zero_add, factorization_Be hen]; simp only [hpE, ↓reduceIte]
            exact hcf.2.1
          · rw [factorization_Be hen, if_neg hpE, add_zero]
            have hpw : p ≤ wScale X := (Nat.mem_primesLE.mp hpL).1
            have hpZ : p ≤ Z := hpw.trans hwZ
            have hDm_le := hen.Dminus_le_L5k (by change 2 ≤ logX X; linarith only [hX.hL_ge])
            have hDpn_eq : en.Dplus X = e_s.Dplus X := by
              rw [← (sigmaOf_fields hen).2.2.2.2, hsign, hDp_eq]
            have hmu_eq : mn * en.ue = Qbase * en.Dminus X := by
              dsimp [Qbase]; rw [← hvn]
              change mn * (en.Be * en.De) = mn * en.Be * e_s.Dplus X * en.Dminus X
              rw [UnitTuple.De_eq_Dminus_mul_Dplus X en, hDpn_eq]; ring
            have hple_n : p * (mn * en.ue) ≤ C * n := by
              have hstep1 : (p : ℝ) * (en.Dminus X : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by
                calc (p : ℝ) * (en.Dminus X : ℝ)
                    ≤ (Z : ℝ) * (logX X) ^ (5 * k) :=
                      mul_le_mul (Nat.cast_le.mpr hpZ) hDm_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                  _ = (logX X) ^ (5 * k) * (Z : ℝ) := mul_comm _ _
                  _ ≤ ((2 ^ a : ℕ) : ℝ) := hL5k_Z
              have hstep1_n : p * en.Dminus X ≤ 2 ^ a := by exact_mod_cast hstep1
              have h1 : p * (mn * en.ue) ≤ n := by
                rw [hmu_eq, show p * (Qbase * en.Dminus X) = (p * en.Dminus X) * Qbase by ring]
                exact (Nat.mul_le_mul_right Qbase hstep1_n).trans hge_n
              exact h1.trans (Nat.le_mul_of_pos_left n hX.hC)
            have hpX : p ∈ Nat.primesLE X := Nat.mem_primesLE.mpr ⟨by
              have := hmn.1.1; have := hen.ue_pos; have hC := hX.hC
              have hpn : p ≤ n := by
                have hstep1_n : p ≤ 2 ^ a := hpZ.trans (by
                  have h1 : (Z : ℝ) ≤ (logX X) ^ (5 * k) * (Z : ℝ) :=
                    le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by change 1 ≤ logX X; linarith only [hX.hL_ge]))
                  exact_mod_cast h1.trans hL5k_Z)
                exact hstep1_n.trans ((Nat.le_mul_of_pos_right _ hQbase_pos).trans hge_n)
              exact hpn.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2, hpr⟩
            have hndvd := hmaxn p hpX hpE hple_n
            have hle_fac := (Nat.factorization_le_iff_dvd hmn.1.1.ne' (by omega)).mpr hmn.2.2.1 p
            by_contra hne
            have hgt : mn.factorization p + 1 ≤ (n + c).factorization p := by omega
            apply hndvd
            rw [← Nat.factorization_le_iff_dvd (Nat.mul_pos hpr.pos hmn.1.1).ne' (by omega)]
            intro q
            rw [Nat.factorization_mul hpr.pos.ne' hmn.1.1.ne', add_apply]
            by_cases hqp : q = p
            · subst hqp; rw [hpr.factorization_self]; omega
            · rw [hpr.factorization, Finsupp.single_eq_of_ne hqp, zero_add]
              exact (Nat.factorization_le_iff_dvd hmn.1.1.ne' (by omega)).mpr hmn.2.2.1 q
        -- Use a clean helper for the `p * mn ∣ n + c` factorization contradiction (handled above with `hpr.factorization`)
        have hstep_dvd : ∀ n₁ ∈ Da, ∀ n₂ ∈ Da, n₁ ≤ n₂ → m_s * step ∣ n₂ - n₁ := by
          intro n₁ hn₁ n₂ hn₂ h12
          rcases (Finset.mem_filter.mp hn₁).2.1 with ⟨hnn1, _, hsig1, hz1, hv1⟩
          rcases (Finset.mem_filter.mp hn₂).2.1 with ⟨hnn2, _, hsig2, hz2, hv2⟩
          obtain ⟨he1, hcg1, hm1, _⟩ := chooseTuple_maxMatch_spec hb hnn1
          obtain ⟨he2, hcg2, hm2, _⟩ := chooseTuple_maxMatch_spec hb hnn2
          have hm1_eq := hm_uniq _ _ he1 hsig1 hm1.2.1 hv1
          have hm2_eq := hm_uniq _ _ he2 hsig2 hm2.2.1 hv2
          have hBe1_eq : (chooseTuple X k C c b n₁).Be = e_s.Be := by
            rw [← (sigmaOf_fields he1).2.2.2.1, hsig1, ← hsig_s, hsf_s.2.2.2.1]
          have hDp1_eq : (chooseTuple X k C c b n₁).Dplus X = e_s.Dplus X := by
            rw [← (sigmaOf_fields he1).2.2.2.2, hsig1, hDp_eq]
          have hd := step_dvd_long he1 he2 (hsig1.trans hsig2.symm)
            hm1.1.1 hm1.2.1 h12 hc hm1.2.2.1 (by rw [hm1_eq, ← hm2_eq]; exact hm2.2.2.1) hcg1 hcg2
            (fun p hpL => by rw [hlow_fac n₁ hn₁ p hpL, ← hv1])
            (fun p hpL => by rw [hlow_fac n₂ hn₂ p hpL, ← hv1])
            hz1 hz2
          rw [hm1_eq, hBe1_eq, hDp1_eq] at hd
          simpa [step, mul_assoc] using hd
        have hrough : ∀ n ∈ Da, ∀ p ∈ P, ¬ p * m_s ∣ n + c := by
          intro n hn p hp
          rcases Finset.mem_sdiff.mp hp with ⟨hp1, hpE⟩
          rcases Finset.mem_sdiff.mp hp1 with ⟨hpZ, _⟩
          have hpr := (Nat.mem_primesLE.mp hpZ).2
          have hp_le_Z := (Nat.mem_primesLE.mp hpZ).1
          rcases (Finset.mem_filter.mp hn).2 with ⟨⟨hnn, _, hsign, _, hvn⟩, hge_n, _⟩
          obtain ⟨hen, _, hmn, hmaxn⟩ := chooseTuple_maxMatch_spec hb hnn
          have hmn_eq := hm_uniq _ _ hen hsign hmn.2.1 hvn
          have hpEn : p ∉ (chooseTuple X k C c b n).supp := by
            rwa [← (sigmaOf_fields hen).1, hsign, ← hsig_s, hsf_s.1]
          have hDm_le := hen.Dminus_le_L5k (by change 2 ≤ logX X; linarith only [hX.hL_ge])
          have hDpn_eq : (chooseTuple X k C c b n).Dplus X = e_s.Dplus X := by
            rw [← (sigmaOf_fields hen).2.2.2.2, hsign, hDp_eq]
          have hmu_eq : maxMatch X k C c b n * (chooseTuple X k C c b n).ue = Qbase * (chooseTuple X k C c b n).Dminus X := by
            dsimp [Qbase]; rw [← hvn]
            change maxMatch X k C c b n * ((chooseTuple X k C c b n).Be * (chooseTuple X k C c b n).De) = _
            rw [UnitTuple.De_eq_Dminus_mul_Dplus, hDpn_eq]; ring
          have hstep1_n : p * (chooseTuple X k C c b n).Dminus X ≤ 2 ^ a := by
            exact_mod_cast (calc (p : ℝ) * ((chooseTuple X k C c b n).Dminus X : ℝ)
                ≤ (Z : ℝ) * (logX X) ^ (5 * k) := mul_le_mul (Nat.cast_le.mpr hp_le_Z) hDm_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              _ = (logX X) ^ (5 * k) * (Z : ℝ) := mul_comm _ _
              _ ≤ ((2 ^ a : ℕ) : ℝ) := hL5k_Z)
          have hple_n : p * (maxMatch X k C c b n * (chooseTuple X k C c b n).ue) ≤ C * n := by
            rw [hmu_eq, show p * (Qbase * (chooseTuple X k C c b n).Dminus X) = (p * (chooseTuple X k C c b n).Dminus X) * Qbase by ring]
            exact ((Nat.mul_le_mul_right Qbase hstep1_n).trans hge_n).trans (Nat.le_mul_of_pos_left n hX.hC)
          have hpX : p ∈ Nat.primesLE X := Nat.mem_primesLE.mpr ⟨by
            have hpn : p ≤ n := by
              have hZ_le : Z ≤ 2 ^ a := by
                have h1 : (Z : ℝ) ≤ (logX X) ^ (5 * k) * (Z : ℝ) :=
                  le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by change 1 ≤ logX X; linarith only [hX.hL_ge]))
                exact_mod_cast h1.trans hL5k_Z
              exact (hp_le_Z.trans hZ_le).trans ((Nat.le_mul_of_pos_right _ hQbase_pos).trans hge_n)
            exact hpn.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2, hpr⟩
          rw [← hmn_eq]; exact hmaxn p hpX hpEn hple_n
        have hms_eq : m_s * step = Qbase * GMod X := by
          dsimp [step, Qbase]; rw [← hv_s]; ring
        have hsub_eq : 2 ^ (a + 1) * Qbase - 2 ^ a * Qbase = 2 ^ a * Qbase := by
          rw [pow_succ, mul_comm (2 ^ a) 2, two_mul, add_mul, Nat.add_sub_cancel]
        have hH_ge : (2 ^ (a + 1) * Qbase - 2 ^ a * Qbase) / (m_s * step) + 1 ≤ H := by
          rw [hsub_eq, hms_eq, Nat.mul_comm (2 ^ a) Qbase, Nat.mul_div_mul_left _ _ hQbase_pos]
        have hH_sieve : Z ^ B0Const ≤ H := by
          have : Z ^ B0Const ≤ 2 ^ a / GMod X := (Nat.le_div_iff_mul_le hG_pos).mpr (by rwa [mul_comm])
          exact this.trans (Nat.le_succ _)
        have hcard := card_prog_sieve_le hm_s.1.1 hstep_pos hZ2 hP_sub hcop_step
          (fun n hn => (Finset.mem_filter.mp hn).2.2) hstep_dvd
          (fun n hn => by
            rcases (Finset.mem_filter.mp hn).2.1 with ⟨hnn, _, hsign, _, hvn⟩
            obtain ⟨hen, _, hmn, _⟩ := chooseTuple_maxMatch_spec hb hnn
            rw [← hm_uniq _ _ hen hsign hmn.2.1 hvn]; exact hmn.2.2.1)
          hrough hH_ge hH_sieve
        have hH_le : (H : ℝ) ≤ 2 * ((2 ^ a : ℕ) : ℝ) / (GMod X : ℝ) := by
          have hq1 : 1 ≤ 2 ^ a / GMod X := (Nat.le_div_iff_mul_le hG_pos).mpr
            (by rw [one_mul]; exact (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans hG_mul_ZB0)
          have hq_le : ((2 ^ a / GMod X : ℕ) : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) / (GMod X : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hG_pos)]
            exact_mod_cast Nat.div_mul_le_self (2 ^ a) (GMod X)
          have h1_le : (1 : ℝ) ≤ ((2 ^ a / GMod X : ℕ) : ℝ) := by exact_mod_cast hq1
          dsimp [H]; rw [Nat.cast_add, Nat.cast_one, mul_div_assoc]; linarith only [hq_le, h1_le]
        have hep_inv := eulerProdOf_low_sdiff_inv (E := e_s.supp) hwZ hZ2
        have hcardE : (2 : ℝ) ^ e_s.supp.card ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) he_s.supp_card_le
        have hB0_pos : (0 : ℝ) < B0Const := by unfold B0Const; norm_num
        have ha_pos_r : (0 : ℝ) < a := by exact_mod_cast ha_pos
        have hlogZ_inv : (Real.log (Z : ℝ))⁻¹ ≤ 12 * (B0Const : ℝ) / (a : ℝ) := by
          have hlz : (a : ℝ) / (12 * (B0Const : ℝ)) ≤ Real.log (Z : ℝ) := by
            have heq : 4 * ((3 * B0Const : ℕ) : ℝ) = 12 * (B0Const : ℝ) := by push_cast; ring
            rwa [heq] at hZ_log_ge
          rw [inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by positivity) hlz)]
          calc (1 : ℝ) = (12 * (B0Const : ℝ) / (a : ℝ)) * ((a : ℝ) / (12 * (B0Const : ℝ))) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hlz (by positivity)
        have htot_eq := totient_GMod_eq X
        have hG_pos_r : (0 : ℝ) < GMod X := by exact_mod_cast hG_pos
        have htG_pos_r : (0 : ℝ) < Nat.totient (GMod X) := by exact_mod_cast GMod_pos_totient X
        have hcard_bd : (Da.card : ℝ) ≤ (72 * (B0Const : ℝ) * (2 : ℝ) ^ k * ((a : ℝ))⁻¹ / (Nat.totient (GMod X) : ℝ)) * ((2 ^ a : ℕ) : ℝ) := by
          rw [div_eq_mul_inv] at hcard
          have hstep_ep : (eulerProdOf P)⁻¹ ≤ (2 : ℝ) ^ k * eulerProd (wScale X) * (12 * (B0Const : ℝ) / (a : ℝ)) := by
            calc (eulerProdOf P)⁻¹
                ≤ (2 : ℝ) ^ e_s.supp.card * (eulerProd (wScale X) / Real.log (Z : ℝ)) := hep_inv
              _ ≤ (2 : ℝ) ^ k * (eulerProd (wScale X) / Real.log (Z : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcardE (div_nonneg (eulerProd_pos _).le (lt_of_lt_of_le (div_pos ha_pos_r (mul_pos (by norm_num) (Nat.cast_pos.mpr (by unfold B0Const; omega)))) hZ_log_ge).le)
              _ = (2 : ℝ) ^ k * eulerProd (wScale X) * (Real.log (Z : ℝ))⁻¹ := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hlogZ_inv (mul_nonneg (by positivity) (eulerProd_pos _).le)
          calc (Da.card : ℝ)
              ≤ 3 * (H : ℝ) * (eulerProdOf P)⁻¹ := hcard
            _ ≤ 3 * (2 * ((2 ^ a : ℕ) : ℝ) / (GMod X : ℝ)) * ((2 : ℝ) ^ k * eulerProd (wScale X) * (12 * (B0Const : ℝ) / (a : ℝ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hH_le (by norm_num)) hstep_ep
                  (inv_nonneg.mpr (eulerProdOf_pos fun _ hp => (Nat.mem_primesLE.mp (hP_sub hp)).2).le) (by positivity)
            _ = (72 * (B0Const : ℝ) * (2 : ℝ) ^ k * ((a : ℝ))⁻¹ * (((GMod X : ℝ))⁻¹ * eulerProd (wScale X))) * ((2 ^ a : ℕ) : ℝ) := by ring
            _ = _ := by rw [htot_eq]; ring
        have hnu := nuX_le_card_mul (X := X)
          (E := fun n => E_pred n ∧ 2 ^ a * Qbase ≤ n ∧ n < 2 ^ (a + 1) * Qbase)
          (w := ENNReal.ofReal (((2 ^ a * Qbase : ℕ) : ℝ) * Real.log (X : ℝ))⁻¹)
          (fun n _ _ hn => ENNReal.ofReal_le_ofReal (inv_anti₀ (mul_pos (by exact_mod_cast Nat.mul_pos hD_pos hQbase_pos) hL_pos)
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.2.1) hL_pos.le)))
        have hDa_eq : ((Finset.Icc 1 X).filter fun n => E_pred n ∧ 2 ^ a * Qbase ≤ n ∧ n < 2 ^ (a + 1) * Qbase) = Da := rfl
        rw [hDa_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hnu
        refine hnu.trans (ENNReal.ofReal_le_ofReal ?_)
        have h2a_ne : ((2 ^ a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
        have hDp_ne : (e_s.Dplus X : ℝ) ≠ 0 := by exact_mod_cast hDp_pos.ne'
        have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast hv_sm.1.ne'
        calc (Da.card : ℝ) * (((2 ^ a * Qbase : ℕ) : ℝ) * Real.log (X : ℝ))⁻¹
            ≤ ((72 * (B0Const : ℝ) * (2 : ℝ) ^ k * ((a : ℝ))⁻¹ / (Nat.totient (GMod X) : ℝ)) * ((2 ^ a : ℕ) : ℝ)) *
                (((2 ^ a * Qbase : ℕ) : ℝ) * Real.log (X : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hcard_bd (inv_nonneg.mpr (by positivity))
          _ = _ := by
              rw [Nat.cast_mul, show (Qbase : ℝ) = (v : ℝ) * (e_s.Dplus X : ℝ) by dsimp [Qbase]; push_cast; rfl]
              field_simp [h2a_ne, hDp_ne, hv_ne, htG_pos_r.ne', hL_pos.ne', ha_pos_r.ne']
      · exact (nuX_eq_zero fun n hn1 hnX h => hDne ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnX⟩, h⟩⟩).trans_le bot_le
    -- Sum over `a ∈ Icc a_lo a_hi`
    have hal_le_hi : a_lo ≤ a_hi := by
      have hlog_le : Real.log (yScale X θ j) / 2 ≤ 2 * Real.log upperR := by
        dsimp [upperR]; split_ifs with hj0
        · subst hj0; rw [log_yScale, pow_zero, div_one]
          have := hX.θ_lt_one; change θ * Real.log (X : ℝ) / 2 ≤ 2 * Real.log (X : ℝ)
          nlinarith only [this, hX.hθ0, hL_pos]
        · rw [Real.log_pow]; push_cast
          have hR1 : (1 : ℝ) ≤ RConst := by exact_mod_cast RConst_pos
          nlinarith only [hR1, hlyj_ge]
      exact (Nat.floor_mono hlog_le).trans (Nat.le_succ _)
    have hsum_inv : ∑ a ∈ Finset.Icc a_lo a_hi, ((a : ℝ))⁻¹ ≤
        1 + Real.log (12 * (RConst : ℝ) + 12) + Real.log (12 / θ) := by
      have h1 := sum_inv_Icc_le ha_lo_ge hal_le_hi
      have ha_lo_pos_r : (0 : ℝ) < a_lo := by exact_mod_cast ha_lo_ge
      have hR_pos_r : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
      have hθ0 := hX.hθ0; have hθ1 := hX.θ_lt_one
      have hratio : (a_hi : ℝ) / (a_lo : ℝ) ≤ (12 * (RConst : ℝ) + 12) * (12 / θ) := by
        dsimp [a_hi]
        have hfl := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_nonneg (by linarith only [hup_ge2])))
        rw [div_le_iff₀ ha_lo_pos_r]
        dsimp [upperR] at hfl ⊢; split_ifs at hfl ⊢ with hj0
        · subst hj0
          have ha_lo_y0 : θ * Real.log (X : ℝ) / 4 ≤ (a_lo : ℝ) := by
            rwa [log_yScale, pow_zero, div_one] at ha_lo_gt
          have hhi_le : ((⌊2 * Real.log (X : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by
            push_cast; linarith only [hfl, show (10000 : ℝ) ≤ Real.log (X : ℝ) from hX.hL_ge]
          have h12 : 1 ≤ 12 * (RConst : ℝ) + 12 := by linarith only [hR_pos_r]
          have hbase : 3 * Real.log (X : ℝ) ≤ (12 / θ) * (θ * Real.log (X : ℝ) / 4) := by
            field_simp [hθ0.ne']; linarith
          calc ((⌊2 * Real.log (X : ℝ)⌋₊ + 1 : ℕ) : ℝ)
              ≤ (12 / θ) * (θ * Real.log (X : ℝ) / 4) := hhi_le.trans hbase
            _ ≤ (12 / θ) * (a_lo : ℝ) := mul_le_mul_of_nonneg_left ha_lo_y0 (by positivity)
            _ = 1 * ((12 / θ) * (a_lo : ℝ)) := (one_mul _).symm
            _ ≤ (12 * (RConst : ℝ) + 12) * ((12 / θ) * (a_lo : ℝ)) := mul_le_mul_of_nonneg_right h12 (by positivity)
            _ = _ := by ring
        · rw [Real.log_pow] at hfl ⊢; push_cast at hfl ⊢
          have hhi_le : (⌊2 * (((RConst : ℝ) + 1) * Real.log (yScale X θ j))⌋₊ : ℝ) + 1 ≤
              3 * ((RConst : ℝ) + 1) * Real.log (yScale X θ j) := by
            nlinarith only [hfl, hlyj_ge, hR_pos_r]
          have h12 : (1 : ℝ) ≤ 12 / θ := by rw [one_le_div hθ0]; linarith only [hθ1]
          calc (⌊2 * (((RConst : ℝ) + 1) * Real.log (yScale X θ j))⌋₊ : ℝ) + 1
              ≤ 3 * ((RConst : ℝ) + 1) * Real.log (yScale X θ j) := hhi_le
            _ = (12 * (RConst : ℝ) + 12) * (Real.log (yScale X θ j) / 4) := by ring
            _ ≤ (12 * (RConst : ℝ) + 12) * (a_lo : ℝ) := mul_le_mul_of_nonneg_left ha_lo_gt (by positivity)
            _ = (12 * (RConst : ℝ) + 12) * 1 * (a_lo : ℝ) := by ring
            _ ≤ (12 * (RConst : ℝ) + 12) * (12 / θ) * (a_lo : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (by positivity)) ha_lo_pos_r.le
      have hlog_r := Real.log_le_log (div_pos (by exact_mod_cast Nat.succ_pos _) ha_lo_pos_r) hratio
      rw [Real.log_mul (by positivity) (by positivity)] at hlog_r
      linarith only [h1, hlog_r]
    set pref : ℝ := 72 * (B0Const : ℝ) * (2 : ℝ) ^ k /
      ((Nat.totient (GMod X) : ℝ) * (e_s.Dplus X : ℝ) * (v : ℝ) * Real.log (X : ℝ))
    have hpref_nn : 0 ≤ pref := by
      unfold pref; have : (0 : ℝ) ≤ B0Const := Nat.cast_nonneg _; positivity
    calc nuX X E_pred
        ≤ ∑ a ∈ Finset.Icc a_lo a_hi, ENNReal.ofReal (pref * ((a : ℝ))⁻¹) := hcov.trans (Finset.sum_le_sum hdyad)
      _ = ENNReal.ofReal (∑ a ∈ Finset.Icc a_lo a_hi, pref * ((a : ℝ))⁻¹) :=
          (ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg hpref_nn (inv_nonneg.mpr (Nat.cast_nonneg _))).symm
      _ = ENNReal.ofReal (pref * ∑ a ∈ Finset.Icc a_lo a_hi, ((a : ℝ))⁻¹) := by rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (pref * (1 + Real.log (12 * (RConst : ℝ) + 12) + Real.log (12 / θ))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_inv hpref_nn)
      _ ≤ ENNReal.ofReal (c6aConst k θ / ((Nat.totient (GMod X) : ℝ) * (σ.Dplus X : ℝ))) *
            ENNReal.ofReal (((v : ℝ) * eulerProd X)⁻¹) := by
          rw [← ENNReal.ofReal_mul (div_nonneg (c6aConst_pos k hX.hθ0 hX.θ_lt_one).le (by positivity))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hil := inv_logX_le_eulerProd (X := X) (by have := hX.hX; omega)
          rw [hDp_eq]; unfold pref c6aConst
          have hrew : 72 * (B0Const : ℝ) * (2 : ℝ) ^ k /
              ((Nat.totient (GMod X) : ℝ) * (e_s.Dplus X : ℝ) * (v : ℝ) * Real.log (X : ℝ)) *
              (1 + Real.log (12 * (RConst : ℝ) + 12) + Real.log (12 / θ)) =
              (72 * (B0Const : ℝ) * (2 : ℝ) ^ k * (1 + Real.log (12 * (RConst : ℝ) + 12) + Real.log (12 / θ)) /
                ((Nat.totient (GMod X) : ℝ) * (e_s.Dplus X : ℝ) * (v : ℝ))) * (Real.log (X : ℝ))⁻¹ := by ring
          rw [hrew]
          have hfac_nn : 0 ≤ 72 * (B0Const : ℝ) * (2 : ℝ) ^ k *
              (1 + Real.log (12 * (RConst : ℝ) + 12) + Real.log (12 / θ)) /
              ((Nat.totient (GMod X) : ℝ) * (e_s.Dplus X : ℝ) * (v : ℝ)) := by
            have hR : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
            have hB : (0 : ℝ) ≤ B0Const := Nat.cast_nonneg _
            have hl1 : 0 ≤ Real.log (12 * (RConst : ℝ) + 12) := Real.log_nonneg (by linarith only [hR])
            have hl2 : 0 ≤ Real.log (12 / θ) := Real.log_nonneg (by rw [one_le_div hX.hθ0]; linarith only [hX.θ_lt_one])
            positivity
          exact (mul_le_mul_of_nonneg_left hil hfac_nn).trans (le_of_eq (by rw [mul_inv]; ring))
      _ ≤ _ := mul_le_mul_right (inv_mul_eulerProd_le_geoWeight Finset.Subset.rfl hv_sm) _
  · have h0 : nuX X E_pred = 0 :=
      nuX_eq_zero fun n hn1 hnX h => hSne ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnX⟩, h⟩⟩
    rw [h0]; split_ifs <;> exact bot_le

/-! ### 4. Comparison `(6b)` (regular window `1 ≤ i ≤ J`) -/

noncomputable def c6bConst (k : ℕ) : ℝ :=
  442368 * (RConst : ℝ) * ((RConst : ℝ) + 1) * (2 : ℝ) ^ k

lemma c6bConst_pos (k : ℕ) : 0 < c6bConst k := by
  unfold c6bConst
  have : (0 : ℝ) < RConst := by exact_mod_cast RConst_pos
  positivity

lemma ZWin_props {k C s₀ X c i n : ℕ} {α θ : ℝ} {b : UnitTuple → ℕ → Bool}
    (hX : GoodX k C α θ s₀ X) (hc : 1 ≤ c) (hi1 : 1 ≤ i) (hiJ : i ≤ JBlocks X θ)
    (hb : IsValidTest X k b) (hn : hitsCond2 X k C c b n) :
    let e := chooseTuple X k C c b n
    let m := maxMatch X k C c b n
    let ci := cWin X θ i m
    let Li := LWin X θ i e (n + c)
    let Zi := ZWin X θ i e m (n + c)
    IsValidTuple X k e ∧
    1 ≤ ci ∧ 1 ≤ Li ∧ 1 ≤ Zi ∧
    ci ∣ m ∧ Li ∣ n + c ∧ Zi ∣ n + c ∧
    Nat.Coprime Zi e.ue ∧
    IsSmooth (erasePrimes X θ i) (Zi * e.Be) ∧
    (∀ p ∈ e.supp, (Zi * e.Be).factorization p = e.rOf p) ∧
    ci = restrictSmooth (Nat.primesLE X \ Nat.primesLE ⌊yScale X θ (i - 1)⌋₊) (Zi * e.Be) ∧
    Li = restrictSmooth (Nat.primesLE ⌊yScale X θ i⌋₊ \ e.supp) (Zi * e.Be) ∧
    Zi * e.Be ≤ n + c := by
  intro e m ci Li Zi
  obtain ⟨he, hcong, hm, _⟩ := chooseTuple_maxMatch_spec hb hn
  have hX1 : 1 ≤ X := by have := hX.hX; omega
  have hθ0 := hX.hθ0.le; have hθ1 := hX.θ_lt_one.le
  set S_hi := Nat.primesLE X \ Nat.primesLE ⌊yScale X θ (i - 1)⌋₊
  set S_lo := Nat.primesLE ⌊yScale X θ i⌋₊ \ e.supp
  have hShi_p : ∀ p ∈ S_hi, Nat.Prime p := fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hSlo_p : ∀ p ∈ S_lo, Nat.Prime p := fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hyi_le_prev : ⌊yScale X θ i⌋₊ ≤ ⌊yScale X θ (i - 1)⌋₊ := Nat.floor_mono (yScale_anti (X := X) hX1 hθ0 (by omega))
  have hyi_le_X : ⌊yScale X θ i⌋₊ ≤ X := Nat.floor_le_of_le ((yScale_anti (X := X) hX1 hθ0 (Nat.zero_le i)).trans (yScale_zero_le hX1 hθ1))
  have hSlo_sub : S_lo ⊆ Nat.primesLE X := fun p hp => by
    have h1 := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨h1.1.trans hyi_le_X, h1.2⟩
  have hci_pos : 1 ≤ ci := restrictSmooth_pos hShi_p m
  have hLi_pos : 1 ≤ Li := restrictSmooth_pos hSlo_p (n + c)
  have hZi_pos : 1 ≤ Zi := Nat.mul_pos hci_pos hLi_pos
  have hci_dvd_m : ci ∣ m := restrictSmooth_dvd hShi_p m
  have hLi_dvd : Li ∣ n + c := restrictSmooth_dvd hSlo_p (n + c)
  have hdisj_hl : Disjoint S_hi S_lo := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have h2' := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp h2).1
    exact (Finset.mem_sdiff.mp h1).2 (Nat.mem_primesLE.mpr ⟨h2'.1.trans hyi_le_prev, h2'.2⟩)
  have hcop_ci_Li : Nat.Coprime ci Li := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hpr, hpd⟩ := Nat.exists_prime_and_dvd hne
    have h1 := (restrictSmooth_isSmooth hShi_p m).2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpd.trans (Nat.gcd_dvd_left _ _), (restrictSmooth_pos hShi_p m).ne'⟩)
    have h2 := (restrictSmooth_isSmooth hSlo_p (n + c)).2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpd.trans (Nat.gcd_dvd_right _ _), (restrictSmooth_pos hSlo_p (n + c)).ne'⟩)
    exact Finset.disjoint_left.mp hdisj_hl h1 h2
  have hZi_dvd : Zi ∣ n + c := hcop_ci_Li.mul_dvd_of_dvd_of_dvd (hci_dvd_m.trans hm.2.2.1) hLi_dvd
  have hcop_Li_ue : Nat.Coprime Li e.ue := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hpr, hpd⟩ := Nat.exists_prime_and_dvd hne
    have h1 := (restrictSmooth_isSmooth hSlo_p (n + c)).2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpd.trans (Nat.gcd_dvd_left _ _), (restrictSmooth_pos hSlo_p (n + c)).ne'⟩)
    have hpE : p ∉ e.supp := (Finset.mem_sdiff.mp h1).2
    exact hpr.not_dvd_one ((prime_coprime_ue he hpr hpE).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (hpd.trans (Nat.gcd_dvd_right _ _)))
  have hcop_Zi_ue : Nat.Coprime Zi e.ue := (hm.2.1.coprime_dvd_left hci_dvd_m).mul_left hcop_Li_ue
  have hBe_sm : IsSmooth (erasePrimes X θ i) e.Be := by
    unfold UnitTuple.Be
    refine Finset.prod_induction _ (IsSmooth (erasePrimes X θ i))
      (fun _ _ ha hb => by simpa [Finset.union_self] using isSmooth_mul ha hb) (isSmooth_one _) fun p hp => ?_
    by_cases hr0 : e.rOf p = 0
    · rw [hr0, pow_zero]; exact isSmooth_one _
    · have hp_le_L5 : (p : ℝ) ≤ (logX X) ^ 5 := by
        by_contra hgt; push Not at hgt; exact hr0 (he.rOf_eq_zero_of_gt_L5 hp hgt).1
      have hp_le_yi : p ≤ ⌊yScale X θ i⌋₊ := Nat.le_floor (hp_le_L5.trans (hX.hL5_lt_yJ.le.trans (yScale_anti (X := X) hX1 hθ0 hiJ)))
      have hpr := (Nat.mem_primesLE.mp (he.supp_subset hp)).2
      have hp_er : p ∈ erasePrimes X θ i := Finset.mem_sdiff.mpr ⟨he.supp_subset hp,
        fun hb => (Finset.mem_sdiff.mp hb).2 (Nat.mem_primesLE.mpr ⟨hp_le_yi, hpr⟩)⟩
      exact isSmooth_mono (Finset.singleton_subset_iff.mpr hp_er) (isSmooth_pow_prime hpr _)
  have hShi_er : S_hi ⊆ erasePrimes X θ i := fun p hp =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1, fun hb => (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hb).1⟩
  have hSlo_er : S_lo ⊆ erasePrimes X θ i := fun p hp =>
    Finset.mem_sdiff.mpr ⟨hSlo_sub hp, fun hb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_sdiff.mp hp).1⟩
  have hZi_sm : IsSmooth (erasePrimes X θ i) Zi := by
    dsimp only [Zi, ZWin, ci, cWin, Li, LWin]
    simpa [Finset.union_self] using isSmooth_mul
      (isSmooth_mono hShi_er (restrictSmooth_isSmooth hShi_p m))
      (isSmooth_mono hSlo_er (restrictSmooth_isSmooth hSlo_p (n + c)))
  have hZiBe_sm : IsSmooth (erasePrimes X θ i) (Zi * e.Be) := by
    simpa [Finset.union_self] using isSmooth_mul hZi_sm hBe_sm
  have hZi_fac0 : ∀ p ∈ e.supp, Zi.factorization p = 0 := fun p hp => by
    apply Nat.factorization_eq_zero_of_not_dvd; intro hd
    have hpr := (Nat.mem_primesLE.mp (he.supp_subset hp)).2
    have hpd : p ∣ e.De := (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp (he.spec_of_mem hp).2.1)).trans (Finset.dvd_prod_of_mem _ hp)
    exact hpr.not_dvd_one (hcop_Zi_ue.gcd_eq_one ▸ Nat.dvd_gcd hd (hpd.trans (dvd_mul_left _ _)))
  have hZiBe_fac : ∀ p ∈ e.supp, (Zi * e.Be).factorization p = e.rOf p := fun p hp => by
    rw [Nat.factorization_mul (by omega : Zi ≠ 0) he.Be_pos.ne', add_apply, hZi_fac0 p hp, zero_add, factorization_Be he, if_pos hp]
  have hci_eq : ci = restrictSmooth S_hi (Zi * e.Be) := by
    apply Nat.eq_of_factorization_eq (by omega) (restrictSmooth_pos hShi_p _).ne'
    intro p
    change (restrictSmooth S_hi m).factorization p = (restrictSmooth S_hi (Zi * e.Be)).factorization p
    rw [factorization_restrictSmooth hShi_p, factorization_restrictSmooth hShi_p]
    split_ifs with hp
    · rw [Nat.factorization_mul (by omega : Zi ≠ 0) he.Be_pos.ne',
        show Zi = restrictSmooth S_hi m * restrictSmooth S_lo (n + c) from rfl,
        Nat.factorization_mul (restrictSmooth_pos hShi_p m).ne' (restrictSmooth_pos hSlo_p (n + c)).ne',
        add_apply, add_apply, factorization_restrictSmooth hShi_p,
        factorization_restrictSmooth hSlo_p]
      simp only [hp, Finset.disjoint_left.mp hdisj_hl hp, ↓reduceIte, add_zero]
      have hBe0 : e.Be.factorization p = 0 := by
        rw [factorization_Be he]; split_ifs with hpE
        · have hp_gt : yScale X θ (i - 1) < (p : ℝ) := by
            by_contra hle; push Not at hle
            exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, hShi_p p hp⟩)
          exact (he.rOf_eq_zero_of_gt_L5 hpE (hX.hL5_lt_yJ.trans_le ((yScale_anti (X := X) hX1 hθ0 (by omega)).trans hp_gt.le))).1
        · rfl
      rw [hBe0, add_zero]
    · rfl
  have hLi_eq : Li = restrictSmooth S_lo (Zi * e.Be) := by
    apply Nat.eq_of_factorization_eq (by omega) (restrictSmooth_pos hSlo_p _).ne'
    intro p
    change (restrictSmooth S_lo (n + c)).factorization p = (restrictSmooth S_lo (Zi * e.Be)).factorization p
    rw [factorization_restrictSmooth hSlo_p, factorization_restrictSmooth hSlo_p]
    split_ifs with hp
    · rw [Nat.factorization_mul (by omega : Zi ≠ 0) he.Be_pos.ne',
        show Zi = restrictSmooth S_hi m * restrictSmooth S_lo (n + c) from rfl,
        Nat.factorization_mul (restrictSmooth_pos hShi_p m).ne' (restrictSmooth_pos hSlo_p (n + c)).ne',
        add_apply, add_apply, factorization_restrictSmooth hShi_p,
        factorization_restrictSmooth hSlo_p, factorization_Be he]
      have hpE : p ∉ e.supp := (Finset.mem_sdiff.mp hp).2
      dsimp only [e] at hpE
      simp only [hp, Finset.disjoint_right.mp hdisj_hl hp, hpE, ↓reduceIte, zero_add, add_zero]
    · rfl
  have hBe_dvd' : e.Be ∣ n + c := by
    rw [← Nat.factorization_le_iff_dvd he.Be_pos.ne' (by omega)]
    intro p; rw [factorization_Be he]; split_ifs with hp
    · have hsp := he.spec_of_mem hp
      have hpr := (Nat.mem_primesLE.mp (he.supp_subset hp)).2
      exact ((cong_prime_pow_iff hpr hsp.2.1 hsp.2.2.1).mp (hcong p hp)).2.1.ge
    · exact Nat.zero_le _
  have hZiBe_dvd : Zi * e.Be ∣ n + c :=
    (hcop_Zi_ue.coprime_dvd_right (dvd_mul_right e.Be e.De)).mul_dvd_of_dvd_of_dvd hZi_dvd hBe_dvd'
  exact ⟨he, hci_pos, hLi_pos, hZi_pos, hci_dvd_m, hLi_dvd, hZi_dvd, hcop_Zi_ue, hZiBe_sm, hZiBe_fac,
    hci_eq, hLi_eq, Nat.le_of_dvd (by omega) hZiBe_dvd⟩

/-- Deterministic comparison `(6b)` at a fixed regular window `1 ≤ i ≤ J`, `σ ∈ sigmaSet X k`,
`ζ : LowUnit X`, and erased-block value `v : ℕ`. -/
theorem compare_6b_pointwise {k C s₀ X c i v : ℕ} {α θ : ℝ} {b : UnitTuple → ℕ → Bool}
    {σ : UnitTuple} {ζ : LowUnit X}
    (hX : GoodX k C α θ s₀ X) (hc : 1 ≤ c) (hb : IsValidTest X k b)
    (hi1 : 1 ≤ i) (hiJ : i ≤ JBlocks X θ) :
    nuX X (fun n => ∃ hn : hitsCond2 X k C c b n,
      isRegWin X θ i (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) n ∧
      sigmaOf X (chooseTuple X k C c b n) = σ ∧
      zetaOf X (n + c) (by omega) = ζ ∧
      ZWin X θ i (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) *
        (chooseTuple X k C c b n).Be = v) ≤
      if IsSmooth (erasePrimes X θ i) v ∧ ∀ p ∈ σ.supp, v.factorization p = σ.rOf p then
        ENNReal.ofReal (c6bConst k / ((Nat.totient (GMod X) : ℝ) * (σ.Dplus X : ℝ))) *
          geoWeight (erasePrimes X θ i) v
      else 0 := by
  set E_pred : ℕ → Prop := fun n => ∃ hn : hitsCond2 X k C c b n,
    isRegWin X θ i (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) n ∧
    sigmaOf X (chooseTuple X k C c b n) = σ ∧
    zetaOf X (n + c) (by omega) = ζ ∧
    ZWin X θ i (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) *
      (chooseTuple X k C c b n).Be = v
  set S_all := (Finset.Icc 1 X).filter E_pred
  by_cases hSne : S_all.Nonempty
  · obtain ⟨n_s, hn_s⟩ := hSne
    obtain ⟨hnn_s, hreg_s, hsig_s, hζ_s, hv_s⟩ := (Finset.mem_filter.mp hn_s).2
    obtain ⟨he_s, hci_s_pos, hLi_s_pos, hZi_s_pos, _, _, _, hcop_s, hv_sm_s, hv_fac_s, hci_s_eq, hLi_s_eq, _⟩ :=
      ZWin_props hX hc hi1 hiJ hb hnn_s
    set e_s := chooseTuple X k C c b n_s
    set ci_s := cWin X θ i (maxMatch X k C c b n_s)
    set Li_s := LWin X θ i e_s (n_s + c)
    set Zi_s := ZWin X θ i e_s (maxMatch X k C c b n_s) (n_s + c)
    have hsf_s := sigmaOf_fields he_s
    have hv_sm : IsSmooth (erasePrimes X θ i) v := hv_s ▸ hv_sm_s
    have hv_fac : ∀ p ∈ σ.supp, v.factorization p = σ.rOf p := fun p hp => by
      rw [← hsig_s, hsf_s.1] at hp; rw [← hv_s, ← hsig_s, hsf_s.2.1 p]; exact hv_fac_s p hp
    rw [if_pos ⟨hv_sm, hv_fac⟩]
    have hDp_eq : σ.Dplus X = e_s.Dplus X := by rw [← hsig_s, hsf_s.2.2.2.2]
    have hDp_pos : 0 < e_s.Dplus X :=
      Finset.prod_pos fun _ hp => pow_pos (Nat.mem_primesLE.mp (he_s.supp_subset (Finset.mem_filter.mp hp).1)).2.pos _
    have hX1 : 1 ≤ X := by have := hX.hX; omega
    have hθ0 := hX.hθ0.le; have hθ1 := hX.θ_lt_one.le
    have hyi_ge_yJ : yScale X θ (JBlocks X θ) ≤ yScale X θ i := yScale_anti (X := X) hX1 hθ0 hiJ
    have hyi_pos : 0 < yScale X θ i := yScale_pos X θ i
    have hyi_ge2 : (2 : ℝ) ≤ yScale X θ i := hX.yJ_ge_two.trans hyi_ge_yJ
    have hlyi_ge : (800000 : ℝ) ≤ Real.log (yScale X θ i) :=
      hX.log_yJ_ge.trans (Real.log_le_log (yScale_pos _ _ _) hyi_ge_yJ)
    have hL_pos := hX.logX_pos
    have hL5k_le_yi : (logX X) ^ (5 * k) ≤ yScale X θ i := by
      have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hX.hC
      have hnn : 0 ≤ (logX X) ^ (5 * k) := pow_nonneg (le_of_lt (show 0 < logX X from hL_pos)) _
      exact (by nlinarith only [hC1, hnn, hX.hL5k_lt_yJ] : (logX X) ^ (5 * k) ≤ yScale X θ (JBlocks X θ)).trans hyi_ge_yJ
    have huniq : ∀ n (hnn : hitsCond2 X k C c b n),
        sigmaOf X (chooseTuple X k C c b n) = σ →
        ZWin X θ i (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) * (chooseTuple X k C c b n).Be = v →
        cWin X θ i (maxMatch X k C c b n) = ci_s ∧
        LWin X θ i (chooseTuple X k C c b n) (n + c) = Li_s ∧
        ZWin X θ i (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) = Zi_s ∧
        (chooseTuple X k C c b n).Be = e_s.Be ∧
        (chooseTuple X k C c b n).Dplus X = e_s.Dplus X := by
      intro n hnn hsign hvn
      obtain ⟨hen, _, _, _, _, _, _, _, _, _, hcin, hLin, _⟩ := ZWin_props hX hc hi1 hiJ hb hnn
      have hsfn := sigmaOf_fields hen
      have hsupp : (chooseTuple X k C c b n).supp = e_s.supp := by rw [← hsfn.1, hsign, ← hsig_s, hsf_s.1]
      have hBe : (chooseTuple X k C c b n).Be = e_s.Be := by rw [← hsfn.2.2.2.1, hsign, ← hsig_s, hsf_s.2.2.2.1]
      have hDp : (chooseTuple X k C c b n).Dplus X = e_s.Dplus X := by rw [← hsfn.2.2.2.2, hsign, hDp_eq]
      have hci : cWin X θ i (maxMatch X k C c b n) = ci_s := by rw [hcin, hvn, hci_s_eq, hv_s]
      have hLi : LWin X θ i (chooseTuple X k C c b n) (n + c) = Li_s := by rw [hLin, hvn, hsupp, hLi_s_eq, hv_s]
      exact ⟨hci, hLi, by show cWin X θ i (maxMatch X k C c b n) * LWin X θ i (chooseTuple X k C c b n) (n + c) = ci_s * Li_s; rw [hci, hLi], hBe, hDp⟩
    set Qbase : ℕ := ci_s * e_s.Be * e_s.Dplus X
    have hQbase_pos : 0 < Qbase := Nat.mul_pos (Nat.mul_pos hci_s_pos he_s.Be_pos) hDp_pos
    let a_hi : ℕ := ⌊2 * ((RConst * RConst + 1 : ℕ) : ℝ) * Real.log (yScale X θ i)⌋₊ + 1
    have hcov : nuX X E_pred ≤ ∑ a ∈ Finset.Icc 0 a_hi,
        nuX X (fun n => E_pred n ∧ 2 ^ a * Qbase ≤ n ∧ n < 2 ^ (a + 1) * Qbase) := by
      refine (nuX_mono fun n _ _ hEn => ?_).trans (nuX_exists_le _ _)
      rcases hEn with ⟨hnn, hregn, hsign, hζn, hvn⟩
      obtain ⟨hcin, _, _, hBen, hDpn⟩ := huniq n hnn hsign hvn
      obtain ⟨hen, _, _, _⟩ := chooseTuple_maxMatch_spec hb hnn
      set en := chooseTuple X k C c b n
      have hDm_pos : 1 ≤ en.Dminus X := Nat.one_le_iff_ne_zero.mpr (by
        have h := hen.De_pos; rw [UnitTuple.De_eq_Dminus_mul_Dplus] at h; exact (Nat.pos_of_mul_pos_right h).ne')
      have hcu_eq : ci_s * en.ue = Qbase * en.Dminus X := by
        dsimp [Qbase]; rw [show en.ue = en.Be * en.De from rfl, UnitTuple.De_eq_Dminus_mul_Dplus, hBen, hDpn]; ring
      have hQ_le_n : Qbase ≤ n := by
        have h1 := hregn.1; rw [hcin, hcu_eq] at h1
        have hyB : (1 : ℝ) ≤ (yScale X θ i) ^ B1Const := one_le_pow₀ (by linarith only [hyi_ge2])
        have hDm1 : (1 : ℝ) ≤ en.Dminus X := by exact_mod_cast hDm_pos
        have hQr : (Qbase : ℝ) ≤ (n : ℝ) := by
          push_cast at h1
          have : (Qbase : ℝ) * 1 ≤ (Qbase : ℝ) * (en.Dminus X : ℝ) := mul_le_mul_of_nonneg_left hDm1 (Nat.cast_nonneg _)
          nlinarith only [hyB, this, h1, Nat.cast_nonneg (α := ℝ) Qbase]
        exact_mod_cast hQr
      let a := Nat.log 2 (n / Qbase)
      have ha1 : 2 ^ a ≤ n / Qbase := Nat.pow_log_le_self 2 (Nat.div_pos hQ_le_n hQbase_pos).ne'
      have ha2 : n / Qbase < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have ha_hi_le : a ≤ a_hi := by
        have h2 := hregn.2.1; rw [hcin, hcu_eq] at h2
        have hDm_le := hen.Dminus_le_L5k (by change 2 ≤ logX X; linarith only [hX.hL_ge])
        have hy_prev : yScale X θ (i - 1) = (yScale X θ i) ^ RConst := by
          have := yScale_eq_pow_R X θ (i - 1); rwa [Nat.sub_add_cancel hi1] at this
        have h2a_le : ((2 ^ a : ℕ) : ℝ) ≤ (yScale X θ i) ^ (RConst * RConst + 1) := by
          have hn_ge : ((2 ^ a : ℕ) : ℝ) * (Qbase : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (Nat.le_div_iff_mul_le hQbase_pos).mp ha1
          have hpow_eq : (yScale X θ (i - 1)) ^ RConst * (en.Dminus X : ℝ) ≤ (yScale X θ i) ^ (RConst * RConst + 1) := by
            rw [hy_prev, ← pow_mul, pow_succ]
            exact mul_le_mul_of_nonneg_left (hDm_le.trans hL5k_le_yi) (pow_nonneg hyi_pos.le _)
          push_cast at h2
          have hQp : (0 : ℝ) < Qbase := by exact_mod_cast hQbase_pos
          nlinarith only [hn_ge, h2, hpow_eq, hQp]
        have hl := Real.log_le_log (by exact_mod_cast pow_pos (by norm_num : 0 < 2) a) h2a_le
        rw [Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hl
        have ha_r : (a : ℝ) ≤ 2 * ((RConst * RConst + 1 : ℕ) : ℝ) * Real.log (yScale X θ i) := by
          nlinarith only [hl, Erdos25SdnbeModel.half_le_log_two, Nat.cast_nonneg (α := ℝ) a]
        exact (Nat.le_floor ha_r).trans (Nat.le_succ _)
      exact ⟨a, Finset.mem_Icc.mpr ⟨Nat.zero_le a, ha_hi_le⟩, ⟨hnn, hregn, hsign, hζn, hvn⟩,
        (Nat.le_div_iff_mul_le hQbase_pos).mp ha1, (Nat.div_lt_iff_lt_mul hQbase_pos).mp ha2⟩
    have hdyad : ∀ a ∈ Finset.Icc 0 a_hi,
        nuX X (fun n => E_pred n ∧ 2 ^ a * Qbase ≤ n ∧ n < 2 ^ (a + 1) * Qbase) ≤
          ENNReal.ofReal (12 * (2 : ℝ) ^ k /
            ((Nat.totient (GMod X) : ℝ) * (e_s.Dplus X : ℝ) * (v : ℝ) * Real.log (X : ℝ) * Real.log (yScale X θ i))) := by
      intro a _
      set Da := (Finset.Icc 1 X).filter fun n => E_pred n ∧ 2 ^ a * Qbase ≤ n ∧ n < 2 ^ (a + 1) * Qbase
      by_cases hDne : Da.Nonempty
      · obtain ⟨n₀, hn₀⟩ := hDne
        rcases (Finset.mem_filter.mp hn₀).2 with ⟨⟨hnn0, hreg0, hsig0, _, hv0⟩, _, hlt0⟩
        obtain ⟨hci0, hLi0, _, hBe0, hDp0⟩ := huniq n₀ hnn0 hsig0 hv0
        obtain ⟨he0, _, _, _⟩ := chooseTuple_maxMatch_spec hb hnn0
        set e0 := chooseTuple X k C c b n₀
        have hDm0_pos : 1 ≤ e0.Dminus X := Nat.one_le_iff_ne_zero.mpr (by
          have h := he0.De_pos; rw [UnitTuple.De_eq_Dminus_mul_Dplus] at h; exact (Nat.pos_of_mul_pos_right h).ne')
        have hQ_le_cu : Qbase ≤ cWin X θ i (maxMatch X k C c b n₀) * e0.ue := by
          rw [hci0, show e0.ue = e0.Be * e0.De from rfl, UnitTuple.De_eq_Dminus_mul_Dplus, hBe0, hDp0]
          calc Qbase = ci_s * e_s.Be * e_s.Dplus X * 1 := (mul_one _).symm
            _ ≤ _ := Nat.mul_le_mul_left _ hDm0_pos
            _ = _ := by ring
        have hQp : (0 : ℝ) < Qbase := by exact_mod_cast hQbase_pos
        have hlt0_r : (n₀ : ℝ) < ((2 ^ (a + 1) : ℕ) : ℝ) * (Qbase : ℝ) := by exact_mod_cast hlt0
        have h2a1_gt_yB : (yScale X θ i) ^ B1Const < ((2 ^ (a + 1) : ℕ) : ℝ) := by
          have h1 := hreg0.1
          have h2 : (yScale X θ i) ^ B1Const * (Qbase : ℝ) ≤ (n₀ : ℝ) :=
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hQ_le_cu) (pow_nonneg hyi_pos.le _)).trans h1
          nlinarith only [h2, hlt0_r, hQp]
        have hLi_sq_lt : (Li_s : ℝ) ^ 2 < ((2 ^ (a + 1) : ℕ) : ℝ) := by
          have h1 := hreg0.2.2; rw [hLi0] at h1
          have h2 : (Li_s : ℝ) ^ 2 * (Qbase : ℝ) ≤ (n₀ : ℝ) :=
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hQ_le_cu) (sq_nonneg _)).trans h1
          nlinarith only [h2, hlt0_r, hQp]
        set Z := ⌊yScale X θ i⌋₊
        have hZ2 : 2 ≤ Z := Nat.le_floor hyi_ge2
        have hZ_le_y : (Z : ℝ) ≤ yScale X θ i := Nat.floor_le hyi_pos.le
        have hG_pos := GMod_pos X
        have hLGZ_le : Li_s * GMod X * Z ^ B0Const ≤ 2 ^ a := by
          have hsq : ((Li_s * GMod X * Z ^ B0Const : ℕ) : ℝ) ^ 2 ≤ ((2 ^ a : ℕ) : ℝ) ^ 2 := by
            push_cast
            have hG2 : (GMod X : ℝ) ^ 2 ≤ yScale X θ i := by
              have h4 := hX.GMod_pow_four_le_yJ.trans hyi_ge_yJ
              have hG1 : (1 : ℝ) ≤ GMod X := by exact_mod_cast hG_pos
              have : (GMod X : ℝ) ^ 2 ≤ (GMod X : ℝ) ^ 4 := pow_le_pow_right₀ hG1 (by norm_num)
              exact this.trans h4
            have hZ2B : (Z : ℝ) ^ (2 * B0Const) ≤ (yScale X θ i) ^ (2 * B0Const) := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_le_y _
            have h2a_gt : 4 * (yScale X θ i) ^ (2 * B0Const + 1) ≤ ((2 ^ a : ℕ) : ℝ) := by
              have hpow_le : (yScale X θ i) ^ (2 * B0Const + 4) ≤ (yScale X θ i) ^ B1Const :=
                pow_le_pow_right₀ (by linarith only [hyi_ge2]) (by unfold B0Const B1Const; omega)
              have h8 : (8 : ℝ) ≤ (yScale X θ i) ^ 3 := by
                calc (8 : ℝ) = 2 ^ 3 := by norm_num
                  _ ≤ _ := pow_le_pow_left₀ (by norm_num) hyi_ge2 3
              have h2a1 : ((2 ^ (a + 1) : ℕ) : ℝ) = 2 * ((2 ^ a : ℕ) : ℝ) := by push_cast; ring
              have hsplit : (yScale X θ i) ^ (2 * B0Const + 4) = (yScale X θ i) ^ 3 * (yScale X θ i) ^ (2 * B0Const + 1) := by
                rw [← pow_add]; congr 1
              have hnn : 0 ≤ (yScale X θ i) ^ (2 * B0Const + 1) := pow_nonneg hyi_pos.le _
              nlinarith only [h2a1_gt_yB, hpow_le, h8, h2a1, hsplit, hnn]
            have h2a1 : ((2 ^ (a + 1) : ℕ) : ℝ) = 2 * ((2 ^ a : ℕ) : ℝ) := by push_cast; ring
            calc ((Li_s : ℝ) * (GMod X : ℝ) * (Z : ℝ) ^ B0Const) ^ 2
                = (Li_s : ℝ) ^ 2 * ((GMod X : ℝ) ^ 2 * (Z : ℝ) ^ (2 * B0Const)) := by rw [pow_mul]; ring
              _ ≤ ((2 ^ (a + 1) : ℕ) : ℝ) * (yScale X θ i) ^ (2 * B0Const + 1) := by
                  refine mul_le_mul hLi_sq_lt.le ?_ (by positivity) (by positivity)
                  rw [show (yScale X θ i) ^ (2 * B0Const + 1) = yScale X θ i * (yScale X θ i) ^ (2 * B0Const) from pow_succ' _ _]
                  exact mul_le_mul hG2 hZ2B (by positivity) hyi_pos.le
              _ ≤ (2 * ((2 ^ a : ℕ) : ℝ)) * (((2 ^ a : ℕ) : ℝ) / 4) := by
                  rw [h2a1]; exact mul_le_mul_of_nonneg_left (by linarith only [h2a_gt]) (by positivity)
              _ ≤ ((2 ^ a : ℕ) : ℝ) ^ 2 := by nlinarith only [sq_nonneg ((2 ^ a : ℕ) : ℝ)]
              _ = (2 ^ a) ^ 2 := by push_cast; rfl
          exact_mod_cast le_of_pow_le_pow_left₀ (by norm_num) (Nat.cast_nonneg _) hsq
        set P := (Nat.primesLE Z \ lowPrimes X) \ e_s.supp
        set step := e_s.Be * e_s.Dplus X * GMod X
        let H := 2 ^ a / (Li_s * GMod X) + 1
        have hstep_pos : 0 < step := by have := he_s.Be_pos; positivity
        have hP_sub : P ⊆ Nat.primesLE Z := Finset.sdiff_subset.trans Finset.sdiff_subset
        have hcop_step : ∀ p ∈ P, Nat.Coprime step p := fun p hp => by
          rcases Finset.mem_sdiff.mp hp with ⟨hp1, hpE⟩
          rcases Finset.mem_sdiff.mp hp1 with ⟨hpZ, hpw⟩
          have hpr := (Nat.mem_primesLE.mp hpZ).2
          have h1 := (prime_coprime_ue he_s hpr hpE).symm.coprime_dvd_left (dvd_mul_right e_s.Be e_s.De)
          have h2 := (prime_coprime_ue he_s hpr hpE).symm.coprime_dvd_left
            (show e_s.Dplus X ∣ e_s.ue from (Finset.prod_dvd_prod_of_subset _ _ (fun q => q ^ e_s.dOf q) (Finset.filter_subset _ _)).trans (dvd_mul_left e_s.De e_s.Be))
          have h3 : Nat.Coprime (GMod X) p := by
            rw [Nat.coprime_comm, hpr.coprime_iff_not_dvd]; intro hd
            rcases prime_dvd_finset_prod hpr hd with ⟨q, hq, hqp⟩
            exact hpw ((Nat.prime_dvd_prime_iff_eq hpr (Nat.mem_primesLE.mp hq).2).mp (hpr.dvd_of_dvd_pow hqp) ▸ hq)
          exact (h1.mul_left h2).mul_left h3
        have hwZ : wScale X ≤ Z := Nat.le_floor (by linarith only [hX.hw_lt_yJ, hyi_ge_yJ])
        have hlow_fac : ∀ n ∈ Da, ∀ p ∈ lowPrimes X, (n + c).factorization p = v.factorization p := by
          intro n hn p hpL
          rcases (Finset.mem_filter.mp hn).2.1 with ⟨hnn, _, hsign, _, hvn⟩
          obtain ⟨hen, hcongn, _, _⟩ := chooseTuple_maxMatch_spec hb hnn
          obtain ⟨_, hcin, hLin, hZin, _, _, _, _, _, _, _, _, _⟩ := ZWin_props hX hc hi1 hiJ hb hnn
          set en := chooseTuple X k C c b n
          have hpr := (Nat.mem_primesLE.mp hpL).2
          have hpw := (Nat.mem_primesLE.mp hpL).1
          rw [← hvn, Nat.factorization_mul (by omega) hen.Be_pos.ne', add_apply]
          unfold ZWin; rw [Nat.factorization_mul (by omega) (by omega), add_apply]
          have hc0 : (cWin X θ i (maxMatch X k C c b n)).factorization p = 0 := by
            rw [cWin, factorization_restrictSmooth (fun _ hq => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hq).1).2), if_neg]
            intro hmem
            have hp_le_prev : p ≤ ⌊yScale X θ (i - 1)⌋₊ := (hpw.trans hwZ).trans (Nat.floor_mono (yScale_anti (X := X) hX1 hθ0 (by omega)))
            exact (Finset.mem_sdiff.mp hmem).2 (Nat.mem_primesLE.mpr ⟨hp_le_prev, hpr⟩)
          rw [hc0, zero_add]
          by_cases hpE : p ∈ en.supp
          · have hsp := hen.spec_of_mem hpE
            have hL0 : (LWin X θ i en (n + c)).factorization p = 0 := by
              rw [LWin, factorization_restrictSmooth (fun _ hq => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hq).1).2),
                if_neg (fun h => (Finset.mem_sdiff.mp h).2 hpE)]
            rw [hL0, zero_add, factorization_Be hen, if_pos hpE]
            exact ((cong_prime_pow_iff hpr hsp.2.1 hsp.2.2.1).mp (hcongn p hpE)).2.1
          · rw [factorization_Be hen, if_neg hpE, add_zero, LWin,
              factorization_restrictSmooth (fun _ hq => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hq).1).2),
              if_pos (Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpw.trans hwZ, hpr⟩, hpE⟩)]
        have hstep_dvd : ∀ n₁ ∈ Da, ∀ n₂ ∈ Da, n₁ ≤ n₂ → Zi_s * step ∣ n₂ - n₁ := by
          intro n₁ hn₁ n₂ hn₂ h12
          rcases (Finset.mem_filter.mp hn₁).2.1 with ⟨hnn1, _, hsig1, hz1, hv1⟩
          rcases (Finset.mem_filter.mp hn₂).2.1 with ⟨hnn2, _, hsig2, hz2, hv2⟩
          obtain ⟨he1, hcg1, _, _⟩ := chooseTuple_maxMatch_spec hb hnn1
          obtain ⟨he2, hcg2, _, _⟩ := chooseTuple_maxMatch_spec hb hnn2
          obtain ⟨_, _, _, hZi1, _, _, hd1, hcop1, _, _, _, _, _⟩ := ZWin_props hX hc hi1 hiJ hb hnn1
          obtain ⟨_, _, _, _, _, _, hd2, _, _, _, _, _, _⟩ := ZWin_props hX hc hi1 hiJ hb hnn2
          obtain ⟨_, _, hZ1_eq, hB1_eq, hD1_eq⟩ := huniq n₁ hnn1 hsig1 hv1
          obtain ⟨_, _, hZ2_eq, _, _⟩ := huniq n₂ hnn2 hsig2 hv2
          have hd := step_dvd_long he1 he2 (hsig1.trans hsig2.symm)
            hZi1 hcop1 h12 hc hd1 (by rwa [hZ1_eq, ← hZ2_eq]) hcg1 hcg2
            (fun p hpL => by rw [hlow_fac n₁ hn₁ p hpL, ← hv1])
            (fun p hpL => by rw [hlow_fac n₂ hn₂ p hpL, ← hv1])
            hz1 hz2
          rw [hZ1_eq, hB1_eq, hD1_eq] at hd
          simpa [step, mul_assoc] using hd
        have hrough : ∀ n ∈ Da, ∀ p ∈ P, ¬ p * Zi_s ∣ n + c := by
          intro n hn p hp hdvd
          rcases Finset.mem_sdiff.mp hp with ⟨hp1, hpE⟩
          rcases Finset.mem_sdiff.mp hp1 with ⟨hpZ, _⟩
          have hpr := (Nat.mem_primesLE.mp hpZ).2
          rcases (Finset.mem_filter.mp hn).2.1 with ⟨hnn, _, hsign, _, hvn⟩
          obtain ⟨hen, _, _, _⟩ := chooseTuple_maxMatch_spec hb hnn
          obtain ⟨_, _, hZ_eq, _, _⟩ := huniq n hnn hsign hvn
          have hpEn : p ∉ (chooseTuple X k C c b n).supp := by
            rwa [← (sigmaOf_fields hen).1, hsign, ← hsig_s, hsf_s.1]
          have hL_dvd : LWin X θ i (chooseTuple X k C c b n) (n + c) ∣ Zi_s := by
            rw [← hZ_eq]; exact dvd_mul_left _ _
          have hpL_dvd : p * LWin X θ i (chooseTuple X k C c b n) (n + c) ∣ n + c :=
            (Nat.mul_dvd_mul_left p hL_dvd).trans hdvd
          have hL_pos : 0 < LWin X θ i (chooseTuple X k C c b n) (n + c) :=
            restrictSmooth_pos (fun _ hq => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hq).1).2) (n + c)
          have hfac_le := (Nat.factorization_le_iff_dvd (Nat.mul_pos hpr.pos hL_pos).ne' (by omega)).mpr hpL_dvd p
          rw [Nat.factorization_mul hpr.pos.ne' hL_pos.ne', add_apply, hpr.factorization_self,
            LWin, factorization_restrictSmooth (fun _ hq => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hq).1).2),
            if_pos (Finset.mem_sdiff.mpr ⟨hpZ, hpEn⟩)] at hfac_le
          omega
        have hms_eq : Zi_s * step = Qbase * (Li_s * GMod X) := by
          dsimp [Zi_s, ZWin, step, Qbase]; ring
        have hsub_eq : 2 ^ (a + 1) * Qbase - 2 ^ a * Qbase = 2 ^ a * Qbase := by
          rw [pow_succ, mul_comm (2 ^ a) 2, two_mul, add_mul, Nat.add_sub_cancel]
        have hH_ge : (2 ^ (a + 1) * Qbase - 2 ^ a * Qbase) / (Zi_s * step) + 1 ≤ H := by
          rw [hsub_eq, hms_eq, Nat.mul_comm (2 ^ a) Qbase, Nat.mul_div_mul_left _ _ hQbase_pos]
        have hLG_pos : 0 < Li_s * GMod X := Nat.mul_pos hLi_s_pos hG_pos
        have hH_sieve : Z ^ B0Const ≤ H :=
          ((Nat.le_div_iff_mul_le hLG_pos).mpr (by rwa [mul_comm])).trans (Nat.le_succ _)
        have hcard := card_prog_sieve_le hZi_s_pos hstep_pos hZ2 hP_sub hcop_step
          (fun n hn => (Finset.mem_filter.mp hn).2.2) hstep_dvd
          (fun n hn => by
            rcases (Finset.mem_filter.mp hn).2.1 with ⟨hnn, _, hsign, _, hvn⟩
            obtain ⟨_, _, hZ_eq, _, _⟩ := huniq n hnn hsign hvn
            rw [← hZ_eq]; exact (ZWin_props hX hc hi1 hiJ hb hnn).2.2.2.2.2.2.1)
          hrough hH_ge hH_sieve
        have hH_le : (H : ℝ) ≤ 2 * ((2 ^ a : ℕ) : ℝ) / ((Li_s : ℝ) * (GMod X : ℝ)) := by
          have hq1 : 1 ≤ 2 ^ a / (Li_s * GMod X) := (Nat.le_div_iff_mul_le hLG_pos).mpr
            (by rw [one_mul]; exact (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans hLGZ_le)
          have hq_le : ((2 ^ a / (Li_s * GMod X) : ℕ) : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) / ((Li_s : ℝ) * (GMod X : ℝ)) := by
            rw [le_div_iff₀ (by exact_mod_cast hLG_pos)]
            exact_mod_cast Nat.div_mul_le_self (2 ^ a) (Li_s * GMod X)
          have h1_le : (1 : ℝ) ≤ ((2 ^ a / (Li_s * GMod X) : ℕ) : ℝ) := by exact_mod_cast hq1
          dsimp [H]; rw [Nat.cast_add, Nat.cast_one, mul_div_assoc]; linarith only [hq_le, h1_le]
        have hep_inv := eulerProdOf_low_sdiff_inv (E := e_s.supp) hwZ hZ2
        have hcardE : (2 : ℝ) ^ e_s.supp.card ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) he_s.supp_card_le
        have hlogZ_ge : Real.log (yScale X θ i) / 2 ≤ Real.log (Z : ℝ) := half_log_le_log_floor hyi_ge2
        have hlyi_pos : 0 < Real.log (yScale X θ i) := by linarith only [hlyi_ge]
        have hlogZ_inv : (Real.log (Z : ℝ))⁻¹ ≤ 2 / Real.log (yScale X θ i) := by
          rw [inv_le_iff_one_le_mul₀ (by linarith only [hlogZ_ge, hlyi_pos])]
          calc (1 : ℝ) = (2 / Real.log (yScale X θ i)) * (Real.log (yScale X θ i) / 2) := by field_simp [hlyi_pos.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_left hlogZ_ge (by positivity)
        have htot_eq := totient_GMod_eq X
        have htG_pos_r : (0 : ℝ) < Nat.totient (GMod X) := by exact_mod_cast GMod_pos_totient X
        have hcard_bd : (Da.card : ℝ) ≤
            (12 * (2 : ℝ) ^ k / ((Nat.totient (GMod X) : ℝ) * (Li_s : ℝ) * Real.log (yScale X θ i))) * ((2 ^ a : ℕ) : ℝ) := by
          rw [div_eq_mul_inv] at hcard
          have hstep_ep : (eulerProdOf P)⁻¹ ≤ (2 : ℝ) ^ k * eulerProd (wScale X) * (2 / Real.log (yScale X θ i)) := by
            calc (eulerProdOf P)⁻¹
                ≤ (2 : ℝ) ^ e_s.supp.card * (eulerProd (wScale X) / Real.log (Z : ℝ)) := hep_inv
              _ ≤ (2 : ℝ) ^ k * (eulerProd (wScale X) / Real.log (Z : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcardE (div_nonneg (eulerProd_pos _).le (by linarith only [hlogZ_ge, hlyi_pos]))
              _ = (2 : ℝ) ^ k * eulerProd (wScale X) * (Real.log (Z : ℝ))⁻¹ := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hlogZ_inv (mul_nonneg (by positivity) (eulerProd_pos _).le)
          calc (Da.card : ℝ)
              ≤ 3 * (H : ℝ) * (eulerProdOf P)⁻¹ := hcard
            _ ≤ 3 * (2 * ((2 ^ a : ℕ) : ℝ) / ((Li_s : ℝ) * (GMod X : ℝ))) *
                  ((2 : ℝ) ^ k * eulerProd (wScale X) * (2 / Real.log (yScale X θ i))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hH_le (by norm_num)) hstep_ep
                  (inv_nonneg.mpr (eulerProdOf_pos fun _ hp => (Nat.mem_primesLE.mp (hP_sub hp)).2).le) (by positivity)
            _ = (12 * (2 : ℝ) ^ k * (((GMod X : ℝ))⁻¹ * eulerProd (wScale X)) / ((Li_s : ℝ) * Real.log (yScale X θ i))) * ((2 ^ a : ℕ) : ℝ) := by ring
            _ = _ := by rw [htot_eq]; ring
        have hnu := nuX_le_card_mul (X := X)
          (E := fun n => E_pred n ∧ 2 ^ a * Qbase ≤ n ∧ n < 2 ^ (a + 1) * Qbase)
          (w := ENNReal.ofReal (((2 ^ a * Qbase : ℕ) : ℝ) * Real.log (X : ℝ))⁻¹)
          (fun n _ _ hn => ENNReal.ofReal_le_ofReal (inv_anti₀ (mul_pos (by exact_mod_cast Nat.mul_pos (pow_pos (by norm_num) a) hQbase_pos) hL_pos)
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.2.1) hL_pos.le)))
        have hDa_eq : ((Finset.Icc 1 X).filter fun n => E_pred n ∧ 2 ^ a * Qbase ≤ n ∧ n < 2 ^ (a + 1) * Qbase) = Da := rfl
        rw [hDa_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hnu
        refine hnu.trans (ENNReal.ofReal_le_ofReal ?_)
        have hv_eq_r : (v : ℝ) = (ci_s : ℝ) * (Li_s : ℝ) * (e_s.Be : ℝ) := by
          rw [← hv_s, show Zi_s = ci_s * Li_s from rfl]; push_cast; rfl
        have h2a_ne : ((2 ^ a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos (by norm_num : 0 < 2) a).ne'
        have hLi_ne : (Li_s : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hLi_s_pos)
        have hci_ne : (ci_s : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hci_s_pos)
        have hBe_ne : (e_s.Be : ℝ) ≠ 0 := by exact_mod_cast he_s.Be_pos.ne'
        have hDp_ne : (e_s.Dplus X : ℝ) ≠ 0 := by exact_mod_cast hDp_pos.ne'
        calc (Da.card : ℝ) * (((2 ^ a * Qbase : ℕ) : ℝ) * Real.log (X : ℝ))⁻¹
            ≤ ((12 * (2 : ℝ) ^ k / ((Nat.totient (GMod X) : ℝ) * (Li_s : ℝ) * Real.log (yScale X θ i))) * ((2 ^ a : ℕ) : ℝ)) *
                (((2 ^ a * Qbase : ℕ) : ℝ) * Real.log (X : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hcard_bd (inv_nonneg.mpr (by positivity))
          _ = _ := by
              rw [Nat.cast_mul, show (Qbase : ℝ) = (ci_s : ℝ) * (e_s.Be : ℝ) * (e_s.Dplus X : ℝ) by dsimp [Qbase]; push_cast; rfl, hv_eq_r]
              field_simp [h2a_ne, hLi_ne, hci_ne, hBe_ne, hDp_ne, htG_pos_r.ne', hL_pos.ne', hlyi_pos.ne']
      · exact (nuX_eq_zero fun n hn1 hnX h => hDne ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnX⟩, h⟩⟩).trans_le bot_le
    have hcard_Icc : (((Finset.Icc 0 a_hi).card : ℕ) : ℝ) ≤ 3 * (RConst : ℝ) * ((RConst : ℝ) + 1) * Real.log (yScale X θ i) := by
      rw [Nat.card_Icc, Nat.sub_zero]
      dsimp [a_hi]
      have hR2 : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
      have hfl := Nat.floor_le (show 0 ≤ 2 * ((RConst * RConst + 1 : ℕ) : ℝ) * Real.log (yScale X θ i) by positivity)
      push_cast at hfl ⊢
      nlinarith only [hfl, hR2, hlyi_ge]
    have hlyi_pos : 0 < Real.log (yScale X θ i) := by linarith only [hlyi_ge]
    calc nuX X E_pred
        ≤ ∑ _a ∈ Finset.Icc 0 a_hi, ENNReal.ofReal (12 * (2 : ℝ) ^ k /
            ((Nat.totient (GMod X) : ℝ) * (e_s.Dplus X : ℝ) * (v : ℝ) * Real.log (X : ℝ) * Real.log (yScale X θ i))) :=
          hcov.trans (Finset.sum_le_sum hdyad)
      _ = ENNReal.ofReal (((Finset.Icc 0 a_hi).card : ℕ) : ℝ) * ENNReal.ofReal _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal ((((Finset.Icc 0 a_hi).card : ℕ) : ℝ) * _) :=
          (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
      _ ≤ ENNReal.ofReal ((3 * (RConst : ℝ) * ((RConst : ℝ) + 1) * Real.log (yScale X θ i)) *
            (12 * (2 : ℝ) ^ k / ((Nat.totient (GMod X) : ℝ) * (e_s.Dplus X : ℝ) * (v : ℝ) * Real.log (X : ℝ) * Real.log (yScale X θ i)))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard_Icc (by positivity))
      _ ≤ ENNReal.ofReal (c6bConst k / ((Nat.totient (GMod X) : ℝ) * (σ.Dplus X : ℝ))) *
            ENNReal.ofReal (((v : ℝ) * eulerProd X)⁻¹) := by
          rw [← ENNReal.ofReal_mul (div_nonneg (c6bConst_pos k).le (by positivity))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hil := inv_logX_le_eulerProd (X := X) (by have := hX.hX; omega)
          rw [hDp_eq]; unfold c6bConst
          have hrew : (3 * (RConst : ℝ) * ((RConst : ℝ) + 1) * Real.log (yScale X θ i)) *
              (12 * (2 : ℝ) ^ k / ((Nat.totient (GMod X) : ℝ) * (e_s.Dplus X : ℝ) * (v : ℝ) * Real.log (X : ℝ) * Real.log (yScale X θ i))) =
              (36 * (RConst : ℝ) * ((RConst : ℝ) + 1) * (2 : ℝ) ^ k /
                ((Nat.totient (GMod X) : ℝ) * (e_s.Dplus X : ℝ) * (v : ℝ))) * (Real.log (X : ℝ))⁻¹ := by
            field_simp [hlyi_pos.ne']; ring
          rw [hrew]
          exact (mul_le_mul_of_nonneg_left hil (by positivity)).trans (le_of_eq (by rw [mul_inv]; ring))
      _ ≤ _ := mul_le_mul_right (inv_mul_eulerProd_le_geoWeight Finset.sdiff_subset hv_sm) _
  · have h0 : nuX X E_pred = 0 :=
      nuX_eq_zero fun n hn1 hnX h => hSne ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnX⟩, h⟩⟩
    rw [h0]; split_ifs <;> exact bot_le

/-! ### 5. Terminal comparison `(7)` (`j = J`, with Gap 1 direct counting) -/

/-- Kept opaque to `linarith`/`norm_num` to avoid expanding `2 ^ 201`. -/
def c7Small : ℕ := 2 ^ (2 * B0Const + 1) + 1

lemma c7Small_pos : 0 < c7Small := Nat.succ_pos _

noncomputable def c7Const (k C : ℕ) : ℝ :=
  12288 * ((c7Small : ℝ) * (C : ℝ) + 48 * (B0Const : ℝ) * (2 : ℝ) ^ k * (1 + Real.log (4 * (RConst : ℝ))))

lemma c7Const_pos (k C : ℕ) : 0 < c7Const k C := by
  unfold c7Const
  have h1 : (0 : ℝ) ≤ (c7Small : ℝ) * (C : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hB : (0 : ℝ) < B0Const := by unfold B0Const; norm_num
  have hR : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
  have hlog : 0 ≤ Real.log (4 * (RConst : ℝ)) := Real.log_nonneg (by linarith only [hR])
  positivity

/-- Deterministic comparison `(7)` at the terminal scale `j = J` for a fixed tuple `e` and value `v`. -/
theorem compare_7_pointwise {k C s₀ X c v : ℕ} {α θ : ℝ} {b : UnitTuple → ℕ → Bool}
    {e : UnitTuple}
    (hX : GoodX k C α θ s₀ X) (hc : 1 ≤ c) (hb : IsValidTest X k b) :
    nuX X (fun n => ∃ hn : hitsCond2 X k C c b n,
      markerJ X k C c θ b n = JBlocks X θ ∧
      chooseTuple X k C c b n = e ∧
      maxMatch X k C c b n * e.Be = v) ≤
      if IsValidTuple X k e ∧ IsSmooth (Nat.primesLE X) v ∧ ∀ p ∈ e.supp, v.factorization p = e.rOf p then
        ENNReal.ofReal (c7Const k C * (1 + loglogX X) / (e.De : ℝ)) *
          geoWeight (Nat.primesLE X) v
      else 0 := by
  set E_pred : ℕ → Prop := fun n => ∃ hn : hitsCond2 X k C c b n,
    markerJ X k C c θ b n = JBlocks X θ ∧
    chooseTuple X k C c b n = e ∧
    maxMatch X k C c b n * e.Be = v
  set S_all := (Finset.Icc 1 X).filter E_pred
  by_cases hSne : S_all.Nonempty
  · obtain ⟨n_s, hn_s⟩ := hSne
    obtain ⟨hnn_s, _, he_eq_s, hv_s⟩ := (Finset.mem_filter.mp hn_s).2
    obtain ⟨he_s, _, hm_s, _⟩ := chooseTuple_maxMatch_spec hb hnn_s
    rw [he_eq_s] at he_s hm_s
    set m_s := maxMatch X k C c b n_s
    have hBe_sm : IsSmooth (Nat.primesLE X) e.Be := by
      unfold UnitTuple.Be
      exact Finset.prod_induction _ (IsSmooth (Nat.primesLE X))
        (fun _ _ ha hb => by simpa [Finset.union_self] using isSmooth_mul ha hb) (isSmooth_one _)
        fun p hp => isSmooth_mono (Finset.singleton_subset_iff.mpr (he_s.supp_subset hp))
          (isSmooth_pow_prime (Nat.mem_primesLE.mp (he_s.supp_subset hp)).2 _)
    have hv_sm : IsSmooth (Nat.primesLE X) v := by
      rw [← hv_s]; simpa [Finset.union_self] using isSmooth_mul hm_s.1 hBe_sm
    have hv_fac : ∀ p ∈ e.supp, v.factorization p = e.rOf p := fun p hp => by
      have hm0 : m_s.factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd; intro hd
        have hpr := (Nat.mem_primesLE.mp (he_s.supp_subset hp)).2
        have hpd : p ∣ e.De := (dvd_pow_self p (by have := (he_s.spec_of_mem hp).2.1; omega)).trans (Finset.dvd_prod_of_mem _ hp)
        exact hpr.not_dvd_one (hm_s.2.1.gcd_eq_one ▸ Nat.dvd_gcd hd (hpd.trans (dvd_mul_left _ _)))
      rw [← hv_s, Nat.factorization_mul hm_s.1.1.ne' he_s.Be_pos.ne', add_apply, hm0, zero_add, factorization_Be he_s, if_pos hp]
    rw [if_pos ⟨he_s, hv_sm, hv_fac⟩]
    have hm_uniq : ∀ m' : ℕ, m' * e.Be = v → m' = m_s := fun m' h' =>
      Nat.eq_of_mul_eq_mul_right he_s.Be_pos (h'.trans hv_s.symm)
    set Qbase : ℕ := m_s * e.ue
    have hQbase_pos : 0 < Qbase := Nat.mul_pos hm_s.1.1 he_s.ue_pos
    have hQbase_eq : Qbase = v * e.De := by dsimp [Qbase]; rw [← hv_s]; unfold UnitTuple.ue; ring
    have hL_pos := hX.logX_pos
    set B2 : ℕ := 2 * B0Const + 1
    let a_hi : ℕ := ⌊2 * (RConst : ℝ) * Real.log (X : ℝ)⌋₊ + 1
    have hstep_all : ∀ n₁ n₂, E_pred n₁ → E_pred n₂ → n₁ ≤ n₂ → Qbase ∣ n₂ - n₁ := by
      intro n₁ n₂ ⟨h1, _, he1, hv1⟩ ⟨h2, _, he2, hv2⟩ h12
      obtain ⟨_, hcg1, hm1, _⟩ := chooseTuple_maxMatch_spec hb h1
      obtain ⟨_, hcg2, hm2, _⟩ := chooseTuple_maxMatch_spec hb h2
      rw [he1] at hcg1 hm1; rw [he2] at hcg2 hm2
      rw [hm_uniq _ hv1] at hm1; rw [hm_uniq _ hv2] at hm2
      exact step_dvd_short he_s hm1.1.1 hm1.2.1 h12 hm1.2.2.1 hm2.2.2.1 hcg1 hcg2
    have hsplit : nuX X E_pred ≤
        nuX X (fun n => E_pred n ∧ n < 2 ^ B2 * Qbase) +
        nuX X (fun n => E_pred n ∧ 2 ^ B2 * Qbase ≤ n) :=
      (nuX_mono fun n _ _ h => (lt_or_ge n (2 ^ B2 * Qbase)).imp (fun hl => ⟨h, hl⟩) (fun hg => ⟨h, hg⟩)).trans (nuX_or_le _ _)
    -- Part 1: small range `n < 2^B2 * Qbase` (Gap 1 direct counting)
    have hsmall : nuX X (fun n => E_pred n ∧ n < 2 ^ B2 * Qbase) ≤
        ENNReal.ofReal ((c7Small : ℝ) * (C : ℝ) / ((e.De : ℝ) * (v : ℝ) * Real.log (X : ℝ))) := by
      set Ssm := (Finset.Icc 1 X).filter fun n => E_pred n ∧ n < 2 ^ B2 * Qbase
      have hcard_sm : Ssm.card ≤ c7Small := by
        by_cases hne : Ssm.Nonempty
        · let n₀ := Ssm.min' hne
          have hn₀ : n₀ ∈ Ssm := Finset.min'_mem Ssm hne
          have hinj : Ssm.card ≤ (Finset.range c7Small).card := by
            refine Finset.card_le_card_of_injOn (fun n => (n - n₀) / Qbase) ?_ ?_
            · intro n hn
              have hlt : n < 2 ^ B2 * Qbase := (Finset.mem_filter.mp hn).2.2
              have hd : (n - n₀) / Qbase < 2 ^ B2 := (Nat.div_lt_iff_lt_mul hQbase_pos).mpr (by omega)
              exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_lt hd))
            · intro n₁ hn₁ n₂ hn₂ heq
              have h1 := Nat.mul_div_cancel' (hstep_all n₀ n₁ (Finset.mem_filter.mp hn₀).2.1 (Finset.mem_filter.mp hn₁).2.1 (Finset.min'_le _ _ hn₁))
              have h2 := Nat.mul_div_cancel' (hstep_all n₀ n₂ (Finset.mem_filter.mp hn₀).2.1 (Finset.mem_filter.mp hn₂).2.1 (Finset.min'_le _ _ hn₂))
              dsimp only at heq; rw [heq] at h1
              have := Finset.min'_le Ssm n₁ hn₁; have := Finset.min'_le Ssm n₂ hn₂; omega
          rwa [Finset.card_range] at hinj
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      have hnu := nuX_le_card_mul (X := X) (E := fun n => E_pred n ∧ n < 2 ^ B2 * Qbase)
        (w := ENNReal.ofReal ((C : ℝ) / ((Qbase : ℝ) * Real.log (X : ℝ))))
        (fun n hn1 _ hn => by
          obtain ⟨hnn, _, hen, hvn⟩ := hn.1
          obtain ⟨_, _, hmn, _⟩ := chooseTuple_maxMatch_spec hb hnn
          rw [hen, hm_uniq _ hvn] at hmn
          have hQCn : (Qbase : ℝ) ≤ (C : ℝ) * (n : ℝ) := by exact_mod_cast hmn.2.2.2.1
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
          have hQp : (0 : ℝ) < Qbase := by exact_mod_cast hQbase_pos
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos hn_pos hL_pos) (mul_pos hQp hL_pos)]
          nlinarith only [hQCn, hL_pos])
      have hS_eq : ((Finset.Icc 1 X).filter fun n => E_pred n ∧ n < 2 ^ B2 * Qbase) = Ssm := rfl
      rw [hS_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hnu
      refine hnu.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : (Ssm.card : ℝ) ≤ c7Small := Nat.cast_le.mpr hcard_sm
      have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg (Nat.cast_nonneg C) (mul_nonneg (Nat.cast_nonneg Qbase) hL_pos.le))
      refine h2.trans (le_of_eq ?_)
      rw [hQbase_eq, Nat.cast_mul]; ring
    -- Part 2: large range `2^B2 * Qbase ≤ n`
    have hcov : nuX X (fun n => E_pred n ∧ 2 ^ B2 * Qbase ≤ n) ≤
        ∑ a ∈ Finset.Icc B2 a_hi,
          nuX X (fun n => E_pred n ∧ 2 ^ a * Qbase ≤ n ∧ n < 2 ^ (a + 1) * Qbase) := by
      refine (nuX_mono fun n _ _ ⟨hEn, hge⟩ => ?_).trans (nuX_exists_le _ _)
      let a := Nat.log 2 (n / Qbase)
      have hq_ge : 2 ^ B2 ≤ n / Qbase := (Nat.le_div_iff_mul_le hQbase_pos).mpr hge
      have hq_pos : 0 < n / Qbase := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hq_ge
      have ha1 : 2 ^ a ≤ n / Qbase := Nat.pow_log_le_self 2 hq_pos.ne'
      have ha2 : n / Qbase < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have ha_lo : B2 ≤ a := Nat.le_log_of_pow_le (by norm_num) hq_ge
      have ha_hi_le : a ≤ a_hi := by
        obtain ⟨hnn, hjn, hen, hvn⟩ := hEn
        have hJ1 : 1 ≤ JBlocks X θ := le_trans (by omega) (le_trans (le_max_left 2 _) hX.hJ_ge)
        have hmj := (markerJ_spec X k C c θ b n).2.1 (by omega)
        rw [hjn, hen, hm_uniq _ hvn] at hmj
        have hy_prev_le : yScale X θ (JBlocks X θ - 1) ≤ (X : ℝ) ^ RConst := by
          have h1 : yScale X θ (JBlocks X θ - 1) ≤ (X : ℝ) :=
            (yScale_anti (X := X) (by have := hX.hX; omega) hX.hθ0.le (Nat.zero_le _)).trans
              (yScale_zero_le (by have := hX.hX; omega) hX.θ_lt_one.le)
          exact h1.trans (le_self_pow₀ (by exact_mod_cast (by have := hX.hX; omega : 1 ≤ X)) RConst_pos.ne')
        have h2a_le : ((2 ^ a : ℕ) : ℝ) ≤ (X : ℝ) ^ RConst := by
          have hn_ge : ((2 ^ a : ℕ) : ℝ) * (Qbase : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (Nat.le_div_iff_mul_le hQbase_pos).mp ha1
          have hQp : (0 : ℝ) < Qbase := by exact_mod_cast hQbase_pos
          have hmul : (Qbase : ℝ) * yScale X θ (JBlocks X θ - 1) ≤ (Qbase : ℝ) * (X : ℝ) ^ RConst :=
            mul_le_mul_of_nonneg_left hy_prev_le hQp.le
          nlinarith only [hn_ge, hmj, hmul, hQp]
        have hl := Real.log_le_log (by exact_mod_cast (pow_pos (by norm_num : 0 < 2) a)) h2a_le
        rw [Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hl
        have ha_r : (a : ℝ) ≤ 2 * (RConst : ℝ) * Real.log (X : ℝ) := by
          nlinarith only [hl, Erdos25SdnbeModel.half_le_log_two, Nat.cast_nonneg (α := ℝ) a]
        exact (Nat.le_floor ha_r).trans (Nat.le_succ _)
      exact ⟨a, Finset.mem_Icc.mpr ⟨ha_lo, ha_hi_le⟩, hEn,
        (Nat.le_div_iff_mul_le hQbase_pos).mp ha1, (Nat.div_lt_iff_lt_mul hQbase_pos).mp ha2⟩
    have hdyad : ∀ a ∈ Finset.Icc B2 a_hi,
        nuX X (fun n => E_pred n ∧ 2 ^ a * Qbase ≤ n ∧ n < 2 ^ (a + 1) * Qbase) ≤
          ENNReal.ofReal ((48 * (B0Const : ℝ) * (2 : ℝ) ^ k / ((e.De : ℝ) * (v : ℝ) * Real.log (X : ℝ))) * ((a : ℝ))⁻¹) := by
      intro a ha
      rcases Finset.mem_Icc.mp ha with ⟨hal, _⟩
      set Da := (Finset.Icc 1 X).filter fun n => E_pred n ∧ 2 ^ a * Qbase ≤ n ∧ n < 2 ^ (a + 1) * Qbase
      by_cases hDne : Da.Nonempty
      · set Z := 2 ^ (a / (2 * B0Const))
        have h2B0_pos : 1 ≤ 2 * B0Const := by unfold B0Const; omega
        have ha_big : 2 * B0Const ≤ a := by dsimp [B2] at hal; omega
        have ha_pos : 1 ≤ a := h2B0_pos.trans ha_big
        have hZ2 : 2 ≤ Z := Nat.le_self_pow (Nat.div_pos ha_big h2B0_pos).ne' 2
        have hZ_le_2a : Z ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self a _)
        have hZB0_le : Z ^ B0Const ≤ 2 ^ a := by
          dsimp [Z]; rw [← pow_mul]
          refine Nat.pow_le_pow_right (by norm_num) ?_
          rw [mul_comm, ← Nat.div_div_eq_div_mul]
          rw [mul_comm]; exact (Nat.div_mul_le_self (a / 2) B0Const).trans (Nat.div_le_self a 2)
        set P := Nat.primesLE Z \ e.supp
        let H := 2 ^ a + 1
        have hsub_eq : 2 ^ (a + 1) * Qbase - 2 ^ a * Qbase = 2 ^ a * Qbase := by
          rw [pow_succ, mul_comm (2 ^ a) 2, two_mul, add_mul, Nat.add_sub_cancel]
        have hcard := card_prog_sieve_le (S := Da) hm_s.1.1 he_s.ue_pos hZ2 Finset.sdiff_subset
          (fun p hp => (prime_coprime_ue he_s (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
            (Finset.mem_sdiff.mp hp).2).symm)
          (fun n hn => (Finset.mem_filter.mp hn).2.2)
          (fun n₁ hn₁ n₂ hn₂ h12 => hstep_all n₁ n₂ (Finset.mem_filter.mp hn₁).2.1 (Finset.mem_filter.mp hn₂).2.1 h12)
          (fun n hn => by
            obtain ⟨hnn, _, hen, hvn⟩ := (Finset.mem_filter.mp hn).2.1
            obtain ⟨_, _, hmn, _⟩ := chooseTuple_maxMatch_spec hb hnn
            rw [hen, hm_uniq _ hvn] at hmn; exact hmn.2.2.1)
          (fun n hn p hp => by
            rcases Finset.mem_filter.mp hn with ⟨hnI, ⟨hnn, _, hen, hvn⟩, hge_n, _⟩
            obtain ⟨_, _, _, hmaxn⟩ := chooseTuple_maxMatch_spec hb hnn
            rw [hen, hm_uniq _ hvn] at hmaxn
            rcases Finset.mem_sdiff.mp hp with ⟨hpZ, hpE⟩
            have hpr := (Nat.mem_primesLE.mp hpZ).2
            have hp_le := (Nat.mem_primesLE.mp hpZ).1
            have hpQ_le : p * Qbase ≤ n := (Nat.mul_le_mul_right Qbase (hp_le.trans hZ_le_2a)).trans hge_n
            have hpX : p ∈ Nat.primesLE X := Nat.mem_primesLE.mpr
              ⟨((Nat.le_mul_of_pos_right p hQbase_pos).trans hpQ_le).trans (Finset.mem_Icc.mp hnI).2, hpr⟩
            exact hmaxn p hpX hpE (hpQ_le.trans (Nat.le_mul_of_pos_left n hX.hC)))
          (H := H) (by rw [hsub_eq, Nat.mul_div_cancel _ hQbase_pos]) (hZB0_le.trans (Nat.le_succ _))
        have hH_le : (H : ℝ) ≤ 2 * ((2 ^ a : ℕ) : ℝ) := by
          have h1 : (1 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
          dsimp [H]; rw [Nat.cast_add, Nat.cast_one]; linarith only [h1]
        have hep_Z : Real.log (Z : ℝ) ≤ eulerProd Z := by
          have := (eulerProd_floor_bounds (y := (Z : ℝ)) (by exact_mod_cast hZ2)).1
          rwa [Nat.floor_natCast] at this
        have hep_sdiff : eulerProd Z / (2 : ℝ) ^ e.supp.card ≤ eulerProdOf P :=
          eulerProdOf_sdiff_ge (fun _ hp => (Nat.mem_primesLE.mp hp).2)
        have hZ_log_ge := log_two_pow_div_ge (a := a) (m := 2 * B0Const) h2B0_pos ha_big
        have hB0_pos : (0 : ℝ) < B0Const := by unfold B0Const; norm_num
        have ha_pos_r : (0 : ℝ) < a := by exact_mod_cast ha_pos
        have hlz : (a : ℝ) / (8 * (B0Const : ℝ)) ≤ Real.log (Z : ℝ) := by
          have heq : 4 * ((2 * B0Const : ℕ) : ℝ) = 8 * (B0Const : ℝ) := by push_cast; ring
          rwa [heq] at hZ_log_ge
        have hlz_pos : 0 < Real.log (Z : ℝ) := lt_of_lt_of_le (by positivity) hlz
        have hcardE : (2 : ℝ) ^ e.supp.card ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) he_s.supp_card_le
        have hep_inv : (eulerProdOf P)⁻¹ ≤ (2 : ℝ) ^ k * (8 * (B0Const : ℝ) / (a : ℝ)) := by
          have hlow : Real.log (Z : ℝ) / (2 : ℝ) ^ k ≤ eulerProdOf P :=
            ((div_le_div_of_nonneg_left hlz_pos.le (by positivity) hcardE).trans
              (div_le_div_of_nonneg_right hep_Z (by positivity))).trans hep_sdiff
          calc (eulerProdOf P)⁻¹ ≤ (Real.log (Z : ℝ) / (2 : ℝ) ^ k)⁻¹ := inv_anti₀ (by positivity) hlow
            _ = (2 : ℝ) ^ k * (Real.log (Z : ℝ))⁻¹ := by rw [inv_div, div_eq_mul_inv]
            _ ≤ _ := mul_le_mul_of_nonneg_left (by
                rw [inv_le_iff_one_le_mul₀ hlz_pos]
                calc (1 : ℝ) = (8 * (B0Const : ℝ) / (a : ℝ)) * ((a : ℝ) / (8 * (B0Const : ℝ))) := by field_simp [ha_pos_r.ne', hB0_pos.ne']
                  _ ≤ _ := mul_le_mul_of_nonneg_left hlz (by positivity)) (by positivity)
        have hcard_bd : (Da.card : ℝ) ≤ (48 * (B0Const : ℝ) * (2 : ℝ) ^ k * ((a : ℝ))⁻¹) * ((2 ^ a : ℕ) : ℝ) := by
          rw [div_eq_mul_inv] at hcard
          calc (Da.card : ℝ) ≤ 3 * (H : ℝ) * (eulerProdOf P)⁻¹ := hcard
            _ ≤ 3 * (2 * ((2 ^ a : ℕ) : ℝ)) * ((2 : ℝ) ^ k * (8 * (B0Const : ℝ) / (a : ℝ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hH_le (by norm_num)) hep_inv
                  (inv_nonneg.mpr (eulerProdOf_pos fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2).le) (by positivity)
            _ = _ := by ring
        have hnu := nuX_le_card_mul (X := X)
          (E := fun n => E_pred n ∧ 2 ^ a * Qbase ≤ n ∧ n < 2 ^ (a + 1) * Qbase)
          (w := ENNReal.ofReal (((2 ^ a * Qbase : ℕ) : ℝ) * Real.log (X : ℝ))⁻¹)
          (fun n _ _ hn => ENNReal.ofReal_le_ofReal (inv_anti₀ (mul_pos (by exact_mod_cast Nat.mul_pos (pow_pos (by norm_num) a) hQbase_pos) hL_pos)
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.2.1) hL_pos.le)))
        have hDa_eq : ((Finset.Icc 1 X).filter fun n => E_pred n ∧ 2 ^ a * Qbase ≤ n ∧ n < 2 ^ (a + 1) * Qbase) = Da := rfl
        rw [hDa_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hnu
        refine hnu.trans (ENNReal.ofReal_le_ofReal ?_)
        have h2a_ne : ((2 ^ a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos (by norm_num : 0 < 2) a).ne'
        have hDe_ne : (e.De : ℝ) ≠ 0 := by exact_mod_cast he_s.De_pos.ne'
        have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast hv_sm.1.ne'
        calc (Da.card : ℝ) * (((2 ^ a * Qbase : ℕ) : ℝ) * Real.log (X : ℝ))⁻¹
            ≤ ((48 * (B0Const : ℝ) * (2 : ℝ) ^ k * ((a : ℝ))⁻¹) * ((2 ^ a : ℕ) : ℝ)) *
                (((2 ^ a * Qbase : ℕ) : ℝ) * Real.log (X : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hcard_bd (inv_nonneg.mpr (by positivity))
          _ = _ := by
              rw [hQbase_eq, Nat.cast_mul, Nat.cast_mul]
              field_simp [h2a_ne, hDe_ne, hv_ne, hL_pos.ne', ha_pos_r.ne']
      · exact (nuX_eq_zero fun n hn1 hnX h => hDne ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnX⟩, h⟩⟩).trans_le bot_le
    have hsum_inv : ∑ a ∈ Finset.Icc B2 a_hi, ((a : ℝ))⁻¹ ≤ (1 + Real.log (4 * (RConst : ℝ))) * (1 + loglogX X) := by
      have hB2_1 : 1 ≤ B2 := by dsimp [B2]; omega
      have hB2_le_hi : B2 ≤ a_hi := by
        apply le_trans _ (Nat.le_succ _)
        apply Nat.le_floor
        have hB2_eq : (B2 : ℝ) = 201 := by dsimp [B2]; unfold B0Const; norm_num
        have hR2 : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
        have hLg : (10000 : ℝ) ≤ Real.log (X : ℝ) := hX.hL_ge
        nlinarith only [hB2_eq, hR2, hLg]
      have h1 := sum_inv_Icc_le hB2_1 hB2_le_hi
      have hR2 : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
      have hratio : (a_hi : ℝ) / (B2 : ℝ) ≤ 4 * (RConst : ℝ) * Real.log (X : ℝ) := by
        have hdiv : (a_hi : ℝ) / (B2 : ℝ) ≤ (a_hi : ℝ) := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hB2_1)
        have hfl := Nat.floor_le (show 0 ≤ 2 * (RConst : ℝ) * Real.log (X : ℝ) by positivity)
        have hLg : (10000 : ℝ) ≤ Real.log (X : ℝ) := hX.hL_ge
        dsimp [a_hi] at hdiv ⊢; push_cast at hdiv ⊢
        nlinarith only [hdiv, hfl, hR2, hLg]
      have hl := Real.log_le_log (div_pos (by exact_mod_cast Nat.succ_pos _) (by exact_mod_cast hB2_1)) hratio
      rw [Real.log_mul (by positivity) hL_pos.ne'] at hl
      have hK_nn : 0 ≤ loglogX X := by linarith only [hX.hK_ge]
      have hlR_nn : 0 ≤ Real.log (4 * (RConst : ℝ)) := Real.log_nonneg (by linarith only [hR2])
      change ∑ a ∈ Finset.Icc B2 a_hi, ((a : ℝ))⁻¹ ≤ _
      have hl' : Real.log ((a_hi : ℝ) / (B2 : ℝ)) ≤ Real.log (4 * (RConst : ℝ)) + loglogX X := hl
      nlinarith only [h1, hl', hK_nn, hlR_nn]
    set pref : ℝ := 48 * (B0Const : ℝ) * (2 : ℝ) ^ k / ((e.De : ℝ) * (v : ℝ) * Real.log (X : ℝ))
    have hpref_nn : 0 ≤ pref := by
      unfold pref; have : (0 : ℝ) ≤ B0Const := Nat.cast_nonneg _; positivity
    have hlarge : nuX X (fun n => E_pred n ∧ 2 ^ B2 * Qbase ≤ n) ≤
        ENNReal.ofReal (pref * ((1 + Real.log (4 * (RConst : ℝ))) * (1 + loglogX X))) := by
      calc _ ≤ ∑ a ∈ Finset.Icc B2 a_hi, ENNReal.ofReal (pref * ((a : ℝ))⁻¹) := hcov.trans (Finset.sum_le_sum hdyad)
        _ = ENNReal.ofReal (pref * ∑ a ∈ Finset.Icc B2 a_hi, ((a : ℝ))⁻¹) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg hpref_nn (inv_nonneg.mpr (Nat.cast_nonneg _))),
              Finset.mul_sum]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_inv hpref_nn)
    have hK_nn : 0 ≤ loglogX X := by linarith only [hX.hK_ge]
    calc nuX X E_pred
        ≤ ENNReal.ofReal ((c7Small : ℝ) * (C : ℝ) / ((e.De : ℝ) * (v : ℝ) * Real.log (X : ℝ))) +
          ENNReal.ofReal (pref * ((1 + Real.log (4 * (RConst : ℝ))) * (1 + loglogX X))) := hsplit.trans (add_le_add hsmall hlarge)
      _ = ENNReal.ofReal (((c7Small : ℝ) * (C : ℝ) / ((e.De : ℝ) * (v : ℝ) * Real.log (X : ℝ))) +
            pref * ((1 + Real.log (4 * (RConst : ℝ))) * (1 + loglogX X))) :=
          (ENNReal.ofReal_add (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hL_pos.le))
            (mul_nonneg hpref_nn (by
              have hR2 : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
              exact mul_nonneg (by linarith only [Real.log_nonneg (by linarith only [hR2] : (1 : ℝ) ≤ 4 * (RConst : ℝ))]) (by linarith only [hK_nn])))).symm
      _ ≤ ENNReal.ofReal (c7Const k C * (1 + loglogX X) / (e.De : ℝ)) *
            ENNReal.ofReal (((v : ℝ) * eulerProd X)⁻¹) := by
          rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (c7Const_pos k C).le (by linarith only [hK_nn])) (Nat.cast_nonneg _))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hil := inv_logX_le_eulerProd (X := X) (by have := hX.hX; omega)
          have h1K : (1 : ℝ) ≤ 1 + loglogX X := by linarith only [hK_nn]
          have hsc_nn : (0 : ℝ) ≤ (c7Small : ℝ) * (C : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hsc_le : (c7Small : ℝ) * (C : ℝ) ≤ (c7Small : ℝ) * (C : ℝ) * (1 + loglogX X) := le_mul_of_one_le_right hsc_nn h1K
          have hden_nn : 0 ≤ ((e.De : ℝ) * (v : ℝ))⁻¹ := inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          have hB_nn : (0 : ℝ) ≤ B0Const := Nat.cast_nonneg _
          have hR2 : (2 : ℝ) ≤ RConst := by exact_mod_cast RConst_ge_two
          have hlR_nn : 0 ≤ Real.log (4 * (RConst : ℝ)) := Real.log_nonneg (by linarith only [hR2])
          unfold pref c7Const
          have hsum_le : (c7Small : ℝ) * (C : ℝ) / ((e.De : ℝ) * (v : ℝ) * Real.log (X : ℝ)) +
              48 * (B0Const : ℝ) * (2 : ℝ) ^ k / ((e.De : ℝ) * (v : ℝ) * Real.log (X : ℝ)) *
                ((1 + Real.log (4 * (RConst : ℝ))) * (1 + loglogX X)) ≤
              (((c7Small : ℝ) * (C : ℝ) + 48 * (B0Const : ℝ) * (2 : ℝ) ^ k * (1 + Real.log (4 * (RConst : ℝ)))) *
                (1 + loglogX X) / ((e.De : ℝ) * (v : ℝ))) * (Real.log (X : ℝ))⁻¹ := by
            have h1 : (c7Small : ℝ) * (C : ℝ) * ((e.De : ℝ) * (v : ℝ))⁻¹ * (Real.log (X : ℝ))⁻¹ ≤
                (c7Small : ℝ) * (C : ℝ) * (1 + loglogX X) * ((e.De : ℝ) * (v : ℝ))⁻¹ * (Real.log (X : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsc_le hden_nn) (inv_nonneg.mpr hL_pos.le)
            have heq1 : (c7Small : ℝ) * (C : ℝ) / ((e.De : ℝ) * (v : ℝ) * Real.log (X : ℝ)) =
                (c7Small : ℝ) * (C : ℝ) * ((e.De : ℝ) * (v : ℝ))⁻¹ * (Real.log (X : ℝ))⁻¹ := by rw [div_eq_mul_inv, mul_inv]; ring
            rw [heq1]
            have heq2 : (((c7Small : ℝ) * (C : ℝ) + 48 * (B0Const : ℝ) * (2 : ℝ) ^ k * (1 + Real.log (4 * (RConst : ℝ)))) *
                (1 + loglogX X) / ((e.De : ℝ) * (v : ℝ))) * (Real.log (X : ℝ))⁻¹ =
                (c7Small : ℝ) * (C : ℝ) * (1 + loglogX X) * ((e.De : ℝ) * (v : ℝ))⁻¹ * (Real.log (X : ℝ))⁻¹ +
                48 * (B0Const : ℝ) * (2 : ℝ) ^ k / ((e.De : ℝ) * (v : ℝ) * Real.log (X : ℝ)) *
                  ((1 + Real.log (4 * (RConst : ℝ))) * (1 + loglogX X)) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
            rw [heq2]; linarith only [h1]
          have hcoef_nn : 0 ≤ ((c7Small : ℝ) * (C : ℝ) + 48 * (B0Const : ℝ) * (2 : ℝ) ^ k * (1 + Real.log (4 * (RConst : ℝ)))) *
              (1 + loglogX X) / ((e.De : ℝ) * (v : ℝ)) :=
            div_nonneg (mul_nonneg (add_nonneg hsc_nn (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB_nn) (pow_nonneg (by norm_num) k)) (by linarith only [hlR_nn]))) (by linarith only [hK_nn])) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          exact hsum_le.trans ((mul_le_mul_of_nonneg_left hil hcoef_nn).trans (le_of_eq (by rw [mul_inv]; ring)))
      _ ≤ _ := mul_le_mul_right (inv_mul_eulerProd_le_geoWeight Finset.Subset.rfl hv_sm) _
  · have h0 : nuX X E_pred = 0 :=
      nuX_eq_zero fun n hn1 hnX h => hSne ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnX⟩, h⟩⟩
    rw [h0]; split_ifs <;> exact bot_le

/-! ### 6. Regular singletons lower bound (end of Section 4) -/

/-- If `¬ badW X s₀ θ (n + c)` and `m` has at least `κ s / 2` high singletons in `I_1..I_s`
(with `s₀ ≤ s ≤ j`), then at least `γ s = κ s / 4` of them are regular windows. -/
theorem regular_singletons_ge_gamma {k C s₀ X c s n : ℕ} {α θ : ℝ} {b : UnitTuple → ℕ → Bool}
    (hX : GoodX k C α θ s₀ X) (hb : IsValidTest X k b)
    (hn : hitsCond2 X k C c b n) (hnbad : ¬ badW X s₀ θ (n + c))
    (hs0 : s₀ ≤ s) (hsj : s ≤ markerJ X k C c θ b n)
    (hhs : ¬ fewHighSingletons X θ s (maxMatch X k C c b n)) :
    gammaConst * (s : ℝ) ≤
      (((Finset.Icc 1 s).filter fun i =>
        isHighSingleton X θ i (maxMatch X k C c b n) ∧
        isRegWin X θ i (chooseTuple X k C c b n) (maxMatch X k C c b n) (n + c) n).card : ℝ) := by
  classical
  set e := chooseTuple X k C c b n
  set m := maxMatch X k C c b n
  obtain ⟨he, _, hm, _⟩ := chooseTuple_maxMatch_spec hb hn
  have hmj := markerJ_spec X k C c θ b n
  have hsJ : s ≤ JBlocks X θ := hsj.trans hmj.1
  have hX1 : 1 ≤ X := by have := hX.hX; omega
  have hθ0 := hX.hθ0.le
  set Bad := (Finset.range (s + 1)).filter fun i =>
    (D0Const : ℝ) / 2 < blockLogSum (scalePrimes X θ i) (yScale X θ i) (n + c)
  have hBad_le : (Bad.card : ℝ) ≤ kappaConst * (s : ℝ) / 16 := by
    by_contra hgt; push Not at hgt
    exact hnbad ⟨s, Finset.mem_Icc.mpr ⟨hs0, hsJ⟩, hgt⟩
  have hsm_sq_le : ∀ t ≤ JBlocks X θ, t ∉ Bad → t ≤ s →
      ((smoothPart ⌊yScale X θ t⌋₊ (n + c) : ℕ) : ℝ) ^ 2 ≤ (yScale X θ t) ^ D0Const := by
    intro t htJ htB hts
    have ht_le : blockLogSum (scalePrimes X θ t) (yScale X θ t) (n + c) ≤ (D0Const : ℝ) / 2 := by
      by_contra hgt; push Not at hgt
      exact htB (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩)
    have hyt_ge2 : (2 : ℝ) ≤ yScale X θ t := yScale_ge_two_of_le_J hX htJ
    have hlyt_pos : 0 < Real.log (yScale X θ t) := Real.log_pos (by linarith only [hyt_ge2])
    have hlog_eq := log_smoothPart_eq_sum ⌊yScale X θ t⌋₊ (n + c)
    unfold blockLogSum at ht_le
    have hmul := (div_le_iff₀ hlyt_pos).mp ht_le
    change (∑ p ∈ Nat.primesLE ⌊yScale X θ t⌋₊, _) ≤ _ at hmul
    rw [← hlog_eq] at hmul
    have hexp := Real.exp_le_exp.mpr (show 2 * Real.log ((smoothPart ⌊yScale X θ t⌋₊ (n + c) : ℕ) : ℝ) ≤
        (D0Const : ℝ) * Real.log (yScale X θ t) by linarith only [hmul])
    have hsm_pos : (0 : ℝ) < ((smoothPart ⌊yScale X θ t⌋₊ (n + c) : ℕ) : ℝ) := by
      exact_mod_cast smoothPart_pos ⌊yScale X θ t⌋₊ (n + c)
    rw [show (2 : ℝ) * Real.log ((smoothPart ⌊yScale X θ t⌋₊ (n + c) : ℕ) : ℝ) =
        ((2 : ℕ) : ℝ) * Real.log ((smoothPart ⌊yScale X θ t⌋₊ (n + c) : ℕ) : ℝ) by norm_num,
      Real.exp_natCast_mul, Real.exp_log hsm_pos,
      Real.exp_natCast_mul, Real.exp_log (by linarith only [hyt_ge2])] at hexp
    exact hexp
  have hmk_reg : ∀ i ∈ Finset.Icc 1 s, isHighSingleton X θ i m → i - 1 ∉ Bad → i ∉ Bad →
      isRegWin X θ i e m (n + c) n := by
    intro i hi hsing hb1 hb2
    rcases Finset.mem_Icc.mp hi with ⟨hi1, his⟩
    have hiJ : i ≤ JBlocks X θ := his.trans hsJ
    have hipJ : i - 1 ≤ JBlocks X θ := (by omega : i - 1 ≤ i).trans hiJ
    set ci := cWin X θ i m
    set mlo := smoothPart ⌊yScale X θ (i - 1)⌋₊ m
    have hm_split : m = ci * mlo := by
      have hdisj : Disjoint (Nat.primesLE X \ Nat.primesLE ⌊yScale X θ (i - 1)⌋₊) (Nat.primesLE ⌊yScale X θ (i - 1)⌋₊) :=
        Finset.sdiff_disjoint
      have hunion : (Nat.primesLE X \ Nat.primesLE ⌊yScale X θ (i - 1)⌋₊) ∪ Nat.primesLE ⌊yScale X θ (i - 1)⌋₊ = Nat.primesLE X := by
        apply Finset.sdiff_union_of_subset
        intro p hp; have h1 := Nat.mem_primesLE.mp hp
        have hle : ⌊yScale X θ (i - 1)⌋₊ ≤ X := Nat.floor_le_of_le
          ((yScale_anti (X := X) hX1 hθ0 (Nat.zero_le _)).trans (yScale_zero_le hX1 hX.θ_lt_one.le))
        exact Nat.mem_primesLE.mpr ⟨h1.1.trans hle, h1.2⟩
      change m = restrictSmooth _ m * restrictSmooth _ m
      rw [← restrictSmooth_union hdisj, hunion, restrictSmooth_eq_self (fun _ hp => (Nat.mem_primesLE.mp hp).2) hm.1]
    have hmlo_gt : (yScale X θ i) ^ (D0Const + 1) < (mlo : ℝ) := by
      rcases hsing with ⟨p, hpI, hp_gt, hp_eq⟩
      have hp_le : p ≤ ⌊yScale X θ (i - 1)⌋₊ := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hpI).1).1
      have hpr := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hpI).1).2
      have hp_dvd_m : p ∣ m := hp_eq ▸ restrictSmooth_dvd (fun _ hq => blockPrimes_prime hq) m
      have hp_dvd_mlo : p ∣ mlo := by
        rw [← Nat.factorization_le_iff_dvd hpr.pos.ne' (smoothPart_pos _ _).ne']
        intro q; rw [hpr.factorization, factorization_smoothPart]
        by_cases hqp : q = p
        · subst hqp; simp [Nat.mem_primesLE.mpr ⟨hp_le, hpr⟩]
          exact hpr.dvd_iff_one_le_factorization hm.1.1.ne' |>.mp hp_dvd_m
        · rw [Finsupp.single_eq_of_ne hqp]; exact Nat.zero_le _
      exact hp_gt.trans_le (Nat.cast_le.mpr (Nat.le_of_dvd (smoothPart_pos _ _) hp_dvd_mlo))
    have hyi_ge2 : (2 : ℝ) ≤ yScale X θ i := yScale_ge_two_of_le_J hX hiJ
    have hC_le_yi : (C : ℝ) ≤ yScale X θ i := by
      have := hX.hC_le_yJ.trans (yScale_anti (X := X) hX1 hθ0 hiJ); linarith only [this]
    have hci_pos : 0 < ci := restrictSmooth_pos (fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2) m
    have hcu_pos : (0 : ℝ) < ((ci * e.ue : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hci_pos he.ue_pos
    have hC_pos : (0 : ℝ) < C := by exact_mod_cast hX.hC
    have hm_le_Cn : ((ci * e.ue : ℕ) : ℝ) * (mlo : ℝ) ≤ (C : ℝ) * (n : ℝ) := by
      have : ci * e.ue * mlo = m * e.ue := by rw [hm_split]; ring
      rw [← Nat.cast_mul, this]; exact_mod_cast hm.2.2.2.1
    have hcond1_strong : (yScale X θ i) ^ D0Const * ((ci * e.ue : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h1 : (yScale X θ i) ^ (D0Const + 1) * ((ci * e.ue : ℕ) : ℝ) ≤ (C : ℝ) * (n : ℝ) :=
        (mul_le_mul_of_nonneg_right hmlo_gt.le hcu_pos.le).trans (by rwa [mul_comm])
      rw [pow_succ'] at h1
      have h2 : (C : ℝ) * ((yScale X θ i) ^ D0Const * ((ci * e.ue : ℕ) : ℝ)) ≤ (C : ℝ) * (n : ℝ) :=
        (mul_le_mul_of_nonneg_right hC_le_yi (mul_nonneg (pow_nonneg (by linarith only [hyi_ge2]) _) hcu_pos.le)).trans
          (by rwa [← mul_assoc])
      exact le_of_mul_le_mul_left h2 hC_pos
    have hcond1 : (yScale X θ i) ^ B1Const * ((ci * e.ue : ℕ) : ℝ) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [hyi_ge2]) D0Const_ge_B1) hcu_pos.le).trans hcond1_strong
    have hcond2 : (n : ℝ) ≤ (yScale X θ (i - 1)) ^ RConst * ((ci * e.ue : ℕ) : ℝ) := by
      have hj1 : 1 ≤ markerJ X k C c θ b n := hi1.trans (his.trans hsj)
      have hn_le := hmj.2.1 hj1
      have hyj_le_prev : yScale X θ (markerJ X k C c θ b n - 1) ≤ yScale X θ (i - 1) :=
        yScale_anti (X := X) hX1 hθ0 (by omega)
      have hmlo_le_nc : mlo ≤ smoothPart ⌊yScale X θ (i - 1)⌋₊ (n + c) := by
        refine Nat.le_of_dvd (smoothPart_pos _ _) ?_
        rw [← Nat.factorization_le_iff_dvd (smoothPart_pos _ _).ne' (smoothPart_pos _ _).ne']
        intro q; rw [factorization_smoothPart, factorization_smoothPart]
        split_ifs
        · exact (Nat.factorization_le_iff_dvd hm.1.1.ne' (by have := hn.1; omega)).mpr hm.2.2.1 q
        · exact le_rfl
      have hprev_ge2 : (2 : ℝ) ≤ yScale X θ (i - 1) := yScale_ge_two_of_le_J hX hipJ
      have hmlo_le_yD : (mlo : ℝ) ≤ (yScale X θ (i - 1)) ^ D0Const := by
        have hsq := hsm_sq_le (i - 1) hipJ hb1 (by omega)
        have h1 : (mlo : ℝ) ≤ (mlo : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ mlo := by exact_mod_cast smoothPart_pos ⌊yScale X θ (i - 1)⌋₊ m
          nlinarith only [this]
        exact h1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hmlo_le_nc) 2).trans hsq)
      have hmu_eq : ((m * e.ue : ℕ) : ℝ) = ((ci * e.ue : ℕ) : ℝ) * (mlo : ℝ) := by
        rw [← Nat.cast_mul, hm_split]; congr 1; ring
      calc (n : ℝ) ≤ ((m * e.ue : ℕ) : ℝ) * yScale X θ (markerJ X k C c θ b n - 1) := hn_le
        _ ≤ ((ci * e.ue : ℕ) : ℝ) * ((mlo : ℝ) * yScale X θ (i - 1)) := by
            rw [hmu_eq, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyj_le_prev (Nat.cast_nonneg _)) hcu_pos.le
        _ ≤ ((ci * e.ue : ℕ) : ℝ) * (yScale X θ (i - 1)) ^ RConst := by
            refine mul_le_mul_of_nonneg_left ?_ hcu_pos.le
            calc (mlo : ℝ) * yScale X θ (i - 1)
                ≤ (yScale X θ (i - 1)) ^ (D0Const + 1) := by
                  rw [pow_succ]; exact mul_le_mul_of_nonneg_right hmlo_le_yD (by linarith only [hprev_ge2])
              _ ≤ _ := pow_le_pow_right₀ (by linarith only [hprev_ge2]) D0Const_succ_le_RConst
        _ = _ := mul_comm _ _
    have hcond3 : ((LWin X θ i e (n + c) : ℕ) : ℝ) ^ 2 * ((ci * e.ue : ℕ) : ℝ) ≤ (n : ℝ) := by
      have hLi_le : LWin X θ i e (n + c) ≤ smoothPart ⌊yScale X θ i⌋₊ (n + c) := by
        refine Nat.le_of_dvd (smoothPart_pos _ _) ?_
        have hLp := restrictSmooth_pos (S := Nat.primesLE ⌊yScale X θ i⌋₊ \ e.supp)
          (fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2) (n + c)
        unfold LWin
        rw [← Nat.factorization_le_iff_dvd hLp.ne' (smoothPart_pos _ _).ne']
        intro q; rw [ factorization_restrictSmooth (fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2),
          factorization_smoothPart]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (Finset.mem_sdiff.mp h1).1 h2
        · exact Nat.zero_le _
        · exact le_rfl
      have hsq := (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hLi_le) 2).trans (hsm_sq_le i hiJ hb2 his)
      exact (mul_le_mul_of_nonneg_right hsq hcu_pos.le).trans hcond1_strong
    exact ⟨hcond1, hcond2, hcond3⟩
  set Sing := (Finset.Icc 1 s).filter fun i => isHighSingleton X θ i m
  set Good := (Finset.Icc 1 s).filter fun i => isHighSingleton X θ i m ∧ isRegWin X θ i e m (n + c) n
  set B1 := Sing.filter fun i => i - 1 ∈ Bad
  set B2 := Sing.filter fun i => i ∈ Bad
  have hsub : Sing ⊆ Good ∪ (B1 ∪ B2) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiI, hsing⟩
    by_cases h1 : i - 1 ∈ Bad
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h1⟩))
    · by_cases h2 : i ∈ Bad
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI, hsing, hmk_reg i hiI hsing h1 h2⟩)
  have hB1_le : B1.card ≤ Bad.card := Finset.card_le_card_of_injOn (fun i => i - 1)
    (fun i hi => Finset.mem_coe.mpr (Finset.mem_filter.mp hi).2)
    (fun a ha b hb hab => by
      dsimp only at hab
      have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1
      have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).1
      omega)
  have hB2_le : B2.card ≤ Bad.card := Finset.card_le_card fun i hi => (Finset.mem_filter.mp hi).2
  have hcard_n : Sing.card ≤ Good.card + 2 * Bad.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (by omega)) _))
  have hcard_r : (Sing.card : ℝ) ≤ (Good.card : ℝ) + 2 * (Bad.card : ℝ) := by exact_mod_cast hcard_n
  have hsing_ge : kappaConst * (s : ℝ) / 2 ≤ (Sing.card : ℝ) := by
    unfold fewHighSingletons at hhs; push Not at hhs; exact hhs
  have hgam : gammaConst = kappaConst / 4 := rfl
  have hks_nn : 0 ≤ kappaConst * (s : ℝ) := mul_nonneg kappaConst_pos.le (Nat.cast_nonneg s)
  rw [hgam]; linarith only [hcard_r, hsing_ge, hBad_le, hks_nn]

end Erdos25SdnbeCompare
