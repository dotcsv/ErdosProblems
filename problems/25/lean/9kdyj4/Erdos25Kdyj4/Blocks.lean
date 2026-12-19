/-
Copyright 2026 Formalization of Erdős Problem 25 Submission 9kdyj4.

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

public import Erdos25Kdyj4.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace Erdos25Kdyj4

open scoped Classical

/-! ### 1. Scale parameters (Section 3, 0-based block indexing) -/

/-- Block parameter `H = C * B_*(A)^k`. -/
noncomputable def HParam (A : ℝ) (k C : ℕ) : ℕ :=
  C * (BStar A) ^ k

lemma HParam_pos (A : ℝ) (k : ℕ) {C : ℕ} (hC : 1 ≤ C) : 1 ≤ HParam A k C :=
  Nat.mul_pos hC (pow_pos (by have := BStar_ge_two A; omega) k)

/-- Exponential ratio `R = D * L^2`. -/
def RParam (D : ℕ) : ℕ :=
  D * LBand ^ 2

lemma LBand_ge_two : 2 ≤ LBand := by norm_num [LBand]

lemma RParam_ge_two {D : ℕ} (hD : 1 ≤ D) : 2 ≤ RParam D := by
  have : 1 ≤ D := hD
  have : 2 ≤ LBand ^ 2 := by norm_num [LBand]
  dsimp [RParam]; nlinarith

lemma RParam_ge_D {D : ℕ} : D ≤ RParam D :=
  Nat.le_mul_of_pos_right D (by norm_num [LBand])

/-- Scale sequence `y_i = exp((log X * θ) / R^i)`. -/
noncomputable def yScale (X : ℕ) (θ : ℝ) (D i : ℕ) : ℝ :=
  Real.exp (Real.log (X : ℝ) * θ / ((RParam D : ℝ) ^ i))

/-- Middle cutoff `z_{l+1} = y_{l+1}^L` for 0-based block `l`. -/
noncomputable def zPt (X : ℕ) (θ : ℝ) (D l : ℕ) : ℝ :=
  (yScale X θ D (l + 1)) ^ LBand

/-- Buffer-top cutoff `z_{l+1}^D = y_{l+1}^{D L}` for 0-based block `l`. -/
noncomputable def bufTop (X : ℕ) (θ : ℝ) (D l : ℕ) : ℝ :=
  (zPt X θ D l) ^ D

lemma yScale_zero {X : ℕ} (_hX : 1 ≤ X) (θ : ℝ) (D : ℕ) :
    yScale X θ D 0 = Real.exp (Real.log (X : ℝ) * θ) := by
  simp [yScale]

lemma yScale_pos (X : ℕ) (θ : ℝ) (D i : ℕ) : 0 < yScale X θ D i :=
  Real.exp_pos _

lemma yScale_succ_pow {D : ℕ} (hD : 1 ≤ D) (X : ℕ) (θ : ℝ) (i : ℕ) :
    (yScale X θ D (i + 1)) ^ (RParam D) = yScale X θ D i := by
  have hR : (0 : ℝ) < RParam D := by exact_mod_cast (by have := RParam_ge_two hD; omega : 0 < RParam D)
  dsimp [yScale]
  rw [← Real.exp_natCast_mul]
  congr 1
  rw [pow_succ]
  field_simp [hR.ne']

lemma bufTop_pow_LBand {D : ℕ} (hD : 1 ≤ D) (X : ℕ) (θ : ℝ) (l : ℕ) :
    (bufTop X θ D l) ^ LBand = yScale X θ D l := by
  dsimp [bufTop, zPt]
  rw [← pow_mul, ← pow_mul]
  rw [show LBand * (D * LBand) = RParam D by dsimp [RParam]; ring]
  exact yScale_succ_pow hD X θ l

lemma yScale_antitone {X : ℕ} (hX : 1 ≤ X) {θ : ℝ} (hθ : 0 ≤ θ) {D : ℕ} (hD : 1 ≤ D)
    {i j : ℕ} (hij : i ≤ j) : yScale X θ D j ≤ yScale X θ D i := by
  have hR1 : (1 : ℝ) ≤ RParam D := by exact_mod_cast (by have := RParam_ge_two hD; omega : 1 ≤ RParam D)
  have hRp : (0 : ℝ) < (RParam D : ℝ) ^ i := pow_pos (by linarith) i
  have hlog : 0 ≤ Real.log (X : ℝ) * θ := mul_nonneg (Real.log_nonneg (by exact_mod_cast hX)) hθ
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hlog hRp (pow_le_pow_right₀ hR1 hij))

lemma yScale_zero_le_X {X : ℕ} (hX : 1 ≤ X) {θ : ℝ} (hθ1 : θ ≤ 1) (D : ℕ) :
    yScale X θ D 0 ≤ (X : ℝ) := by
  rw [yScale_zero hX]
  have hXp : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  calc Real.exp (Real.log (X : ℝ) * θ)
      ≤ Real.exp (Real.log (X : ℝ) * 1) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hθ1 hlog)
    _ = (X : ℝ) := by rw [mul_one, Real.exp_log hXp]

lemma yScale_le_zPt_le_bufTop_le_yTop {X D : ℕ} (hD : 1 ≤ D) {θ : ℝ} {l : ℕ}
    (hge : 2 ≤ yScale X θ D (l + 1)) :
    yScale X θ D (l + 1) ≤ zPt X θ D l ∧
    zPt X θ D l ≤ bufTop X θ D l ∧
    bufTop X θ D l ≤ yScale X θ D l := by
  have h1 : 1 ≤ yScale X θ D (l + 1) := by linarith
  have hz : yScale X θ D (l + 1) ≤ zPt X θ D l := by
    dsimp [zPt]; exact le_self_pow₀ h1 (by have := LBand_ge_two; omega)
  have hb : zPt X θ D l ≤ bufTop X θ D l := by
    dsimp [bufTop]; exact le_self_pow₀ (h1.trans hz) (by omega)
  have ht : bufTop X θ D l ≤ yScale X θ D l := by
    rw [← bufTop_pow_LBand hD X θ l]
    exact le_self_pow₀ ((h1.trans hz).trans hb) (by have := LBand_ge_two; omega)
  exact ⟨hz, hb, ht⟩

lemma log_zPt_eq (X : ℕ) (θ : ℝ) (D l : ℕ) :
    Real.log (zPt X θ D l) = (LBand : ℝ) * Real.log (yScale X θ D (l + 1)) := by
  simp [zPt, Real.log_pow]

lemma log_zPt_ratio {D : ℕ} (hD : 1 ≤ D) (X : ℕ) (θ : ℝ) {i j : ℕ} (hij : i ≤ j) :
    Real.log (zPt X θ D j) / Real.log (zPt X θ D i) =
      if Real.log (X : ℝ) * θ = 0 then 0 else ((RParam D : ℝ) ^ (j - i))⁻¹ := by
  have hR : (0 : ℝ) < RParam D := by exact_mod_cast (by have := RParam_ge_two hD; omega : 0 < RParam D)
  have hL : (0 : ℝ) < LBand := by exact_mod_cast (by have := LBand_ge_two; omega : 0 < LBand)
  simp only [log_zPt_eq, yScale, Real.log_exp]
  split_ifs with h0
  · simp [h0]
  · have heq : j + 1 = (i + 1) + (j - i) := by omega
    rw [heq, pow_add]
    field_simp [hR.ne', hL.ne', h0]; exact div_self h0

lemma exists_yScale_succ_lt (X : ℕ) {θ : ℝ} {D : ℕ} (hD : 1 ≤ D) {Ys : ℝ} (hYs : 2 ≤ Ys) :
    ∃ j : ℕ, yScale X θ D (j + 1) < Ys := by
  have hR2 : (2 : ℝ) ≤ RParam D := by exact_mod_cast RParam_ge_two hD
  have hlog2 : (1 / 2 : ℝ) < Real.log Ys :=
    log_two_gt_half.trans_le (Real.log_le_log (by norm_num) hYs)
  refine ⟨Nat.ceil (max 0 (Real.log (X : ℝ) * θ) * 4), ?_⟩
  set j := Nat.ceil (max 0 (Real.log (X : ℝ) * θ) * 4)
  have hj1 : ((j + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast Nat.lt_two_pow_self
  have hpow : (2 : ℝ) ^ (j + 1) ≤ (RParam D : ℝ) ^ (j + 1) := pow_le_pow_left₀ (by norm_num) hR2 _
  have hce : max 0 (Real.log (X : ℝ) * θ) * 4 ≤ (j : ℝ) := Nat.le_ceil _
  have hRpos : (0 : ℝ) < (RParam D : ℝ) ^ (j + 1) := pow_pos (by linarith) _
  have hfrac : Real.log (X : ℝ) * θ / ((RParam D : ℝ) ^ (j + 1)) < Real.log Ys := by
    rw [div_lt_iff₀ hRpos]
    have hm : Real.log (X : ℝ) * θ ≤ max 0 (Real.log (X : ℝ) * θ) := le_max_right _ _
    have hm0 : 0 ≤ max 0 (Real.log (X : ℝ) * θ) := le_max_left _ _
    have hjr : (j : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have : (j : ℝ) + 1 ≤ (RParam D : ℝ) ^ (j + 1) := by linarith
    nlinarith
  exact (Real.exp_lt_exp.mpr hfrac).trans_eq (Real.exp_log (by linarith))

/-- Number of blocks `J = max {j ≥ 0 : y_j ≥ Y_*}` (defined when `y_0 ≥ Y_* ≥ 2`). -/
noncomputable def JScale (X : ℕ) (θ : ℝ) (D : ℕ) (Ys : ℝ) : ℕ :=
  if h : 1 ≤ D ∧ 2 ≤ Ys ∧ Ys ≤ yScale X θ D 0 then
    Nat.find (exists_yScale_succ_lt X (θ := θ) h.1 h.2.1)
  else 0

lemma JScale_spec {X D : ℕ} (hD : 1 ≤ D) {θ Ys : ℝ} (hYs : 2 ≤ Ys) (hy0 : Ys ≤ yScale X θ D 0) :
    Ys ≤ yScale X θ D (JScale X θ D Ys) ∧ yScale X θ D (JScale X θ D Ys + 1) < Ys := by
  dsimp [JScale]
  split_ifs with hc
  swap; · exact absurd ⟨hD, hYs, hy0⟩ hc
  set J := Nat.find (exists_yScale_succ_lt X (θ := θ) hD hYs)
  refine ⟨?_, Nat.find_spec (exists_yScale_succ_lt X (θ := θ) hD hYs)⟩
  cases hJ : J with
  | zero => exact hy0
  | succ m =>
    have hmin := Nat.find_min (exists_yScale_succ_lt X (θ := θ) hD hYs) (m := m) (by omega)
    exact not_lt.mp hmin

lemma JScale_ge_of_le {X : ℕ} (hX : 1 ≤ X) {D : ℕ} (hD : 1 ≤ D) {θ Ys : ℝ}
    (hθ : 0 ≤ θ) (hYs : 2 ≤ Ys) {j₀ : ℕ} (hj₀ : Ys ≤ yScale X θ D j₀) :
    j₀ ≤ JScale X θ D Ys := by
  have hy0 : Ys ≤ yScale X θ D 0 := hj₀.trans (yScale_antitone hX hθ hD (Nat.zero_le _))
  have hlt := (JScale_spec hD hYs hy0).2
  by_contra hgt
  have hle := yScale_antitone hX hθ hD (show JScale X θ D Ys + 1 ≤ j₀ by omega)
  linarith

lemma yScale_J_lt {X D : ℕ} (hD : 1 ≤ D) {θ Ys : ℝ} (hYs : 2 ≤ Ys) (hy0 : Ys ≤ yScale X θ D 0) :
    yScale X θ D (JScale X θ D Ys) < Ys ^ (RParam D) := by
  rw [← yScale_succ_pow hD]
  exact pow_lt_pow_left₀ (JScale_spec hD hYs hy0).2 (yScale_pos _ _ _ _).le
    (by have := RParam_ge_two hD; omega)

/-! ### 2. Admissible primes and greedy descending split -/

/-- Admissible primes `p ∈ S` with `r_p ≤ B_*(A)`. -/
noncomputable def admissible (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun p => paletteCard ρ p 1 ≤ BStar A)

/-- Reciprocal sum of a list of natural numbers. -/
noncomputable def listInvSum : List ℕ → ℝ
  | [] => 0
  | p :: ps => (p : ℝ)⁻¹ + listInvSum ps

lemma listInvSum_append (l₁ l₂ : List ℕ) :
    listInvSum (l₁ ++ l₂) = listInvSum l₁ + listInvSum l₂ := by
  induction l₁ with
  | nil => simp [listInvSum]
  | cons p ps ih => simp [listInvSum, ih, add_assoc]

lemma listInvSum_nonneg (l : List ℕ) : 0 ≤ listInvSum l := by
  induction l with
  | nil => simp [listInvSum]
  | cons p ps ih => exact add_nonneg (by positivity) ih

lemma listInvSum_eq_sum_toFinset {l : List ℕ} (hnd : l.Nodup) :
    listInvSum l = ∑ p ∈ l.toFinset, (p : ℝ)⁻¹ := by
  induction l with
  | nil => simp [listInvSum]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    rw [listInvSum, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

/-- Greedily take the shortest prefix of `ps` whose reciprocal sum is at least `t`. -/
noncomputable def takeUntilMass (t : ℝ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | p :: ps =>
    if t ≤ 0 then ([], p :: ps)
    else
      let r := takeUntilMass (t - (p : ℝ)⁻¹) ps
      (p :: r.1, r.2)

private lemma takeUntilMass_spec (t δ : ℝ) (ps : List ℕ)
    (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hsm : ∀ p ∈ ps, (p : ℝ)⁻¹ ≤ δ) :
    let r := takeUntilMass t ps
    r.1 ++ r.2 = ps ∧
    listInvSum r.1 ≤ t + δ ∧
    (r.2 ≠ [] → t ≤ listInvSum r.1) := by
  induction ps generalizing t with
  | nil =>
    refine ⟨rfl, by simp [takeUntilMass, listInvSum]; linarith, fun h => absurd rfl h⟩
  | cons p ps ih =>
    dsimp [takeUntilMass]
    split_ifs with hle
    · refine ⟨rfl, by simp [listInvSum]; linarith, fun _ => by simp [listInvSum]; linarith⟩
    · have hpδ : (p : ℝ)⁻¹ ≤ δ := hsm p (by simp)
      by_cases ht' : 0 ≤ t - (p : ℝ)⁻¹
      · obtain ⟨happ, hub, hlb⟩ := ih (t - (p : ℝ)⁻¹) ht' fun q hq => hsm q (by simp [hq])
        refine ⟨by simp [happ], by simp [listInvSum]; linarith,
          fun hne => by simp [listInvSum]; linarith [hlb hne]⟩
      · have hneg : t - (p : ℝ)⁻¹ ≤ 0 := le_of_not_ge ht'
        cases ps with
        | nil =>
          refine ⟨rfl, by simp [takeUntilMass, listInvSum]; linarith, fun h => absurd rfl h⟩
        | cons q qs =>
          dsimp [takeUntilMass]
          simp only [hneg, ↓reduceIte]
          refine ⟨rfl, by simp [listInvSum]; linarith, fun _ => by simp [listInvSum]; linarith⟩

/-- Split a list `ps` into `m` consecutive chunks by greedily taking mass `t` for the first `m - 1`. -/
noncomputable def splitMass (t : ℝ) : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | 1, ps => [ps]
  | m + 2, ps =>
    let r := takeUntilMass t ps
    r.1 :: splitMass t (m + 1) r.2

private lemma splitMass_spec (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (ps : List ℕ),
      (∀ p ∈ ps, (p : ℝ)⁻¹ ≤ δ) →
      (m : ℝ) * t + ((m - 1 : ℕ) : ℝ) * δ ≤ listInvSum ps →
      let gs := splitMass t m ps
      gs.length = m ∧
      gs.flatten = ps ∧
      ∀ g ∈ gs, t ≤ listInvSum g
  | 0, hm, _, _, _ => by omega
  | 1, _, ps, _, htot => by
    refine ⟨rfl, by simp [splitMass], fun g hg => ?_⟩
    simp only [splitMass, List.mem_singleton] at hg; subst hg
    simpa using htot
  | m + 2, _, ps, hsm, htot => by
    dsimp [splitMass]
    obtain ⟨happ, hub, hlb⟩ := takeUntilMass_spec t δ ps ht hδ hsm
    set pre := (takeUntilMass t ps).1
    set rest := (takeUntilMass t ps).2
    have hsum_eq : listInvSum pre + listInvSum rest = listInvSum ps := by
      rw [← listInvSum_append, happ]
    have hrest_sm : ∀ p ∈ rest, (p : ℝ)⁻¹ ≤ δ := fun p hp =>
      hsm p (by rw [← happ]; exact List.mem_append_right _ hp)
    have hrest_tot : ((m + 1 : ℕ) : ℝ) * t + ((m : ℕ) : ℝ) * δ ≤ listInvSum rest := by
      have hc1 : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hc2 : ((m + 2 - 1 : ℕ) : ℝ) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hc1, hc2] at htot; linarith
    have hpre_lb : t ≤ listInvSum pre := by
      by_cases hne : rest = []
      · simp [hne, listInvSum] at hrest_tot
        have : 0 ≤ ((m + 1 : ℕ) : ℝ) * t := by positivity
        have : 0 ≤ (m : ℝ) * δ := by positivity
        have : t = 0 := by nlinarith [show (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ m + 1)]
        linarith [listInvSum_nonneg pre]
      · exact hlb hne
    obtain ⟨hlen, hflat, hall⟩ := splitMass_spec t δ ht hδ (m + 1) (by omega) rest hrest_sm hrest_tot
    refine ⟨by simp [hlen], by simp [hflat, happ], fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact hpre_lb
    · exact hall g hg'

/-- The `m` consecutive descending admissible chunks of `S`. -/
noncomputable def admChunks (S : Finset ℕ) (m : ℕ) (r : Fin m) : Finset ℕ :=
  ((splitMass (1 / (4 * (m : ℝ))) m (primeWord S)).getD r.val []).toFinset

lemma admChunks_spec {S : Finset ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hmin : ∀ p ∈ S, 4 * m ≤ p)
    (hmass : 1 / 2 ≤ ∑ p ∈ S, (p : ℝ)⁻¹) :
    (∀ r : Fin m, admChunks S m r ⊆ S) ∧
    (∀ r : Fin m, 1 / (4 * (m : ℝ)) ≤ ∑ p ∈ admChunks S m r, (p : ℝ)⁻¹) ∧
    (∀ r₁ r₂ : Fin m, r₁.val < r₂.val →
      ∀ p ∈ admChunks S m r₁, ∀ q ∈ admChunks S m r₂, q < p) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set t : ℝ := 1 / (4 * (m : ℝ))
  have ht : 0 ≤ t := by positivity
  have hsm : ∀ p ∈ primeWord S, (p : ℝ)⁻¹ ≤ t := fun p hp => by
    have h4 : (4 : ℝ) * (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmin p (mem_primeWord.mp hp)
    dsimp [t]; rw [one_div]; exact inv_anti₀ (by positivity) h4
  have hpw := primeWord_pairwise_gt S
  have hnd : (primeWord S).Nodup := hpw.imp fun h => h.ne'
  have htot_eq : listInvSum (primeWord S) = ∑ p ∈ S, (p : ℝ)⁻¹ := by
    rw [listInvSum_eq_sum_toFinset hnd]
    congr 1; ext p; simp [mem_primeWord]
  have htot : (m : ℝ) * t + ((m - 1 : ℕ) : ℝ) * t ≤ listInvSum (primeWord S) := by
    rw [htot_eq]
    have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have : (m : ℝ) * t = 1 / 4 := by dsimp [t]; field_simp [hm_pos.ne']
    nlinarith
  obtain ⟨hlen, hflat, hall⟩ := splitMass_spec t t ht ht m hm (primeWord S) hsm htot
  set gs := splitMass t m (primeWord S)
  have hpw_flat : gs.flatten.Pairwise (fun x y => y < x) := hflat.symm ▸ hpw
  rw [List.pairwise_flatten] at hpw_flat
  have hmem_gs : ∀ r : Fin m, gs[r.val]'(by omega) ∈ gs := fun r => List.getElem_mem _
  have hgetD : ∀ r : Fin m, gs.getD r.val [] = gs[r.val]'(by omega) := fun r => by
    simp [List.getD_eq_getElem?_getD, show r.val < gs.length by omega]
  refine ⟨?_, ?_, ?_⟩
  · intro r p hp
    change p ∈ (gs.getD r.val []).toFinset at hp
    rw [List.mem_toFinset, hgetD r] at hp
    exact mem_primeWord.mp (by rw [← hflat]; exact List.mem_flatten.mpr ⟨_, hmem_gs r, hp⟩)
  · intro r
    change t ≤ ∑ p ∈ (gs.getD r.val []).toFinset, (p : ℝ)⁻¹
    rw [hgetD r]
    have hndr : (gs[r.val]'(by omega)).Nodup := (hpw_flat.1 _ (hmem_gs r)).imp fun h => h.ne'
    rw [← listInvSum_eq_sum_toFinset hndr]
    exact hall _ (hmem_gs r)
  · intro r₁ r₂ hlt p hp q hq
    change p ∈ (gs.getD r₁.val []).toFinset at hp
    change q ∈ (gs.getD r₂.val []).toFinset at hq
    rw [List.mem_toFinset, hgetD r₁] at hp
    rw [List.mem_toFinset, hgetD r₂] at hq
    exact (List.pairwise_iff_getElem.mp hpw_flat.2) r₁.val r₂.val (by omega) (by omega) hlt p hp q hq

lemma admChunks_nonempty {S : Finset ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hmin : ∀ p ∈ S, 4 * m ≤ p) (hmass : 1 / 2 ≤ ∑ p ∈ S, (p : ℝ)⁻¹) (r : Fin m) :
    (admChunks S m r).Nonempty := by
  have h := (admChunks_spec hm hmin hmass).2.1 r
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at h
  have : (0 : ℝ) < 1 / (4 * (m : ℝ)) := by positivity
  linarith

/-! ### 3. Block cutpoints, intervals, and good blocks -/

/-- Top-band, buffer-band, and final-band prime sets for 0-based block `l`. -/
noncomputable def topBand (X : ℕ) (θ : ℝ) (D l : ℕ) : Finset ℕ :=
  primesIoc (bufTop X θ D l) (yScale X θ D l)

noncomputable def bufBand (X : ℕ) (θ : ℝ) (D l : ℕ) : Finset ℕ :=
  primesIoc (zPt X θ D l) (bufTop X θ D l)

noncomputable def finBand (X : ℕ) (θ : ℝ) (D l : ℕ) : Finset ℕ :=
  primesIoc (yScale X θ D (l + 1)) (zPt X θ D l)

/-- Cutpoint `w_i` in `[bufTop l, yScale l]` determined by choice `a : Fin H`. -/
noncomputable def blockCut (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X : ℕ) (θ : ℝ) (D l : ℕ)
    (a : Fin (HParam A k C)) : ℝ :=
  if ha : a.val = 0 then yScale X θ D l
  else
    let prev := admChunks (admissible ρ A (topBand X θ D l)) (HParam A k C) ⟨a.val - 1, by omega⟩
    if hp : prev.Nonempty then max (bufTop X θ D l) ((prev.min' hp : ℝ) - 1 / 2)
    else yScale X θ D l

/-- Insertion interval `I_i = (zPt l, blockCut l a]` for 0-based block `l`. -/
noncomputable def insInt (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X : ℕ) (θ : ℝ) (D l : ℕ)
    (a : Fin (HParam A k C)) : Finset ℕ :=
  primesIoc (zPt X θ D l) (blockCut ρ A k C X θ D l a)

lemma blockCut_bounds {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D l : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hyB : 2 ≤ yScale X θ D (l + 1))
    (hYsH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D (l + 1))
    (a : Fin (HParam A k C)) :
    let w := blockCut ρ A k C X θ D l a
    let chunks := admChunks (admissible ρ A (topBand X θ D l)) (HParam A k C)
    bufTop X θ D l ≤ w ∧ w ≤ yScale X θ D l ∧
    (∀ r : Fin (HParam A k C), r.val < a.val → ∀ p ∈ chunks r, w < (p : ℝ)) ∧
    (∀ r : Fin (HParam A k C), a.val ≤ r.val → ∀ p ∈ chunks r, (p : ℝ) ≤ w) := by
  obtain ⟨hyz, hzb, hbt⟩ := yScale_le_zPt_le_bufTop_le_yTop hD hyB
  let S := admissible ρ A (topBand X θ D l)
  have hH : 1 ≤ HParam A k C := HParam_pos A k hC
  have hmin : ∀ p ∈ S, 4 * HParam A k C ≤ p := fun p hp => by
    have hpt := (mem_primesIoc (by linarith) (by linarith)).mp (Finset.filter_subset _ _ hp)
    exact_mod_cast (by linarith : (4 * (HParam A k C : ℝ)) ≤ (p : ℝ))
  have hmass : 1 / 2 ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := by
    have h := sum_inv_admissible_LBand_ge hpal (show 2 ≤ bufTop X θ D l by linarith)
    rw [bufTop_pow_LBand hD X θ l] at h
    exact h
  obtain ⟨hsub, _, hord⟩ := admChunks_spec hH hmin hmass
  dsimp only [blockCut]
  split_ifs with ha hp
  · refine ⟨hbt, le_rfl, fun r hr => by omega, fun r _ p hp' => ?_⟩
    exact ((mem_primesIoc (by linarith) (by linarith)).mp (Finset.filter_subset _ _ (hsub r hp'))).2.2
  · have ha1 : a.val - 1 < HParam A k C := by omega
    have hmS : (admChunks S (HParam A k C) ⟨a.val - 1, ha1⟩).min' hp ∈ S :=
      hsub _ (Finset.min'_mem _ hp)
    have hm_gt : bufTop X θ D l < ((admChunks S (HParam A k C) ⟨a.val - 1, ha1⟩).min' hp : ℝ) :=
      ((mem_primesIoc (by linarith) (by linarith)).mp (Finset.filter_subset _ _ hmS)).2.1
    have hm_le : ((admChunks S (HParam A k C) ⟨a.val - 1, ha1⟩).min' hp : ℝ) ≤ yScale X θ D l :=
      ((mem_primesIoc (by linarith) (by linarith)).mp (Finset.filter_subset _ _ hmS)).2.2
    refine ⟨le_max_left _ _, max_le hbt (by linarith), ?_, ?_⟩
    · intro r hr p hp'
      have hge : (admChunks S (HParam A k C) ⟨a.val - 1, ha1⟩).min' hp ≤ p := by
        rcases eq_or_lt_of_le (show r.val ≤ a.val - 1 by omega) with heq | hlt
        · rw [show r = ⟨a.val - 1, ha1⟩ from Fin.ext heq] at hp'
          exact Finset.min'_le _ p hp'
        · exact (hord r ⟨a.val - 1, ha1⟩ hlt p hp' _ (Finset.min'_mem _ hp)).le
      have hger : ((admChunks S (HParam A k C) ⟨a.val - 1, ha1⟩).min' hp : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge
      exact max_lt (by linarith) (by linarith)
    · intro r hr p hp'
      have hlt : p < (admChunks S (HParam A k C) ⟨a.val - 1, ha1⟩).min' hp :=
        hord ⟨a.val - 1, ha1⟩ r (by dsimp; omega) _ (Finset.min'_mem _ hp) p hp'
      have hltr : (p : ℝ) + 1 ≤ ((admChunks S (HParam A k C) ⟨a.val - 1, ha1⟩).min' hp : ℝ) := by exact_mod_cast hlt
      exact le_max_of_le_right (by linarith)
  · exact absurd (admChunks_nonempty hH hmin hmass ⟨a.val - 1, by omega⟩) hp

/-- Eligibility of an insertion support `E ⊆ I_l` relative to history `hAbove` and final band `G`. -/
def IsEligible (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ) (yB : ℝ)
    (hAbove E G : Finset ℕ) : Prop :=
  1 ≤ E.card ∧ E.card ≤ HParam A k C ∧
  (∀ p ∈ E, paletteCard ρ p 1 ≤ BStar A) ∧
  G.card = k ∧ (∀ p ∈ G, paletteCard ρ p 1 ≤ BStar A) ∧
  PreservesAfter ρ hAbove E G ⌊yB⌋₊

/-- Goodness of a single block `(yB, zP, bT, w, yT)` on high support `d`. -/
def IsGoodBlock (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ) (yB zP bT w : ℝ)
    (hAbove E buf G : Finset ℕ) : Prop :=
  buf = ∅ ∧ IsEligible ρ A k C yB hAbove E G ∧
  (∀ p ∈ E, bT < (p : ℝ)) ∧ (∀ p ∈ E, (p : ℝ) ≤ w) ∧ (∀ p ∈ G, yB < (p : ℝ) ∧ (p : ℝ) ≤ zP)

/-- Block `l` is good on full support `d` under choice `a`. -/
def IsGoodBlockAt (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X : ℕ) (θ : ℝ) (D l : ℕ)
    (a : Fin (HParam A k C)) (d : Finset ℕ) : Prop :=
  let yB := yScale X θ D (l + 1)
  let zP := zPt X θ D l
  let bT := bufTop X θ D l
  let w := blockCut ρ A k C X θ D l a
  IsGoodBlock ρ A k C yB zP bT w
    (d.filter (fun p => w < (p : ℝ)))
    (d ∩ primesIoc zP w)
    (d ∩ primesIoc zP bT)
    (d ∩ primesIoc yB zP)

lemma isGoodBlockAt_congr_above {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D l : ℕ} {θ : ℝ}
    {a : Fin (HParam A k C)} {d₁ d₂ : Finset ℕ}
    (hlo : yScale X θ D (l + 1) ≤ zPt X θ D l)
    (hzb : zPt X θ D l ≤ bufTop X θ D l)
    (hbw : bufTop X θ D l ≤ blockCut ρ A k C X θ D l a)
    (hy0 : 0 ≤ yScale X θ D (l + 1))
    (heq : ∀ p : ℕ, yScale X θ D (l + 1) < (p : ℝ) → (p ∈ d₁ ↔ p ∈ d₂)) :
    IsGoodBlockAt ρ A k C X θ D l a d₁ ↔ IsGoodBlockAt ρ A k C X θ D l a d₂ := by
  have h1 : d₁.filter (fun p : ℕ => blockCut ρ A k C X θ D l a < (p : ℝ)) =
      d₂.filter (fun p : ℕ => blockCut ρ A k C X θ D l a < (p : ℝ)) := by
    ext p; simp only [Finset.mem_filter]
    exact and_congr_left fun hp => heq p (by linarith)
  have h2 : d₁ ∩ primesIoc (zPt X θ D l) (blockCut ρ A k C X θ D l a) =
      d₂ ∩ primesIoc (zPt X θ D l) (blockCut ρ A k C X θ D l a) := by
    ext p; simp only [Finset.mem_inter]
    exact and_congr_left fun hp => heq p (by
      have := (mem_primesIoc (by linarith) (by linarith)).mp hp; linarith)
  have h3 : d₁ ∩ primesIoc (zPt X θ D l) (bufTop X θ D l) =
      d₂ ∩ primesIoc (zPt X θ D l) (bufTop X θ D l) := by
    ext p; simp only [Finset.mem_inter]
    exact and_congr_left fun hp => heq p (by
      have := (mem_primesIoc (by linarith) (by linarith)).mp hp; linarith)
  have h4 : d₁ ∩ primesIoc (yScale X θ D (l + 1)) (zPt X θ D l) =
      d₂ ∩ primesIoc (yScale X θ D (l + 1)) (zPt X θ D l) := by
    ext p; simp only [Finset.mem_inter]
    exact and_congr_left fun hp => heq p ((mem_primesIoc hy0 (by linarith)).mp hp).2.1
  dsimp only [IsGoodBlockAt]; rw [h1, h2, h3, h4]

/-! ### 4. Single-block good probability lower bound -/

/-- Explicit positive constant `κ(A, k, C)` independent of `D`. -/
noncomputable def kappaParam (A : ℝ) (k C : ℕ) : ℝ :=
  let H := HParam A k C
  (1 / (cMert * (LBand : ℝ))) ^ 2 *
  (1 / (4 * (max 1 k : ℝ))) ^ k *
  (1 / (4 * (H : ℝ))) ^ H *
  (1 / (H : ℝ)) *
  (1 / cMert)

lemma kappaParam_pos (A : ℝ) (k : ℕ) {C : ℕ} (hC : 1 ≤ C) : 0 < kappaParam A k C := by
  have hH : (0 : ℝ) < HParam A k C := Nat.cast_pos.mpr (HParam_pos A k hC)
  have hL : (0 : ℝ) < LBand := by exact_mod_cast (by have := LBand_ge_two; omega : 0 < LBand)
  have hk : (0 : ℝ) < max 1 k := by positivity
  have hc := cMert_pos
  dsimp [kappaParam]
  positivity

lemma kappaParam_le_one (A : ℝ) (k : ℕ) {C : ℕ} (hC : 1 ≤ C) : kappaParam A k C ≤ 1 := by
  have hH : (1 : ℝ) ≤ HParam A k C := by exact_mod_cast HParam_pos A k hC
  have hL : (2 : ℝ) ≤ LBand := by exact_mod_cast LBand_ge_two
  have hc : (1 : ℝ) ≤ cMert := by norm_num [cMert]
  have hk : (1 : ℝ) ≤ (max 1 k : ℝ) := le_max_left _ _
  have h1 : 1 / (cMert * (LBand : ℝ)) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
  have h2 : 1 / (4 * (max 1 k : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have h3 : 1 / (4 * (HParam A k C : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have h4 : 1 / (HParam A k C : ℝ) ≤ 1 := div_le_one_of_le₀ hH (by positivity)
  have h5 : 1 / cMert ≤ 1 := div_le_one_of_le₀ hc (by positivity)
  dsimp [kappaParam]
  have p1 : (1 / (cMert * (LBand : ℝ))) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h1
  have p2 : (1 / (4 * (max 1 k : ℝ))) ^ k ≤ 1 := pow_le_one₀ (by positivity) h2
  have p3 : (1 / (4 * (HParam A k C : ℝ))) ^ HParam A k C ≤ 1 := pow_le_one₀ (by positivity) h3
  have hmle : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun _ hx1 hy _ => by nlinarith
  exact hmle (by positivity) (hmle (by positivity) (hmle (by positivity)
    (hmle (by positivity) p1 (by positivity) p2) (by positivity) p3) (by positivity) h4) (by positivity) h5

private lemma bernWeight_eq_empty_mul {S d : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) (hd : d ⊆ S) :
    bernWeight S d = (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) * ∏ p ∈ d, ((p : ℝ) - 1)⁻¹ := by
  rw [bernWeight_eq_inv_prod_mul hd, ← Finset.prod_sdiff hd, Nat.cast_prod, ← Finset.prod_inv_distrib]
  rw [mul_assoc (∏ p ∈ S \ d, _), ← Finset.prod_mul_distrib, mul_comm (∏ p ∈ S \ d, _)]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS p (hd hp)
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  dsimp [id]; field_simp [hp0, hp1]

private lemma prod_one_sub_inv_pow_band {v : ℝ} (hv : 2 ≤ v) {m : ℕ} (hm : 1 ≤ m) :
    1 / (cMert * (m : ℝ)) ≤ ∏ p ∈ primesIoc v (v ^ m), (1 - (p : ℝ)⁻¹) := by
  have hvm : v ≤ v ^ m := le_self_pow₀ (by linarith) (by omega)
  have h := prod_one_sub_inv_primesIoc_ge hv hvm
  rw [Real.log_pow] at h
  have hlv : (0 : ℝ) < Real.log v := Real.log_pos (by linarith)
  have hc := cMert_pos
  have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine le_trans ?_ h
  rw [show Real.log v / (cMert * ((m : ℝ) * Real.log v)) = 1 / (cMert * (m : ℝ)) by
    field_simp [hlv.ne', hc.ne', hmr.ne']]

/-- Interchange product over `Fin n` with sum over `Fintype.piFinset`. -/
lemma sum_piFinset_prod_fin {β : Type*} [DecidableEq β] :
    ∀ (n : ℕ) (S : Fin n → Finset β) (f : Fin n → β → ℝ),
      ∑ t ∈ Fintype.piFinset S, ∏ r : Fin n, f r (t r) =
        ∏ r : Fin n, ∑ p ∈ S r, f r p
  | 0, S, f => by
    have h : Fintype.piFinset S = {Fin.elim0} := by
      ext t; simp [funext_iff]
    rw [h, Finset.sum_singleton]; simp
  | n + 1, S, f => by
    let S' : Fin n → Finset β := fun r => S r.castSucc
    let e_to : (Fin (n + 1) → β) → (Fin n → β) × β := fun t => (fun r => t r.castSucc, t (Fin.last n))
    let e_inv : (Fin n → β) × β → (Fin (n + 1) → β) := fun p => Fin.snoc p.1 p.2
    have hbij : ∑ t ∈ Fintype.piFinset S, ∏ r : Fin (n + 1), f r (t r) =
        ∑ p ∈ Fintype.piFinset S' ×ˢ S (Fin.last n), ∏ r : Fin (n + 1), f r (e_inv p r) := by
      refine Finset.sum_nbij' e_to e_inv ?_ ?_ ?_ ?_ ?_
      · intro t ht; exact Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mpr fun r => Fintype.mem_piFinset.mp ht _, Fintype.mem_piFinset.mp ht _⟩
      · intro p hp; refine Fintype.mem_piFinset.mpr fun r => Fin.lastCases ?_ ?_ r
        · simpa [e_inv] using (Finset.mem_product.mp hp).2
        · intro i; simpa [e_inv, S'] using Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).1 i
      · intro t _; funext r; refine Fin.lastCases ?_ ?_ r <;> simp [e_to, e_inv]
      · intro p _; exact Prod.ext (funext fun r => by simp [e_to, e_inv]) (by simp [e_to, e_inv])
      · intro t _
        have : e_inv (e_to t) = t := by funext r; refine Fin.lastCases ?_ ?_ r <;> simp [e_to, e_inv]
        rw [this]
    rw [hbij, Finset.sum_product, Fin.prod_univ_castSucc, ← sum_piFinset_prod_fin n S' (fun r => f r.castSucc)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fin.prod_univ_castSucc]; simp [e_inv]

private lemma sum_finBand_admissible_ge {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) {v : ℝ} (hv : 2 ≤ v) {k : ℕ} (hvk : 4 * (k : ℝ) ≤ v) :
    (1 / (cMert * (LBand : ℝ))) * (1 / (4 * (max 1 k : ℝ))) ^ k ≤
      ∑ G ∈ (primesIoc v (v ^ LBand)).powerset,
        bernWeight (primesIoc v (v ^ LBand)) G *
          (if G.card = k ∧ ∀ p ∈ G, paletteCard ρ p 1 ≤ BStar A then 1 else 0) := by
  set B := primesIoc v (v ^ LBand)
  have hBpr : ∀ p ∈ B, 2 ≤ p := fun p hp => (prime_of_mem_primesIoc hp).two_le
  have hBnn : ∀ p ∈ B, 1 ≤ p := fun p hp => by have := hBpr p hp; omega
  have hP0 := prod_one_sub_inv_pow_band hv (show 1 ≤ LBand by have := LBand_ge_two; omega)
  by_cases hk : k = 0
  · subst hk
    simp only [pow_zero, mul_one]
    have hle : bernWeight B ∅ ≤ ∑ G ∈ B.powerset, bernWeight B G *
        (if G.card = 0 ∧ ∀ p ∈ G, paletteCard ρ p 1 ≤ BStar A then 1 else 0) := by
      refine (le_trans (le_of_eq (by simp))
        (Finset.single_le_sum (fun G _ => mul_nonneg (bernWeight_nonneg hBnn G) (by split_ifs <;> norm_num))
          (Finset.mem_powerset.mpr (Finset.empty_subset _))))
    exact hP0.trans ((by simp [bernWeight] : ∏ p ∈ B, (1 - (p : ℝ)⁻¹) = bernWeight B ∅).le.trans hle)
  · have hk1 : 1 ≤ k := by omega
    have hmax : (max 1 k : ℝ) = (k : ℝ) := by simp [hk1]
    rw [hmax]
    set S := admissible ρ A B
    have hmin : ∀ p ∈ S, 4 * k ≤ p := fun p hp => by
      have hm := (mem_primesIoc (by linarith) (by positivity)).mp (Finset.filter_subset _ _ hp)
      exact_mod_cast (by linarith : (4 * k : ℝ) ≤ (p : ℝ))
    have hmass : 1 / 2 ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := sum_inv_admissible_LBand_ge hpal hv
    obtain ⟨hsub, hcmass, hord⟩ := admChunks_spec hk1 hmin hmass
    let chunks := admChunks S k
    let toSet : (Fin k → ℕ) → Finset ℕ := fun t => Finset.univ.image t
    have hinj : Set.InjOn toSet (Fintype.piFinset chunks : Set (Fin k → ℕ)) := by
      intro t₁ h1 t₂ h2 heq
      funext r
      have hr1 : t₁ r ∈ toSet t₂ := heq ▸ Finset.mem_image_of_mem t₁ (Finset.mem_univ r)
      rcases Finset.mem_image.mp hr1 with ⟨r', _, hrr'⟩
      by_contra hne
      have hrne : r.val ≠ r'.val := fun h => hne (by rw [← hrr', Fin.ext h])
      rcases lt_or_gt_of_ne hrne with hlt | hlt
      · have := hord r r' hlt _ (Fintype.mem_piFinset.mp h1 r) _ (Fintype.mem_piFinset.mp h2 r'); omega
      · have := hord r' r hlt _ (Fintype.mem_piFinset.mp h2 r') _ (Fintype.mem_piFinset.mp h1 r); omega
    have hmaps : (Fintype.piFinset chunks).image toSet ⊆ B.powerset := by
      intro G hG; rcases Finset.mem_image.mp hG with ⟨t, ht, rfl⟩
      refine Finset.mem_powerset.mpr fun p hp => ?_
      rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
      exact Finset.filter_subset _ _ (hsub r (Fintype.mem_piFinset.mp ht r))
    have hprod_lb : (1 / (4 * (k : ℝ))) ^ k ≤
        ∏ r : Fin k, ∑ p ∈ chunks r, ((p : ℝ) - 1)⁻¹ := by
      calc (1 / (4 * (k : ℝ))) ^ k = ∏ _r : Fin k, (1 / (4 * (k : ℝ))) := by simp
        _ ≤ ∏ r : Fin k, ∑ p ∈ chunks r, ((p : ℝ) - 1)⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun r _ =>
            (hcmass r).trans (Finset.sum_le_sum fun p hp => by
              have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hBpr p (Finset.filter_subset _ _ (hsub r hp))
              exact inv_anti₀ (by linarith) (by linarith))
    have hsum_pi' : ∑ t ∈ Fintype.piFinset chunks, ∏ r : Fin k, ((t r : ℝ) - 1)⁻¹ =
        ∏ r : Fin k, ∑ p ∈ chunks r, ((p : ℝ) - 1)⁻¹ :=
      sum_piFinset_prod_fin k chunks (fun _ p => ((p : ℝ) - 1)⁻¹)
    have hterm_eq : ∀ t ∈ Fintype.piFinset chunks,
        (∏ p ∈ B, (1 - (p : ℝ)⁻¹)) * ∏ r : Fin k, ((t r : ℝ) - 1)⁻¹ =
        bernWeight B (toSet t) *
          (if (toSet t).card = k ∧ ∀ p ∈ toSet t, paletteCard ρ p 1 ≤ BStar A then 1 else 0) := by
      intro t ht
      have htinj : Set.InjOn t ((Finset.univ : Finset (Fin k)) : Set (Fin k)) := by
        intro r₁ _ r₂ _ heq; by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have := hord r₁ r₂ hlt _ (Fintype.mem_piFinset.mp ht r₁) _ (Fintype.mem_piFinset.mp ht r₂); omega
        · have := hord r₂ r₁ hlt _ (Fintype.mem_piFinset.mp ht r₂) _ (Fintype.mem_piFinset.mp ht r₁); omega
      have hcard : (toSet t).card = k := by
        rw [Finset.card_image_of_injOn htinj, Finset.card_fin]
      have hadm : ∀ p ∈ toSet t, paletteCard ρ p 1 ≤ BStar A := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
        exact (Finset.mem_filter.mp (hsub r (Fintype.mem_piFinset.mp ht r))).2
      split_ifs with h_ok
      swap; · exact absurd ⟨hcard, hadm⟩ h_ok
      rw [mul_one]
      have htsub : toSet t ⊆ B := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
        exact Finset.filter_subset _ _ (hsub r (Fintype.mem_piFinset.mp ht r))
      rw [bernWeight_eq_empty_mul hBpr htsub, Finset.prod_image htinj]
    have hP0_nn : 0 ≤ ∏ p ∈ B, (1 - (p : ℝ)⁻¹) := le_trans (by have := cMert_pos; positivity : (0 : ℝ) ≤ 1 / (cMert * (LBand : ℝ))) hP0
    calc (1 / (cMert * (LBand : ℝ))) * (1 / (4 * (k : ℝ))) ^ k
        ≤ (∏ p ∈ B, (1 - (p : ℝ)⁻¹)) * (∏ r : Fin k, ∑ p ∈ chunks r, ((p : ℝ) - 1)⁻¹) :=
          mul_le_mul hP0 hprod_lb (by positivity) hP0_nn
      _ = ∑ t ∈ Fintype.piFinset chunks, (∏ p ∈ B, (1 - (p : ℝ)⁻¹)) * ∏ r : Fin k, ((t r : ℝ) - 1)⁻¹ := by
          rw [← hsum_pi', Finset.mul_sum]
      _ = ∑ G ∈ (Fintype.piFinset chunks).image toSet, bernWeight B G *
            (if G.card = k ∧ ∀ p ∈ G, paletteCard ρ p 1 ≤ BStar A then 1 else 0) := by
          rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl hterm_eq
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hmaps fun G _ _ =>
          mul_nonneg (bernWeight_nonneg hBnn G) (by split_ifs <;> norm_num)

set_option maxHeartbeats 600000 in
/-- Single-block pigeonhole lower bound (Section 3, lines 92–100): given any entering history
`hIn` of primes strictly above `y_l`, block `l` is good with probability at least `κ / D`. -/
theorem goodBlock_prob_ge {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D l : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hcont : HasBoundedContinuations ρ k C)
    (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hyB : 2 ≤ yScale X θ D (l + 1))
    (hYs : 4 * ((HParam A k C + k : ℕ) : ℝ) ≤ yScale X θ D (l + 1))
    {hIn : Finset ℕ} (hhIn : ∀ p ∈ hIn, Nat.Prime p ∧ yScale X θ D l < (p : ℝ)) :
    kappaParam A k C / (D : ℝ) ≤
      (HParam A k C : ℝ)⁻¹ * ∑ a : Fin (HParam A k C),
        ∑ dBlk ∈ (primesIoc (yScale X θ D (l + 1)) (yScale X θ D l)).powerset,
          bernWeight (primesIoc (yScale X θ D (l + 1)) (yScale X θ D l)) dBlk *
            (if IsGoodBlockAt ρ A k C X θ D l a (hIn ∪ dBlk) then 1 else 0) := by
  set yB := yScale X θ D (l + 1)
  set zP := zPt X θ D l
  set bT := bufTop X θ D l
  set yT := yScale X θ D l
  set H := HParam A k C
  have hH : 1 ≤ H := HParam_pos A k hC
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  obtain ⟨hyz, hzb, hbt⟩ := yScale_le_zPt_le_bufTop_le_yTop hD hyB
  set T := topBand X θ D l
  set U := bufBand X θ D l
  set V := finBand X θ D l
  have hTpr : ∀ p ∈ T, Nat.Prime p := fun _ hp => prime_of_mem_primesIoc hp
  have hUpr : ∀ p ∈ U, Nat.Prime p := fun _ hp => prime_of_mem_primesIoc hp
  have hVpr : ∀ p ∈ V, Nat.Prime p := fun _ hp => prime_of_mem_primesIoc hp
  have hTnn : ∀ p ∈ T, 1 ≤ p := fun p hp => (hTpr p hp).one_le
  have hUnn : ∀ p ∈ U, 1 ≤ p := fun p hp => (hUpr p hp).one_le
  have hVnn : ∀ p ∈ V, 1 ≤ p := fun p hp => (hVpr p hp).one_le
  have hV_disj_U : Disjoint V U := primesIoc_disjoint le_rfl
  have hVU_disj_T : Disjoint (V ∪ U) T := by
    dsimp only [V, U, T, finBand, bufBand, topBand]
    rw [primesIoc_union hyz hzb]; exact primesIoc_disjoint le_rfl
  have hblk_eq : primesIoc yB yT = (V ∪ U) ∪ T := by
    dsimp only [V, U, T, finBand, bufBand, topBand, yB, yT]
    rw [primesIoc_union hyz hzb, primesIoc_union (hyz.trans hzb) hbt]
  -- Prepare top-band chunks
  set S := admissible ρ A T
  have hYsH : 4 * (H : ℝ) ≤ yB := by push_cast at hYs; linarith
  have hYsk : 4 * (k : ℝ) ≤ yB := by push_cast at hYs; linarith
  have hminS : ∀ p ∈ S, 4 * H ≤ p := fun p hp => by
    have hm := (mem_primesIoc (by linarith) (by linarith)).mp (Finset.filter_subset _ _ hp)
    exact_mod_cast (by linarith : (4 * H : ℝ) ≤ (p : ℝ))
  have hmassS : 1 / 2 ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := by
    have h := sum_inv_admissible_LBand_ge hpal (show 2 ≤ bT by linarith)
    dsimp only [bT] at h; rw [bufTop_pow_LBand hD X θ l] at h; exact h
  obtain ⟨hsubS, hcmassS, hordS⟩ := admChunks_spec hH hminS hmassS
  let chunks := admChunks S H
  have hcut := fun a : Fin H => blockCut_bounds (X := X) (θ := θ) (D := D) (l := l) hpal hC hD hyB hYsH a
  -- Step 1: For fixed admissible `G ⊆ V` of card `k`, prove top-band + `a` sum ≥ `(1/(cMert*L)) * (1/(4H))^H`
  have htop_lb : ∀ G ∈ V.powerset, G.card = k → (∀ p ∈ G, paletteCard ρ p 1 ≤ BStar A) →
      (1 / (cMert * (LBand : ℝ))) * (1 / (4 * (H : ℝ))) ^ H ≤
        ∑ a : Fin H, ∑ dT ∈ T.powerset, bernWeight T dT *
          (if IsGoodBlockAt ρ A k C X θ D l a (hIn ∪ (G ∪ ∅ ∪ dT)) then 1 else 0) := by
    intro G hGV hGk hGadm
    have hGsub : G ⊆ V := Finset.mem_powerset.mp hGV
    have hGpr : ∀ p ∈ G, Nat.Prime p := fun p hp => hVpr p (hGsub hp)
    have hGgt : ∀ p ∈ G, ⌊yB⌋₊ < p := fun p hp => by
      have hm := (mem_primesIoc (by linarith) (by linarith)).mp (hGsub hp)
      exact Nat.floor_lt (by linarith) |>.mpr hm.2.1
    obtain ⟨F, hFcard, hFmem⟩ := hcont ⌊yB⌋₊ (primeWord G)
      (isDecPrimeWord_primeWord hGpr) (by rw [length_primeWord, hGk])
      (fun p hp => hGgt p (mem_primeWord.mp hp))
    -- Construct the finite record set `recSet = (G.attach → Finset)` × `F` of size ≤ `H`
    let gWord := primeWord G
    have hglen : gWord.length = k := by rw [length_primeWord, hGk]
    let palAt : Fin k → Finset ℕ := fun j => palette ρ (gWord[j.val]'(by omega)) 1
    let recSet := Fintype.piFinset palAt ×ˢ F
    have hrec_card : recSet.card ≤ H := by
      rw [Finset.card_product, Fintype.card_piFinset]; dsimp only [H]; rw [HParam, mul_comm]
      have hpal_prod : ∏ j : Fin k, (palAt j).card ≤ ∏ _j : Fin k, BStar A :=
        Finset.prod_le_prod fun j _ => hGadm _ (mem_primeWord.mp (List.getElem_mem _))
      simp only [Finset.prod_const, Finset.card_fin] at hpal_prod
      exact Nat.mul_le_mul hFcard hpal_prod
    let pref : (Fin H → ℕ) → Fin (H + 1) → Finset ℕ := fun t b =>
      (Finset.univ.filter (fun r : Fin H => r.val < b.val)).image t
    let recVal : (Fin H → ℕ) → Fin (H + 1) → (Fin k → ℕ) × (List ℕ → List ℕ) := fun t b =>
      (fun j => emittedDigit ρ (toPPWord (primeWord (hIn ∪ pref t b ∪ G.filter (fun r => gWord[j.val]'(by omega) < r))))
          (gWord[j.val]'(by omega)) 1,
       continuation ρ ⌊yB⌋₊ (primeWord (hIn ∪ pref t b ∪ G)))
    have hpref_sub : ∀ t ∈ Fintype.piFinset chunks, ∀ b : Fin (H + 1), pref t b ⊆ T := by
      intro t ht b p hp
      rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
      exact Finset.filter_subset _ _ (hsubS r (Fintype.mem_piFinset.mp ht r))
    have hrec_maps : ∀ t ∈ Fintype.piFinset chunks, ∀ b : Fin (H + 1), recVal t b ∈ recSet := by
      intro t ht b
      have hhp : ∀ p ∈ hIn ∪ pref t b, Nat.Prime p ∧ zP < (p : ℝ) := fun p hp => by
        rcases Finset.mem_union.mp hp with h | h
        · exact ⟨(hhIn p h).1, by linarith [(hhIn p h).2]⟩
        · have hm := (mem_primesIoc (by linarith) (by linarith)).mp (hpref_sub t ht b h)
          exact ⟨hm.1, by linarith⟩
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
      · set pj := gWord[j.val]'(by omega)
        have hpjG : pj ∈ G := mem_primeWord.mp (List.getElem_mem _)
        have hpj_le : (pj : ℝ) ≤ zP := ((mem_primesIoc (by linarith) (by linarith)).mp (hGsub hpjG)).2.2
        refine emittedDigit_mem_palette (hGpr pj hpjG).one_le
          (isDecPPWord_toPPWord (isDecPrimeWord_primeWord fun r hr => ?_)) ?_
        · rcases Finset.mem_union.mp hr with h | h
          · exact (hhp r h).1
          · exact hGpr r (Finset.mem_filter.mp h).1
        · intro pe hpe; rcases List.mem_map.mp hpe with ⟨r, hr, rfl⟩
          rcases Finset.mem_union.mp (mem_primeWord.mp hr) with h | h
          · exact_mod_cast (by linarith [(hhp r h).2] : (pj : ℝ) < (r : ℝ))
          · exact (Finset.mem_filter.mp h).2
      · have hgt : ∀ p ∈ hIn ∪ pref t b, ∀ q ∈ G, q < p := fun p hp q hq => by
          have hqle := ((mem_primesIoc (by linarith) (by linarith)).mp (hGsub hq)).2.2
          exact_mod_cast (by linarith [(hhp p hp).2] : (q : ℝ) < (p : ℝ))
        have hu_eq : primeWord (hIn ∪ pref t b ∪ G) = primeWord (hIn ∪ pref t b) ++ primeWord G :=
          primeWord_union_of_gt hgt
        dsimp only [recVal]; rw [hu_eq]
        exact hFmem (primeWord (hIn ∪ pref t b))
          (isDecPrimeWord_primeWord fun p hp => (hhp p hp).1)
          fun p hp => ⟨Nat.floor_lt (by linarith) |>.mpr (by linarith [(hhp p (mem_primeWord.mp hp)).2]),
            fun q hq => hgt p (mem_primeWord.mp hp) q (mem_primeWord.mp hq)⟩
    -- Pigeonhole: every `t ∈ piFinset chunks` has `a < b` with `recVal t a.castSucc = recVal t b`
    have hpig : ∀ t ∈ Fintype.piFinset chunks,
        ∃ (a : Fin H) (b : Fin (H + 1)), a.val < b.val ∧ recVal t a.castSucc = recVal t b := by
      intro t ht
      obtain ⟨b₁, _, b₂, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (by rw [Finset.card_fin]; omega : recSet.card < (Finset.univ : Finset (Fin (H + 1))).card)
        (fun b _ => hrec_maps t ht b)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact ⟨⟨b₁.val, by omega⟩, b₂, hlt, heq⟩
      · exact ⟨⟨b₂.val, by omega⟩, b₁, hlt, heq.symm⟩
    -- If `a < b` and `recVal t a = recVal t b`, then `dT = pref t b` makes block `l` good at `a`
    have hgood_of_eq : ∀ t ∈ Fintype.piFinset chunks, ∀ (a : Fin H) (b : Fin (H + 1)),
        a.val < b.val → recVal t a.castSucc = recVal t b →
        IsGoodBlockAt ρ A k C X θ D l a (hIn ∪ (G ∪ ∅ ∪ pref t b)) := by
      intro t ht a b hab heq
      obtain ⟨hbw, hwy, hgt_w, hle_w⟩ := hcut a
      set w := blockCut ρ A k C X θ D l a
      set d := hIn ∪ (G ∪ ∅ ∪ pref t b)
      have htinj : Set.InjOn t ((Finset.univ : Finset (Fin H)) : Set (Fin H)) := by
        intro r₁ _ r₂ _ h; by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have := hordS r₁ r₂ hlt _ (Fintype.mem_piFinset.mp ht r₁) _ (Fintype.mem_piFinset.mp ht r₂); omega
        · have := hordS r₂ r₁ hlt _ (Fintype.mem_piFinset.mp ht r₂) _ (Fintype.mem_piFinset.mp ht r₁); omega
      have hA_eq : d.filter (fun p : ℕ => w < (p : ℝ)) = hIn ∪ pref t a.castSucc := by
        ext p; simp only [d, Finset.mem_filter, Finset.mem_union, Finset.notMem_empty, or_false, pref, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hp | hpG | ⟨r, hrb, rfl⟩, hpw⟩
          · exact Or.inl hp
          · have := ((mem_primesIoc (by linarith) (by linarith)).mp (hGsub hpG)).2.2; linarith
          · refine Or.inr ⟨r, ?_, rfl⟩
            by_contra hge
            have := hle_w r (not_lt.mp hge) (t r) (Fintype.mem_piFinset.mp ht r); linarith
        · rintro (hp | ⟨r, hra, rfl⟩)
          · exact ⟨Or.inl hp, by linarith [(hhIn p hp).2]⟩
          · exact ⟨Or.inr (Or.inr ⟨r, by dsimp at hra; omega, rfl⟩),
              hgt_w r hra (t r) (Fintype.mem_piFinset.mp ht r)⟩
      set E_set := (Finset.univ.filter (fun r : Fin H => a.val ≤ r.val ∧ r.val < b.val)).image t
      have hE_eq : d ∩ primesIoc zP w = E_set := by
        ext p; simp only [d, E_set, Finset.mem_inter, Finset.mem_union, Finset.notMem_empty, or_false,
          pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hp | hpG | ⟨r, hrb, rfl⟩, hpI⟩
          · have hpm := (mem_primesIoc (by linarith) (by linarith)).mp hpI
            linarith [(hhIn p hp).2]
          · have hpm := (mem_primesIoc (by linarith) (by linarith)).mp hpI
            have := ((mem_primesIoc (by linarith) (by linarith)).mp (hGsub hpG)).2.2; linarith
          · have hpm := (mem_primesIoc (by linarith) (by linarith)).mp hpI
            refine ⟨r, ⟨?_, hrb⟩, rfl⟩
            by_contra hlt
            have := hgt_w r (not_le.mp hlt) (t r) (Fintype.mem_piFinset.mp ht r); linarith
        · rintro ⟨r, ⟨har, hrb⟩, rfl⟩
          have htr := Finset.filter_subset _ _ (hsubS r (Fintype.mem_piFinset.mp ht r))
          have htm := (mem_primesIoc (by linarith) (by linarith)).mp htr
          exact ⟨Or.inr (Or.inr ⟨r, hrb, rfl⟩),
            (mem_primesIoc (by linarith) (by linarith)).mpr ⟨htm.1, by linarith, hle_w r har _ (Fintype.mem_piFinset.mp ht r)⟩⟩
      have hbuf_eq : d ∩ primesIoc zP bT = ∅ := by
        ext p; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hpd hpU
        have hpm := (mem_primesIoc (by linarith) (by linarith)).mp hpU
        simp only [d, Finset.mem_union, Finset.notMem_empty, or_false] at hpd
        rcases hpd with hp | hpG | hpP
        · linarith [(hhIn p hp).2]
        · have := ((mem_primesIoc (by linarith) (by linarith)).mp (hGsub hpG)).2.2; linarith
        · have := ((mem_primesIoc (by linarith) (by linarith)).mp (hpref_sub t ht b hpP)).2.1; linarith
      have hG_eq : d ∩ primesIoc yB zP = G := by
        ext p; simp only [d, Finset.mem_inter, Finset.mem_union, Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨hp | hpG | hpP, hpV⟩
          · have := ((mem_primesIoc (by linarith) (by linarith)).mp hpV).2.2; linarith [(hhIn p hp).2]
          · exact hpG
          · have := ((mem_primesIoc (by linarith) (by linarith)).mp hpV).2.2
            have := ((mem_primesIoc (by linarith) (by linarith)).mp (hpref_sub t ht b hpP)).2.1; linarith
        · intro hpG; exact ⟨Or.inr (Or.inl hpG), hGsub hpG⟩
      have hAE_eq : (hIn ∪ pref t a.castSucc) ∪ E_set = hIn ∪ pref t b := by
        ext p; simp only [E_set, pref, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ((hp | ⟨r, hra, rfl⟩) | ⟨r, ⟨_, hrb⟩, rfl⟩)
          · exact Or.inl hp
          · exact Or.inr ⟨r, by dsimp at hra; omega, rfl⟩
          · exact Or.inr ⟨r, hrb, rfl⟩
        · rintro (hp | ⟨r, hrb, rfl⟩)
          · exact Or.inl (Or.inl hp)
          · by_cases har : a.val ≤ r.val
            · exact Or.inr ⟨r, ⟨har, hrb⟩, rfl⟩
            · exact Or.inl (Or.inr ⟨r, by dsimp; omega, rfl⟩)
      have hE_card_ge : 1 ≤ E_set.card :=
        Finset.one_le_card.mpr ⟨t a, Finset.mem_image_of_mem t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hab⟩)⟩
      have hE_card_le : E_set.card ≤ H := by
        calc E_set.card ≤ (Finset.univ.filter (fun r : Fin H => a.val ≤ r.val ∧ r.val < b.val)).card := Finset.card_image_le
          _ ≤ (Finset.univ : Finset (Fin H)).card := Finset.card_filter_le _ _
          _ = H := Finset.card_fin H
      dsimp only [IsGoodBlockAt, IsGoodBlock, IsEligible]
      rw [hA_eq, hE_eq, hbuf_eq, hG_eq]
      refine ⟨rfl, ⟨hE_card_ge, hE_card_le, fun p hp => ?_, hGk, hGadm, ?_⟩, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
      · rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
        exact (Finset.mem_filter.mp (hsubS r (Fintype.mem_piFinset.mp ht r))).2
      · dsimp only [PreservesAfter]; rw [hAE_eq]
        have heq1 := congrArg Prod.fst heq
        have heq2 := congrArg Prod.snd heq
        dsimp [recVal] at heq1 heq2
        refine ⟨fun p hp => ?_, heq2.symm⟩
        rcases List.getElem_of_mem (mem_primeWord.mpr hp) with ⟨j, hj, hgj⟩
        have h := congrFun heq1 ⟨j, by rw [length_primeWord, hGk] at hj; exact hj⟩
        dsimp at h; convert h.symm using 2 <;> simp [gWord, hgj]
      · rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
        exact ((mem_primesIoc (by linarith) (by linarith)).mp (Finset.filter_subset _ _ (hsubS r (Fintype.mem_piFinset.mp ht r)))).2.1
      · rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
        exact hle_w r (Finset.mem_filter.mp hr).2.1 _ (Fintype.mem_piFinset.mp ht r)
      · exact ((mem_primesIoc (by linarith) (by linarith)).mp (hGsub hp)).2
    -- Weighted sampling distribution on `Fintype.piFinset chunks`
    let Z : Fin H → ℝ := fun r => ∑ p ∈ chunks r, ((p : ℝ) - 1)⁻¹
    have hZ_ge : ∀ r : Fin H, 1 / (4 * (H : ℝ)) ≤ Z r := fun r =>
      (hcmassS r).trans (Finset.sum_le_sum fun p hp => by
        have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hTpr p (Finset.filter_subset _ _ (hsubS r hp))).two_le
        exact inv_anti₀ (by linarith) (by linarith))
    have hZ_pos : ∀ r : Fin H, 0 < Z r := fun r => lt_of_lt_of_le (by positivity) (hZ_ge r)
    let q : Fin H → ℕ → ℝ := fun r p => ((p : ℝ) - 1)⁻¹ / Z r
    have hq_nn : ∀ r p, p ∈ chunks r → 0 ≤ q r p := fun r p hp => by
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hTpr p (Finset.filter_subset _ _ (hsubS r hp))).two_le
      exact div_nonneg (inv_nonneg.mpr (by linarith)) (hZ_pos r).le
    have hq_sum : ∀ r : Fin H, ∑ p ∈ chunks r, q r p = 1 := fun r => by
      dsimp [q]; simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ (hZ_pos r).ne'
    let Qwt : (Fin H → ℕ) → ℝ := fun t => ∏ r : Fin H, q r (t r)
    have hQwt_nn : ∀ t ∈ Fintype.piFinset chunks, 0 ≤ Qwt t := fun t ht =>
      Finset.prod_nonneg fun r _ => hq_nn r (t r) (Fintype.mem_piFinset.mp ht r)
    have hQwt_sum : ∑ t ∈ Fintype.piFinset chunks, Qwt t = 1 := by
      dsimp [Qwt]; rw [sum_piFinset_prod_fin]; exact Finset.prod_eq_one fun r _ => hq_sum r
    set Ptop := ∏ p ∈ T, (1 - (p : ℝ)⁻¹)
    have hPtop_ge : 1 / (cMert * (LBand : ℝ)) ≤ Ptop := by
      have h := prod_one_sub_inv_pow_band (show 2 ≤ bT by linarith) (show 1 ≤ LBand by have := LBand_ge_two; omega)
      dsimp only [bT] at h; rw [bufTop_pow_LBand hD X θ l] at h; exact h
    have hPtop_nn : 0 ≤ Ptop := le_trans (by have := cMert_pos; positivity : (0 : ℝ) ≤ 1 / (cMert * (LBand : ℝ))) hPtop_ge
    -- For each `a : Fin H` and `b : Fin (H + 1)` with `a < b`, relate Bernoulli mass on `dT.card = b` to `Qwt`
    have hab_bound : ∀ (a : Fin H) (b : Fin (H + 1)), a.val < b.val →
        Ptop * (1 / (4 * (H : ℝ))) ^ H *
          (∑ t ∈ Fintype.piFinset chunks, if recVal t a.castSucc = recVal t b then Qwt t else 0) ≤
        ∑ dT ∈ T.powerset.filter (fun d => d.card = b.val), bernWeight T dT *
          (if IsGoodBlockAt ρ A k C X θ D l a (hIn ∪ (G ∪ ∅ ∪ dT)) then 1 else 0) := by
      intro a b hab
      -- Pick a dummy default element in each `chunks r` for reconstructing a prefix representative
      have hne_c : ∀ r : Fin H, (chunks r).Nonempty := admChunks_nonempty hH hminS hmassS
      let defP : Fin H → ℕ := fun r => (hne_c r).choose
      have hdefP : ∀ r : Fin H, defP r ∈ chunks r := fun r => (hne_c r).choose_spec
      let proj : (Fin H → ℕ) → (Fin H → ℕ) := fun t r => if r.val < b.val then t r else defP r
      -- Notice `pref t b` and `pref t a.castSucc` only depend on `proj t`
      have hpref_proj : ∀ t (c : Fin (H + 1)), c.val ≤ b.val → pref (proj t) c = pref t c := by
        intro t c hcb; ext p; simp only [pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact exists_congr fun r => and_congr_right fun hr => by simp [proj, show r.val < b.val by omega]
      -- Split `Qwt t = Qpre(proj t) * Qsuf(t)` and sum over prefix set `Pset`
      let Pset : Finset (Fin b.val → ℕ) := Fintype.piFinset (fun r : Fin b.val => chunks ⟨r.val, by omega⟩)
      let Sset : Finset (Fin (H - b.val) → ℕ) := Fintype.piFinset (fun r : Fin (H - b.val) => chunks ⟨b.val + r.val, by omega⟩)
      let merge : (Fin b.val → ℕ) → (Fin (H - b.val) → ℕ) → (Fin H → ℕ) := fun tp ts r =>
        if hr : r.val < b.val then tp ⟨r.val, hr⟩ else ts ⟨r.val - b.val, by omega⟩
      have hmerge_mem : ∀ tp ∈ Pset, ∀ ts ∈ Sset, merge tp ts ∈ Fintype.piFinset chunks := by
        intro tp htp ts hts; refine Fintype.mem_piFinset.mpr fun r => ?_
        dsimp [merge]; split_ifs with hr
        · exact Fintype.mem_piFinset.mp htp ⟨r.val, hr⟩
        · convert Fintype.mem_piFinset.mp hts ⟨r.val - b.val, by omega⟩ using 2
          ext; dsimp; omega
      have hsum_split : ∑ t ∈ Fintype.piFinset chunks,
            (if recVal t a.castSucc = recVal t b then Qwt t else 0) =
          ∑ tp ∈ Pset, (∏ r : Fin b.val, q ⟨r.val, by omega⟩ (tp r)) *
            (if recVal (merge tp (fun r => defP ⟨b.val + r.val, by omega⟩)) a.castSucc =
                recVal (merge tp (fun r => defP ⟨b.val + r.val, by omega⟩)) b then 1 else 0) := by
        -- Bijection between `piFinset chunks` and `Pset ×ˢ Sset`
        let splitF : (Fin H → ℕ) → (Fin b.val → ℕ) × (Fin (H - b.val) → ℕ) := fun t =>
          (fun r => t ⟨r.val, by omega⟩, fun r => t ⟨b.val + r.val, by omega⟩)
        have hbij : ∑ t ∈ Fintype.piFinset chunks, (if recVal t a.castSucc = recVal t b then Qwt t else 0) =
            ∑ p ∈ Pset ×ˢ Sset, (if recVal (merge p.1 p.2) a.castSucc = recVal (merge p.1 p.2) b then Qwt (merge p.1 p.2) else 0) := by
          refine Finset.sum_nbij' splitF (fun p => merge p.1 p.2) ?_ ?_ ?_ ?_ ?_
          · intro t ht; exact Finset.mem_product.mpr
              ⟨Fintype.mem_piFinset.mpr fun r => Fintype.mem_piFinset.mp ht _,
               Fintype.mem_piFinset.mpr fun r => Fintype.mem_piFinset.mp ht _⟩
          · intro p hp; exact hmerge_mem p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
          · intro t _; funext r; dsimp [merge, splitF]; split_ifs with hr
            · rfl
            · congr 1; ext; dsimp; omega
          · intro p _; ext r
            · simp [splitF, merge, r.isLt]
            · simp [splitF, merge]
          · intro t _
            have hmt : merge (splitF t).1 (splitF t).2 = t := by
              funext r; dsimp [merge, splitF]; split_ifs with hr
              · rfl
              · congr 1; ext; dsimp; omega
            rw [hmt]
        rw [hbij, Finset.sum_product]
        refine Finset.sum_congr rfl fun tp _ => ?_
        let ts0 : Fin (H - b.val) → ℕ := fun r => defP ⟨b.val + r.val, by omega⟩
        have hQ_prod : ∀ ts, Qwt (merge tp ts) =
            (∏ r : Fin b.val, q ⟨r.val, by omega⟩ (tp r)) *
            (∏ r : Fin (H - b.val), q ⟨b.val + r.val, by omega⟩ (ts r)) := by
          intro ts; dsimp [Qwt]
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin H => r.val < b.val)]
          congr 1
          · refine Finset.prod_nbij' (fun r => if hr : r.val < b.val then ⟨r.val, hr⟩ else ⟨0, by omega⟩)
              (fun r => ⟨r.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩
            · intro r hr; have h := (Finset.mem_filter.mp hr).2; simp [h]
            · intro r _; simp [r.isLt]
            · intro r hr; have h := (Finset.mem_filter.mp hr).2; simp [merge, h]
          · by_cases hbH : b.val = H
            · have he1 : Finset.univ.filter (fun r : Fin H => ¬ r.val < b.val) = ∅ := by
                ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
                omega
              have he2 : (Finset.univ : Finset (Fin (H - b.val))) = ∅ := by
                ext r; have := r.isLt; omega
              rw [he1, he2, Finset.prod_empty, Finset.prod_empty]
            · refine Finset.prod_nbij'
                (fun r : Fin H => if hr : b.val ≤ r.val then (⟨r.val - b.val, by omega⟩ : Fin (H - b.val)) else ⟨0, by omega⟩)
                (fun r : Fin (H - b.val) => (⟨b.val + r.val, by omega⟩ : Fin H)) ?_ ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
              · intro r hr; have h : b.val ≤ r.val := not_lt.mp (Finset.mem_filter.mp hr).2
                ext; simp [h]
              · intro r _; ext; simp
              · intro r hr; have h : ¬ r.val < b.val := (Finset.mem_filter.mp hr).2
                have h2 : b.val ≤ r.val := not_lt.mp h
                simp only [merge, h, ↓reduceDIte, h2]
                congr 1; ext; dsimp; omega
        have hrec_eq : ∀ ts, recVal (merge tp ts) a.castSucc = recVal (merge tp ts) b ↔
            recVal (merge tp ts0) a.castSucc = recVal (merge tp ts0) b := by
          intro ts
          have hpa : pref (merge tp ts) a.castSucc = pref (merge tp ts0) a.castSucc := by
            rw [← hpref_proj _ _ (by dsimp; omega), ← hpref_proj (merge tp ts0) _ (by dsimp; omega)]
            congr 1; funext r; simp only [proj, merge]; split_ifs <;> rfl
          have hpb : pref (merge tp ts) b = pref (merge tp ts0) b := by
            rw [← hpref_proj _ _ le_rfl, ← hpref_proj (merge tp ts0) _ le_rfl]
            congr 1; funext r; simp only [proj, merge]; split_ifs <;> rfl
          dsimp only [recVal]; rw [hpa, hpb]
        have hSsum : ∑ ts ∈ Sset, ∏ r : Fin (H - b.val), q ⟨b.val + r.val, by omega⟩ (ts r) = 1 := by
          dsimp [Sset]; rw [sum_piFinset_prod_fin]; exact Finset.prod_eq_one fun r _ => hq_sum _
        split_ifs with hc
        · simp only [mul_one]
          have h1 : (∑ ts ∈ Sset, (if recVal (merge tp ts) a.castSucc = recVal (merge tp ts) b then Qwt (merge tp ts) else (0 : ℝ))) =
              ∑ ts ∈ Sset, Qwt (merge tp ts) :=
            Finset.sum_congr rfl fun ts _ => by simp only [(hrec_eq ts).mpr hc, ↓reduceIte]
          rw [h1]
          calc ∑ ts ∈ Sset, Qwt (merge tp ts)
              = (∏ r : Fin b.val, q ⟨r.val, by omega⟩ (tp r)) *
                  ∑ ts ∈ Sset, ∏ r : Fin (H - b.val), q ⟨b.val + r.val, by omega⟩ (ts r) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ts _ => hQ_prod ts
            _ = _ := by rw [hSsum, mul_one]
        · simp only [mul_zero]
          exact Finset.sum_eq_zero fun ts _ => by simp only [(hrec_eq ts).not.mpr hc, ↓reduceIte]
      rw [hsum_split]
      let ts0 : Fin (H - b.val) → ℕ := fun r => defP ⟨b.val + r.val, by omega⟩
      have hts0 : ts0 ∈ Sset := Fintype.mem_piFinset.mpr fun r => hdefP _
      let toSetP : (Fin b.val → ℕ) → Finset ℕ := fun tp => Finset.univ.image tp
      have htoSet_eq : ∀ tp, toSetP tp = pref (merge tp ts0) b := by
        intro tp; ext p; simp only [toSetP, pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, rfl⟩; exact ⟨⟨r.val, by omega⟩, r.isLt, by simp [merge, r.isLt]⟩
        · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r.val, hr⟩, by simp [merge, hr]⟩
      have hpinj : Set.InjOn toSetP (Pset : Set (Fin b.val → ℕ)) := by
        intro t₁ h1 t₂ h2 heq; funext r
        have hm : t₁ r ∈ toSetP t₂ := by rw [← heq]; exact Finset.mem_image_of_mem t₁ (Finset.mem_univ r)
        rcases Finset.mem_image.mp hm with ⟨r', _, hrr'⟩
        by_contra hne
        rcases lt_or_gt_of_ne (show r.val ≠ r'.val from fun h => hne (by rw [← hrr', Fin.ext h])) with hlt | hlt
        · have := hordS ⟨r.val, by omega⟩ ⟨r'.val, by omega⟩ hlt _
            (Fintype.mem_piFinset.mp h1 r) _ (Fintype.mem_piFinset.mp h2 r'); omega
        · have := hordS ⟨r'.val, by omega⟩ ⟨r.val, by omega⟩ hlt _
            (Fintype.mem_piFinset.mp h2 r') _ (Fintype.mem_piFinset.mp h1 r); omega
      have hZb_ge : (1 / (4 * (H : ℝ))) ^ H ≤ ∏ r : Fin b.val, Z ⟨r.val, by omega⟩ := by
        have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
        have h1 : (1 / (4 * (H : ℝ))) ^ H ≤ (1 / (4 * (H : ℝ))) ^ b.val :=
          pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)) (by omega)
        refine h1.trans ?_
        calc (1 / (4 * (H : ℝ))) ^ b.val = ∏ _r : Fin b.val, (1 / (4 * (H : ℝ))) := by simp
          _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun r _ => hZ_ge _
      have hmapsP : Pset.image toSetP ⊆ T.powerset.filter (fun d => d.card = b.val) := by
        intro d hd; rcases Finset.mem_image.mp hd with ⟨tp, htp, rfl⟩
        have htinj : Set.InjOn tp ((Finset.univ : Finset (Fin b.val)) : Set (Fin b.val)) := by
          intro r₁ _ r₂ _ h; by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · have := hordS ⟨r₁.val, by omega⟩ ⟨r₂.val, by omega⟩ hlt _
              (Fintype.mem_piFinset.mp htp r₁) _ (Fintype.mem_piFinset.mp htp r₂); omega
          · have := hordS ⟨r₂.val, by omega⟩ ⟨r₁.val, by omega⟩ hlt _
              (Fintype.mem_piFinset.mp htp r₂) _ (Fintype.mem_piFinset.mp htp r₁); omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp => ?_, by
          rw [Finset.card_image_of_injOn htinj, Finset.card_fin]⟩
        rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
        exact Finset.filter_subset _ _ (hsubS _ (Fintype.mem_piFinset.mp htp r))
      calc _ ≤ ∑ dT ∈ Pset.image toSetP, bernWeight T dT *
                (if IsGoodBlockAt ρ A k C X θ D l a (hIn ∪ (G ∪ ∅ ∪ dT)) then 1 else 0) := by
            rw [Finset.sum_image hpinj, Finset.mul_sum]
            refine Finset.sum_le_sum fun tp htp => ?_
            by_cases hc : recVal (merge tp ts0) a.castSucc = recVal (merge tp ts0) b
            · have hite : (if recVal (merge tp fun r => defP ⟨b.val + r.val, by omega⟩) a.castSucc =
                  recVal (merge tp fun r => defP ⟨b.val + r.val, by omega⟩) b then (1 : ℝ) else 0) = 1 := by
                change (if recVal (merge tp ts0) a.castSucc = recVal (merge tp ts0) b then (1 : ℝ) else 0) = 1
                simp only [hc, ↓reduceIte]
              rw [hite, mul_one]
              have hgd := hgood_of_eq (merge tp ts0) (hmerge_mem tp htp ts0 hts0) a b hab hc
              rw [← htoSet_eq tp] at hgd
              simp only [hgd, ↓reduceIte, mul_one]
              have htsub : toSetP tp ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp (hmapsP (Finset.mem_image_of_mem toSetP htp))).1
              have htinj : Set.InjOn tp ((Finset.univ : Finset (Fin b.val)) : Set (Fin b.val)) := by
                intro r₁ _ r₂ _ h; by_contra hne
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
                · have := hordS ⟨r₁.val, by omega⟩ ⟨r₂.val, by omega⟩ hlt _
                    (Fintype.mem_piFinset.mp htp r₁) _ (Fintype.mem_piFinset.mp htp r₂); omega
                · have := hordS ⟨r₂.val, by omega⟩ ⟨r₁.val, by omega⟩ hlt _
                    (Fintype.mem_piFinset.mp htp r₂) _ (Fintype.mem_piFinset.mp htp r₁); omega
              rw [bernWeight_eq_empty_mul (fun p hp => (hTpr p hp).two_le) htsub, Finset.prod_image htinj]
              have hq_eq : (∏ r : Fin b.val, Z ⟨r.val, by omega⟩) *
                  (∏ r : Fin b.val, q ⟨r.val, by omega⟩ (tp r)) =
                  ∏ r : Fin b.val, ((tp r : ℝ) - 1)⁻¹ := by
                rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun r _ => ?_
                dsimp [q]; exact mul_div_cancel₀ _ (hZ_pos _).ne'
              have hqp_nn : 0 ≤ ∏ r : Fin b.val, q ⟨r.val, by omega⟩ (tp r) :=
                Finset.prod_nonneg fun r _ => hq_nn _ _ (Fintype.mem_piFinset.mp htp r)
              calc Ptop * (1 / (4 * (H : ℝ))) ^ H * ∏ r : Fin b.val, q ⟨r.val, by omega⟩ (tp r)
                  ≤ Ptop * (∏ r : Fin b.val, Z ⟨r.val, by omega⟩) * ∏ r : Fin b.val, q ⟨r.val, by omega⟩ (tp r) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZb_ge hPtop_nn) hqp_nn
                _ = Ptop * ∏ r : Fin b.val, ((tp r : ℝ) - 1)⁻¹ := by rw [mul_assoc, hq_eq]
            · have hite : (if recVal (merge tp fun r => defP ⟨b.val + r.val, by omega⟩) a.castSucc =
                  recVal (merge tp fun r => defP ⟨b.val + r.val, by omega⟩) b then (1 : ℝ) else 0) = 0 := by
                change (if recVal (merge tp ts0) a.castSucc = recVal (merge tp ts0) b then (1 : ℝ) else 0) = 0
                simp only [hc, ↓reduceIte]
              rw [hite, mul_zero, mul_zero]; exact mul_nonneg (bernWeight_nonneg hTnn _) (by split_ifs <;> norm_num)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hmapsP fun dT _ _ =>
            mul_nonneg (bernWeight_nonneg hTnn dT) (by split_ifs <;> norm_num)
    -- Sum `hab_bound` over all `a < b` and apply pigeonhole
    have hpig_sum : (1 : ℝ) ≤ ∑ a : Fin H, ∑ b : Fin (H + 1),
        if a.val < b.val then ∑ t ∈ Fintype.piFinset chunks, if recVal t a.castSucc = recVal t b then Qwt t else 0 else 0 := by
      rw [← hQwt_sum]
      calc ∑ t ∈ Fintype.piFinset chunks, Qwt t
          ≤ ∑ t ∈ Fintype.piFinset chunks, ∑ a : Fin H, ∑ b : Fin (H + 1),
              if a.val < b.val ∧ recVal t a.castSucc = recVal t b then Qwt t else 0 := by
            refine Finset.sum_le_sum fun t ht => ?_
            obtain ⟨a₀, b₀, hab, heq⟩ := hpig t ht
            calc Qwt t ≤ ∑ b : Fin (H + 1), if a₀.val < b.val ∧ recVal t a₀.castSucc = recVal t b then Qwt t else 0 :=
                  (le_of_eq (by simp [hab, heq])).trans
                    (Finset.single_le_sum (fun b _ => by split_ifs; exact hQwt_nn t ht; exact le_rfl) (Finset.mem_univ b₀))
              _ ≤ _ := Finset.single_le_sum
                  (f := fun a : Fin H => ∑ b : Fin (H + 1), if a.val < b.val ∧ recVal t a.castSucc = recVal t b then Qwt t else 0)
                  (fun a _ => Finset.sum_nonneg fun b _ => by split_ifs; exact hQwt_nn t ht; exact le_rfl)
                  (Finset.mem_univ a₀)
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs with hab
            · refine Finset.sum_congr rfl fun t _ => by simp [hab]
            · exact Finset.sum_eq_zero fun t _ => by simp only [show ¬ (a.val < b.val ∧ recVal t a.castSucc = recVal t b) from fun h => hab h.1, ↓reduceIte]
    calc (1 / (cMert * (LBand : ℝ))) * (1 / (4 * (H : ℝ))) ^ H
        ≤ Ptop * (1 / (4 * (H : ℝ))) ^ H * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right hPtop_ge (by positivity)
      _ ≤ ∑ a : Fin H, ∑ b : Fin (H + 1),
            if a.val < b.val then
              Ptop * (1 / (4 * (H : ℝ))) ^ H *
                ∑ t ∈ Fintype.piFinset chunks, if recVal t a.castSucc = recVal t b then Qwt t else 0
            else 0 := by
          refine (mul_le_mul_of_nonneg_left hpig_sum (mul_nonneg hPtop_nn (by positivity))).trans_eq ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
      _ ≤ ∑ a : Fin H, ∑ b : Fin (H + 1),
            ∑ dT ∈ T.powerset.filter (fun d => d.card = b.val), bernWeight T dT *
              (if IsGoodBlockAt ρ A k C X θ D l a (hIn ∪ (G ∪ ∅ ∪ dT)) then 1 else 0) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          split_ifs with hab
          · exact hab_bound a b hab
          · exact Finset.sum_nonneg fun dT _ => mul_nonneg (bernWeight_nonneg hTnn dT) (by split_ifs <;> norm_num)
      _ ≤ ∑ a : Fin H, ∑ dT ∈ T.powerset, bernWeight T dT *
            (if IsGoodBlockAt ρ A k C X θ D l a (hIn ∪ (G ∪ ∅ ∪ dT)) then 1 else 0) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (H + 1))) : Set (Fin (H + 1)))
              (fun b => T.powerset.filter (fun d => d.card = b.val)) := by
            intro b₁ _ b₂ _ hne; refine Finset.disjoint_left.mpr fun d h1 h2 => hne (Fin.ext ?_)
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          rw [← Finset.sum_biUnion hdisj]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
            fun dT _ _ => mul_nonneg (bernWeight_nonneg hTnn dT) (by split_ifs <;> norm_num)
  -- Step 2: Combine `V`, `U = ∅`, and `T` via `sum_bernWeight_union`
  have hU_empty : 1 / (cMert * (D : ℝ)) ≤ bernWeight U ∅ := by
    rw [show bernWeight U ∅ = ∏ p ∈ U, (1 - (p : ℝ)⁻¹) by simp [bernWeight]]
    exact prod_one_sub_inv_pow_band (show 2 ≤ zP by linarith) hD
  have hU_nn : 0 ≤ bernWeight U ∅ := bernWeight_nonneg hUnn ∅
  have hV_lb := sum_finBand_admissible_ge hpal hyB hYsk
  -- Swap `∑ a` inside `∑ G`
  have hcomb : ∀ a : Fin H,
      ∑ G ∈ V.powerset, bernWeight V G * bernWeight U ∅ *
        ∑ dT ∈ T.powerset, bernWeight T dT *
          (if IsGoodBlockAt ρ A k C X θ D l a (hIn ∪ (G ∪ ∅ ∪ dT)) then 1 else 0) ≤
      ∑ dBlk ∈ (primesIoc yB yT).powerset, bernWeight (primesIoc yB yT) dBlk *
        (if IsGoodBlockAt ρ A k C X θ D l a (hIn ∪ dBlk) then 1 else 0) := by
    intro a
    rw [hblk_eq, sum_bernWeight_union hVU_disj_T, sum_bernWeight_union hV_disj_U]
    refine Finset.sum_le_sum fun G _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg hVnn G)
    exact Finset.single_le_sum
      (f := fun dU => bernWeight U dU * ∑ dT ∈ T.powerset, bernWeight T dT *
        (if IsGoodBlockAt ρ A k C X θ D l a (hIn ∪ (G ∪ dU ∪ dT)) then 1 else 0))
      (fun dU _ => mul_nonneg (bernWeight_nonneg hUnn dU)
        (Finset.sum_nonneg fun dT _ => mul_nonneg (bernWeight_nonneg hTnn dT) (by split_ifs <;> norm_num)))
      (Finset.mem_powerset.mpr (Finset.empty_subset _))
  calc kappaParam A k C / (D : ℝ)
      = (H : ℝ)⁻¹ * (((1 / (cMert * (LBand : ℝ))) * (1 / (4 * (max 1 k : ℝ))) ^ k) *
          (1 / (cMert * (D : ℝ))) *
          ((1 / (cMert * (LBand : ℝ))) * (1 / (4 * (H : ℝ))) ^ H)) := by
        dsimp [kappaParam, H]; ring
    _ ≤ (H : ℝ)⁻¹ * ∑ G ∈ V.powerset,
          bernWeight V G * bernWeight U ∅ *
            ∑ a : Fin H, ∑ dT ∈ T.powerset, bernWeight T dT *
              (if IsGoodBlockAt ρ A k C X θ D l a (hIn ∪ (G ∪ ∅ ∪ dT)) then 1 else 0) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        set cT := (1 / (cMert * (LBand : ℝ))) * (1 / (4 * (H : ℝ))) ^ H
        calc _ ≤ (∑ G ∈ V.powerset, bernWeight V G *
                    (if G.card = k ∧ ∀ p ∈ G, paletteCard ρ p 1 ≤ BStar A then 1 else 0)) *
                  (bernWeight U ∅ * cT) := by
                have hcM := cMert_pos
                have hcT_nn : 0 ≤ cT := by dsimp [cT]; positivity
                have hU_lb_nn : 0 ≤ 1 / (cMert * (D : ℝ)) := by positivity
                rw [mul_assoc]
                exact mul_le_mul hV_lb (mul_le_mul_of_nonneg_right hU_empty hcT_nn)
                  (mul_nonneg hU_lb_nn hcT_nn)
                  (Finset.sum_nonneg fun G _ => mul_nonneg (bernWeight_nonneg hVnn G) (by split_ifs <;> norm_num))
          _ ≤ _ := by
                rw [Finset.sum_mul]
                refine Finset.sum_le_sum fun G hG => ?_
                split_ifs with hGc
                · rw [mul_one, ← mul_assoc]
                  exact mul_le_mul_of_nonneg_left (htop_lb G hG hGc.1 hGc.2)
                    (mul_nonneg (bernWeight_nonneg hVnn G) hU_nn)
                · rw [mul_zero, zero_mul]
                  exact mul_nonneg (mul_nonneg (bernWeight_nonneg hVnn G) hU_nn)
                    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun dT _ =>
                      mul_nonneg (bernWeight_nonneg hTnn dT) (by split_ifs <;> norm_num))
    _ = (H : ℝ)⁻¹ * ∑ a : Fin H, ∑ G ∈ V.powerset, bernWeight V G * bernWeight U ∅ *
          ∑ dT ∈ T.powerset, bernWeight T dT *
            (if IsGoodBlockAt ρ A k C X θ D l a (hIn ∪ (G ∪ ∅ ∪ dT)) then 1 else 0) := by
        congr 1; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hcomb a) (by positivity)

/-! ### 5. Exponential tail for few good blocks (Section 4, line 141) -/

/-- Count of good blocks among the first `s` blocks (`0 ≤ l < s`). -/
noncomputable def goodBlockCount (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X : ℕ) (θ : ℝ) (D : ℕ)
    (s : ℕ) (ch : Fin s → Fin (HParam A k C)) (d : Finset ℕ) : ℕ :=
  (Finset.univ.filter (fun l : Fin s => IsGoodBlockAt ρ A k C X θ D l.val (ch l) d)).card

lemma goodBlockCount_succ (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X D m : ℕ) (θ : ℝ)
    (hD : 1 ≤ D) (hθ : 0 ≤ θ) (hX : 1 ≤ X)
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C)
    (hyB : 2 ≤ yScale X θ D (m + 1)) (hYsH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D (m + 1))
    (ch : Fin (m + 1) → Fin (HParam A k C))
    (dPrev dNew : Finset ℕ) (hdNew : dNew ⊆ primesIoc (yScale X θ D (m + 1)) (yScale X θ D m)) :
    goodBlockCount ρ A k C X θ D (m + 1) ch (dPrev ∪ dNew) =
      goodBlockCount ρ A k C X θ D m (fun l => ch l.castSucc) dPrev +
      if IsGoodBlockAt ρ A k C X θ D m (ch (Fin.last m)) (dPrev ∪ dNew) then 1 else 0 := by
  simp only [goodBlockCount, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hyl : 2 ≤ yScale X θ D (l.val + 1) :=
    hyB.trans (yScale_antitone hX hθ hD (by omega))
  have hylH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D (l.val + 1) :=
    hYsH.trans (yScale_antitone hX hθ hD (by omega))
  obtain ⟨hyz, hzb, _⟩ := yScale_le_zPt_le_bufTop_le_yTop hD hyl
  have hbw := (blockCut_bounds (X := X) (θ := θ) (D := D) (l := l.val) hpal hC hD hyl hylH (ch l.castSucc)).1
  have hiff := isGoodBlockAt_congr_above (ρ := ρ) (A := A) (k := k) (C := C) (X := X) (θ := θ)
    (D := D) (l := l.val) (a := ch l.castSucc) (d₁ := dPrev ∪ dNew) (d₂ := dPrev)
    hyz hzb hbw (by linarith) fun p hp => by
      simp only [Finset.mem_union, or_iff_left_iff_imp]
      intro hpN
      have hpm := (mem_primesIoc (by linarith) (by have := yScale_pos X θ D m; linarith)).mp (hdNew hpN)
      have hle := yScale_antitone hX hθ hD (show l.val + 1 ≤ m by omega)
      linarith
  simp [hiff]

/-- Helper: averaging over `ch : Fin J → α` a function depending only on `ch ∘ Fin.castLE hsJ`. -/
lemma avg_fin_castLE {α : Type*} [Fintype α] [Nonempty α] {s J : ℕ} (hsJ : s ≤ J)
    (f : (Fin s → α) → ℝ) :
    ((Fintype.card α : ℝ) ^ J)⁻¹ * ∑ ch : Fin J → α, f (fun l => ch (Fin.castLE hsJ l)) =
      ((Fintype.card α : ℝ) ^ s)⁻¹ * ∑ ch' : Fin s → α, f ch' := by
  let e : (Fin J → α) ≃ (Fin s → α) × (Fin (J - s) → α) :=
    { toFun := fun ch => (fun l => ch ⟨l.val, by omega⟩, fun r => ch ⟨s + r.val, by omega⟩)
      invFun := fun p i => if hi : i.val < s then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - s, by omega⟩
      left_inv := fun ch => by funext i; dsimp; split_ifs with hi; rfl; congr 1; ext; dsimp; omega
      right_inv := fun p => by
        ext r
        · simp [r.isLt]
        · simp }
  have hsum : ∑ ch : Fin J → α, f (fun l => ch (Fin.castLE hsJ l)) =
      ∑ p : (Fin s → α) × (Fin (J - s) → α), f p.1 :=
    Fintype.sum_equiv e _ _ fun ch => rfl
  have hprod : ∑ p : (Fin s → α) × (Fin (J - s) → α), f p.1 =
      ∑ x : Fin s → α, ∑ _y : Fin (J - s) → α, f x := Fintype.sum_prod_type _
  rw [hsum, hprod]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, Nat.cast_pow, show J = (J - s) + s by omega, pow_add]
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Nat.add_sub_cancel]; field_simp [hc]

set_option maxHeartbeats 400000 in
/-- MGF bound for `goodBlockCount` under `bernWeight` and uniform `ch : Fin s → Fin H`. -/
lemma goodBlockCount_mgf_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hcont : HasBoundedContinuations ρ k C)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {s : ℕ} (hyB : 2 ≤ yScale X θ D s)
    (hYs : 4 * ((HParam A k C + k : ℕ) : ℝ) ≤ yScale X θ D s) :
    ((HParam A k C : ℝ) ^ s)⁻¹ * ∑ ch : Fin s → Fin (HParam A k C),
      ∑ d ∈ (primesIoc (yScale X θ D s) (X : ℝ)).powerset,
        bernWeight (primesIoc (yScale X θ D s) (X : ℝ)) d *
          (1 / 2 : ℝ) ^ (goodBlockCount ρ A k C X θ D s ch d) ≤
      (1 - kappaParam A k C / (2 * (D : ℝ))) ^ s := by
  set H := HParam A k C
  have hH : 1 ≤ H := HParam_pos A k hC
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hκ_pos := kappaParam_pos A k hC
  have hκ_le := kappaParam_le_one A k hC
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hbase_nn : 0 ≤ 1 - kappaParam A k C / (2 * (D : ℝ)) := by
    have : kappaParam A k C / (2 * (D : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    linarith
  induction s with
  | zero =>
    simp only [goodBlockCount, pow_zero, inv_one, one_mul, Finset.filter_eq_empty_iff.mpr (fun x _ => Fin.elim0 x),
      Finset.card_empty, mul_one, sum_bernWeight_eq_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  | succ m ih =>
    have hym : 2 ≤ yScale X θ D m := hyB.trans (yScale_antitone hX hθ hD (Nat.le_succ m))
    have hym_Ys : 4 * ((H + k : ℕ) : ℝ) ≤ yScale X θ D m :=
      hYs.trans (yScale_antitone hX hθ hD (Nat.le_succ m))
    have hYsH : 4 * (H : ℝ) ≤ yScale X θ D (m + 1) := by push_cast at hYs; linarith
    have hmX : yScale X θ D m ≤ (X : ℝ) :=
      (yScale_antitone hX hθ hD (Nat.zero_le m)).trans (yScale_zero_le_X hX hθ1 D)
    have hsplit : primesIoc (yScale X θ D (m + 1)) (X : ℝ) =
        primesIoc (yScale X θ D m) (X : ℝ) ∪ primesIoc (yScale X θ D (m + 1)) (yScale X θ D m) := by
      rw [Finset.union_comm, primesIoc_union (yScale_antitone hX hθ hD (Nat.le_succ m)) hmX]
    have hdisj : Disjoint (primesIoc (yScale X θ D m) (X : ℝ))
        (primesIoc (yScale X θ D (m + 1)) (yScale X θ D m)) :=
      (primesIoc_disjoint le_rfl).symm
    let e : (Fin (m + 1) → Fin H) ≃ (Fin m → Fin H) × Fin H :=
      { toFun := fun ch => (fun l => ch l.castSucc, ch (Fin.last m))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun ch => by funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun p => by ext l; simp; simp }
    have hstep : ∀ (dP : Finset ℕ), dP ⊆ primesIoc (yScale X θ D m) (X : ℝ) →
        (H : ℝ)⁻¹ * ∑ a : Fin H,
          ∑ dN ∈ (primesIoc (yScale X θ D (m + 1)) (yScale X θ D m)).powerset,
            bernWeight (primesIoc (yScale X θ D (m + 1)) (yScale X θ D m)) dN *
              (1 / 2 : ℝ) ^ (if IsGoodBlockAt ρ A k C X θ D m a (dP ∪ dN) then 1 else 0) ≤
          1 - kappaParam A k C / (2 * (D : ℝ)) := by
      intro dP hdP
      have hterm : ∀ (a : Fin H) (dN : Finset ℕ),
          (1 / 2 : ℝ) ^ (if IsGoodBlockAt ρ A k C X θ D m a (dP ∪ dN) then 1 else 0) =
          1 - (1 / 2 : ℝ) * (if IsGoodBlockAt ρ A k C X θ D m a (dP ∪ dN) then 1 else 0) := fun a dN => by
        split_ifs <;> norm_num
      have hrewrite : ∀ a : Fin H,
          ∑ dN ∈ (primesIoc (yScale X θ D (m + 1)) (yScale X θ D m)).powerset,
            bernWeight (primesIoc (yScale X θ D (m + 1)) (yScale X θ D m)) dN *
              (1 / 2 : ℝ) ^ (if IsGoodBlockAt ρ A k C X θ D m a (dP ∪ dN) then 1 else 0) =
          1 - (1 / 2 : ℝ) * ∑ dN ∈ (primesIoc (yScale X θ D (m + 1)) (yScale X θ D m)).powerset,
            bernWeight (primesIoc (yScale X θ D (m + 1)) (yScale X θ D m)) dN *
              (if IsGoodBlockAt ρ A k C X θ D m a (dP ∪ dN) then 1 else 0) := by
        intro a
        simp_rw [hterm a, mul_sub, mul_one]
        rw [Finset.sum_sub_distrib, sum_bernWeight_eq_one]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun dN _ => by ring
      simp_rw [hrewrite]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, mul_sub, inv_mul_cancel₀ hHr.ne',
        mul_left_comm (H : ℝ)⁻¹ (1 / 2 : ℝ)]
      have hgb := goodBlock_prob_ge (X := X) (θ := θ) (D := D) (l := m) hpal hcont hC hD hyB hYs
        (hIn := dP) fun p hp => by
          have hm := (mem_primesIoc (by linarith) (by linarith)).mp (hdP hp)
          exact ⟨hm.1, hm.2.1⟩
      change kappaParam A k C / (D : ℝ) ≤ (H : ℝ)⁻¹ * _ at hgb
      have hdiv : kappaParam A k C / (2 * (D : ℝ)) = 1 / 2 * (kappaParam A k C / (D : ℝ)) := by ring
      linarith
    have hch_eq : ∑ ch : Fin (m + 1) → Fin H,
          ∑ d ∈ (primesIoc (yScale X θ D (m + 1)) (X : ℝ)).powerset,
            bernWeight (primesIoc (yScale X θ D (m + 1)) (X : ℝ)) d *
              (1 / 2 : ℝ) ^ (goodBlockCount ρ A k C X θ D (m + 1) ch d) =
        ∑ ch' : Fin m → Fin H, ∑ dP ∈ (primesIoc (yScale X θ D m) (X : ℝ)).powerset,
          bernWeight (primesIoc (yScale X θ D m) (X : ℝ)) dP *
            (1 / 2 : ℝ) ^ (goodBlockCount ρ A k C X θ D m ch' dP) *
          (∑ a : Fin H, ∑ dN ∈ (primesIoc (yScale X θ D (m + 1)) (yScale X θ D m)).powerset,
            bernWeight (primesIoc (yScale X θ D (m + 1)) (yScale X θ D m)) dN *
              (1 / 2 : ℝ) ^ (if IsGoodBlockAt ρ A k C X θ D m a (dP ∪ dN) then 1 else 0)) := by
      rw [Fintype.sum_equiv e
        (fun ch => ∑ d ∈ (primesIoc (yScale X θ D (m + 1)) (X : ℝ)).powerset,
          bernWeight (primesIoc (yScale X θ D (m + 1)) (X : ℝ)) d *
            (1 / 2 : ℝ) ^ (goodBlockCount ρ A k C X θ D (m + 1) ch d))
        (fun p => ∑ d ∈ (primesIoc (yScale X θ D (m + 1)) (X : ℝ)).powerset,
          bernWeight (primesIoc (yScale X θ D (m + 1)) (X : ℝ)) d *
            (1 / 2 : ℝ) ^ (goodBlockCount ρ A k C X θ D (m + 1) (Fin.snoc p.1 p.2) d))
        (fun ch => by dsimp [e]; rw [show Fin.snoc (fun l : Fin m => ch l.castSucc) (ch (Fin.last m)) = ch from e.left_inv ch])]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ch' _ => ?_
      have hinner : ∀ a : Fin H,
          ∑ d ∈ (primesIoc (yScale X θ D (m + 1)) (X : ℝ)).powerset,
            bernWeight (primesIoc (yScale X θ D (m + 1)) (X : ℝ)) d *
              (1 / 2 : ℝ) ^ (goodBlockCount ρ A k C X θ D (m + 1) (Fin.snoc ch' a) d) =
          ∑ dP ∈ (primesIoc (yScale X θ D m) (X : ℝ)).powerset,
            bernWeight (primesIoc (yScale X θ D m) (X : ℝ)) dP *
              (1 / 2 : ℝ) ^ (goodBlockCount ρ A k C X θ D m ch' dP) *
            ∑ dN ∈ (primesIoc (yScale X θ D (m + 1)) (yScale X θ D m)).powerset,
              bernWeight (primesIoc (yScale X θ D (m + 1)) (yScale X θ D m)) dN *
                (1 / 2 : ℝ) ^ (if IsGoodBlockAt ρ A k C X θ D m a (dP ∪ dN) then 1 else 0) := by
        intro a; rw [hsplit, sum_bernWeight_union hdisj]
        refine Finset.sum_congr rfl fun dP _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun dN hdN => ?_
        rw [goodBlockCount_succ ρ A k C X D m θ hD hθ hX hpal hC hyB hYsH (Fin.snoc ch' a) dP dN
          (Finset.mem_powerset.mp hdN)]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, pow_add]; ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun dP _ => (Finset.mul_sum _ _ _).symm
    change ((H : ℝ) ^ (m + 1))⁻¹ * _ ≤ _
    rw [hch_eq, pow_succ, mul_inv, mul_assoc]
    calc _ ≤ ((H : ℝ) ^ m)⁻¹ * ∑ ch' : Fin m → Fin H,
              ∑ dP ∈ (primesIoc (yScale X θ D m) (X : ℝ)).powerset,
                bernWeight (primesIoc (yScale X θ D m) (X : ℝ)) dP *
                  (1 / 2 : ℝ) ^ (goodBlockCount ρ A k C X θ D m ch' dP) *
                (1 - kappaParam A k C / (2 * (D : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg hHr.le m))
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ch' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun dP hdP => ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hstep dP (Finset.mem_powerset.mp hdP))
            (mul_nonneg (bernWeight_nonneg (fun p hp => (prime_of_mem_primesIoc hp).one_le) dP) (by positivity))
      _ = (((H : ℝ) ^ m)⁻¹ * ∑ ch' : Fin m → Fin H,
              ∑ dP ∈ (primesIoc (yScale X θ D m) (X : ℝ)).powerset,
                bernWeight (primesIoc (yScale X θ D m) (X : ℝ)) dP *
                  (1 / 2 : ℝ) ^ (goodBlockCount ρ A k C X θ D m ch' dP)) *
            (1 - kappaParam A k C / (2 * (D : ℝ))) := by
          simp_rw [← Finset.sum_mul]; ring
      _ ≤ (1 - kappaParam A k C / (2 * (D : ℝ))) ^ m * (1 - kappaParam A k C / (2 * (D : ℝ))) :=
          mul_le_mul_of_nonneg_right (ih hym hym_Ys) hbase_nn
      _ = _ := by rw [pow_succ]

/-- Exponential Markov tail for having `goodBlockCount ≤ κ s / (2 D)` at cutoff `w ≤ y_s`,
summed over `ch : Fin s → Fin H` (uniformly) and `d ⊆ primesIoc w X`. -/
theorem goodBlock_few_prob_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ w : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hcont : HasBoundedContinuations ρ k C)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hyB : 2 ≤ yScale X θ D s)
    (hYs : 4 * ((HParam A k C + k : ℕ) : ℝ) ≤ yScale X θ D s)
    (hw : 0 ≤ w) (hwy : w ≤ yScale X θ D s) :
    ((HParam A k C : ℝ) ^ s)⁻¹ * ∑ ch : Fin s → Fin (HParam A k C),
      ∑ d ∈ (primesIoc w (X : ℝ)).powerset,
        bernWeight (primesIoc w (X : ℝ)) d *
          (if (goodBlockCount ρ A k C X θ D s ch d : ℝ) ≤
              kappaParam A k C * (s : ℝ) / (2 * (D : ℝ)) then 1 else 0) ≤
      Real.exp (-((1 - Real.log 2) * kappaParam A k C / (2 * (D : ℝ))) * (s : ℝ)) := by
  set H := HParam A k C
  set κ := kappaParam A k C
  have hH : 1 ≤ H := HParam_pos A k hC
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hsX : yScale X θ D s ≤ (X : ℝ) :=
    (yScale_antitone hX hθ hD (Nat.zero_le s)).trans (yScale_zero_le_X hX hθ1 D)
  have hYsH : 4 * (H : ℝ) ≤ yScale X θ D s := by push_cast at hYs; linarith
  -- First marginalize out `primesIoc w (yScale X θ D s)`
  have hsplit : primesIoc w (X : ℝ) = primesIoc (yScale X θ D s) (X : ℝ) ∪ primesIoc w (yScale X θ D s) := by
    rw [Finset.union_comm, primesIoc_union hwy hsX]
  have hdisj : Disjoint (primesIoc (yScale X θ D s) (X : ℝ)) (primesIoc w (yScale X θ D s)) :=
    (primesIoc_disjoint le_rfl).symm
  have hmarg : ∀ ch : Fin s → Fin H,
      ∑ d ∈ (primesIoc w (X : ℝ)).powerset, bernWeight (primesIoc w (X : ℝ)) d *
        (if (goodBlockCount ρ A k C X θ D s ch d : ℝ) ≤ κ * (s : ℝ) / (2 * (D : ℝ)) then 1 else 0) =
      ∑ dH ∈ (primesIoc (yScale X θ D s) (X : ℝ)).powerset, bernWeight (primesIoc (yScale X θ D s) (X : ℝ)) dH *
        (if (goodBlockCount ρ A k C X θ D s ch dH : ℝ) ≤ κ * (s : ℝ) / (2 * (D : ℝ)) then 1 else 0) := by
    intro ch; rw [hsplit, sum_bernWeight_union hdisj]
    refine Finset.sum_congr rfl fun dH _ => ?_
    have hcongr : ∀ dL ∈ (primesIoc w (yScale X θ D s)).powerset,
        goodBlockCount ρ A k C X θ D s ch (dH ∪ dL) = goodBlockCount ρ A k C X θ D s ch dH := by
      intro dL hdL
      simp only [goodBlockCount]; congr 1; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hyl : 2 ≤ yScale X θ D (l.val + 1) := hyB.trans (yScale_antitone hX hθ hD (by omega))
      have hylH : 4 * (H : ℝ) ≤ yScale X θ D (l.val + 1) := hYsH.trans (yScale_antitone hX hθ hD (by omega))
      obtain ⟨hyz, hzb, _⟩ := yScale_le_zPt_le_bufTop_le_yTop hD hyl
      have hbw := (blockCut_bounds (X := X) (θ := θ) (D := D) (l := l.val) hpal hC hD hyl hylH (ch l)).1
      exact isGoodBlockAt_congr_above hyz hzb hbw (by linarith) fun p hp => by
        simp only [Finset.mem_union, or_iff_left_iff_imp]; intro hpL
        have hpm := (mem_primesIoc hw (by linarith)).mp (Finset.mem_powerset.mp hdL hpL)
        have hle := yScale_antitone hX hθ hD (show l.val + 1 ≤ s by omega)
        linarith
    rw [show ∑ dL ∈ (primesIoc w (yScale X θ D s)).powerset, bernWeight (primesIoc w (yScale X θ D s)) dL *
          (if (goodBlockCount ρ A k C X θ D s ch (dH ∪ dL) : ℝ) ≤ κ * (s : ℝ) / (2 * (D : ℝ)) then 1 else 0) =
        (if (goodBlockCount ρ A k C X θ D s ch dH : ℝ) ≤ κ * (s : ℝ) / (2 * (D : ℝ)) then 1 else 0) by
      rw [Finset.sum_congr rfl (fun dL hdL => by rw [hcongr dL hdL]), ← Finset.sum_mul, sum_bernWeight_eq_one, one_mul]]
  simp_rw [hmarg]
  -- Apply Markov with `(1/2) ^ G`
  set thresh := κ * (s : ℝ) / (2 * (D : ℝ))
  have hmarkov : ∀ n : ℕ, (if (n : ℝ) ≤ thresh then (1 : ℝ) else 0) ≤
      Real.exp (Real.log 2 * thresh) * (1 / 2 : ℝ) ^ n := by
    intro n; split_ifs with hle
    · have hhalf : (1 / 2 : ℝ) ^ n = Real.exp (-(Real.log 2 * (n : ℝ))) := by
        rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div],
          ← Real.exp_natCast_mul]; congr 1; ring
      rw [hhalf, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [log_two_gt_half])
    · positivity
  have hmgf := goodBlockCount_mgf_le hpal hcont hC hD hX hθ hθ1 hyB hYs
  have hpow_exp : (1 - κ / (2 * (D : ℝ))) ^ s ≤ Real.exp (-(κ * (s : ℝ) / (2 * (D : ℝ)))) := by
    have hκ_le := kappaParam_le_one A k hC
    have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hnn : 0 ≤ 1 - κ / (2 * (D : ℝ)) := by
      have : κ / (2 * (D : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith
    have h1 : 1 - κ / (2 * (D : ℝ)) ≤ Real.exp (-(κ / (2 * (D : ℝ)))) := by
      linarith [Real.add_one_le_exp (-(κ / (2 * (D : ℝ))))]
    calc _ ≤ (Real.exp (-(κ / (2 * (D : ℝ))))) ^ s := pow_le_pow_left₀ hnn h1 s
      _ = Real.exp (-(κ * (s : ℝ) / (2 * (D : ℝ)))) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  calc _ ≤ Real.exp (Real.log 2 * thresh) *
            (((H : ℝ) ^ s)⁻¹ * ∑ ch : Fin s → Fin H,
              ∑ dH ∈ (primesIoc (yScale X θ D s) (X : ℝ)).powerset,
                bernWeight (primesIoc (yScale X θ D s) (X : ℝ)) dH *
                  (1 / 2 : ℝ) ^ (goodBlockCount ρ A k C X θ D s ch dH)) := by
        change ((H : ℝ) ^ s)⁻¹ * _ ≤ _
        rw [mul_left_comm (Real.exp (Real.log 2 * thresh))]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg hHr.le s))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ch _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun dH _ => ?_
        rw [← mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hmarkov _)
          (bernWeight_nonneg (fun p hp => (prime_of_mem_primesIoc hp).one_le) dH)
    _ ≤ Real.exp (Real.log 2 * thresh) * Real.exp (-thresh) :=
        mul_le_mul_of_nonneg_left (hmgf.trans hpow_exp) (Real.exp_pos _).le
    _ = Real.exp (-((1 - Real.log 2) * κ / (2 * (D : ℝ))) * (s : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp [thresh]; ring

end Erdos25Kdyj4
