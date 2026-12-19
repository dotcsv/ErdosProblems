module

public import Erdos25Kdyj4.ArithComp

@[expose] public section

namespace Erdos25Kdyj4

open scoped Classical

/-! ### 1. Trial probabilities `δ_l = (l + 1)^{-3/4}` -/

/-- Fourth-root shorthand `(l + 1)^{1/4}`. -/
noncomputable def qrtSucc (l : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt ((l : ℝ) + 1))

lemma qrtSucc_pos (l : ℕ) : 0 < qrtSucc l :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))

lemma qrtSucc_ge_one (l : ℕ) : 1 ≤ qrtSucc l := by
  dsimp [qrtSucc]
  exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) l]))

lemma qrtSucc_sq (l : ℕ) : (qrtSucc l) ^ 2 = Real.sqrt ((l : ℝ) + 1) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

lemma qrtSucc_pow_four (l : ℕ) : (qrtSucc l) ^ 4 = (l : ℝ) + 1 := by
  calc (qrtSucc l) ^ 4 = ((qrtSucc l) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt ((l : ℝ) + 1)) ^ 2 := by rw [qrtSucc_sq]
    _ = (l : ℝ) + 1 := Real.sq_sqrt (by positivity)

lemma qrtSucc_mono {i j : ℕ} (hij : i ≤ j) : qrtSucc i ≤ qrtSucc j :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by linarith [Nat.cast_le (α := ℝ).mpr hij]))

/-- Trial probability `δ_l = (l + 1)^{-3/4}` for 0-based block `l`. -/
noncomputable def deltaL (l : ℕ) : ℝ :=
  ((qrtSucc l) ^ 3)⁻¹

lemma deltaL_pos (l : ℕ) : 0 < deltaL l :=
  inv_pos.mpr (pow_pos (qrtSucc_pos l) 3)

lemma deltaL_le_one (l : ℕ) : deltaL l ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (qrtSucc_ge_one l))

lemma deltaL_antitone {i j : ℕ} (hij : i ≤ j) : deltaL j ≤ deltaL i :=
  inv_anti₀ (pow_pos (qrtSucc_pos i) 3) (pow_le_pow_left₀ (qrtSucc_pos i).le (qrtSucc_mono hij) 3)

lemma deltaL_sq (l : ℕ) : (deltaL l) ^ 2 = (((l : ℝ) + 1) * Real.sqrt ((l : ℝ) + 1))⁻¹ := by
  rw [deltaL, inv_pow]; congr 1
  calc (qrtSucc l ^ 3) ^ 2 = (qrtSucc l ^ 4) * (qrtSucc l ^ 2) := by ring
    _ = ((l : ℝ) + 1) * Real.sqrt ((l : ℝ) + 1) := by rw [qrtSucc_pow_four, qrtSucc_sq]

lemma sum_deltaL_sq_le (J : ℕ) : ∑ l ∈ Finset.range J, (deltaL l) ^ 2 ≤ 3 := by
  have hstrong : ∀ m : ℕ, 1 ≤ m → ∑ l ∈ Finset.range m, (deltaL l) ^ 2 ≤ 3 - 2 / Real.sqrt (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simp [deltaL, qrtSucc]; norm_num
      · have ihk := ih (by omega)
        rw [Finset.sum_range_succ, deltaL_sq]
        have hkr : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkr
        have hsk1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
        have hle_s : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
        have hdiff : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
            (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
          have : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
              (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) =
              (Real.sqrt ((k : ℝ) + 1)) ^ 2 - (Real.sqrt (k : ℝ)) ^ 2 := by ring
          rw [this, Real.sq_sqrt (by linarith), Real.sq_sqrt hkr.le]; ring
        have hgap : 1 ≤ 2 * Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
          have hnn : 0 ≤ Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) := sub_nonneg.mpr hle_s
          nlinarith
        have hstep : (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ ≤
            2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k : ℝ) + 1) := by
          rw [div_sub_div _ _ hsk.ne' hsk1.ne', inv_eq_one_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
            Real.mul_self_sqrt (by linarith)
          calc 1 * (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1))
              ≤ Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) := by nlinarith
            _ = (k : ℝ) + 1 := hsq
            _ ≤ ((k : ℝ) + 1) * (2 * Real.sqrt ((k : ℝ) + 1) *
                  (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))) :=
                by nlinarith
            _ = (2 * Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) * 2) *
                  (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by ring
        rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
        linarith
  cases J with
  | zero => norm_num
  | succ m =>
    have h := hstrong (m + 1) (by omega)
    have : 0 ≤ 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
    linarith

lemma mul_deltaL_pred_eq {s : ℕ} (hs : 1 ≤ s) :
    (s : ℝ) * deltaL (s - 1) = Real.sqrt (Real.sqrt (s : ℝ)) := by
  have hs_eq : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
    have : s - 1 + 1 = s := by omega
    exact_mod_cast this
  have hq : qrtSucc (s - 1) = Real.sqrt (Real.sqrt (s : ℝ)) := by simp [qrtSucc, hs_eq]
  have hqp : 0 < qrtSucc (s - 1) := qrtSucc_pos (s - 1)
  rw [deltaL, ← hq, ← hs_eq, ← qrtSucc_pow_four (s - 1)]
  field_simp [hqp.ne']

/-! ### 2. Single-interval trial and proposal laws -/

/-- Fill option `a` with `b` if `a` is `none`. -/
def fillOpt (a b : Option ℕ) : Option ℕ :=
  match a with
  | some r => some r
  | none => b

/-- Single-prime conditional trial law: propose `p` with probability `1/p`, uniform over `palette ρ p 1`. -/
noncomputable def trialCoord (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (p : ℕ) (c : Option ℕ) : ℝ :=
  match c with
  | none => 1 - (p : ℝ)⁻¹
  | some r => if r ∈ palette ρ p 1 then ((p : ℝ) * (paletteCard ρ p 1 : ℝ))⁻¹ else 0

lemma trialCoord_nonneg (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {p : ℕ} (hp : 1 ≤ p) (c : Option ℕ) :
    0 ≤ trialCoord ρ p c := by
  cases c with
  | none =>
    simp only [trialCoord, sub_nonneg]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  | some r =>
    dsimp [trialCoord]; split_ifs <;> positivity

lemma sum_trialCoord_eq_one (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {p : ℕ} (hp : 1 ≤ p) :
    ∑ c ∈ coordSet ρ p, trialCoord ρ p c = 1 := by
  dsimp [coordSet]
  rw [Finset.sum_insert (by simp), Finset.sum_image (by intro _ _ _ _ h; exact Option.some.inj h)]
  simp only [trialCoord]
  have hin : ∑ r ∈ palette ρ p 1,
      (if r ∈ palette ρ p 1 then ((p : ℝ) * (paletteCard ρ p 1 : ℝ))⁻¹ else 0) =
      (p : ℝ)⁻¹ := by
    rw [Finset.sum_congr rfl fun r hr => show
      (if r ∈ palette ρ p 1 then ((p : ℝ) * (paletteCard ρ p 1 : ℝ))⁻¹ else 0) =
      ((p : ℝ) * (paletteCard ρ p 1 : ℝ))⁻¹ by simp [hr]]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
    have hr_pos : (0 : ℝ) < paletteCard ρ p 1 := Nat.cast_pos.mpr (paletteCard_pos ρ 1 hp)
    change (paletteCard ρ p 1 : ℝ) * ((p : ℝ) * (paletteCard ρ p 1 : ℝ))⁻¹ = (p : ℝ)⁻¹
    field_simp [hp_pos.ne', hr_pos.ne']
  rw [hin]; ring

/-- Trial distribution on an interval `I`. -/
noncomputable def trialWeight (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (I : Finset ℕ) (η : ℕ → Option ℕ) : ℝ :=
  ∏ p ∈ I, trialCoord ρ p (η p)

lemma trialWeight_nonneg (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {I : Finset ℕ}
    (hI : ∀ p ∈ I, 1 ≤ p) (η : ℕ → Option ℕ) : 0 ≤ trialWeight ρ I η :=
  Finset.prod_nonneg fun p hp => trialCoord_nonneg ρ (hI p hp) (η p)

lemma sum_trialWeight_eq_one (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {I : Finset ℕ}
    (hI : ∀ p ∈ I, 1 ≤ p) : ∑ η ∈ patSet ρ I, trialWeight ρ I η = 1 := by
  simp only [trialWeight, sum_patSet_prod]
  exact Finset.prod_eq_one fun p hp => sum_trialCoord_eq_one ρ (hI p hp)

/-- Factorization of `trialWeight` in terms of `bernWeight` of its support and inverse palette sizes. -/
lemma trialWeight_eq_bernWeight_mul (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {I : Finset ℕ}
    {η : ℕ → Option ℕ} (hη : η ∈ patSet ρ I) :
    trialWeight ρ I η = bernWeight I (suppPat I η) * ∏ p ∈ suppPat I η, (paletteCard ρ p 1 : ℝ)⁻¹ := by
  have h1 : ∏ p ∈ suppPat I η, (paletteCard ρ p 1 : ℝ)⁻¹ =
      ∏ p ∈ I, if p ∈ suppPat I η then (paletteCard ρ p 1 : ℝ)⁻¹ else 1 := by
    rw [← Finset.prod_filter]; refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p; simp [suppPat]
  rw [trialWeight, bernWeight, h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hc := (mem_patSet.mp hη).1 p hp
  cases h : η p with
  | none =>
    simp [trialCoord, suppPat, h]
  | some r =>
    have hr : r ∈ palette ρ p 1 := by simpa [h] using mem_coordSet.mp hc
    simp only [trialCoord, suppPat, Finset.mem_filter, hp, h, Option.isSome_some, and_self,
      ↓reduceIte, hr, mul_inv]

/-- Proposal distribution on `I` with trial probability `δ`. -/
noncomputable def propWeight (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (I : Finset ℕ) (δ : ℝ)
    (η : ℕ → Option ℕ) : ℝ :=
  (1 - δ) * (if η = emptyPat then 1 else 0) + δ * trialWeight ρ I η

lemma propWeight_nonneg (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {I : Finset ℕ}
    (hI : ∀ p ∈ I, 1 ≤ p) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (η : ℕ → Option ℕ) :
    0 ≤ propWeight ρ I δ η :=
  add_nonneg (mul_nonneg (by linarith) (by split_ifs <;> norm_num))
    (mul_nonneg hδ0 (trialWeight_nonneg ρ hI η))

lemma sum_propWeight_eq_one (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {I : Finset ℕ}
    (hI : ∀ p ∈ I, 1 ≤ p) {δ : ℝ} :
    ∑ η ∈ patSet ρ I, propWeight ρ I δ η = 1 := by
  simp only [propWeight, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_trialWeight_eq_one ρ hI, mul_one]
  have hem : ∑ η ∈ patSet ρ I, (if η = emptyPat then (1 : ℝ) else 0) = 1 := by
    simp [emptyPat_mem_patSet]
  rw [hem]; ring

lemma propWeight_of_nonempty_supp (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {I : Finset ℕ}
    (δ : ℝ) {η : ℕ → Option ℕ} (hne : (suppPat I η).Nonempty) :
    propWeight ρ I δ η = δ * trialWeight ρ I η := by
  rcases hne with ⟨p, hp⟩
  have hne_pat : η ≠ emptyPat := by
    intro heq
    have := (Finset.mem_filter.mp hp).2
    simp [heq, emptyPat] at this
  simp [propWeight, hne_pat]

/-! ### 3. Single-prime and single-interval `L²` density bounds (Section 5) -/

/-- Supplemented single-prime coordinate probability when filling `nuCoord` with `trialCoord`. -/
noncomputable def suppCoord (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (p : ℕ) (c' : Option ℕ) : ℝ :=
  ∑ a ∈ coordSet ρ p, ∑ b ∈ coordSet ρ p,
    nuCoord ρ p a * trialCoord ρ p b * (if fillOpt a b = c' then 1 else 0)

lemma suppCoord_none (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (p : ℕ) :
    suppCoord ρ p none = nuCoord ρ p none * (1 - (p : ℝ)⁻¹) := by
  dsimp [suppCoord]
  have houter : ∀ a ∈ coordSet ρ p,
      ∑ b ∈ coordSet ρ p, nuCoord ρ p a * trialCoord ρ p b * (if fillOpt a b = none then 1 else 0) =
      if a = none then nuCoord ρ p none * (1 - (p : ℝ)⁻¹) else 0 := by
    intro a _
    cases a with
    | none =>
      simp only [fillOpt, ↓reduceIte]
      trans nuCoord ρ p none * trialCoord ρ p none
      · rw [Finset.sum_eq_single none]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (by simp [coordSet]) h
      · simp [trialCoord]
    | some r =>
      simp [fillOpt]
  rw [Finset.sum_congr rfl houter]
  simp [coordSet]

lemma suppCoord_some (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {p : ℕ} (hp : 1 ≤ p)
    {r : ℕ} (hr : r ∈ palette ρ p 1) :
    suppCoord ρ p (some r) =
      (p : ℝ)⁻¹ + nuCoord ρ p none * ((p : ℝ) * (paletteCard ρ p 1 : ℝ))⁻¹ := by
  dsimp [suppCoord]
  have hcs : coordSet ρ p = insert none ((palette ρ p 1).image some) := rfl
  rw [hcs, Finset.sum_insert (by simp),
    Finset.sum_image (by intro _ _ _ _ h; exact Option.some.inj h)]
  have h1 : ∑ b ∈ insert none ((palette ρ p 1).image some),
      nuCoord ρ p none * trialCoord ρ p b * (if fillOpt none b = some r then 1 else 0) =
      nuCoord ρ p none * ((p : ℝ) * (paletteCard ρ p 1 : ℝ))⁻¹ := by
    rw [Finset.sum_eq_single (some r)]
    · simp [fillOpt, trialCoord, hr]
    · intro b _ hb; simp [fillOpt, hb]
    · intro h; exact absurd (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hr)) h
  have h2 : ∑ x ∈ palette ρ p 1, ∑ b ∈ insert none ((palette ρ p 1).image some),
      nuCoord ρ p (some x) * trialCoord ρ p b * (if fillOpt (some x) b = some r then 1 else 0) =
      (p : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single r]
    · simp only [fillOpt, ↓reduceIte, mul_one, ← Finset.mul_sum]
      rw [← hcs, sum_trialCoord_eq_one ρ hp, mul_one]
      simp [nuCoord, hr]
    · intro x _ hx; simp [fillOpt, hx]
    · intro h; exact absurd hr h
  rw [h1, h2]; ring

lemma suppCoord_nonneg (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {p : ℕ} (hp : 1 ≤ p) (c : Option ℕ) :
    0 ≤ suppCoord ρ p c :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (nuCoord_nonneg ρ hp a) (trialCoord_nonneg ρ hp b))
      (by split_ifs <;> norm_num)

lemma suppCoord_eq_zero_of_nuCoord_eq_zero (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {p : ℕ} (hp : 1 ≤ p)
    {c : Option ℕ} (hc : c ∈ coordSet ρ p) (h0 : nuCoord ρ p c = 0) :
    suppCoord ρ p c = 0 := by
  cases c with
  | none => rw [suppCoord_none, h0, zero_mul]
  | some r =>
    have hr : r ∈ palette ρ p 1 := by simpa using mem_coordSet.mp hc
    simp only [nuCoord, hr, ↓reduceIte] at h0
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
    exact absurd h0 (inv_ne_zero hp_pos.ne')

lemma single_prime_L2_le (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {p : ℕ} (hp : 1 ≤ p) :
    ∑ c ∈ coordSet ρ p,
      (if nuCoord ρ p c = 0 then (0 : ℝ) else (suppCoord ρ p c) ^ 2 / nuCoord ρ p c) ≤
      1 + (p : ℝ)⁻¹ := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hr_nat : 1 ≤ paletteCard ρ p 1 := paletteCard_pos ρ 1 hp
  have hr_pos : (0 : ℝ) < paletteCard ρ p 1 := by exact_mod_cast hr_nat
  have hr_ge1 : (1 : ℝ) ≤ paletteCard ρ p 1 := by exact_mod_cast hr_nat
  have hr_le_p : (paletteCard ρ p 1 : ℝ) ≤ (p : ℝ) := by
    have := paletteCard_le ρ p 1; rw [pow_one] at this; exact_mod_cast this
  set r : ℝ := (paletteCard ρ p 1 : ℝ)
  set q : ℝ := 1 - r / (p : ℝ)
  have hq0 : 0 ≤ q := by dsimp [q]; rw [sub_nonneg, div_le_one hp_pos]; exact hr_le_p
  have hq1 : q ≤ 1 := by dsimp [q]; linarith [div_nonneg hr_pos.le hp_pos.le]
  have hnu_none : nuCoord ρ p none = q := rfl
  dsimp [coordSet]
  rw [Finset.sum_insert (by simp),
    Finset.sum_image (by intro _ _ _ _ h; exact Option.some.inj h)]
  have hnone_eq : (if nuCoord ρ p none = 0 then (0 : ℝ) else
      (suppCoord ρ p none) ^ 2 / nuCoord ρ p none) = q * (1 - (p : ℝ)⁻¹) ^ 2 := by
    rw [suppCoord_none, hnu_none]
    by_cases hq : q = 0
    · simp [hq]
    · simp only [hq, ↓reduceIte]; field_simp [hq]
  have hsome_eq : ∑ x ∈ palette ρ p 1,
      (if nuCoord ρ p (some x) = 0 then (0 : ℝ) else
        (suppCoord ρ p (some x)) ^ 2 / nuCoord ρ p (some x)) =
      r * (p : ℝ) * ((p : ℝ)⁻¹ + q * ((p : ℝ) * r)⁻¹) ^ 2 := by
    have hpt : ∀ x ∈ palette ρ p 1,
        (if nuCoord ρ p (some x) = 0 then (0 : ℝ) else
          (suppCoord ρ p (some x)) ^ 2 / nuCoord ρ p (some x)) =
        (p : ℝ) * ((p : ℝ)⁻¹ + q * ((p : ℝ) * r)⁻¹) ^ 2 := by
      intro x hx
      rw [suppCoord_some ρ hp hx, hnu_none]
      simp only [nuCoord, hx, ↓reduceIte, inv_eq_zero, hp_pos.ne', div_inv_eq_mul, r]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    change r * ((p : ℝ) * ((p : ℝ)⁻¹ + q * ((p : ℝ) * r)⁻¹) ^ 2) = _
    ring
  rw [hnone_eq, hsome_eq]
  have hid : q * (1 - (p : ℝ)⁻¹) ^ 2 + r * (p : ℝ) * ((p : ℝ)⁻¹ + q * ((p : ℝ) * r)⁻¹) ^ 2 =
      1 + q / ((p : ℝ) * r) := by
    have hqr : q = ((p : ℝ) - r) / (p : ℝ) := by dsimp [q]; field_simp [hp_pos.ne']
    rw [hqr]; field_simp [hp_pos.ne', hr_pos.ne']; ring
  rw [hid]
  have hle : q / ((p : ℝ) * r) ≤ (p : ℝ)⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hp_pos]
    nlinarith
  linarith

/-- Normalized `L²` norm of `μ` with respect to `patWeight ρ S`. -/
noncomputable def patL2 (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (S : Finset ℕ)
    (μ : (ℕ → Option ℕ) → ℝ) : ℝ :=
  ∑ σ ∈ patSet ρ S, if patWeight ρ S σ = 0 then 0 else (μ σ) ^ 2 / patWeight ρ S σ

/-- Supplemented law on `I` under `trialWeight`. -/
noncomputable def trialSupp (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (I : Finset ℕ)
    (σ' : ℕ → Option ℕ) : ℝ :=
  ∑ σ ∈ patSet ρ I, ∑ η ∈ patSet ρ I,
    patWeight ρ I σ * trialWeight ρ I η * (if fillPat σ η = σ' then 1 else 0)

lemma trialSupp_eq_prod (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (I : Finset ℕ)
    {σ' : ℕ → Option ℕ} (hσ' : σ' ∈ patSet ρ I) :
    trialSupp ρ I σ' = ∏ p ∈ I, suppCoord ρ p (σ' p) := by
  dsimp [trialSupp, suppCoord]
  have hcongr : ∀ σ ∈ patSet ρ I, ∀ η ∈ patSet ρ I,
      patWeight ρ I σ * trialWeight ρ I η * (if fillPat σ η = σ' then 1 else 0) =
      ∏ p ∈ I, (nuCoord ρ p (σ p) * trialCoord ρ p (η p) * (if fillOpt (σ p) (η p) = σ' p then 1 else 0)) := by
    intro σ hσ η hη
    rw [patWeight, trialWeight]
    have hiff : fillPat σ η = σ' ↔ ∀ p ∈ I, fillOpt (σ p) (η p) = σ' p := by
      constructor
      · intro heq p _; exact congrFun heq p
      · intro hall; funext p
        by_cases hp : p ∈ I
        · exact hall p hp
        · have h1 := (mem_patSet.mp hσ).2 p hp
          have h2 := (mem_patSet.mp hη).2 p hp
          have h3 := (mem_patSet.mp hσ').2 p hp
          simp [fillPat, h1, h2, h3]
    have hprod_ind : (if fillPat σ η = σ' then (1 : ℝ) else 0) =
        ∏ p ∈ I, if fillOpt (σ p) (η p) = σ' p then (1 : ℝ) else 0 := by
      by_cases heq : fillPat σ η = σ'
      · simp only [heq, ↓reduceIte]
        exact (Finset.prod_eq_one fun p hp => by simp [hiff.mp heq p hp]).symm
      · simp only [heq, ↓reduceIte]
        rw [hiff] at heq; push Not at heq
        rcases heq with ⟨p, hp, hne⟩
        exact (Finset.prod_eq_zero hp (by simp [hne])).symm
    rw [hprod_ind, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  trans ∑ σ ∈ patSet ρ I, ∑ η ∈ patSet ρ I,
      ∏ p ∈ I, (nuCoord ρ p (σ p) * trialCoord ρ p (η p) * (if fillOpt (σ p) (η p) = σ' p then 1 else 0))
  · exact Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun η hη => hcongr σ hσ η hη
  · have hin : ∀ (σ : ℕ → Option ℕ), ∑ η ∈ patSet ρ I,
          ∏ p ∈ I, (nuCoord ρ p (σ p) * trialCoord ρ p (η p) * (if fillOpt (σ p) (η p) = σ' p then 1 else 0)) =
          ∏ p ∈ I, ∑ b ∈ coordSet ρ p,
            nuCoord ρ p (σ p) * trialCoord ρ p b * (if fillOpt (σ p) b = σ' p then 1 else 0) :=
        fun σ => sum_patSet_prod ρ I (fun p b =>
          nuCoord ρ p (σ p) * trialCoord ρ p b * (if fillOpt (σ p) b = σ' p then 1 else 0))
    simp_rw [hin]
    exact sum_patSet_prod ρ I (fun p a => ∑ b ∈ coordSet ρ p,
      nuCoord ρ p a * trialCoord ρ p b * (if fillOpt a b = σ' p then 1 else 0))

lemma trialSupp_nonneg (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {I : Finset ℕ}
    (hI : ∀ p ∈ I, 1 ≤ p) (σ' : ℕ → Option ℕ) : 0 ≤ trialSupp ρ I σ' :=
  Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun η _ =>
    mul_nonneg (mul_nonneg (patWeight_nonneg ρ hI σ) (trialWeight_nonneg ρ hI η))
      (by split_ifs <;> norm_num)

lemma trialSupp_eq_zero_of_patWeight_eq_zero (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {I : Finset ℕ}
    (hI : ∀ p ∈ I, 1 ≤ p) {σ' : ℕ → Option ℕ} (hσ' : σ' ∈ patSet ρ I)
    (h0 : patWeight ρ I σ' = 0) : trialSupp ρ I σ' = 0 := by
  rw [trialSupp_eq_prod ρ I hσ']
  rw [patWeight, Finset.prod_eq_zero_iff] at h0
  rcases h0 with ⟨p, hp, hnp⟩
  exact Finset.prod_eq_zero hp (suppCoord_eq_zero_of_nuCoord_eq_zero ρ (hI p hp)
    ((mem_patSet.mp hσ').1 p hp) hnp)

lemma sum_trialSupp_eq_one (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {I : Finset ℕ}
    (hI : ∀ p ∈ I, 1 ≤ p) : ∑ σ' ∈ patSet ρ I, trialSupp ρ I σ' = 1 := by
  dsimp [trialSupp]
  rw [Finset.sum_comm]
  trans ∑ σ ∈ patSet ρ I, patWeight ρ I σ * ∑ η ∈ patSet ρ I, trialWeight ρ I η
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η hη => ?_
    rw [← Finset.mul_sum, mul_assoc]
    have hmem : fillPat σ η ∈ patSet ρ I := by
      have := fillPat_mem_patSet hσ hη; rwa [Finset.union_self] at this
    simp [hmem]
  · simp_rw [sum_trialWeight_eq_one ρ hI, mul_one, sum_patWeight_eq_one ρ hI]

lemma patL2_trialSupp_le (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {I : Finset ℕ}
    (hI : ∀ p ∈ I, 1 ≤ p) :
    patL2 ρ I (trialSupp ρ I) ≤ ∏ p ∈ I, (1 + (p : ℝ)⁻¹) := by
  have heq : patL2 ρ I (trialSupp ρ I) =
      ∏ p ∈ I, ∑ c ∈ coordSet ρ p,
        (if nuCoord ρ p c = 0 then (0 : ℝ) else (suppCoord ρ p c) ^ 2 / nuCoord ρ p c) := by
    rw [← sum_patSet_prod]; dsimp [patL2]
    refine Finset.sum_congr rfl fun σ' hσ' => ?_
    by_cases h0 : patWeight ρ I σ' = 0
    · simp only [h0, ↓reduceIte]
      rw [patWeight, Finset.prod_eq_zero_iff] at h0
      rcases h0 with ⟨p, hp, hnp⟩
      exact (Finset.prod_eq_zero hp (by simp [hnp])).symm
    · simp only [h0, ↓reduceIte]
      have hall : ∀ p ∈ I, nuCoord ρ p (σ' p) ≠ 0 := by
        intro p hp hnp; exact h0 (Finset.prod_eq_zero hp hnp)
      rw [Finset.prod_congr rfl (fun p hp => show (if nuCoord ρ p (σ' p) = 0 then (0 : ℝ) else
            (suppCoord ρ p (σ' p)) ^ 2 / nuCoord ρ p (σ' p)) =
            (suppCoord ρ p (σ' p)) ^ 2 / nuCoord ρ p (σ' p) by simp [hall p hp]),
        trialSupp_eq_prod ρ I hσ', patWeight, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  rw [heq]
  refine Finset.prod_le_prod₀ (fun p hp => Finset.sum_nonneg fun c _ => ?_)
    (fun p hp => single_prime_L2_le ρ (hI p hp))
  split_ifs
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (nuCoord_nonneg ρ (hI p hp) c)

/-- Supplemented law on `I` under `propWeight ρ I δ`. -/
noncomputable def propSupp (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (I : Finset ℕ) (δ : ℝ)
    (σ' : ℕ → Option ℕ) : ℝ :=
  ∑ σ ∈ patSet ρ I, ∑ η ∈ patSet ρ I,
    patWeight ρ I σ * propWeight ρ I δ η * (if fillPat σ η = σ' then 1 else 0)

lemma propSupp_eq_mix (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (I : Finset ℕ) (δ : ℝ)
    {σ' : ℕ → Option ℕ} (hσ' : σ' ∈ patSet ρ I) :
    propSupp ρ I δ σ' = (1 - δ) * patWeight ρ I σ' + δ * trialSupp ρ I σ' := by
  dsimp [propSupp, propWeight, trialSupp]
  have h1 : ∀ σ ∈ patSet ρ I, ∀ η ∈ patSet ρ I,
      patWeight ρ I σ * ((1 - δ) * (if η = emptyPat then 1 else 0) + δ * trialWeight ρ I η) *
        (if fillPat σ η = σ' then 1 else 0) =
      (1 - δ) * (patWeight ρ I σ * (if η = emptyPat then 1 else 0) * (if fillPat σ η = σ' then 1 else 0)) +
      δ * (patWeight ρ I σ * trialWeight ρ I η * (if fillPat σ η = σ' then 1 else 0)) :=
    fun _ _ _ _ => by ring
  trans ∑ σ ∈ patSet ρ I, ∑ η ∈ patSet ρ I,
      ((1 - δ) * (patWeight ρ I σ * (if η = emptyPat then 1 else 0) * (if fillPat σ η = σ' then 1 else 0)) +
      δ * (patWeight ρ I σ * trialWeight ρ I η * (if fillPat σ η = σ' then 1 else 0)))
  · exact Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun η hη => h1 σ hσ η hη
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    have hinner : ∀ σ ∈ patSet ρ I,
        ∑ η ∈ patSet ρ I, patWeight ρ I σ * (if η = emptyPat then 1 else 0) *
          (if fillPat σ η = σ' then 1 else 0) =
        if σ = σ' then patWeight ρ I σ' else 0 := by
      intro σ _
      rw [Finset.sum_eq_single emptyPat]
      · simp only [↓reduceIte, mul_one, fillPat_empty_right]; split_ifs with h <;> simp [h]
      · intro η _ hne; simp [hne]
      · intro h; exact absurd (emptyPat_mem_patSet ρ I) h
    rw [Finset.sum_congr rfl hinner]; simp [hσ']

lemma propSupp_nonneg (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {I : Finset ℕ}
    (hI : ∀ p ∈ I, 1 ≤ p) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (σ' : ℕ → Option ℕ) :
    0 ≤ propSupp ρ I δ σ' :=
  Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun η _ =>
    mul_nonneg (mul_nonneg (patWeight_nonneg ρ hI σ) (propWeight_nonneg ρ hI hδ0 hδ1 η))
      (by split_ifs <;> norm_num)

lemma propSupp_eq_zero_of_patWeight_eq_zero (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {I : Finset ℕ}
    (hI : ∀ p ∈ I, 1 ≤ p) (δ : ℝ) {σ' : ℕ → Option ℕ} (hσ' : σ' ∈ patSet ρ I)
    (h0 : patWeight ρ I σ' = 0) : propSupp ρ I δ σ' = 0 := by
  rw [propSupp_eq_mix ρ I δ hσ', h0, trialSupp_eq_zero_of_patWeight_eq_zero ρ hI hσ' h0]; ring

lemma patL2_propSupp_le (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {I : Finset ℕ}
    (hI : ∀ p ∈ I, 1 ≤ p) {δ : ℝ} :
    patL2 ρ I (propSupp ρ I δ) ≤ 1 + δ ^ 2 * ∏ p ∈ I, (1 + (p : ℝ)⁻¹) := by
  have heq : patL2 ρ I (propSupp ρ I δ) =
      (1 - δ) ^ 2 + 2 * δ * (1 - δ) + δ ^ 2 * patL2 ρ I (trialSupp ρ I) := by
    dsimp [patL2]
    have hpt : ∀ σ' ∈ patSet ρ I,
        (if patWeight ρ I σ' = 0 then (0 : ℝ) else (propSupp ρ I δ σ') ^ 2 / patWeight ρ I σ') =
        (1 - δ) ^ 2 * patWeight ρ I σ' + 2 * δ * (1 - δ) * trialSupp ρ I σ' +
        δ ^ 2 * (if patWeight ρ I σ' = 0 then 0 else (trialSupp ρ I σ') ^ 2 / patWeight ρ I σ') := by
      intro σ' hσ'
      rw [propSupp_eq_mix ρ I δ hσ']
      by_cases h0 : patWeight ρ I σ' = 0
      · simp only [h0, ↓reduceIte, trialSupp_eq_zero_of_patWeight_eq_zero ρ hI hσ' h0]; ring
      · simp only [h0, ↓reduceIte]; field_simp [h0]; ring
    rw [Finset.sum_congr rfl hpt]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_patWeight_eq_one ρ hI, sum_trialSupp_eq_one ρ hI, mul_one]
  rw [heq]
  have hlin : (1 - δ) ^ 2 + 2 * δ * (1 - δ) = 1 - δ ^ 2 := by ring
  nlinarith [patL2_trialSupp_le ρ hI, sq_nonneg δ]

lemma patL2_propSupp_block_le (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {I : Finset ℕ}
    {z y δ : ℝ} (hz : 2 ≤ z) (hzy : z ≤ y) (hI : I ⊆ primesIoc z y) {K : ℝ}
    (hK : Real.log y / Real.log z ≤ K) :
    patL2 ρ I (propSupp ρ I δ) ≤ Real.exp (cMert * K * δ ^ 2) := by
  have hI1 : ∀ p ∈ I, 1 ≤ p := fun _ hp => (prime_of_mem_primesIoc (hI hp)).one_le
  have hprod : ∏ p ∈ I, (1 + (p : ℝ)⁻¹) ≤ cMert * K := by
    calc ∏ p ∈ I, (1 + (p : ℝ)⁻¹)
        ≤ ∏ p ∈ primesIoc z y, (1 + (p : ℝ)⁻¹) := by
          rw [← Finset.prod_sdiff hI]
          exact le_mul_of_one_le_left
            (Finset.prod_nonneg fun p _ => by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)])
            (by
              have hge1 : ∀ T : Finset ℕ, 1 ≤ ∏ p ∈ T, (1 + (p : ℝ)⁻¹) := fun T =>
                Finset.induction_on T (by simp) fun p S hp ih => by
                  rw [Finset.prod_insert hp]; nlinarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)]
              exact hge1 _)
      _ ≤ cMert * Real.log y / Real.log z := prod_one_add_inv_primesIoc_le hz hzy
      _ = cMert * (Real.log y / Real.log z) := mul_div_assoc _ _ _
      _ ≤ cMert * K := mul_le_mul_of_nonneg_left hK cMert_pos.le
  calc patL2 ρ I (propSupp ρ I δ)
      ≤ 1 + δ ^ 2 * ∏ p ∈ I, (1 + (p : ℝ)⁻¹) := patL2_propSupp_le ρ hI1
    _ ≤ 1 + cMert * K * δ ^ 2 := by nlinarith [sq_nonneg δ]
    _ ≤ Real.exp (cMert * K * δ ^ 2) := by linarith [Real.add_one_le_exp (cMert * K * δ ^ 2)]

/-! ### 4. Product proposal space and folded supplementation -/

/-- Product finite set of proposal vectors on `I : Fin m → Finset ℕ`. -/
noncomputable def propSpace (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {m : ℕ}
    (I : Fin m → Finset ℕ) : Finset (Fin m → (ℕ → Option ℕ)) :=
  Fintype.piFinset (fun r => patSet ρ (I r))

/-- Product proposal weight. -/
noncomputable def propProdWeight (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {m : ℕ}
    (I : Fin m → Finset ℕ) (δ : Fin m → ℝ) (props : Fin m → (ℕ → Option ℕ)) : ℝ :=
  ∏ r : Fin m, propWeight ρ (I r) (δ r) (props r)

lemma propProdWeight_nonneg (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {m : ℕ}
    {I : Fin m → Finset ℕ} (hI : ∀ r p, p ∈ I r → 1 ≤ p)
    {δ : Fin m → ℝ} (hδ0 : ∀ r, 0 ≤ δ r) (hδ1 : ∀ r, δ r ≤ 1)
    (props : Fin m → (ℕ → Option ℕ)) : 0 ≤ propProdWeight ρ I δ props :=
  Finset.prod_nonneg fun r _ => propWeight_nonneg ρ (hI r) (hδ0 r) (hδ1 r) (props r)

lemma sum_propProdWeight_eq_one (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {m : ℕ}
    {I : Fin m → Finset ℕ} (hI : ∀ r p, p ∈ I r → 1 ≤ p) (δ : Fin m → ℝ) :
    ∑ props ∈ propSpace ρ I, propProdWeight ρ I δ props = 1 := by
  dsimp [propSpace, propProdWeight]
  rw [sum_piFinset_prod_fin]
  exact Finset.prod_eq_one fun r _ => sum_propWeight_eq_one ρ (hI r)

/-- Combine a vector of proposal patterns by iterated `fillPat`. -/
def foldFill : ∀ {m : ℕ}, (Fin m → (ℕ → Option ℕ)) → (ℕ → Option ℕ)
  | 0, _ => emptyPat
  | _ + 1, props => fillPat (foldFill (fun r => props r.castSucc)) (props (Fin.last _))

lemma foldFill_apply_eq_some {m : ℕ} {I : Fin m → Finset ℕ}
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j))
    {props : Fin m → (ℕ → Option ℕ)} (hmem : ∀ r, ∀ p ∉ I r, props r p = none)
    {r₀ : Fin m} {p : ℕ} (hp : p ∈ I r₀) :
    foldFill props p = props r₀ p := by
  induction m with
  | zero => exact r₀.elim0
  | succ k ih =>
    dsimp [foldFill, fillPat]
    revert hp
    refine Fin.lastCases ?_ ?_ r₀
    · intro hp
      have hprev : ∀ r : Fin k, props r.castSucc p = none := fun r =>
        hmem r.castSucc p (Finset.disjoint_right.mp (hdisj (Fin.castSucc_ne_last r)) hp)
      have hfold_none : ∀ {t : ℕ} (f : Fin t → (ℕ → Option ℕ)),
          (∀ r, f r p = none) → foldFill f p = none := by
        intro t
        induction t with
        | zero => intro _ _; rfl
        | succ t iht =>
          intro f hf
          dsimp [foldFill, fillPat]
          rw [iht (fun r => f r.castSucc) (fun r => hf r.castSucc), hf (Fin.last t)]
      rw [hfold_none (fun r : Fin k => props r.castSucc) hprev]
    · intro j hp
      have hlast_none : props (Fin.last k) p = none :=
        hmem (Fin.last k) p (Finset.disjoint_left.mp (hdisj (Fin.castSucc_ne_last j)) hp)
      have hprev := ih (fun a b hab => hdisj (fun h => hab (Fin.castSucc_injective k h)))
        (fun r => hmem r.castSucc) (r₀ := j) hp
      rw [hprev]; cases props j.castSucc p <;> simp [hlast_none]

lemma foldFill_apply_eq_none {m : ℕ} {I : Fin m → Finset ℕ}
    {props : Fin m → (ℕ → Option ℕ)} (hmem : ∀ r, ∀ p ∉ I r, props r p = none)
    {p : ℕ} (hp : ∀ r, p ∉ I r) : foldFill props p = none := by
  induction m with
  | zero => rfl
  | succ k ih =>
    dsimp [foldFill, fillPat]
    rw [ih (fun r => hmem r.castSucc) (fun r => hp r.castSucc), hmem (Fin.last k) p (hp (Fin.last k))]

/-- Combine proposals at indices `r ≥ start` from a `Fin J` proposal vector. -/
def foldFillFrom {J : ℕ} (start : ℕ) (props : Fin J → (ℕ → Option ℕ)) : ℕ → Option ℕ :=
  foldFill (fun r : Fin (J - start) => props ⟨start + r.val, by omega⟩)

lemma foldFillFrom_apply_mem {J : ℕ} {I : Fin J → Finset ℕ}
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j))
    {props : Fin J → (ℕ → Option ℕ)} (hmem : ∀ r, ∀ p ∉ I r, props r p = none)
    {start : ℕ} {l : Fin J} (hl : start ≤ l.val) {p : ℕ} (hp : p ∈ I l) :
    foldFillFrom start props p = props l p := by
  dsimp [foldFillFrom]
  let r₀ : Fin (J - start) := ⟨l.val - start, by omega⟩
  have hidx : (⟨start + r₀.val, by omega⟩ : Fin J) = l := Fin.ext (by dsimp [r₀]; omega)
  have h := foldFill_apply_eq_some
    (I := fun r : Fin (J - start) => I ⟨start + r.val, by omega⟩)
    (fun a b hab => hdisj (fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))))
    (fun r => hmem ⟨start + r.val, by omega⟩) (r₀ := r₀) (hidx.symm ▸ hp)
  simpa [hidx] using h

lemma foldFillFrom_apply_not_mem {J : ℕ} {I : Fin J → Finset ℕ}
    {props : Fin J → (ℕ → Option ℕ)} (hmem : ∀ r, ∀ p ∉ I r, props r p = none)
    {start : ℕ} {p : ℕ} (hp : ∀ l : Fin J, start ≤ l.val → p ∉ I l) :
    foldFillFrom start props p = none :=
  foldFill_apply_eq_none (I := fun r : Fin (J - start) => I ⟨start + r.val, by omega⟩)
    (fun r => hmem _) (fun r => hp ⟨start + r.val, by omega⟩ (by dsimp; omega))

lemma lePat_foldFillFrom_mono {J : ℕ} {I : Fin J → Finset ℕ}
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j))
    {props : Fin J → (ℕ → Option ℕ)} (hmem : ∀ r, ∀ p ∉ I r, props r p = none)
    {a b : ℕ} (hab : a ≤ b) :
    lePat (foldFillFrom b props) (foldFillFrom a props) := by
  intro p v hv
  by_cases hex : ∃ l : Fin J, b ≤ l.val ∧ p ∈ I l
  · rcases hex with ⟨l, hbl, hpl⟩
    rw [foldFillFrom_apply_mem hdisj hmem hbl hpl] at hv
    rw [foldFillFrom_apply_mem hdisj hmem (hab.trans hbl) hpl, hv]
  · push Not at hex
    rw [foldFillFrom_apply_not_mem hmem hex] at hv
    exact absurd hv (by simp)

/-- Supplemented law on `S` obtained by filling `σ ∼ patWeight ρ S` with `foldFill props`. -/
noncomputable def multiSupp (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (S : Finset ℕ)
    {m : ℕ} (I : Fin m → Finset ℕ) (δ : Fin m → ℝ) (σ' : ℕ → Option ℕ) : ℝ :=
  ∑ σ ∈ patSet ρ S, ∑ props ∈ propSpace ρ I,
    patWeight ρ S σ * propProdWeight ρ I δ props * (if fillPat σ (foldFill props) = σ' then 1 else 0)

lemma multiSupp_nonneg (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) {m : ℕ} {I : Fin m → Finset ℕ} (hI : ∀ r, I r ⊆ S)
    {δ : Fin m → ℝ} (hδ0 : ∀ r, 0 ≤ δ r) (hδ1 : ∀ r, δ r ≤ 1) (σ' : ℕ → Option ℕ) :
    0 ≤ multiSupp ρ S I δ σ' :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (patWeight_nonneg ρ hS _)
      (propProdWeight_nonneg ρ (fun r p hp => hS p (hI r hp)) hδ0 hδ1 _))
      (by split_ifs <;> norm_num)

lemma patSet_mono {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {T S : Finset ℕ} (hTS : T ⊆ S) :
    patSet ρ T ⊆ patSet ρ S := by
  intro σ hσ
  have hm := mem_patSet.mp hσ
  refine mem_patSet.mpr ⟨fun p _ => ?_, fun p hp => hm.2 p fun h => hp (hTS h)⟩
  by_cases hpT : p ∈ T
  · exact hm.1 p hpT
  · rw [hm.2 p hpT]; simp [coordSet]

lemma foldFill_mem_patSet {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {S : Finset ℕ}
    {m : ℕ} {I : Fin m → Finset ℕ} (hI : ∀ r, I r ⊆ S)
    {props : Fin m → (ℕ → Option ℕ)} (hprops : props ∈ propSpace ρ I) :
    foldFill props ∈ patSet ρ S := by
  have hmem := Fintype.mem_piFinset.mp hprops
  induction m with
  | zero => exact emptyPat_mem_patSet ρ S
  | succ k ih =>
    dsimp [foldFill]
    have h1 := ih (fun r => hI r.castSucc) (Fintype.mem_piFinset.mpr fun r => hmem r.castSucc)
      (fun r => hmem r.castSucc)
    have h2 := patSet_mono (hI (Fin.last k)) (hmem (Fin.last k))
    have hu := fillPat_mem_patSet h1 h2
    rwa [Finset.union_self] at hu

/-- Rewriting expectation over `(σ, props)` using `multiSupp`. -/
lemma sum_multiSupp_eq (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (S : Finset ℕ)
    {m : ℕ} (I : Fin m → Finset ℕ) (hI : ∀ r, I r ⊆ S) (δ : Fin m → ℝ)
    (g : (ℕ → Option ℕ) → ℝ) :
    ∑ σ ∈ patSet ρ S, ∑ props ∈ propSpace ρ I,
      patWeight ρ S σ * propProdWeight ρ I δ props * g (fillPat σ (foldFill props)) =
    ∑ σ' ∈ patSet ρ S, multiSupp ρ S I δ σ' * g σ' := by
  symm
  dsimp [multiSupp]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun props hprops => ?_
  have hmem : fillPat σ (foldFill props) ∈ patSet ρ S := by
    have := fillPat_mem_patSet hσ (foldFill_mem_patSet hI hprops)
    rwa [Finset.union_self] at this
  rw [Finset.sum_eq_single (fillPat σ (foldFill props))]
  · simp
  · intro σ' _ hne; simp [hne.symm]
  · intro h; exact absurd hmem h

/-- Splitting a sum over `propSpace ρ I` at `Fin.last k`. -/
lemma sum_propSpace_succ (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {k : ℕ}
    (I : Fin (k + 1) → Finset ℕ) (F : (Fin (k + 1) → (ℕ → Option ℕ)) → ℝ) :
    ∑ props ∈ propSpace ρ I, F props =
      ∑ props' ∈ propSpace ρ (fun r : Fin k => I r.castSucc),
        ∑ η ∈ patSet ρ (I (Fin.last k)), F (Fin.snoc props' η) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun props => (fun r : Fin k => props r.castSucc, props (Fin.last k)))
    (fun pair => Fin.snoc pair.1 pair.2) ?_ ?_ ?_ ?_ ?_
  · intro props hp
    have hm := Fintype.mem_piFinset.mp hp
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun r => hm r.castSucc, hm (Fin.last k)⟩
  · intro pair hp
    have hm := Finset.mem_product.mp hp
    have hm1 := Fintype.mem_piFinset.mp hm.1
    refine Fintype.mem_piFinset.mpr fun r => Fin.lastCases ?_ ?_ r
    · simpa using hm.2
    · intro j; simpa using hm1 j
  · intro props _; ext r : 1
    refine Fin.lastCases ?_ ?_ r <;> simp
  · intro pair _; apply Prod.ext
    · ext r : 1; simp
    · simp
  · intro props _; congr 1; ext r : 1
    refine Fin.lastCases ?_ ?_ r <;> simp

lemma fillPat_comm_of_disjoint {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {S₁ S₂ : Finset ℕ}
    (hdisj : Disjoint S₁ S₂) {σ₁ σ₂ : ℕ → Option ℕ}
    (h1 : σ₁ ∈ patSet ρ S₁) (h2 : σ₂ ∈ patSet ρ S₂) :
    fillPat σ₁ σ₂ = fillPat σ₂ σ₁ := by
  funext p; dsimp [fillPat]
  by_cases hp1 : p ∈ S₁
  · have h2n := (mem_patSet.mp h2).2 p (Finset.disjoint_left.mp hdisj hp1)
    cases σ₁ p <;> simp [h2n]
  · have h1n := (mem_patSet.mp h1).2 p hp1
    cases σ₂ p <;> simp [h1n]

lemma fillPat_inj_of_disjoint {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {S₁ S₂ : Finset ℕ}
    (hdisj : Disjoint S₁ S₂) {a₁ b₁ a₂ b₂ : ℕ → Option ℕ}
    (ha₁ : a₁ ∈ patSet ρ S₁) (hb₁ : b₁ ∈ patSet ρ S₁)
    (ha₂ : a₂ ∈ patSet ρ S₂) (hb₂ : b₂ ∈ patSet ρ S₂) :
    fillPat a₁ a₂ = fillPat b₁ b₂ ↔ a₁ = b₁ ∧ a₂ = b₂ := by
  constructor
  · intro heq; constructor
    · funext p; have hp := congrFun heq p; dsimp [fillPat] at hp
      by_cases h1 : p ∈ S₁
      · have h2a := (mem_patSet.mp ha₂).2 p (Finset.disjoint_left.mp hdisj h1)
        have h2b := (mem_patSet.mp hb₂).2 p (Finset.disjoint_left.mp hdisj h1)
        rw [h2a, h2b] at hp
        cases hxa : a₁ p <;> cases hxb : b₁ p <;> simp_all
      · rw [(mem_patSet.mp ha₁).2 p h1, (mem_patSet.mp hb₁).2 p h1]
    · funext p; have hp := congrFun heq p; dsimp [fillPat] at hp
      by_cases h2 : p ∈ S₂
      · rw [(mem_patSet.mp ha₁).2 p (Finset.disjoint_right.mp hdisj h2),
          (mem_patSet.mp hb₁).2 p (Finset.disjoint_right.mp hdisj h2)] at hp
        exact hp
      · rw [(mem_patSet.mp ha₂).2 p h2, (mem_patSet.mp hb₂).2 p h2]
  · rintro ⟨rfl, rfl⟩; rfl

/-- `multiSupp` is absolutely continuous with respect to `patWeight` and its `L²` norm factorizes. -/
lemma multiSupp_ac_and_L2 (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) :
    ∀ {m : ℕ} {S : Finset ℕ} (I : Fin m → Finset ℕ)
      (_hS : ∀ p ∈ S, 1 ≤ p)
      (_hI : ∀ r, I r ⊆ S)
      (_hdisj : Pairwise fun i j => Disjoint (I i) (I j))
      (δ : Fin m → ℝ),
      (∀ σ' ∈ patSet ρ S, patWeight ρ S σ' = 0 → multiSupp ρ S I δ σ' = 0) ∧
      patL2 ρ S (multiSupp ρ S I δ) = ∏ r : Fin m, patL2 ρ (I r) (propSupp ρ (I r) (δ r))
  | 0, S, I, hS, _hI, _hdisj, δ => by
    have hms : ∀ σ' ∈ patSet ρ S, multiSupp ρ S I δ σ' = patWeight ρ S σ' := by
      intro σ' hσ'
      have hps : propSpace ρ I = {Fin.elim0} := by
        ext f; simp [propSpace, funext_iff]
      dsimp [multiSupp]
      simp_rw [hps, Finset.sum_singleton, propProdWeight, Finset.univ_eq_empty,
        Finset.prod_empty, mul_one, foldFill, fillPat_empty_right]
      rw [Finset.sum_eq_single σ']
      · simp
      · intro σ _ hne; simp [hne]
      · intro h; exact absurd hσ' h
    refine ⟨fun σ' hσ' h0 => by rw [hms σ' hσ', h0], ?_⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty]; dsimp [patL2]
    rw [Finset.sum_congr rfl fun σ' hσ' => by rw [hms σ' hσ']]
    have hpt : ∀ σ' ∈ patSet ρ S,
        (if patWeight ρ S σ' = 0 then (0 : ℝ) else (patWeight ρ S σ') ^ 2 / patWeight ρ S σ') =
        patWeight ρ S σ' := fun σ' _ => by
      by_cases h0 : patWeight ρ S σ' = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]; field_simp [h0]
    rw [Finset.sum_congr rfl hpt, sum_patWeight_eq_one ρ hS]
  | k + 1, S, I, hS, hI, hdisj, δ => by
    let Il := I (Fin.last k)
    let S' := S \ Il
    let I' : Fin k → Finset ℕ := fun r => I r.castSucc
    let δ' : Fin k → ℝ := fun r => δ r.castSucc
    have hdisj_S : Disjoint S' Il := disjoint_sdiff_self_left
    have hSu : S' ∪ Il = S := Finset.sdiff_union_of_subset (hI (Fin.last k))
    have hS'1 : ∀ p ∈ S', 1 ≤ p := fun p hp => hS p (Finset.sdiff_subset hp)
    have hIl1 : ∀ p ∈ Il, 1 ≤ p := fun p hp => hS p (hI (Fin.last k) hp)
    have hI'sub : ∀ r : Fin k, I' r ⊆ S' := fun r p hp =>
      Finset.mem_sdiff.mpr ⟨hI r.castSucc hp,
        Finset.disjoint_left.mp (hdisj (Fin.castSucc_ne_last r)) hp⟩
    have hI'disj : Pairwise fun i j => Disjoint (I' i) (I' j) :=
      fun a b hab => hdisj (fun h => hab (Fin.castSucc_injective k h))
    have hfac : ∀ τ' ∈ patSet ρ S', ∀ τ₁ ∈ patSet ρ Il,
        multiSupp ρ S I δ (fillPat τ' τ₁) =
          multiSupp ρ S' I' δ' τ' * propSupp ρ Il (δ (Fin.last k)) τ₁ := by
      intro τ' hτ' τ₁ hτ₁
      dsimp [multiSupp]
      rw [← hSu, sum_patSet_union ρ hdisj_S]
      have hterm : ∀ σ' ∈ patSet ρ S',
          ∑ σ₁ ∈ patSet ρ Il, ∑ props ∈ propSpace ρ I,
            patWeight ρ (S' ∪ Il) (fillPat σ' σ₁) * propProdWeight ρ I δ props *
              (if fillPat (fillPat σ' σ₁) (foldFill props) = fillPat τ' τ₁ then 1 else 0) =
          (∑ props' ∈ propSpace ρ I', patWeight ρ S' σ' * propProdWeight ρ I' δ' props' *
              (if fillPat σ' (foldFill props') = τ' then 1 else 0)) *
          propSupp ρ Il (δ (Fin.last k)) τ₁ := by
        intro σ' hσ'
        have hstep1 : ∀ σ₁ ∈ patSet ρ Il,
            ∑ props ∈ propSpace ρ I,
              patWeight ρ (S' ∪ Il) (fillPat σ' σ₁) * propProdWeight ρ I δ props *
                (if fillPat (fillPat σ' σ₁) (foldFill props) = fillPat τ' τ₁ then 1 else 0) =
            (∑ props' ∈ propSpace ρ I', patWeight ρ S' σ' * propProdWeight ρ I' δ' props' *
                (if fillPat σ' (foldFill props') = τ' then 1 else 0)) *
            (∑ η ∈ patSet ρ Il, patWeight ρ Il σ₁ * propWeight ρ Il (δ (Fin.last k)) η *
                (if fillPat σ₁ η = τ₁ then 1 else 0)) := by
          intro σ₁ hσ₁
          rw [sum_propSpace_succ ρ I, Finset.sum_mul]
          refine Finset.sum_congr rfl fun props' hprops' => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun η hη => ?_
          rw [patWeight_fillPat ρ hdisj_S hσ' hσ₁]
          have hpp : propProdWeight ρ I δ (Fin.snoc props' η) =
              propProdWeight ρ I' δ' props' * propWeight ρ Il (δ (Fin.last k)) η := by
            dsimp [propProdWeight]; rw [Fin.prod_univ_castSucc]
            congr 1
            · exact Finset.prod_congr rfl fun r _ => by simp [I', δ']
            · simp [Il]
          have hff : fillPat (fillPat σ' σ₁) (foldFill (Fin.snoc props' η)) =
              fillPat (fillPat σ' (foldFill props')) (fillPat σ₁ η) := by
            have hfold_snoc : foldFill (Fin.snoc props' η) = fillPat (foldFill props') η := by
              dsimp [foldFill]; simp
            rw [hfold_snoc]
            have hfm : foldFill props' ∈ patSet ρ S' := foldFill_mem_patSet hI'sub hprops'
            have hcomm := fillPat_comm_of_disjoint hdisj_S.symm hσ₁ hfm
            rw [fillPat_assoc, ← fillPat_assoc σ₁, hcomm, fillPat_assoc, ← fillPat_assoc]
          have ha1 : fillPat σ' (foldFill props') ∈ patSet ρ S' := by
            have := fillPat_mem_patSet hσ' (foldFill_mem_patSet hI'sub hprops')
            rwa [Finset.union_self] at this
          have ha2 : fillPat σ₁ η ∈ patSet ρ Il := by
            have := fillPat_mem_patSet hσ₁ hη; rwa [Finset.union_self] at this
          have hind : (if fillPat (fillPat σ' σ₁) (foldFill (Fin.snoc props' η)) = fillPat τ' τ₁
              then (1 : ℝ) else 0) =
              (if fillPat σ' (foldFill props') = τ' then (1 : ℝ) else 0) *
              (if fillPat σ₁ η = τ₁ then (1 : ℝ) else 0) := by
            rw [hff, fillPat_inj_of_disjoint hdisj_S ha1 hτ' ha2 hτ₁]
            split_ifs <;> simp_all
          rw [hpp, hind]; ring
        rw [Finset.sum_congr rfl hstep1, ← Finset.mul_sum]; rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    obtain ⟨ih_ac, ih_L2⟩ := multiSupp_ac_and_L2 ρ I' hS'1 hI'sub hI'disj δ'
    constructor
    · intro σ' hσ' h0
      have hdecomp : σ' = fillPat (restrictPat S' σ') (restrictPat Il σ') := by
        funext p; dsimp [fillPat, restrictPat]
        by_cases hp' : p ∈ S'
        · have hnot : p ∉ Il := Finset.disjoint_left.mp hdisj_S hp'
          simp only [hp', ↓reduceIte, hnot]; cases σ' p <;> rfl
        · simp only [hp', ↓reduceIte]
          by_cases hpl : p ∈ Il
          · simp [hpl]
          · have hnotS : p ∉ S := by rw [← hSu]; simp [hp', hpl]
            simp [hpl, (mem_patSet.mp hσ').2 p hnotS]
      have hr1 : restrictPat S' σ' ∈ patSet ρ S' :=
        restrictPat_mem_patSet (by rw [← hSu]; exact Finset.subset_union_left) hσ'
      have hr2 : restrictPat Il σ' ∈ patSet ρ Il :=
        restrictPat_mem_patSet (by rw [← hSu]; exact Finset.subset_union_right) hσ'
      rw [hdecomp] at h0 ⊢
      rw [hfac _ hr1 _ hr2]
      rw [← hSu, patWeight_fillPat ρ hdisj_S hr1 hr2, mul_eq_zero] at h0
      rcases h0 with h0 | h0
      · rw [ih_ac _ hr1 h0, zero_mul]
      · rw [propSupp_eq_zero_of_patWeight_eq_zero ρ hIl1 _ hr2 h0, mul_zero]
    · rw [Fin.prod_univ_castSucc, ← ih_L2]
      have hL2_eq : patL2 ρ S (multiSupp ρ S I δ) =
          patL2 ρ S' (multiSupp ρ S' I' δ') * patL2 ρ Il (propSupp ρ Il (δ (Fin.last k))) := by
        dsimp [patL2]
        conv_lhs => rw [← hSu, sum_patSet_union ρ hdisj_S]
        have hpt : ∀ τ' ∈ patSet ρ S', ∀ τ₁ ∈ patSet ρ Il,
            (if patWeight ρ S (fillPat τ' τ₁) = 0 then (0 : ℝ)
              else (multiSupp ρ S I δ (fillPat τ' τ₁)) ^ 2 / patWeight ρ S (fillPat τ' τ₁)) =
            (if patWeight ρ S' τ' = 0 then (0 : ℝ)
              else (multiSupp ρ S' I' δ' τ') ^ 2 / patWeight ρ S' τ') *
            (if patWeight ρ Il τ₁ = 0 then (0 : ℝ)
              else (propSupp ρ Il (δ (Fin.last k)) τ₁) ^ 2 / patWeight ρ Il τ₁) := by
          intro τ' hτ' τ₁ hτ₁
          rw [← hSu, patWeight_fillPat ρ hdisj_S hτ' hτ₁, hSu, hfac τ' hτ' τ₁ hτ₁]
          by_cases h1 : patWeight ρ S' τ' = 0
          · simp [h1]
          · by_cases h2 : patWeight ρ Il τ₁ = 0
            · simp [h1, h2]
            · simp only [h1, h2, mul_eq_zero, or_self, ↓reduceIte, mul_pow, mul_div_mul_comm]
        simp_rw [hSu]
        rw [Finset.sum_congr rfl fun τ' hτ' => by
          rw [Finset.sum_congr rfl (hpt τ' hτ'), ← Finset.mul_sum]]
        rw [← Finset.sum_mul]
      exact hL2_eq

/-! ### 5. Reference probability bound `(6)` via high coupling and Cauchy–Schwarz -/

/-- Actually when `σ₁, σ₂` are supported on `S_hi` and `η` is supported on `S_lo` with `Disjoint S_hi S_lo`,
`fillPat σ₁ η` IS monotone in `σ₁`! -/
lemma lePat_fillPat_left_disjoint {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂)
    {σ₁ σ₂ η : ℕ → Option ℕ} (h2 : ∀ p ∉ S₁, σ₂ p = none) (hη : ∀ p ∉ S₂, η p = none)
    (h : lePat σ₁ σ₂) : lePat (fillPat σ₁ η) (fillPat σ₂ η) := by
  intro p v hv; dsimp [fillPat] at hv ⊢
  by_cases hp1 : p ∈ S₁
  · have hηn := hη p (Finset.disjoint_left.mp hdisj hp1)
    rw [hηn] at hv ⊢
    cases h1 : σ₁ p with
    | some r => rw [h1] at hv; rw [h p r h1, hv]
    | none => rw [h1] at hv; exact absurd hv (by simp)
  · rw [h2 p hp1]
    cases h1 : σ₁ p with
    | some r => exact absurd (h p r h1) (by rw [h2 p hp1]; simp)
    | none => rw [h1] at hv; exact hv

/-- General equation `(6)`: reference test probability bound on disjoint proposal intervals in `(Y, z]`. -/
theorem reference_test_prob_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ}
    {Q : Finset ℕ} {a : ℕ → ℤ} {Y F X m : ℕ} {z w M : ℝ}
    (hF : 1 ≤ F) (hF_pr : ∀ p ∈ F.primeFactors, p ≤ Y)
    (hQ : ∀ q ∈ Q, q ≤ X ∧ IsReducedModulus Y F q) (hreal : Realizes ρ (Q : Set ℕ) a)
    (hYz : (Y : ℝ) ≤ z) (hzw : z ≤ w) (hwX : w ≤ (X : ℝ))
    (I : Fin m → Finset ℕ) (hI : ∀ r, I r ⊆ primesIoc (Y : ℝ) z)
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j))
    (δ : Fin m → ℝ) (hδ0 : ∀ r, 0 ≤ δ r) (hδ1 : ∀ r, δ r ≤ 1)
    (hM0 : 0 ≤ M) (hL2 : patL2 ρ (primesIoc (Y : ℝ) z) (multiSupp ρ (primesIoc (Y : ℝ) z) I δ) ≤ M) :
    let S_hi := primesIoc w (X : ℝ)
    let S_lo := primesIoc (Y : ℝ) z
    ∑ r₀ ∈ Finset.range F, ∑ d ∈ S_hi.powerset, ∑ σ ∈ patSet ρ S_lo, ∑ props ∈ propSpace ρ I,
      (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ * propProdWeight ρ I δ props *
        (if testMatches Q a Y r₀ (fillPat (emitHigh ρ d) (fillPat σ (foldFill props))) then 1 else 0) ≤
      Real.sqrt M * Real.sqrt (tailHaar Q (Q.filter (fun q => q ≤ Y)) a) := by
  intro S_hi S_lo
  have hShi_pr : ∀ p ∈ S_hi, Nat.Prime p := fun _ hp => prime_of_mem_primesIoc hp
  have hSlo_pr : ∀ p ∈ S_lo, Nat.Prime p := fun _ hp => prime_of_mem_primesIoc hp
  have hShi_1 : ∀ p ∈ S_hi, 1 ≤ p := fun p hp => (hShi_pr p hp).one_le
  have hSlo_1 : ∀ p ∈ S_lo, 1 ≤ p := fun p hp => (hSlo_pr p hp).one_le
  have hSgap_pr : ∀ p ∈ primesIoc z w, Nat.Prime p := fun _ hp => prime_of_mem_primesIoc hp
  have hSgap_1 : ∀ p ∈ primesIoc z w, 1 ≤ p := fun p hp => (hSgap_pr p hp).one_le
  have hdisj_lh : Disjoint S_lo S_hi := by
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    have hm1 := (mem_primesIoc (Nat.cast_nonneg Y) (by linarith [Nat.cast_nonneg (α := ℝ) Y])).mp h1
    have hm2 := (mem_primesIoc (by linarith [Nat.cast_nonneg (α := ℝ) Y]) (Nat.cast_nonneg X)).mp h2
    linarith
  have hdisj_lg : Disjoint S_lo (primesIoc z w) := primesIoc_disjoint le_rfl
  have hdisj_gh : Disjoint (primesIoc (Y : ℝ) w) S_hi := primesIoc_disjoint le_rfl
  let μ := multiSupp ρ S_lo I δ
  have hμ_nn : ∀ σ', 0 ≤ μ σ' := multiSupp_nonneg ρ hSlo_1 hI hδ0 hδ1
  have hμ_ac : ∀ σ' ∈ patSet ρ S_lo, patWeight ρ S_lo σ' = 0 → μ σ' = 0 :=
    (multiSupp_ac_and_L2 ρ I hSlo_1 hI hdisj δ).1
  -- Step 1: Collapse `(σ, props)` into `μ` and apply `high_coupling` to `d`
  have hstep1 :
      ∑ r₀ ∈ Finset.range F, ∑ d ∈ S_hi.powerset, ∑ σ ∈ patSet ρ S_lo, ∑ props ∈ propSpace ρ I,
        (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ * propProdWeight ρ I δ props *
          (if testMatches Q a Y r₀ (fillPat (emitHigh ρ d) (fillPat σ (foldFill props))) then 1 else 0) ≤
      ∑ r₀ ∈ Finset.range F, ∑ τ ∈ patSet ρ S_hi, ∑ σ' ∈ patSet ρ S_lo,
        (F : ℝ)⁻¹ * patWeight ρ S_hi τ * μ σ' *
          (if testMatches Q a Y r₀ (fillPat τ σ') then 1 else 0) := by
    refine Finset.sum_le_sum fun r₀ _ => ?_
    have hrewrite : ∀ d ∈ S_hi.powerset,
        ∑ σ ∈ patSet ρ S_lo, ∑ props ∈ propSpace ρ I,
          (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ * propProdWeight ρ I δ props *
            (if testMatches Q a Y r₀ (fillPat (emitHigh ρ d) (fillPat σ (foldFill props))) then 1 else 0) =
        ((F : ℝ)⁻¹ * bernWeight S_hi d) * ∑ σ' ∈ patSet ρ S_lo, μ σ' *
          (if testMatches Q a Y r₀ (fillPat (emitHigh ρ d) σ') then 1 else 0) := by
      intro d _
      rw [← sum_multiSupp_eq ρ S_lo I hI δ (fun η => if testMatches Q a Y r₀ (fillPat (emitHigh ρ d) η) then 1 else 0),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun props _ => by ring
    rw [Finset.sum_congr rfl hrewrite]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- Apply `high_coupling` to `f τ := if τ ∈ patSet ρ S_hi then ∑ σ' ... else ...`
    -- Define `f τ := ∑ σ' ∈ patSet ρ S_lo, μ σ' * if testMatches Q a Y r₀ (fillPat (restrictPat S_hi τ) σ') then 1 else 0`
    let f : (ℕ → Option ℕ) → ℝ := fun τ =>
      ∑ σ' ∈ patSet ρ S_lo, μ σ' *
        (if testMatches Q a Y r₀ (fillPat (restrictPat S_hi τ) σ') then 1 else 0)
    have hf_nn : ∀ τ, 0 ≤ f τ := fun _ =>
      Finset.sum_nonneg fun σ' _ => mul_nonneg (hμ_nn σ') (by split_ifs <;> norm_num)
    have hf_mono : ∀ τ₁ τ₂, lePat τ₁ τ₂ → f τ₁ ≤ f τ₂ := fun τ₁ τ₂ hle => by
      refine Finset.sum_le_sum fun σ' hσ' => mul_le_mul_of_nonneg_left ?_ (hμ_nn σ')
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        refine testMatches_mono (lePat_fillPat_left_disjoint hdisj_lh.symm
          (fun p hp => by simp [restrictPat, hp]) (mem_patSet.mp hσ').2
          (fun p v hv => ?_)) h1
        dsimp [restrictPat] at hv ⊢
        split_ifs at hv ⊢ with hp
        exact hle p v hv
      · norm_num
      · exact le_rfl
    have hrest : ∀ {τ}, τ ∈ patSet ρ S_hi → restrictPat S_hi τ = τ := fun hτ => by
      funext p; dsimp [restrictPat]; split_ifs with hp
      · rfl
      · exact ((mem_patSet.mp hτ).2 p hp).symm
    calc ∑ d ∈ S_hi.powerset, bernWeight S_hi d * ∑ σ' ∈ patSet ρ S_lo, μ σ' *
            (if testMatches Q a Y r₀ (fillPat (emitHigh ρ d) σ') then 1 else 0)
        = ∑ d ∈ S_hi.powerset, bernWeight S_hi d * f (emitHigh ρ d) :=
          Finset.sum_congr rfl fun d hd => by
            dsimp [f]; rw [hrest (emitHigh_mem_patSet ρ hShi_pr (Finset.mem_powerset.mp hd))]
      _ ≤ ∑ τ ∈ patSet ρ S_hi, patWeight ρ S_hi τ * f τ := high_coupling ρ hShi_pr f hf_nn hf_mono
      _ = ∑ τ ∈ patSet ρ S_hi, patWeight ρ S_hi τ * ∑ σ' ∈ patSet ρ S_lo, μ σ' *
            (if testMatches Q a Y r₀ (fillPat τ σ') then 1 else 0) :=
          Finset.sum_congr rfl fun τ hτ => by dsimp [f]; rw [hrest hτ]
  -- Step 2: Cauchy–Schwarz on `Finset.range F ×ˢ patSet ρ S_hi ×ˢ patSet ρ S_lo`
  let Ω := (Finset.range F ×ˢ patSet ρ S_hi) ×ˢ patSet ρ S_lo
  let u : (ℕ × (ℕ → Option ℕ)) × (ℕ → Option ℕ) → ℝ := fun x =>
    if patWeight ρ S_lo x.2 = 0 then 0
    else Real.sqrt ((F : ℝ)⁻¹ * patWeight ρ S_hi x.1.2) * (μ x.2 / Real.sqrt (patWeight ρ S_lo x.2))
  let v : (ℕ × (ℕ → Option ℕ)) × (ℕ → Option ℕ) → ℝ := fun x =>
    Real.sqrt ((F : ℝ)⁻¹ * patWeight ρ S_hi x.1.2) * Real.sqrt (patWeight ρ S_lo x.2) *
      (if testMatches Q a Y x.1.1 (fillPat x.1.2 x.2) then 1 else 0)
  have hsum_uv :
      ∑ r₀ ∈ Finset.range F, ∑ τ ∈ patSet ρ S_hi, ∑ σ' ∈ patSet ρ S_lo,
        (F : ℝ)⁻¹ * patWeight ρ S_hi τ * μ σ' *
          (if testMatches Q a Y r₀ (fillPat τ σ') then 1 else 0) =
      ∑ x ∈ Ω, u x * v x := by
    dsimp [Ω]; rw [Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun r₀ _ => Finset.sum_congr rfl fun τ _ =>
      Finset.sum_congr rfl fun σ' hσ' => ?_
    dsimp [u, v]
    have hnn1 : 0 ≤ (F : ℝ)⁻¹ * patWeight ρ S_hi τ := mul_nonneg (by positivity) (patWeight_nonneg ρ hShi_1 τ)
    have hnn2 : 0 ≤ patWeight ρ S_lo σ' := patWeight_nonneg ρ hSlo_1 σ'
    by_cases h0 : patWeight ρ S_lo σ' = 0
    · simp [h0, hμ_ac σ' hσ' h0]
    · simp only [h0, ↓reduceIte]
      have hsr_ne : Real.sqrt (patWeight ρ S_lo σ') ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne hnn2 (Ne.symm h0))).ne'
      have hsq1 : Real.sqrt ((F : ℝ)⁻¹ * patWeight ρ S_hi τ) *
          Real.sqrt ((F : ℝ)⁻¹ * patWeight ρ S_hi τ) = (F : ℝ)⁻¹ * patWeight ρ S_hi τ :=
        Real.mul_self_sqrt hnn1
      calc (F : ℝ)⁻¹ * patWeight ρ S_hi τ * μ σ' *
            (if testMatches Q a Y r₀ (fillPat τ σ') then 1 else 0)
          = (Real.sqrt ((F : ℝ)⁻¹ * patWeight ρ S_hi τ) * Real.sqrt ((F : ℝ)⁻¹ * patWeight ρ S_hi τ)) *
            μ σ' * (if testMatches Q a Y r₀ (fillPat τ σ') then 1 else 0) := by rw [hsq1]
        _ = _ := by field_simp [hsr_ne]
  have hFr : (0 : ℝ) < F := Nat.cast_pos.mpr hF
  have hu2 : ∑ x ∈ Ω, (u x) ^ 2 ≤ M := by
    have heq : ∑ x ∈ Ω, (u x) ^ 2 = patL2 ρ S_lo μ := by
      dsimp [Ω]; rw [Finset.sum_product, Finset.sum_product]
      have hinner : ∀ r₀ τ,
          ∑ σ' ∈ patSet ρ S_lo, (u ((r₀, τ), σ')) ^ 2 =
          ((F : ℝ)⁻¹ * patWeight ρ S_hi τ) * patL2 ρ S_lo μ := by
        intro r₀ τ; rw [patL2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ' _ => ?_
        dsimp [u]
        have hnn1 : 0 ≤ (F : ℝ)⁻¹ * patWeight ρ S_hi τ := mul_nonneg (by positivity) (patWeight_nonneg ρ hShi_1 τ)
        have hnn2 : 0 ≤ patWeight ρ S_lo σ' := patWeight_nonneg ρ hSlo_1 σ'
        by_cases h0 : patWeight ρ S_lo σ' = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte, mul_pow, div_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
      have hmid : ∑ τ ∈ patSet ρ S_hi, ((F : ℝ)⁻¹ * patWeight ρ S_hi τ) * patL2 ρ S_lo μ =
          (F : ℝ)⁻¹ * patL2 ρ S_lo μ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, sum_patWeight_eq_one ρ hShi_1, mul_one]
      simp_rw [hinner, hmid]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hFr.ne']
    exact heq.le.trans hL2
  have hv2 : ∑ x ∈ Ω, (v x) ^ 2 ≤ tailHaar Q (Q.filter (fun q => q ≤ Y)) a := by
    have heq : ∑ x ∈ Ω, (v x) ^ 2 =
        ∑ r₀ ∈ Finset.range F, ∑ τ ∈ patSet ρ S_hi, ∑ σ' ∈ patSet ρ S_lo,
          (F : ℝ)⁻¹ * patWeight ρ S_hi τ * patWeight ρ S_lo σ' *
            (if testMatches Q a Y r₀ (fillPat τ σ') then 1 else 0) := by
      dsimp [Ω]; rw [Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun r₀ _ => Finset.sum_congr rfl fun τ _ =>
        Finset.sum_congr rfl fun σ' _ => ?_
      dsimp [v]
      have hnn1 : 0 ≤ (F : ℝ)⁻¹ * patWeight ρ S_hi τ := mul_nonneg (by positivity) (patWeight_nonneg ρ hShi_1 τ)
      have hnn2 : 0 ≤ patWeight ρ S_lo σ' := patWeight_nonneg ρ hSlo_1 σ'
      simp only [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
      congr 1; split_ifs <;> norm_num
    rw [heq, ← sum_nu_testMatches_eq_tailHaar hF hF_pr hQ hreal]
    refine Finset.sum_le_sum fun r₀ _ => ?_
    have hsplit1 : primesIoc (Y : ℝ) (X : ℝ) = S_hi ∪ (S_lo ∪ primesIoc z w) := by
      dsimp only [S_lo, S_hi]
      rw [primesIoc_union hYz hzw, Finset.union_comm, primesIoc_union (hYz.trans hzw) hwX]
    have hdisj_u : Disjoint S_hi (S_lo ∪ primesIoc z w) := by
      dsimp only [S_lo]; rw [primesIoc_union hYz hzw]; exact hdisj_gh.symm
    rw [hsplit1, sum_patSet_union ρ hdisj_u]
    refine Finset.sum_le_sum fun τ hτ => ?_
    rw [sum_patSet_union ρ hdisj_lg]
    refine Finset.sum_le_sum fun σ' hσ' => ?_
    have hge : ∀ γ ∈ patSet ρ (primesIoc z w),
        patWeight ρ (primesIoc z w) γ *
          ((F : ℝ)⁻¹ * patWeight ρ S_hi τ * patWeight ρ S_lo σ' *
            (if testMatches Q a Y r₀ (fillPat τ σ') then 1 else 0)) ≤
        (F : ℝ)⁻¹ * patWeight ρ (S_hi ∪ (S_lo ∪ primesIoc z w)) (fillPat τ (fillPat σ' γ)) *
          (if testMatches Q a Y r₀ (fillPat τ (fillPat σ' γ)) then 1 else 0) := by
      intro γ hγ
      rw [patWeight_fillPat ρ hdisj_u hτ (fillPat_mem_patSet hσ' hγ),
        patWeight_fillPat ρ hdisj_lg hσ' hγ]
      have hfac_eq : (F : ℝ)⁻¹ * (patWeight ρ S_hi τ * (patWeight ρ S_lo σ' * patWeight ρ (primesIoc z w) γ)) =
          patWeight ρ (primesIoc z w) γ * ((F : ℝ)⁻¹ * patWeight ρ S_hi τ * patWeight ρ S_lo σ') := by ring
      rw [hfac_eq, ← mul_assoc (patWeight ρ (primesIoc z w) γ)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (patWeight_nonneg ρ hSgap_1 γ)
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) F)) (patWeight_nonneg ρ hShi_1 τ)) (patWeight_nonneg ρ hSlo_1 σ')))
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        refine testMatches_mono (fun p v hv => ?_) h1
        dsimp [fillPat] at hv ⊢
        cases htp : τ p with
        | some r => rw [htp] at hv; exact hv
        | none => rw [htp] at hv; exact lePat_fillPat_left σ' γ p v hv
      · norm_num
      · exact le_rfl
    calc (F : ℝ)⁻¹ * patWeight ρ S_hi τ * patWeight ρ S_lo σ' *
            (if testMatches Q a Y r₀ (fillPat τ σ') then 1 else 0)
        = (∑ γ ∈ patSet ρ (primesIoc z w), patWeight ρ (primesIoc z w) γ) *
            ((F : ℝ)⁻¹ * patWeight ρ S_hi τ * patWeight ρ S_lo σ' *
              (if testMatches Q a Y r₀ (fillPat τ σ') then 1 else 0)) := by
            rw [sum_patWeight_eq_one ρ hSgap_1, one_mul]
      _ = ∑ γ ∈ patSet ρ (primesIoc z w), patWeight ρ (primesIoc z w) γ *
            ((F : ℝ)⁻¹ * patWeight ρ S_hi τ * patWeight ρ S_lo σ' *
              (if testMatches Q a Y r₀ (fillPat τ σ') then 1 else 0)) := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum hge
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Ω u v
  have hsum_nn : 0 ≤ ∑ x ∈ Ω, u x * v x := by
    rw [← hsum_uv]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun σ' _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (patWeight_nonneg ρ hShi_1 _)) (hμ_nn σ'))
        (by split_ifs <;> norm_num)
  have hu2_nn : 0 ≤ ∑ x ∈ Ω, (u x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv2_nn : 0 ≤ ∑ x ∈ Ω, (v x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq_le : (∑ x ∈ Ω, u x * v x) ^ 2 ≤ M * tailHaar Q (Q.filter (fun q => q ≤ Y)) a :=
    hcs.trans (mul_le_mul hu2 hv2 hv2_nn hM0)
  rw [← Real.sqrt_mul hM0]
  exact hstep1.trans (hsum_uv.le.trans (Real.le_sqrt_of_sq_le hsq_le))

/-- Splitting a sum over `propSpace ρ I` (`Fin J`) into the prefix `Fin s` and suffix `Fin (J - s)`. -/
lemma sum_propSpace_split (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {J s : ℕ} (hsJ : s ≤ J)
    (I : Fin J → Finset ℕ) (δ : Fin J → ℝ) (F : (Fin J → (ℕ → Option ℕ)) → ℝ) :
    let I₁ : Fin s → Finset ℕ := fun r => I ⟨r.val, by omega⟩
    let I₂ : Fin (J - s) → Finset ℕ := fun r => I ⟨s + r.val, by omega⟩
    let δ₁ : Fin s → ℝ := fun r => δ ⟨r.val, by omega⟩
    let δ₂ : Fin (J - s) → ℝ := fun r => δ ⟨s + r.val, by omega⟩
    ∑ props ∈ propSpace ρ I, propProdWeight ρ I δ props * F props =
      ∑ p₁ ∈ propSpace ρ I₁, propProdWeight ρ I₁ δ₁ p₁ *
        ∑ p₂ ∈ propSpace ρ I₂, propProdWeight ρ I₂ δ₂ p₂ *
          F (fun r : Fin J => if h : r.val < s then p₁ ⟨r.val, h⟩ else p₂ ⟨r.val - s, by omega⟩) := by
  intro I₁ I₂ δ₁ δ₂
  have h1 : ∑ p₁ ∈ propSpace ρ I₁, propProdWeight ρ I₁ δ₁ p₁ *
        ∑ p₂ ∈ propSpace ρ I₂, propProdWeight ρ I₂ δ₂ p₂ *
          F (fun r : Fin J => if h : r.val < s then p₁ ⟨r.val, h⟩ else p₂ ⟨r.val - s, by omega⟩) =
      ∑ pair ∈ propSpace ρ I₁ ×ˢ propSpace ρ I₂,
        propProdWeight ρ I₁ δ₁ pair.1 * (propProdWeight ρ I₂ δ₂ pair.2 *
          F (fun r : Fin J => if h : r.val < s then pair.1 ⟨r.val, h⟩ else pair.2 ⟨r.val - s, by omega⟩)) := by
    rw [Finset.sum_product]; refine Finset.sum_congr rfl fun p₁ _ => Finset.mul_sum _ _ _
  rw [h1]
  let toPair : (Fin J → (ℕ → Option ℕ)) → (Fin s → (ℕ → Option ℕ)) × (Fin (J - s) → (ℕ → Option ℕ)) :=
    fun props => (fun r => props ⟨r.val, by omega⟩, fun r => props ⟨s + r.val, by omega⟩)
  let fromPair : (Fin s → (ℕ → Option ℕ)) × (Fin (J - s) → (ℕ → Option ℕ)) → (Fin J → (ℕ → Option ℕ)) :=
    fun pair r => if h : r.val < s then pair.1 ⟨r.val, h⟩ else pair.2 ⟨r.val - s, by omega⟩
  refine Finset.sum_nbij' toPair fromPair ?_ ?_ ?_ ?_ ?_
  · intro props hp
    have hm := Fintype.mem_piFinset.mp hp
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun r => hm _,
      Fintype.mem_piFinset.mpr fun r => hm _⟩
  · intro pair hp
    have hm := Finset.mem_product.mp hp
    have h1 := Fintype.mem_piFinset.mp hm.1
    have h2 := Fintype.mem_piFinset.mp hm.2
    refine Fintype.mem_piFinset.mpr fun r => by
      dsimp [fromPair]; split_ifs with h
      · exact h1 ⟨r.val, h⟩
      · have hidx : (⟨s + (r.val - s), by omega⟩ : Fin J) = r := Fin.ext (by dsimp; omega)
        simpa [I₂, hidx] using h2 ⟨r.val - s, by omega⟩
  · intro props _; ext r : 1
    dsimp [toPair, fromPair]; split_ifs with h
    · rfl
    · congr 1; exact Fin.ext (by dsimp; omega)
  · intro pair _; apply Prod.ext
    · ext r : 1; simp [toPair, fromPair, r.isLt]
    · ext r : 1; dsimp [toPair, fromPair]
      have h : ¬ (s + r.val < s) := by omega
      simp only [h, ↓reduceDIte]; exact congrArg pair.2 (Fin.ext (by dsimp; omega))
  · intro props _
    have hrew : fromPair (toPair props) = props := by
      ext r : 1; dsimp [toPair, fromPair]; split_ifs
      · rfl
      · congr 1; exact Fin.ext (by dsimp; omega)
    dsimp [fromPair] at hrew
    rw [← mul_assoc]
    congr 1
    · -- Product splits into `< s` and `≥ s`
      dsimp [propProdWeight]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin J => r.val < s)]
      congr 1
      · have hfilt1 : Finset.univ.filter (fun r : Fin J => r.val < s) =
            Finset.univ.image (fun r : Fin s => (⟨r.val, by omega⟩ : Fin J)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨⟨r.val, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by subst ha; exact a.isLt⟩
        rw [hfilt1, Finset.prod_image (f := fun x : Fin J => propWeight ρ (I x) (δ x) (props x))
          (g := fun r : Fin s => (⟨r.val, by omega⟩ : Fin J))
          (fun a _ b _ h => Fin.ext (by have := congrArg (fun x : Fin J => x.val) h; simpa using this))]
      · have hfilt2 : Finset.univ.filter (fun r : Fin J => ¬ r.val < s) =
            Finset.univ.image (fun r : Fin (J - s) => (⟨s + r.val, by omega⟩ : Fin J)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨⟨r.val - s, by omega⟩, Fin.ext (by dsimp; omega)⟩,
            fun ⟨a, ha⟩ => by subst ha; dsimp; omega⟩
        rw [hfilt2, Finset.prod_image (f := fun x : Fin J => propWeight ρ (I x) (δ x) (props x))
          (g := fun r : Fin (J - s) => (⟨s + r.val, by omega⟩ : Fin J))
          (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
    · congr 1; exact hrew.symm

/-- Corollary of `(6)` summed over the full `Fin J` proposal space, using only `foldFillFrom start`. -/
theorem reference_test_prob_from_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ}
    {Q : Finset ℕ} {a : ℕ → ℤ} {Y F X D J start : ℕ} {z w : ℝ}
    (hF : 1 ≤ F) (hF_pr : ∀ p ∈ F.primeFactors, p ≤ Y)
    (hQ : ∀ q ∈ Q, q ≤ X ∧ IsReducedModulus Y F q) (hreal : Realizes ρ (Q : Set ℕ) a)
    (hYz : (Y : ℝ) ≤ z) (hzw : z ≤ w) (hwX : w ≤ (X : ℝ)) (hstart : start ≤ J)
    (I : Fin J → Finset ℕ) (hI1 : ∀ r p, p ∈ I r → 1 ≤ p)
    (hI_lo : ∀ r : Fin J, start ≤ r.val → I r ⊆ primesIoc (Y : ℝ) z)
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j))
    (hI_block : ∀ r : Fin J, start ≤ r.val →
      ∃ zl yl : ℝ, 2 ≤ zl ∧ zl ≤ yl ∧ I r ⊆ primesIoc zl yl ∧ Real.log yl / Real.log zl ≤ (D : ℝ) * (LBand : ℝ)) :
    let δ : Fin J → ℝ := fun r => deltaL r.val
    let S_hi := primesIoc w (X : ℝ)
    let S_lo := primesIoc (Y : ℝ) z
    ∑ r₀ ∈ Finset.range F, ∑ d ∈ S_hi.powerset, ∑ σ ∈ patSet ρ S_lo, ∑ props ∈ propSpace ρ I,
      (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ * propProdWeight ρ I δ props *
        (if testMatches Q a Y r₀ (fillPat (emitHigh ρ d) (fillPat σ (foldFillFrom start props))) then 1 else 0) ≤
      Real.exp (3 * cMert * (D : ℝ) * (LBand : ℝ) / 2) *
        Real.sqrt (tailHaar Q (Q.filter (fun q => q ≤ Y)) a) := by
  intro δ S_hi S_lo
  let I₁ : Fin start → Finset ℕ := fun r => I ⟨r.val, by omega⟩
  let I₂ : Fin (J - start) → Finset ℕ := fun r => I ⟨start + r.val, by omega⟩
  let δ₁ : Fin start → ℝ := fun r => δ ⟨r.val, by omega⟩
  let δ₂ : Fin (J - start) → ℝ := fun r => δ ⟨start + r.val, by omega⟩
  have hSlo_1 : ∀ p ∈ S_lo, 1 ≤ p := fun _ hp => (prime_of_mem_primesIoc hp).one_le
  have hI₂_sub : ∀ r : Fin (J - start), I₂ r ⊆ S_lo := fun r => hI_lo ⟨start + r.val, by omega⟩ (by dsimp; omega)
  have hI₂_disj : Pairwise fun i j => Disjoint (I₂ i) (I₂ j) := fun i j hij =>
    hdisj (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
  have hsum_collapse : ∀ r₀ d σ,
      ∑ props ∈ propSpace ρ I,
        (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ * propProdWeight ρ I δ props *
          (if testMatches Q a Y r₀ (fillPat (emitHigh ρ d) (fillPat σ (foldFillFrom start props))) then 1 else 0) =
      ∑ p₂ ∈ propSpace ρ I₂,
        (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ * propProdWeight ρ I₂ δ₂ p₂ *
          (if testMatches Q a Y r₀ (fillPat (emitHigh ρ d) (fillPat σ (foldFill p₂))) then 1 else 0) := by
    intro r₀ d σ
    have hpull : ∀ props, (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ * propProdWeight ρ I δ props *
          (if testMatches Q a Y r₀ (fillPat (emitHigh ρ d) (fillPat σ (foldFillFrom start props))) then 1 else 0) =
        ((F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ) * (propProdWeight ρ I δ props *
          (if testMatches Q a Y r₀ (fillPat (emitHigh ρ d) (fillPat σ (foldFillFrom start props))) then 1 else 0)) :=
      fun _ => by ring
    simp_rw [hpull, ← Finset.mul_sum]
    rw [sum_propSpace_split ρ hstart I δ]
    have hconst : ∀ (p₁ : Fin start → (ℕ → Option ℕ)) (p₂ : Fin (J - start) → (ℕ → Option ℕ)),
        foldFillFrom start (fun r : Fin J => if h : r.val < start then p₁ ⟨r.val, h⟩ else p₂ ⟨r.val - start, by omega⟩) =
        foldFill p₂ := by
      intro p₁ p₂; dsimp [foldFillFrom]; congr 1; ext r : 1
      have hn : ¬ (start + r.val < start) := by omega
      simp only [hn, ↓reduceDIte]; exact congrArg p₂ (Fin.ext (by dsimp; omega))
    simp_rw [hconst]
    rw [← Finset.sum_mul, sum_propProdWeight_eq_one ρ (fun r => hI1 _) δ₁, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => by ring
  have hL2 : patL2 ρ S_lo (multiSupp ρ S_lo I₂ δ₂) ≤ Real.exp (3 * cMert * (D : ℝ) * (LBand : ℝ)) := by
    rw [(multiSupp_ac_and_L2 ρ I₂ hSlo_1 hI₂_sub hI₂_disj δ₂).2]
    calc ∏ r : Fin (J - start), patL2 ρ (I₂ r) (propSupp ρ (I₂ r) (δ₂ r))
        ≤ ∏ r : Fin (J - start), Real.exp (cMert * ((D : ℝ) * (LBand : ℝ)) * (δ₂ r) ^ 2) := by
          refine Finset.prod_le_prod₀ (fun r _ => Finset.sum_nonneg fun σ' _ => ?_) (fun r _ => ?_)
          · split_ifs
            · exact le_rfl
            · exact div_nonneg (sq_nonneg _) (patWeight_nonneg ρ (hI1 _) σ')
          · rcases hI_block ⟨start + r.val, by omega⟩ (by dsimp; omega) with ⟨zl, yl, hzl, hzy, hsub, hlog⟩
            exact patL2_propSupp_block_le ρ hzl hzy hsub hlog
      _ = Real.exp (∑ r : Fin (J - start), cMert * ((D : ℝ) * (LBand : ℝ)) * (δ₂ r) ^ 2) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (3 * cMert * (D : ℝ) * (LBand : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [← Finset.mul_sum]
          have hsub_sum : ∑ r : Fin (J - start), (δ₂ r) ^ 2 ≤ ∑ l ∈ Finset.range J, (deltaL l) ^ 2 := by
            have hinj : Set.InjOn (fun r : Fin (J - start) => start + r.val) ((Finset.univ : Finset (Fin (J - start))) : Set _) := by
              intro a _ b _ h; exact Fin.ext (by dsimp at h; omega)
            calc ∑ r : Fin (J - start), (δ₂ r) ^ 2
                = ∑ l ∈ Finset.univ.image (fun r : Fin (J - start) => start + r.val), (deltaL l) ^ 2 :=
                  (Finset.sum_image (f := fun l => (deltaL l) ^ 2) hinj).symm
              _ ≤ ∑ l ∈ Finset.range J, (deltaL l) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun l hl => by rcases Finset.mem_image.mp hl with ⟨r, _, rfl⟩; exact Finset.mem_range.mpr (by omega))
                    (fun _ _ _ => sq_nonneg _)
          have h3 := hsub_sum.trans (sum_deltaL_sq_le J)
          have hc_nn : 0 ≤ cMert * ((D : ℝ) * (LBand : ℝ)) := mul_nonneg cMert_pos.le (by positivity)
          nlinarith
  have hsqrt : Real.sqrt (Real.exp (3 * cMert * (D : ℝ) * (LBand : ℝ))) =
      Real.exp (3 * cMert * (D : ℝ) * (LBand : ℝ) / 2) := by
    rw [← Real.exp_half]
  rw [← hsqrt]
  simp_rw [hsum_collapse]
  exact reference_test_prob_le hF hF_pr hQ hreal hYz hzw hwX I₂ hI₂_sub hI₂_disj δ₂
    (fun r => (deltaL_pos _).le) (fun r => deltaL_le_one _) (Real.exp_pos _).le hL2

/-! ### 6. Collision discard bound (Section 5, line 154) -/

/-- A proposal vector collides with `n` if some proposed prime `p ∈ I l` is already nonblank in `n`. -/
def HasCollision (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {J : ℕ}
    (I : Fin J → Finset ℕ) (props : Fin J → (ℕ → Option ℕ)) (n : ℕ) : Prop :=
  ∃ l : Fin J, ∃ p ∈ I l, (props l p).isSome = true ∧ n % p ∈ palette ρ p 1

lemma propWeight_isSome_le (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {I : Finset ℕ}
    (hI : ∀ q ∈ I, 1 ≤ q) {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {p : ℕ} (hp : p ∈ I) :
    ∑ η ∈ patSet ρ I, propWeight ρ I δ η * (if (η p).isSome = true then 1 else 0) ≤ (p : ℝ)⁻¹ := by
  have hsplit : I = insert p (I.erase p) := (Finset.insert_erase hp).symm
  have h1 : ∑ η ∈ patSet ρ I, trialWeight ρ I η * (if (η p).isSome = true then 1 else 0) = (p : ℝ)⁻¹ := by
    conv_lhs => rw [hsplit]
    rw [sum_patSet_insert ρ (Finset.notMem_erase p I)]
    have hinner : ∀ τ ∈ patSet ρ (I.erase p),
        ∑ c ∈ coordSet ρ p, trialWeight ρ (insert p (I.erase p)) (Function.update τ p c) *
          (if (Function.update τ p c p).isSome = true then 1 else 0) =
        trialWeight ρ (I.erase p) τ * (p : ℝ)⁻¹ := by
      intro τ _
      have htw : ∀ c, trialWeight ρ (insert p (I.erase p)) (Function.update τ p c) =
          trialWeight ρ (I.erase p) τ * trialCoord ρ p c := fun c => by
        rw [trialWeight, Finset.prod_insert (Finset.notMem_erase p I), Function.update_self, mul_comm]
        congr 1; exact Finset.prod_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
      simp_rw [htw, Function.update_self, mul_assoc, ← Finset.mul_sum]
      congr 1; dsimp [coordSet]
      rw [Finset.sum_insert (by simp), Finset.sum_image (by intro _ _ _ _ h; exact Option.some.inj h)]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add,
        Option.isSome_some, mul_one, trialCoord]
      rw [Finset.sum_congr rfl fun r hr => show
        (if r ∈ palette ρ p 1 then ((p : ℝ) * (paletteCard ρ p 1 : ℝ))⁻¹ else 0) =
        ((p : ℝ) * (paletteCard ρ p 1 : ℝ))⁻¹ by simp [hr],
        Finset.sum_const, nsmul_eq_mul]
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hI p hp
      have hr_pos : (0 : ℝ) < paletteCard ρ p 1 := Nat.cast_pos.mpr (paletteCard_pos ρ 1 (hI p hp))
      change (paletteCard ρ p 1 : ℝ) * ((p : ℝ) * (paletteCard ρ p 1 : ℝ))⁻¹ = (p : ℝ)⁻¹
      field_simp [hp_pos.ne', hr_pos.ne']
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul,
      sum_trialWeight_eq_one ρ (fun q hq => hI q (Finset.mem_of_mem_erase hq)), one_mul]
  have h2 : ∑ η ∈ patSet ρ I, propWeight ρ I δ η * (if (η p).isSome = true then 1 else 0) =
      δ * (p : ℝ)⁻¹ := by
    rw [← h1]
    have hpt : ∀ η ∈ patSet ρ I,
        propWeight ρ I δ η * (if (η p).isSome = true then 1 else 0) =
        δ * (trialWeight ρ I η * (if (η p).isSome = true then 1 else 0)) := fun η _ => by
      dsimp [propWeight]
      by_cases he : η = emptyPat
      · simp [he, emptyPat]
      · simp only [he, ↓reduceIte, mul_zero, zero_add]; ring
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
  rw [h2]; nlinarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)]

lemma propProdWeight_hasCollision_le (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {J : ℕ}
    {I : Fin J → Finset ℕ} (hI : ∀ r p, p ∈ I r → 1 ≤ p)
    {δ : Fin J → ℝ} (hδ0 : ∀ r, 0 ≤ δ r) (hδ1 : ∀ r, δ r ≤ 1) (n : ℕ) :
    ∑ props ∈ propSpace ρ I, propProdWeight ρ I δ props *
      (if HasCollision ρ I props n then 1 else 0) ≤
    ∑ l : Fin J, ∑ p ∈ I l, if n % p ∈ palette ρ p 1 then (p : ℝ)⁻¹ else 0 := by
  have hpt : ∀ props, (if HasCollision ρ I props n then (1 : ℝ) else 0) ≤
      ∑ l : Fin J, ∑ p ∈ I l,
        if n % p ∈ palette ρ p 1 then (if (props l p).isSome = true then (1 : ℝ) else 0) else 0 := by
    intro props; by_cases hc : HasCollision ρ I props n
    · simp only [hc, ↓reduceIte]; rcases hc with ⟨l, p, hp, hsome, hpal⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun l' : Fin J => ∑ p' ∈ I l',
        if n % p' ∈ palette ρ p' 1 then (if (props l' p').isSome = true then (1 : ℝ) else 0) else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ l))
      refine le_trans (le_of_eq (by simp [hpal, hsome])) (Finset.single_le_sum
        (f := fun p' => if n % p' ∈ palette ρ p' 1 then (if (props l p').isSome = true then (1 : ℝ) else 0) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hp)
    · simp only [hc, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc _ ≤ ∑ props ∈ propSpace ρ I, propProdWeight ρ I δ props *
            ∑ l : Fin J, ∑ p ∈ I l,
              if n % p ∈ palette ρ p 1 then (if (props l p).isSome = true then (1 : ℝ) else 0) else 0 :=
        Finset.sum_le_sum fun props _ => mul_le_mul_of_nonneg_left (hpt props)
          (propProdWeight_nonneg ρ hI hδ0 hδ1 props)
    _ = ∑ l : Fin J, ∑ p ∈ I l, if n % p ∈ palette ρ p 1 then
          ∑ props ∈ propSpace ρ I, propProdWeight ρ I δ props *
            (if (props l p).isSome = true then (1 : ℝ) else 0) else 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    _ ≤ ∑ l : Fin J, ∑ p ∈ I l, if n % p ∈ palette ρ p 1 then (p : ℝ)⁻¹ else 0 := by
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun p hp => ?_
        split_ifs
        · -- Factor `propSpace ρ I` to integrate out `r ≠ l`
          have hfac : ∑ props ∈ propSpace ρ I, propProdWeight ρ I δ props *
              (if (props l p).isSome = true then (1 : ℝ) else 0) =
              ∑ η ∈ patSet ρ (I l), propWeight ρ (I l) (δ l) η * (if (η p).isSome = true then 1 else 0) := by
            dsimp [propSpace, propProdWeight]
            let g : Fin J → (ℕ → Option ℕ) → ℝ := fun r η =>
              propWeight ρ (I r) (δ r) η * (if r = l then (if (η p).isSome = true then 1 else 0) else 1)
            have heq : ∀ (props : Fin J → (ℕ → Option ℕ)), (∏ r : Fin J, propWeight ρ (I r) (δ r) (props r)) *
                (if (props l p).isSome = true then (1 : ℝ) else 0) = ∏ r : Fin J, g r (props r) := fun props => by
              dsimp only [g]; rw [Finset.prod_mul_distrib]; congr 1
              rw [Finset.prod_eq_single l]
              · simp
              · intro r _ hr; simp [hr]
              · intro h; exact absurd (Finset.mem_univ l) h
            simp_rw [heq]; rw [sum_piFinset_prod_fin]
            rw [Finset.prod_eq_single l]
            · simp [g]
            · intro r _ hr; simp [g, hr, sum_propWeight_eq_one ρ (hI r)]
            · intro h; exact absurd (Finset.mem_univ l) h
          rw [hfac]; exact propWeight_isSome_le ρ (hI l) (hδ0 l) (hδ1 l) hp
        · exact le_rfl

/-- Average logarithmic mass of collision-discarded `n` is `≤ 108 * cMert * A / Ys` (Section 5, line 154). -/
theorem collision_discard_bound {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A)
    {Y F X J : ℕ} (hY : 2 ≤ Y) (hF : 1 ≤ F) (hF_pr : ∀ p ∈ F.primeFactors, p ≤ Y) (hYX : Y ≤ X)
    {Ys y₀ : ℝ} (hYs : 3 ≤ Ys) (hYYs : (Y : ℝ) ≤ Ys) (hYsy : Ys ≤ y₀) (hyX : y₀ ≤ (X : ℝ))
    (I : Fin J → Finset ℕ) (hI : ∀ r, I r ⊆ primesIoc Ys y₀)
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j))
    (δ : Fin J → ℝ) (hδ0 : ∀ r, 0 ≤ δ r) (hδ1 : ∀ r, δ r ≤ 1) :
    ∑ props ∈ propSpace ρ I, propProdWeight ρ I δ props *
      logMass X {n : ℕ | y₀ ^ B1 A ≤ (n : ℝ) ∧
        ((F * obsProd ρ Y y₀ n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧ HasCollision ρ I props n} ≤
    (108 * cMert) * A / Ys := by
  let S₀ := primesIoc (Y : ℝ) y₀
  have hI_S₀ : ∀ r, I r ⊆ S₀ := fun r => (hI r).trans (primesIoc_subset hYYs le_rfl)
  have hI1 : ∀ r p, p ∈ I r → 1 ≤ p := fun r _ hp => (prime_of_mem_primesIoc (hI r hp)).one_le
  have hS₀1 : ∀ p ∈ S₀, 1 ≤ p := fun _ hp => (prime_of_mem_primesIoc hp).one_le
  have hlogX_nn : 0 ≤ (Real.log (X : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))
  let Good := (Finset.Icc 1 X).filter (fun n : ℕ =>
    y₀ ^ B1 A ≤ (n : ℝ) ∧ ((F * obsProd ρ Y y₀ n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ))
  have hlm : ∀ props,
      logMass X {n : ℕ | y₀ ^ B1 A ≤ (n : ℝ) ∧
        ((F * obsProd ρ Y y₀ n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧ HasCollision ρ I props n} =
      (Real.log (X : ℝ))⁻¹ * ∑ n ∈ Good, (n : ℝ)⁻¹ * (if HasCollision ρ I props n then 1 else 0) := by
    intro props; dsimp [logMass]; congr 1
    trans ∑ n ∈ Good, (if HasCollision ρ I props n then (n : ℝ)⁻¹ else 0)
    · rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext n; simp [Good, and_assoc]
    · refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
  simp_rw [hlm]
  have hswap :
      ∑ props ∈ propSpace ρ I, propProdWeight ρ I δ props *
        ((Real.log (X : ℝ))⁻¹ * ∑ n ∈ Good, (n : ℝ)⁻¹ * (if HasCollision ρ I props n then 1 else 0)) =
      (Real.log (X : ℝ))⁻¹ * ∑ n ∈ Good, (n : ℝ)⁻¹ *
        ∑ props ∈ propSpace ρ I, propProdWeight ρ I δ props * (if HasCollision ρ I props n then 1 else 0) := by
    have h1 : ∀ props, propProdWeight ρ I δ props *
        ((Real.log (X : ℝ))⁻¹ * ∑ n ∈ Good, (n : ℝ)⁻¹ * (if HasCollision ρ I props n then 1 else 0)) =
        (Real.log (X : ℝ))⁻¹ * ∑ n ∈ Good, (n : ℝ)⁻¹ * (propProdWeight ρ I δ props *
          (if HasCollision ρ I props n then 1 else 0)) := fun props => by
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [h1, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]
  have hstep1 :
      (Real.log (X : ℝ))⁻¹ * ∑ n ∈ Good, (n : ℝ)⁻¹ *
        ∑ props ∈ propSpace ρ I, propProdWeight ρ I δ props * (if HasCollision ρ I props n then 1 else 0) ≤
      ∑ l : Fin J, ∑ p ∈ I l, (p : ℝ)⁻¹ *
        logMass X {n : ℕ | y₀ ^ B1 A ≤ (n : ℝ) ∧
          ((F * obsProd ρ Y y₀ n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧ (obsPat ρ S₀ n p).isSome = true} := by
    calc _ ≤ (Real.log (X : ℝ))⁻¹ * ∑ n ∈ Good, (n : ℝ)⁻¹ *
              ∑ l : Fin J, ∑ p ∈ I l, if n % p ∈ palette ρ p 1 then (p : ℝ)⁻¹ else 0 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
              mul_le_mul_of_nonneg_left (propProdWeight_hasCollision_le ρ hI1 hδ0 hδ1 n) (by positivity))
              hlogX_nn
      _ = _ := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpS : p ∈ S₀ := hI_S₀ l hp
            dsimp [logMass]
            have hfilt : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
                y₀ ^ B1 A ≤ (n : ℝ) ∧ ((F * obsProd ρ Y y₀ n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧
                (obsPat ρ S₀ n p).isSome = true), (n : ℝ)⁻¹ =
                ∑ n ∈ Good.filter (fun n => n % p ∈ palette ρ p 1), (n : ℝ)⁻¹ := by
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext n; simp only [Finset.mem_filter, Good, obsPat, hpS, true_and, and_assoc]
              constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, h3, ?_⟩
              · split_ifs at h4 with h; exact h; simp at h4
              · simp [h4]
            have hrhs : (p : ℝ)⁻¹ * ((Real.log (X : ℝ))⁻¹ * ∑ n ∈ Good.filter (fun n => n % p ∈ palette ρ p 1), (n : ℝ)⁻¹) =
                ∑ n ∈ Good, (Real.log (X : ℝ))⁻¹ * ((n : ℝ)⁻¹ * if n % p ∈ palette ρ p 1 then (p : ℝ)⁻¹ else 0) := by
              rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
            rw [← hrhs]; congr 2; rw [← hfilt]; refine Finset.sum_congr ?_ fun _ _ => rfl
            ext n; simp only [Finset.mem_filter]
  have hmarg : ∀ p ∈ S₀, ∑ σ ∈ patSet ρ S₀, patWeight ρ S₀ σ * (if (σ p).isSome = true then 1 else 0) =
      (paletteCard ρ p 1 : ℝ) / (p : ℝ) := by
    intro p hp
    have hsplit : S₀ = insert p (S₀.erase p) := (Finset.insert_erase hp).symm
    conv_lhs => rw [hsplit]
    rw [sum_patSet_insert ρ (Finset.notMem_erase p S₀)]
    have hinner : ∀ τ ∈ patSet ρ (S₀.erase p),
        ∑ c ∈ coordSet ρ p, patWeight ρ (insert p (S₀.erase p)) (Function.update τ p c) *
          (if (Function.update τ p c p).isSome = true then 1 else 0) =
        patWeight ρ (S₀.erase p) τ * ((paletteCard ρ p 1 : ℝ) / (p : ℝ)) := by
      intro τ _
      have hpw : ∀ c, patWeight ρ (insert p (S₀.erase p)) (Function.update τ p c) =
          patWeight ρ (S₀.erase p) τ * nuCoord ρ p c := fun c => by
        rw [patWeight, Finset.prod_insert (Finset.notMem_erase p S₀), Function.update_self, mul_comm]
        congr 1; exact Finset.prod_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
      simp_rw [hpw, Function.update_self, mul_assoc, ← Finset.mul_sum]
      congr 1; dsimp [coordSet]
      rw [Finset.sum_insert (by simp), Finset.sum_image (by intro _ _ _ _ h; exact Option.some.inj h)]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add,
        Option.isSome_some, mul_one, nuCoord]
      rw [Finset.sum_congr rfl fun r hr => show (if r ∈ palette ρ p 1 then (p : ℝ)⁻¹ else 0) = (p : ℝ)⁻¹ by simp [hr],
        Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; rfl
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul,
      sum_patWeight_eq_one ρ (fun q hq => hS₀1 q (Finset.mem_of_mem_erase hq)), one_mul]
  refine hstep1.trans ?_
  calc ∑ l : Fin J, ∑ p ∈ I l, (p : ℝ)⁻¹ *
          logMass X {n : ℕ | y₀ ^ B1 A ≤ (n : ℝ) ∧
            ((F * obsProd ρ Y y₀ n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧ (obsPat ρ S₀ n p).isSome = true}
      ≤ ∑ l : Fin J, ∑ p ∈ I l, (54 * cMert) * ((paletteCard ρ p 1 : ℝ) / (p : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun p hp => ?_
        have hdom := domination_y0_event hpal hY hF hF_pr hYX (hYYs.trans hYsy) hyX (fun σ => (σ p).isSome = true)
        dsimp only at hdom
        have hdom2 : logMass X {n : ℕ | y₀ ^ B1 A ≤ (n : ℝ) ∧
            ((F * obsProd ρ Y y₀ n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧ (obsPat ρ S₀ n p).isSome = true} ≤
            (54 * cMert) * ((paletteCard ρ p 1 : ℝ) / (p : ℝ)) := by
          refine hdom.trans_eq ?_
          rw [← hmarg p (hI_S₀ l hp)]; congr 1
          refine Finset.sum_congr rfl fun σ _ => ?_; split_ifs <;> rfl
        have := mul_le_mul_of_nonneg_left hdom2 (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p))
        linarith [show (p : ℝ)⁻¹ * (54 * cMert * ((paletteCard ρ p 1 : ℝ) / (p : ℝ))) =
          54 * cMert * ((paletteCard ρ p 1 : ℝ) / (p : ℝ) ^ 2) by ring]
    _ = (54 * cMert) * ∑ p ∈ Finset.univ.biUnion I, (paletteCard ρ p 1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.sum_biUnion (fun i _ j _ hij => hdisj hij), Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (54 * cMert) * ∑ p ∈ primesIoc Ys y₀, (paletteCard ρ p 1 : ℝ) / (p : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.biUnion_subset.mpr fun l _ => hI l) (fun _ _ _ => by positivity)) (by linarith [cMert_pos])
    _ ≤ (54 * cMert) * (2 * A / Ys) :=
        mul_le_mul_of_nonneg_left (sum_palette_div_sq_le hpal hYs hYsy) (by linarith [cMert_pos])
    _ = (108 * cMert) * A / Ys := by ring

end Erdos25Kdyj4
