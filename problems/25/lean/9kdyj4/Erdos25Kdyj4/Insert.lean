module

public import Erdos25Kdyj4.Proposals

/-!
# Section 6: Auxiliary Insertion, Conditional Factorization `(7)`, and Supermartingale `(8)`

Formalizes the sequential insertion operator on the first `s` high blocks,
continuation invariance under erasing eligible block supports, exact conditional
factorization `(7)`, and the predictable supermartingale bound `(8)` for
DotCSV's submission `25/9kdyj4`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace Erdos25Kdyj4

/-! ### 1. Pattern erasure and continuation invariance -/

/-- Erase coordinates in `T` from a pattern `σ` (setting them to `none`). -/
def erasePat (T : Finset ℕ) (σ : ℕ → Option ℕ) : ℕ → Option ℕ :=
  fun p => if p ∈ T then none else σ p

lemma erasePat_empty (σ : ℕ → Option ℕ) : erasePat ∅ σ = σ := by
  funext p; simp [erasePat]

lemma lePat_erasePat (T : Finset ℕ) (σ : ℕ → Option ℕ) : lePat (erasePat T σ) σ := by
  intro p v hv; dsimp [erasePat] at hv; split_ifs at hv; exact hv

lemma erasePat_lePat_mono {T : Finset ℕ} {σ τ : ℕ → Option ℕ} (h : lePat σ τ) :
    lePat (erasePat T σ) (erasePat T τ) := by
  intro p v hv; dsimp [erasePat] at hv ⊢; split_ifs at hv ⊢; exact h p v hv

lemma lePat_erasePat_subset {T₁ T₂ : Finset ℕ} (h : T₂ ⊆ T₁) (σ : ℕ → Option ℕ) :
    lePat (erasePat T₁ σ) (erasePat T₂ σ) := by
  intro p v hv; dsimp [erasePat] at hv ⊢
  split_ifs at hv ⊢ with h1 h2
  · exact absurd (h h1) h2
  · exact hv

/-- Two prime sets induce the same continuation at threshold `y` from their elements `> y`. -/
def SameAbove (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (y : ℝ) (d₁ d₂ : Finset ℕ) : Prop :=
  continuation ρ ⌊y⌋₊ (primeWord (d₁.filter (fun p : ℕ => y < (p : ℝ)))) =
    continuation ρ ⌊y⌋₊ (primeWord (d₂.filter (fun p : ℕ => y < (p : ℝ))))

/-- If `d₁, d₂` have the same continuation through `y` and agree on `(y', y]`,
they have the same continuation through `y'`. -/
lemma sameAbove_step_same {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {y y' : ℝ}
    (hy'0 : 0 ≤ y') (hy'y : y' ≤ y) {d₁ d₂ : Finset ℕ}
    (hd₁ : ∀ p ∈ d₁, Nat.Prime p)
    (hsa : SameAbove ρ y d₁ d₂)
    (hagree : ∀ q : ℕ, y' < (q : ℝ) → (q : ℝ) ≤ y → (q ∈ d₁ ↔ q ∈ d₂)) :
    SameAbove ρ y' d₁ d₂ := by
  set M := d₁.filter (fun q : ℕ => y' < (q : ℝ) ∧ (q : ℝ) ≤ y)
  have hsplit : ∀ d : Finset ℕ, (∀ q : ℕ, y' < (q : ℝ) → (q : ℝ) ≤ y → (q ∈ d ↔ q ∈ d₁)) →
      d.filter (fun q : ℕ => y' < (q : ℝ)) = d.filter (fun q : ℕ => y < (q : ℝ)) ∪ M := by
    intro d hd; ext q; simp only [Finset.mem_filter, Finset.mem_union, M]
    constructor
    · rintro ⟨hqd, hqy'⟩
      by_cases hqy : y < (q : ℝ)
      · exact Or.inl ⟨hqd, hqy⟩
      · exact Or.inr ⟨(hd q hqy' (not_lt.mp hqy)).mp hqd, hqy', not_lt.mp hqy⟩
    · rintro (⟨hqd, hqy⟩ | ⟨hqd1, hqy', hqy⟩)
      · exact ⟨hqd, hy'y.trans_lt hqy⟩
      · exact ⟨(hd q hqy' hqy).mpr hqd1, hqy'⟩
  have hgt : ∀ d : Finset ℕ, ∀ p ∈ d.filter (fun q : ℕ => y < (q : ℝ)), ∀ q ∈ M, q < p := by
    intro d p hp q hq
    exact_mod_cast (Finset.mem_filter.mp hq).2.2.trans_lt (Finset.mem_filter.mp hp).2
  have hM_pr : IsDecPrimeWord (primeWord M) :=
    isDecPrimeWord_primeWord fun q hq => hd₁ q (Finset.mem_filter.mp hq).1
  have hM_bnd : ∀ q ∈ primeWord M, ⌊y'⌋₊ < q ∧ q ≤ ⌊y⌋₊ := by
    intro q hq
    have hm := (Finset.mem_filter.mp (mem_primeWord.mp hq)).2
    exact ⟨(Nat.floor_lt hy'0).mpr hm.1, Nat.le_floor hm.2⟩
  unfold SameAbove
  rw [hsplit d₁ (fun _ _ _ => Iff.rfl), hsplit d₂ (fun q h1 h2 => (hagree q h1 h2).symm),
    primeWord_union_of_gt (hgt d₁), primeWord_union_of_gt (hgt d₂)]
  exact continuation_append_of_eq hsa (Nat.floor_mono hy'y) hM_pr hM_bnd

/-- If `d₁, d₂` have the same continuation through `y` and agree on `(p, y]`,
they emit the same digit at prime `p ≤ y`. -/
lemma sameAbove_emit_eq {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {y : ℝ}
    {d₁ d₂ : Finset ℕ} (hd₁ : ∀ q ∈ d₁, Nat.Prime q)
    (hsa : SameAbove ρ y d₁ d₂) {p : ℕ} (hp : Nat.Prime p) (hpy : (p : ℝ) ≤ y)
    (hagree : ∀ q : ℕ, p < q → (q : ℝ) ≤ y → (q ∈ d₁ ↔ q ∈ d₂)) :
    emittedDigit ρ (toPPWord (primeWord (d₁.filter (fun r => p < r)))) p 1 =
      emittedDigit ρ (toPPWord (primeWord (d₂.filter (fun r => p < r)))) p 1 := by
  set M := d₁.filter (fun q : ℕ => p < q ∧ (q : ℝ) ≤ y)
  have hsplit : ∀ d : Finset ℕ, (∀ q : ℕ, p < q → (q : ℝ) ≤ y → (q ∈ d ↔ q ∈ d₁)) →
      d.filter (fun q : ℕ => p < q) = d.filter (fun q : ℕ => y < (q : ℝ)) ∪ M := by
    intro d hd; ext q; simp only [Finset.mem_filter, Finset.mem_union, M]
    constructor
    · rintro ⟨hqd, hqp⟩
      by_cases hqy : y < (q : ℝ)
      · exact Or.inl ⟨hqd, hqy⟩
      · exact Or.inr ⟨(hd q hqp (not_lt.mp hqy)).mp hqd, hqp, not_lt.mp hqy⟩
    · rintro (⟨hqd, hqy⟩ | ⟨hqd1, hqp, hqy⟩)
      · exact ⟨hqd, by exact_mod_cast hpy.trans_lt hqy⟩
      · exact ⟨(hd q hqp hqy).mpr hqd1, hqp⟩
  have hgt : ∀ d : Finset ℕ, ∀ r ∈ d.filter (fun q : ℕ => y < (q : ℝ)), ∀ q ∈ M, q < r := by
    intro d r hr q hq
    exact_mod_cast (Finset.mem_filter.mp hq).2.2.trans_lt (Finset.mem_filter.mp hr).2
  have hM_pr : IsDecPrimeWord (primeWord M) :=
    isDecPrimeWord_primeWord fun q hq => hd₁ q (Finset.mem_filter.mp hq).1
  rw [hsplit d₁ (fun _ _ _ => Iff.rfl), hsplit d₂ (fun q h1 h2 => (hagree q h1 h2).symm),
    primeWord_union_of_gt (hgt d₁), primeWord_union_of_gt (hgt d₂)]
  exact emittedDigit_eq_of_continuation_eq hsa hM_pr
    (fun q hq => Nat.le_floor (Finset.mem_filter.mp (mem_primeWord.mp hq)).2.2)
    hp (Nat.le_floor hpy)
    (fun q hq => (Finset.mem_filter.mp (mem_primeWord.mp hq)).2.1)

/-- `PreservesAfter` depends only on the continuation of `hIn` through `w` when `E` lies strictly above `G`. -/
lemma preservesAfter_congr {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {yB w : ℝ}
    (hyB0 : 0 ≤ yB) (hyBw : yB ≤ w) {hIn₁ hIn₂ E G : Finset ℕ}
    (hh₁ : ∀ p ∈ hIn₁, w < (p : ℝ)) (hh₂ : ∀ p ∈ hIn₂, w < (p : ℝ))
    (hE : ∀ p ∈ E, Nat.Prime p ∧ yB < (p : ℝ) ∧ (p : ℝ) ≤ w)
    (hG : ∀ p ∈ G, Nat.Prime p ∧ yB < (p : ℝ) ∧ (p : ℝ) ≤ w)
    (hEG_ord : ∀ p ∈ G, ∀ q ∈ E, p < q)
    (hcont : continuation ρ ⌊w⌋₊ (primeWord hIn₁) = continuation ρ ⌊w⌋₊ (primeWord hIn₂)) :
    PreservesAfter ρ hIn₁ E G ⌊yB⌋₊ ↔ PreservesAfter ρ hIn₂ E G ⌊yB⌋₊ := by
  have hfwd : ∀ (a b : Finset ℕ),
      (∀ p ∈ a, w < (p : ℝ)) → (∀ p ∈ b, w < (p : ℝ)) →
      continuation ρ ⌊w⌋₊ (primeWord a) = continuation ρ ⌊w⌋₊ (primeWord b) →
      PreservesAfter ρ a E G ⌊yB⌋₊ → PreservesAfter ρ b E G ⌊yB⌋₊ := by
    intro a b ha hb hab ⟨hdig, hc⟩
    have hgtU : ∀ (h U : Finset ℕ), (∀ p ∈ h, w < (p : ℝ)) → (∀ q ∈ U, (q : ℝ) ≤ w) →
        primeWord (h ∪ U) = primeWord h ++ primeWord U := fun h U hh hU =>
      primeWord_union_of_gt fun p hp q hq => by exact_mod_cast (hU q hq).trans_lt (hh p hp)
    have hEG_pr : IsDecPrimeWord (primeWord (E ∪ G)) := isDecPrimeWord_primeWord fun q hq => by
      rcases Finset.mem_union.mp hq with h | h; exact (hE q h).1; exact (hG q h).1
    have hG_pr : IsDecPrimeWord (primeWord G) := isDecPrimeWord_primeWord fun q hq => (hG q hq).1
    have hEG_le : ∀ q ∈ E ∪ G, (q : ℝ) ≤ w := fun q hq => by
      rcases Finset.mem_union.mp hq with h | h; exact (hE q h).2.2; exact (hG q h).2.2
    have hG_le : ∀ q ∈ G, (q : ℝ) ≤ w := fun q hq => (hG q hq).2.2
    have hEG_gt : ∀ q ∈ E ∪ G, yB < (q : ℝ) := fun q hq => by
      rcases Finset.mem_union.mp hq with h | h; exact (hE q h).2.1; exact (hG q h).2.1
    constructor
    · intro p hp
      have hGp_le : ∀ q ∈ G.filter (fun r => p < r), (q : ℝ) ≤ w := fun q hq => hG_le q (Finset.mem_filter.mp hq).1
      have hGp_pr : IsDecPrimeWord (primeWord (G.filter (fun r => p < r))) :=
        isDecPrimeWord_primeWord fun q hq => (hG q (Finset.mem_filter.mp hq).1).1
      have hEGp_le : ∀ q ∈ E ∪ G.filter (fun r => p < r), (q : ℝ) ≤ w := fun q hq => by
        rcases Finset.mem_union.mp hq with h | h; exact (hE q h).2.2; exact hGp_le q h
      have hEGp_pr : IsDecPrimeWord (primeWord (E ∪ G.filter (fun r => p < r))) :=
        isDecPrimeWord_primeWord fun q hq => by
          rcases Finset.mem_union.mp hq with h | h; exact (hE q h).1; exact (hG q (Finset.mem_filter.mp h).1).1
      have hp_pr := (hG p hp).1
      have hp_le : p ≤ ⌊w⌋₊ := Nat.le_floor (hG p hp).2.2
      rw [Finset.union_assoc, hgtU b _ hb hEGp_le, hgtU b _ hb hGp_le,
        ← emittedDigit_eq_of_continuation_eq hab hEGp_pr
          (fun q hq => Nat.le_floor (hEGp_le q (mem_primeWord.mp hq))) hp_pr hp_le
          (fun q hq => by
            rcases Finset.mem_union.mp (mem_primeWord.mp hq) with h | h
            · exact hEG_ord p hp q h
            · exact (Finset.mem_filter.mp h).2),
        ← emittedDigit_eq_of_continuation_eq hab hGp_pr
          (fun q hq => Nat.le_floor (hGp_le q (mem_primeWord.mp hq))) hp_pr hp_le
          (fun q hq => (Finset.mem_filter.mp (mem_primeWord.mp hq)).2),
        ← hgtU a _ ha hEGp_le, ← hgtU a _ ha hGp_le, ← Finset.union_assoc]
      exact hdig p hp
    · rw [Finset.union_assoc, hgtU b _ hb hEG_le, hgtU b _ hb hG_le,
        ← continuation_append_of_eq hab (Nat.floor_mono hyBw) hEG_pr
          (fun q hq => ⟨(Nat.floor_lt hyB0).mpr (hEG_gt q (mem_primeWord.mp hq)),
            Nat.le_floor (hEG_le q (mem_primeWord.mp hq))⟩),
        ← continuation_append_of_eq hab (Nat.floor_mono hyBw) hG_pr
          (fun q hq => ⟨(Nat.floor_lt hyB0).mpr (hG q (mem_primeWord.mp hq)).2.1,
            Nat.le_floor (hG_le q (mem_primeWord.mp hq))⟩),
        ← hgtU a _ ha hEG_le, ← hgtU a _ ha hG_le, ← Finset.union_assoc]
      exact hc
  exact ⟨hfwd hIn₁ hIn₂ hh₁ hh₂ hcont, hfwd hIn₂ hIn₁ hh₂ hh₁ hcont.symm⟩

/-- `IsEligible` is preserved when `hIn₁, hIn₂` have the same continuation through `w`. -/
lemma isEligible_congr {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C : ℕ} {yB w : ℝ}
    (hyB0 : 0 ≤ yB) (hyBw : yB ≤ w) {hIn₁ hIn₂ E G : Finset ℕ}
    (hh₁ : ∀ p ∈ hIn₁, w < (p : ℝ)) (hh₂ : ∀ p ∈ hIn₂, w < (p : ℝ))
    (hE : ∀ p ∈ E, Nat.Prime p ∧ yB < (p : ℝ) ∧ (p : ℝ) ≤ w)
    (hG : ∀ p ∈ G, Nat.Prime p ∧ yB < (p : ℝ) ∧ (p : ℝ) ≤ w)
    (hEG_ord : ∀ p ∈ G, ∀ q ∈ E, p < q)
    (hcont : continuation ρ ⌊w⌋₊ (primeWord hIn₁) = continuation ρ ⌊w⌋₊ (primeWord hIn₂)) :
    IsEligible ρ A k C yB hIn₁ E G ↔ IsEligible ρ A k C yB hIn₂ E G := by
  unfold IsEligible
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
      preservesAfter_congr hyB0 hyBw hh₁ hh₂ hE hG hEG_ord hcont

/-! ### 2. Block-interval geometry and erasure compatibility -/

/-- Shorthand for the insertion interval in block `l` under choice `a`. -/
lemma block_chain {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s l : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (hls : l < s) (a : Fin (HParam A k C)) :
    2 ≤ yScale X θ D s ∧
    yScale X θ D s ≤ yScale X θ D (l + 1) ∧
    yScale X θ D (l + 1) ≤ zPt X θ D l ∧
    zPt X θ D l ≤ bufTop X θ D l ∧
    bufTop X θ D l ≤ blockCut ρ A k C X θ D l a ∧
    blockCut ρ A k C X θ D l a ≤ yScale X θ D l ∧
    yScale X θ D l ≤ yScale X θ D 0 ∧
    yScale X θ D 0 ≤ (X : ℝ) := by
  have hys_l1 := yScale_antitone hX hθ hD (show l + 1 ≤ s by omega)
  have hyl1_2 : 2 ≤ yScale X θ D (l + 1) := hy2.trans hys_l1
  have hyl1_H : 4 * (HParam A k C : ℝ) ≤ yScale X θ D (l + 1) := hyH.trans hys_l1
  obtain ⟨hyz, hzb, _⟩ := yScale_le_zPt_le_bufTop_le_yTop hD hyl1_2
  obtain ⟨hbw, hwy, _, _⟩ := blockCut_bounds (X := X) (θ := θ) (D := D) (l := l) hpal hC hD hyl1_2 hyl1_H a
  exact ⟨hy2, hys_l1, hyz, hzb, hbw, hwy, yScale_antitone hX hθ hD (Nat.zero_le l),
    yScale_zero_le_X hX hθ1 D⟩

lemma insInt_log_ratio_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D l : ℕ} {θ : ℝ}
    (hD : 1 ≤ D) (hyB : 2 ≤ yScale X θ D (l + 1)) (a : Fin (HParam A k C))
    (hwy : blockCut ρ A k C X θ D l a ≤ yScale X θ D l)
    (hzw : zPt X θ D l ≤ blockCut ρ A k C X θ D l a) :
    Real.log (blockCut ρ A k C X θ D l a) / Real.log (zPt X θ D l) ≤ (D : ℝ) * (LBand : ℝ) := by
  obtain ⟨hyz, _, _⟩ := yScale_le_zPt_le_bufTop_le_yTop hD hyB
  have hz2 : 2 ≤ zPt X θ D l := hyB.trans hyz
  have hlogz : 0 < Real.log (zPt X θ D l) := Real.log_pos (by linarith)
  have hyl_eq : yScale X θ D l = (zPt X θ D l) ^ (D * LBand) := by
    rw [← bufTop_pow_LBand hD X θ l, bufTop, ← pow_mul]
  rw [div_le_iff₀ hlogz]
  calc Real.log (blockCut ρ A k C X θ D l a)
      ≤ Real.log (yScale X θ D l) := Real.log_le_log (by linarith) hwy
    _ = Real.log ((zPt X θ D l) ^ (D * LBand)) := by rw [hyl_eq]
    _ = ((D * LBand : ℕ) : ℝ) * Real.log (zPt X θ D l) := Real.log_pow _ _
    _ = (D : ℝ) * (LBand : ℝ) * Real.log (zPt X θ D l) := by push_cast; ring

lemma insInt_mem_bounds {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s l : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (hls : l < s) (a : Fin (HParam A k C)) {p : ℕ}
    (hp : p ∈ insInt ρ A k C X θ D l a) :
    Nat.Prime p ∧ zPt X θ D l < (p : ℝ) ∧ (p : ℝ) ≤ blockCut ρ A k C X θ D l a ∧
      yScale X θ D (l + 1) < (p : ℝ) ∧ (p : ℝ) ≤ yScale X θ D l ∧
      yScale X θ D s < (p : ℝ) ∧ (p : ℝ) ≤ yScale X θ D 0 ∧ (p : ℝ) ≤ (X : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := block_chain hpal hC hD hX hθ hθ1 hy2 hyH hls a
  have hm := (mem_primesIoc (by linarith) (by linarith)).mp hp
  exact ⟨hm.1, hm.2.1, hm.2.2, by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma insInt_pairwise_disjoint {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (ch : Fin s → Fin (HParam A k C)) :
    Pairwise fun i j : Fin s =>
      Disjoint (insInt ρ A k C X θ D i.val (ch i)) (insInt ρ A k C X θ D j.val (ch j)) := by
  intro i j hij
  refine Finset.disjoint_left.mpr fun p hi hj => ?_
  have hbi := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH i.isLt (ch i) hi
  have hbj := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH j.isLt (ch j) hj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have := yScale_antitone hX hθ hD (show i.val + 1 ≤ j.val by omega); linarith
  · have := yScale_antitone hX hθ hD (show j.val + 1 ≤ i.val by omega); linarith

lemma insInt_disjoint_finBand {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s i j : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (his : i < s) (hjs : j < s) (a : Fin (HParam A k C)) :
    Disjoint (insInt ρ A k C X θ D i a) (finBand X θ D j) := by
  refine Finset.disjoint_left.mpr fun p hi hj => ?_
  have hbi := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH his a hi
  have hyj1 := yScale_antitone hX hθ hD (show j + 1 ≤ s by omega)
  have ⟨hyz, _, _⟩ := yScale_le_zPt_le_bufTop_le_yTop hD (hy2.trans hyj1)
  have hbj := (mem_primesIoc (by linarith) (by linarith)).mp hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have := yScale_antitone hX hθ hD (show i + 1 ≤ j by omega)
    have ⟨_, hzb, hbt⟩ := yScale_le_zPt_le_bufTop_le_yTop hD (hy2.trans hyj1)
    linarith
  · linarith
  · have := yScale_antitone hX hθ hD (show j + 1 ≤ i by omega); linarith

/-- `d₁ ⊆ d₂` differ only by deleting eligible insertion-interval supports from `d₂`. -/
def EraseCompatible (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X : ℕ) (θ : ℝ) (D s : ℕ)
    (ch : Fin s → Fin (HParam A k C)) (d₁ d₂ : Finset ℕ) : Prop :=
  d₁ ⊆ d₂ ∧
  (∀ p ∈ d₂, Nat.Prime p) ∧
  (∀ p ∈ d₂, p ∉ d₁ → ∃ l : Fin s, p ∈ insInt ρ A k C X θ D l.val (ch l)) ∧
  ∀ l : Fin s,
    let Il := insInt ρ A k C X θ D l.val (ch l)
    d₂ ∩ Il = d₁ ∩ Il ∨
      (d₁ ∩ Il = ∅ ∧
        IsEligible ρ A k C (yScale X θ D (l.val + 1))
          (d₂.filter (fun p : ℕ => blockCut ρ A k C X θ D l.val (ch l) < (p : ℝ)))
          (d₂ ∩ Il) (d₂ ∩ finBand X θ D l.val))

lemma eraseCompatible_sameAbove {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    {ch : Fin s → Fin (HParam A k C)} {d₁ d₂ : Finset ℕ}
    (hec : EraseCompatible ρ A k C X θ D s ch d₁ d₂) :
    ∀ m : ℕ, m ≤ s → SameAbove ρ (yScale X θ D m) d₁ d₂ := by
  obtain ⟨hsub, hd₂_pr, hdiff, hblk⟩ := hec
  have hd₁_pr : ∀ p ∈ d₁, Nat.Prime p := fun p hp => hd₂_pr p (hsub hp)
  have hagree_of_not : ∀ q : ℕ, (∀ l : Fin s, q ∉ insInt ρ A k C X θ D l.val (ch l)) →
      (q ∈ d₁ ↔ q ∈ d₂) := fun q hnot =>
    ⟨fun h => hsub h, fun h => by_contra fun hn => by rcases hdiff q h hn with ⟨l, hl⟩; exact hnot l hl⟩
  intro m
  induction m with
  | zero =>
    intro _
    unfold SameAbove
    have hfeq : d₁.filter (fun p : ℕ => yScale X θ D 0 < (p : ℝ)) =
        d₂.filter (fun p : ℕ => yScale X θ D 0 < (p : ℝ)) := by
      ext q; simp only [Finset.mem_filter]
      refine and_congr_left fun hqy => hagree_of_not q fun l hql => ?_
      have := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l) hql
      linarith
    rw [hfeq]
  | succ r ih =>
    intro hrs
    have hsa_r := ih (by omega)
    let l : Fin s := ⟨r, by omega⟩
    let w := blockCut ρ A k C X θ D r (ch l)
    let z := zPt X θ D r
    let yB := yScale X θ D (r + 1)
    let yT := yScale X θ D r
    obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := block_chain hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l)
    have hagree_top : ∀ q : ℕ, w < (q : ℝ) → (q : ℝ) ≤ yT → (q ∈ d₁ ↔ q ∈ d₂) := by
      intro q hqw hqy; refine hagree_of_not q fun j hqj => ?_
      have hbj := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH j.isLt (ch j) hqj
      rcases lt_trichotomy j.val r with hlt | heq | hgt
      · have := yScale_antitone hX hθ hD (show j.val + 1 ≤ r by omega); linarith
      · have hje : j = l := Fin.ext heq; subst hje; linarith
      · have := yScale_antitone hX hθ hD (show r + 1 ≤ j.val by omega); linarith
    have hsa_w : SameAbove ρ w d₁ d₂ := sameAbove_step_same (by linarith) h6 hd₁_pr hsa_r hagree_top
    have hagree_fin : ∀ q : ℕ, yB < (q : ℝ) → (q : ℝ) ≤ z → (q ∈ d₁ ↔ q ∈ d₂) := by
      intro q hqy hqz; refine hagree_of_not q fun j hqj => ?_
      have hbj := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH j.isLt (ch j) hqj
      rcases lt_trichotomy j.val r with hlt | heq | hgt
      · have := yScale_antitone hX hθ hD (show j.val + 1 ≤ r by omega); linarith
      · have hje : j = l := Fin.ext heq; subst hje; linarith
      · have := yScale_antitone hX hθ hD (show r + 1 ≤ j.val by omega); linarith
    rcases hblk l with heq_I | ⟨hemp_I, helig⟩
    · refine sameAbove_step_same (by linarith) (by linarith) hd₁_pr hsa_w fun q hqy hqw => ?_
      by_cases hqz : z < (q : ℝ)
      · by_cases hqp : Nat.Prime q
        · have hqI : q ∈ insInt ρ A k C X θ D r (ch l) :=
            (mem_primesIoc (by linarith) (by linarith)).mpr ⟨hqp, hqz, hqw⟩
          have hiff : q ∈ d₂ ∩ insInt ρ A k C X θ D r (ch l) ↔ q ∈ d₁ ∩ insInt ρ A k C X θ D r (ch l) :=
            iff_of_eq (congrArg (fun S => q ∈ S) heq_I)
          exact ⟨fun h => (Finset.mem_inter.mp (hiff.mpr (Finset.mem_inter.mpr ⟨h, hqI⟩))).1,
            fun h => (Finset.mem_inter.mp (hiff.mp (Finset.mem_inter.mpr ⟨h, hqI⟩))).1⟩
        · exact ⟨fun h => absurd (hd₁_pr q h) hqp, fun h => absurd (hd₂_pr q h) hqp⟩
      · exact hagree_fin q hqy (not_lt.mp hqz)
    · set E := d₂ ∩ insInt ρ A k C X θ D r (ch l)
      set G := d₂ ∩ finBand X θ D r
      have hG_eq : d₁ ∩ finBand X θ D r = G := by
        ext q; simp only [Finset.mem_inter, G]
        refine and_congr_left fun hq => ?_
        have hm := (mem_primesIoc (by linarith) (by linarith)).mp hq
        exact hagree_fin q hm.2.1 hm.2.2
      have hdecomp2 : d₂.filter (fun q : ℕ => yB < (q : ℝ)) =
          d₂.filter (fun q : ℕ => w < (q : ℝ)) ∪ E ∪ G := by
        ext q; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, E, G]
        constructor
        · rintro ⟨hq2, hqy⟩
          have hqp := hd₂_pr q hq2
          by_cases hqw : w < (q : ℝ)
          · exact Or.inl (Or.inl ⟨hq2, hqw⟩)
          · by_cases hqz : z < (q : ℝ)
            · exact Or.inl (Or.inr ⟨hq2, (mem_primesIoc (by linarith) (by linarith)).mpr ⟨hqp, hqz, not_lt.mp hqw⟩⟩)
            · exact Or.inr ⟨hq2, (mem_primesIoc (by linarith) (by linarith)).mpr ⟨hqp, hqy, not_lt.mp hqz⟩⟩
        · rintro ((⟨hq2, hqw⟩ | ⟨hq2, hqI⟩) | ⟨hq2, hqG⟩)
          · exact ⟨hq2, by linarith⟩
          · exact ⟨hq2, (insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l) hqI).2.2.2.1⟩
          · exact ⟨hq2, ((mem_primesIoc (by linarith) (by linarith)).mp hqG).2.1⟩
      have hdecomp1 : d₁.filter (fun q : ℕ => yB < (q : ℝ)) =
          d₁.filter (fun q : ℕ => w < (q : ℝ)) ∪ G := by
        rw [← hG_eq]; ext q; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro ⟨hq1, hqy⟩
          have hqp := hd₁_pr q hq1
          by_cases hqw : w < (q : ℝ)
          · exact Or.inl ⟨hq1, hqw⟩
          · by_cases hqz : z < (q : ℝ)
            · exfalso
              have hqI : q ∈ insInt ρ A k C X θ D r (ch l) :=
                (mem_primesIoc (by linarith) (by linarith)).mpr ⟨hqp, hqz, not_lt.mp hqw⟩
              have : q ∈ d₁ ∩ insInt ρ A k C X θ D r (ch l) := Finset.mem_inter.mpr ⟨hq1, hqI⟩
              rw [hemp_I] at this; exact Finset.notMem_empty q this
            · exact Or.inr ⟨hq1, (mem_primesIoc (by linarith) (by linarith)).mpr ⟨hqp, hqy, not_lt.mp hqz⟩⟩
        · rintro (⟨hq1, hqw⟩ | ⟨hq1, hqG⟩)
          · exact ⟨hq1, by linarith⟩
          · exact ⟨hq1, ((mem_primesIoc (by linarith) (by linarith)).mp hqG).2.1⟩
      have hG_pr : IsDecPrimeWord (primeWord G) :=
        isDecPrimeWord_primeWord fun q hq => hd₂_pr q (Finset.mem_inter.mp hq).1
      have hgtG : ∀ d : Finset ℕ, ∀ p ∈ d.filter (fun q : ℕ => w < (q : ℝ)), ∀ q ∈ G, q < p := by
        intro d p hp q hq
        have h1 := (Finset.mem_filter.mp hp).2
        have h2 := ((mem_primesIoc (by linarith) (by linarith)).mp (Finset.mem_inter.mp hq).2).2.2
        exact_mod_cast (by linarith : (q : ℝ) < (p : ℝ))
      have hpres := helig.2.2.2.2.2.2
      unfold SameAbove
      change continuation ρ ⌊yB⌋₊ (primeWord (d₁.filter (fun q : ℕ => yB < (q : ℝ)))) =
        continuation ρ ⌊yB⌋₊ (primeWord (d₂.filter (fun q : ℕ => yB < (q : ℝ))))
      rw [hdecomp1, hdecomp2, hpres, primeWord_union_of_gt (hgtG d₁), primeWord_union_of_gt (hgtG d₂)]
      exact continuation_append_of_eq hsa_w (Nat.floor_mono (by linarith)) hG_pr fun q hq => by
        have hm := ((mem_primesIoc (by linarith) (by linarith)).mp (Finset.mem_inter.mp (mem_primeWord.mp hq)).2).2
        exact ⟨(Nat.floor_lt (by linarith)).mpr hm.1, Nat.le_floor (by linarith)⟩

lemma eraseCompatible_emitHigh_eq {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    {ch : Fin s → Fin (HParam A k C)} {d₁ d₂ : Finset ℕ}
    (hec : EraseCompatible ρ A k C X θ D s ch d₁ d₂)
    {p : ℕ} (hp : p ∈ d₁) :
    emitHigh ρ d₁ p = emitHigh ρ d₂ p := by
  obtain ⟨hsub, hd₂_pr, hdiff, hblk⟩ := hec
  have hd₁_pr : ∀ q ∈ d₁, Nat.Prime q := fun q hq => hd₂_pr q (hsub hq)
  have hpp := hd₁_pr p hp
  have hsa_all := eraseCompatible_sameAbove hpal hC hD hX hθ hθ1 hy2 hyH ⟨hsub, hd₂_pr, hdiff, hblk⟩
  have hagree_of_not : ∀ q : ℕ, (∀ l : Fin s, q ∉ insInt ρ A k C X θ D l.val (ch l)) →
      (q ∈ d₁ ↔ q ∈ d₂) := fun q hnot =>
    ⟨fun h => hsub h, fun h => by_contra fun hn => by rcases hdiff q h hn with ⟨l, hl⟩; exact hnot l hl⟩
  simp only [emitHigh, hp, hsub hp, ↓reduceIte]
  congr 1
  by_cases hgt0 : yScale X θ D 0 < (p : ℝ)
  · refine congrArg (fun U => emittedDigit ρ (toPPWord (primeWord U)) p 1) ?_; ext q; simp only [Finset.mem_filter]
    refine and_congr_left fun hqp => hagree_of_not q fun l hql => ?_
    have := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l) hql
    have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hqp
    linarith
  by_cases hles : (p : ℝ) ≤ yScale X θ D s
  · refine sameAbove_emit_eq hd₁_pr (hsa_all s le_rfl) hpp hles fun q _ hqs => hagree_of_not q fun l hql => ?_
    have := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l) hql; linarith
  -- Find `l : Fin s` with `yScale (l+1) < p ≤ yScale l`
  have hex : ∃ l : Fin s, yScale X θ D (l.val + 1) < (p : ℝ) ∧ (p : ℝ) ≤ yScale X θ D l.val := by
    have haux : ∀ m : ℕ, m ≤ s → (p : ℝ) ≤ yScale X θ D 0 → yScale X θ D m < (p : ℝ) →
        ∃ r : ℕ, r < m ∧ yScale X θ D (r + 1) < (p : ℝ) ∧ (p : ℝ) ≤ yScale X θ D r := by
      intro m; induction m with
      | zero => intro _ h1 h2; linarith
      | succ t ih =>
        intro hts h0 ht1
        by_cases hpt : (p : ℝ) ≤ yScale X θ D t
        · exact ⟨t, Nat.lt_succ_self t, ht1, hpt⟩
        · rcases ih (by omega) h0 (not_le.mp hpt) with ⟨r, hr, h1, h2⟩
          exact ⟨r, by omega, h1, h2⟩
    rcases haux s le_rfl (not_lt.mp hgt0) (not_le.mp hles) with ⟨r, hr, h1, h2⟩
    exact ⟨⟨r, hr⟩, h1, h2⟩
  rcases hex with ⟨l, hpyB, hpyT⟩
  let w := blockCut ρ A k C X θ D l.val (ch l)
  let z := zPt X θ D l.val
  let yB := yScale X θ D (l.val + 1)
  let yT := yScale X θ D l.val
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := block_chain hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l)
  have hagree_top : ∀ q : ℕ, w < (q : ℝ) → (q : ℝ) ≤ yT → (q ∈ d₁ ↔ q ∈ d₂) := by
    intro q hqw hqy; refine hagree_of_not q fun j hqj => ?_
    have hbj := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH j.isLt (ch j) hqj
    rcases lt_trichotomy j.val l.val with hlt | heq | hgt
    · have := yScale_antitone hX hθ hD (show j.val + 1 ≤ l.val by omega); linarith
    · have hje : j = l := Fin.ext heq; subst hje; linarith
    · have := yScale_antitone hX hθ hD (show l.val + 1 ≤ j.val by omega); linarith
  have hsa_w : SameAbove ρ w d₁ d₂ :=
    sameAbove_step_same (by linarith) h6 hd₁_pr (hsa_all l.val l.isLt.le) hagree_top
  by_cases hpw : w < (p : ℝ)
  · refine sameAbove_emit_eq hd₁_pr (hsa_all l.val l.isLt.le) hpp hpyT fun q hqp hqy => ?_
    have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hqp
    exact hagree_top q (by linarith) hqy
  have hagree_fin : ∀ q : ℕ, yB < (q : ℝ) → (q : ℝ) ≤ z → (q ∈ d₁ ↔ q ∈ d₂) := by
    intro q hqy hqz; refine hagree_of_not q fun j hqj => ?_
    have hbj := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH j.isLt (ch j) hqj
    rcases lt_trichotomy j.val l.val with hlt | heq | hgt
    · have := yScale_antitone hX hθ hD (show j.val + 1 ≤ l.val by omega); linarith
    · have hje : j = l := Fin.ext heq; subst hje; linarith
    · have := yScale_antitone hX hθ hD (show l.val + 1 ≤ j.val by omega); linarith
  rcases hblk l with heq_I | ⟨hemp_I, helig⟩
  · refine sameAbove_emit_eq hd₁_pr hsa_w hpp (not_lt.mp hpw) fun q hqp hqw => ?_
    have hpqr : (p : ℝ) < (q : ℝ) := by exact_mod_cast hqp
    by_cases hqz : z < (q : ℝ)
    · by_cases hqpr : Nat.Prime q
      · have hqI : q ∈ insInt ρ A k C X θ D l.val (ch l) :=
          (mem_primesIoc (by linarith) (by linarith)).mpr ⟨hqpr, hqz, hqw⟩
        have := congrArg (fun S => q ∈ S) heq_I
        simpa [Finset.mem_inter, hqI] using this.symm
      · exact ⟨fun h => absurd (hd₁_pr q h) hqpr, fun h => absurd (hd₂_pr q h) hqpr⟩
    · exact hagree_fin q (by linarith) (not_lt.mp hqz)
  · -- Since `d₁ ∩ I_l = ∅` and `p ∈ d₁` with `p ≤ w`, we must have `p ≤ z`, so `p ∈ G`
    have hpz : (p : ℝ) ≤ z := by
      by_contra hgtz
      have hmem : p ∈ d₁ ∩ insInt ρ A k C X θ D l.val (ch l) :=
        Finset.mem_inter.mpr ⟨hp, (mem_primesIoc (by linarith) (by linarith)).mpr ⟨hpp, not_le.mp hgtz, not_lt.mp hpw⟩⟩
      rw [hemp_I] at hmem; exact Finset.notMem_empty p hmem
    set E := d₂ ∩ insInt ρ A k C X θ D l.val (ch l)
    set G := d₂ ∩ finBand X θ D l.val
    have hpG : p ∈ G := Finset.mem_inter.mpr ⟨hsub hp, (mem_primesIoc (by linarith) (by linarith)).mpr ⟨hpp, hpyB, hpz⟩⟩
    have hG_eq : d₁ ∩ finBand X θ D l.val = G := by
      ext q; simp only [Finset.mem_inter, G]
      refine and_congr_left fun hq => ?_
      have hm := (mem_primesIoc (by linarith) (by linarith)).mp hq
      exact hagree_fin q hm.2.1 hm.2.2
    have hf2 : d₂.filter (fun q => p < q) = d₂.filter (fun q : ℕ => w < (q : ℝ)) ∪ E ∪ G.filter (fun q => p < q) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, E, G]
      constructor
      · rintro ⟨hq2, hqp⟩
        have hqpr := hd₂_pr q hq2
        have hpqr : (p : ℝ) < (q : ℝ) := by exact_mod_cast hqp
        by_cases hqw : w < (q : ℝ)
        · exact Or.inl (Or.inl ⟨hq2, hqw⟩)
        · by_cases hqz : z < (q : ℝ)
          · exact Or.inl (Or.inr ⟨hq2, (mem_primesIoc (by linarith) (by linarith)).mpr ⟨hqpr, hqz, not_lt.mp hqw⟩⟩)
          · exact Or.inr ⟨⟨hq2, (mem_primesIoc (by linarith) (by linarith)).mpr ⟨hqpr, by linarith, not_lt.mp hqz⟩⟩, hqp⟩
      · rintro ((⟨hq2, hqw⟩ | ⟨hq2, hqI⟩) | ⟨⟨hq2, _⟩, hqp⟩)
        · exact ⟨hq2, by exact_mod_cast lt_of_le_of_lt (not_lt.mp hpw) hqw⟩
        · exact ⟨hq2, by exact_mod_cast lt_of_le_of_lt hpz ((mem_primesIoc (by linarith) (by linarith)).mp hqI).2.1⟩
        · exact ⟨hq2, hqp⟩
    have hf1 : d₁.filter (fun q => p < q) = d₁.filter (fun q : ℕ => w < (q : ℝ)) ∪ G.filter (fun q => p < q) := by
      rw [← hG_eq]; ext q; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨hq1, hqp⟩
        have hqpr := hd₁_pr q hq1
        have hpqr : (p : ℝ) < (q : ℝ) := by exact_mod_cast hqp
        by_cases hqw : w < (q : ℝ)
        · exact Or.inl ⟨hq1, hqw⟩
        · by_cases hqz : z < (q : ℝ)
          · exfalso
            have hmem : q ∈ d₁ ∩ insInt ρ A k C X θ D l.val (ch l) :=
              Finset.mem_inter.mpr ⟨hq1, (mem_primesIoc (by linarith) (by linarith)).mpr ⟨hqpr, hqz, not_lt.mp hqw⟩⟩
            rw [hemp_I] at hmem; exact Finset.notMem_empty q hmem
          · exact Or.inr ⟨⟨hq1, (mem_primesIoc (by linarith) (by linarith)).mpr ⟨hqpr, by linarith, not_lt.mp hqz⟩⟩, hqp⟩
      · rintro (⟨hq1, hqw⟩ | ⟨⟨hq1, _⟩, hqp⟩)
        · exact ⟨hq1, by exact_mod_cast lt_of_le_of_lt (not_lt.mp hpw) hqw⟩
        · exact ⟨hq1, hqp⟩
    have hgtGp : ∀ d : Finset ℕ, ∀ r ∈ d.filter (fun q : ℕ => w < (q : ℝ)), ∀ q ∈ G.filter (fun q => p < q), q < r := by
      intro d r hr q hq
      have hqG := ((mem_primesIoc (by linarith) (by linarith)).mp (Finset.mem_inter.mp (Finset.mem_filter.mp hq).1).2).2.2
      exact_mod_cast (by linarith [(Finset.mem_filter.mp hr).2] : (q : ℝ) < (r : ℝ))
    rw [hf1, hf2, helig.2.2.2.2.2.1 p hpG, primeWord_union_of_gt (hgtGp d₁), primeWord_union_of_gt (hgtGp d₂)]
    exact emittedDigit_eq_of_continuation_eq hsa_w
      (isDecPrimeWord_primeWord fun q hq => hd₂_pr q (Finset.mem_inter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => Nat.le_floor (by
        have hm := ((mem_primesIoc (by linarith) (by linarith)).mp
          (Finset.mem_inter.mp (Finset.mem_filter.mp (mem_primeWord.mp hq)).1).2).2.2
        linarith))
      hpp (Nat.le_floor (not_lt.mp hpw))
      (fun q hq => (Finset.mem_filter.mp (mem_primeWord.mp hq)).2)

lemma eraseCompatible_sameAbove_cut {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    {ch : Fin s → Fin (HParam A k C)} {d₁ d₂ : Finset ℕ}
    (hec : EraseCompatible ρ A k C X θ D s ch d₁ d₂) (l : Fin s) :
    SameAbove ρ (blockCut ρ A k C X θ D l.val (ch l)) d₁ d₂ := by
  have ⟨hsub, hd₂_pr, hdiff, _⟩ := hec
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := block_chain hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l)
  refine sameAbove_step_same (by linarith) h6 (fun p hp => hd₂_pr p (hsub hp))
    (eraseCompatible_sameAbove hpal hC hD hX hθ hθ1 hy2 hyH hec l.val l.isLt.le) fun q hqw hqy => ?_
  refine ⟨fun h => hsub h, fun h => by_contra fun hn => ?_⟩
  rcases hdiff q h hn with ⟨j, hqj⟩
  have hbj := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH j.isLt (ch j) hqj
  rcases lt_trichotomy j.val l.val with hlt | heq | hgt
  · have := yScale_antitone hX hθ hD (show j.val + 1 ≤ l.val by omega); linarith
  · have hje : j = l := Fin.ext heq; subst hje; linarith
  · have := yScale_antitone hX hθ hD (show l.val + 1 ≤ j.val by omega); linarith

/-! ### 3. Sequential insertion operator and exact conditional factorization `(7)` -/

/-- Whether proposal `η` is insertable into state `cur` at block `r` under choice `a`. -/
def canInsert (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X : ℕ) (θ : ℝ) (D r : ℕ)
    (a : Fin (HParam A k C)) (cur : Finset ℕ) (η : ℕ → Option ℕ) : Prop :=
  let Ir := insInt ρ A k C X θ D r a
  let E := suppPat Ir η
  cur ∩ Ir = ∅ ∧
  IsEligible ρ A k C (yScale X θ D (r + 1))
    (cur.filter (fun p : ℕ => blockCut ρ A k C X θ D r a < (p : ℝ))) E (cur ∩ finBand X θ D r) ∧
  ∀ p ∈ E, η p = emitHigh ρ (cur ∪ E) p

/-- Sequential insertion state after processing blocks `0, ..., m - 1` (capped at `s`). -/
noncomputable def insStateAux (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X : ℕ) (θ : ℝ) (D s : ℕ)
    (ch : Fin s → Fin (HParam A k C)) (props : Fin s → (ℕ → Option ℕ)) (d : Finset ℕ) : ℕ → Finset ℕ
  | 0 => d
  | r + 1 =>
    let cur := insStateAux ρ A k C X θ D s ch props d r
    if hr : r < s then
      if canInsert ρ A k C X θ D r (ch ⟨r, hr⟩) cur (props ⟨r, hr⟩) then
        cur ∪ suppPat (insInt ρ A k C X θ D r (ch ⟨r, hr⟩)) (props ⟨r, hr⟩)
      else cur
    else cur

/-- Final combined high support after all `s` insertion steps. -/
noncomputable def insState (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X : ℕ) (θ : ℝ) (D s : ℕ)
    (ch : Fin s → Fin (HParam A k C)) (props : Fin s → (ℕ → Option ℕ)) (d : Finset ℕ) : Finset ℕ :=
  insStateAux ρ A k C X θ D s ch props d s

/-- Indicator bit: `true` iff step `l` inserted a proposal. -/
noncomputable def insBit (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X : ℕ) (θ : ℝ) (D s : ℕ)
    (ch : Fin s → Fin (HParam A k C)) (props : Fin s → (ℕ → Option ℕ)) (d : Finset ℕ) (l : Fin s) : Bool :=
  decide (canInsert ρ A k C X θ D l.val (ch l) (insStateAux ρ A k C X θ D s ch props d l.val) (props l))

/-- Combined support `DFin` has an eligible block `l`. -/
noncomputable def eligAt (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X : ℕ) (θ : ℝ) (D s : ℕ)
    (ch : Fin s → Fin (HParam A k C)) (DFin : Finset ℕ) (l : Fin s) : Bool :=
  decide (IsEligible ρ A k C (yScale X θ D (l.val + 1))
    (DFin.filter (fun p : ℕ => blockCut ρ A k C X θ D l.val (ch l) < (p : ℝ)))
    (DFin ∩ insInt ρ A k C X θ D l.val (ch l))
    (DFin ∩ finBand X θ D l.val))

/-- Union of `I r` for `r < m` with `b r = true`. -/
def erasedBefore {s : ℕ} (I : Fin s → Finset ℕ) (m : ℕ) (b : Fin s → Bool) : Finset ℕ :=
  (Finset.univ.filter (fun r : Fin s => r.val < m ∧ b r = true)).biUnion I

/-- Union of `I r` for `m ≤ r` with `b r = true`. -/
def erasedFrom {s : ℕ} (I : Fin s → Finset ℕ) (m : ℕ) (b : Fin s → Bool) : Finset ℕ :=
  (Finset.univ.filter (fun r : Fin s => m ≤ r.val ∧ b r = true)).biUnion I

/-- Reconstructed original support from `(DFin, b)`. -/
def dOrig {s : ℕ} (I : Fin s → Finset ℕ) (DFin : Finset ℕ) (b : Fin s → Bool) : Finset ℕ :=
  DFin \ erasedFrom I 0 b

/-- Whether `η` would be inserted into an empty `I l` given final support `DFin`. -/
def isInsertableAt (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X : ℕ) (θ : ℝ) (D s : ℕ)
    (ch : Fin s → Fin (HParam A k C)) (DFin : Finset ℕ) (l : Fin s) (η : ℕ → Option ℕ) : Prop :=
  let E := suppPat (insInt ρ A k C X θ D l.val (ch l)) η
  let hA := DFin.filter (fun p : ℕ => blockCut ρ A k C X θ D l.val (ch l) < (p : ℝ))
  IsEligible ρ A k C (yScale X θ D (l.val + 1)) hA E (DFin ∩ finBand X θ D l.val) ∧
  ∀ p ∈ E, η p = emitHigh ρ (hA ∪ E) p

/-- Coordinatewise acceptance predicate for `props l` to realize `(DFin, b)`. -/
def propAccepts (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X : ℕ) (θ : ℝ) (D s : ℕ)
    (ch : Fin s → Fin (HParam A k C)) (DFin : Finset ℕ) (b : Fin s → Bool) (l : Fin s)
    (η : ℕ → Option ℕ) : Prop :=
  let Il := insInt ρ A k C X θ D l.val (ch l)
  if eligAt ρ A k C X θ D s ch DFin l = true then
    if b l = true then η = restrictPat Il (emitHigh ρ DFin) else True
  else
    DFin ∩ Il = ∅ → ¬ isInsertableAt ρ A k C X θ D s ch DFin l η

/-- Non-insertion probability at block `l` when `eligAt DFin l = false`. -/
noncomputable def nonInsProb (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X : ℕ) (θ : ℝ) (D s : ℕ)
    (ch : Fin s → Fin (HParam A k C)) (DFin : Finset ℕ) (l : Fin s) : ℝ :=
  let Il := insInt ρ A k C X θ D l.val (ch l)
  if DFin ∩ Il = ∅ then
    ∑ η ∈ patSet ρ Il, propWeight ρ Il (deltaL l.val) η *
      (if isInsertableAt ρ A k C X θ D s ch DFin l η then 0 else 1)
  else 1

/-- Conditional inserted-to-original ratio `(7)` at block `l`. -/
noncomputable def insRatio (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X : ℕ) (θ : ℝ) (D s : ℕ)
    (ch : Fin s → Fin (HParam A k C)) (DFin : Finset ℕ) (l : Fin s) : ℝ :=
  let Il := insInt ρ A k C X θ D l.val (ch l)
  bernWeight Il ∅ * deltaL l.val * ∏ p ∈ DFin ∩ Il, (paletteCard ρ p 1 : ℝ)⁻¹

/-- Common base weight of `DFin` independent of `b`. -/
noncomputable def insBaseWeight (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X : ℕ) (θ : ℝ) (D s : ℕ)
    (ch : Fin s → Fin (HParam A k C)) (S_hi DFin : Finset ℕ) : ℝ :=
  bernWeight S_hi DFin *
    ∏ l : Fin s, if eligAt ρ A k C X θ D s ch DFin l = true then 1 else nonInsProb ρ A k C X θ D s ch DFin l

/-- Marginal weight `Z(DFin) = insBaseWeight * ∏_{elig} (1 + insRatio)`. -/
noncomputable def insZWeight (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C X : ℕ) (θ : ℝ) (D s : ℕ)
    (ch : Fin s → Fin (HParam A k C)) (S_hi DFin : Finset ℕ) : ℝ :=
  insBaseWeight ρ A k C X θ D s ch S_hi DFin *
    ∏ l : Fin s, if eligAt ρ A k C X θ D s ch DFin l = true then
      1 + insRatio ρ A k C X θ D s ch DFin l else 1

lemma emitHigh_filter_gt_eq {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {S T : Finset ℕ} {w : ℝ}
    {p : ℕ} (_hpw : (p : ℝ) ≤ w) (hST : ∀ q : ℕ, (q : ℝ) ≤ w → (q ∈ S ↔ q ∈ T))
    (hgt : S.filter (fun q : ℕ => w < (q : ℝ)) = T.filter (fun q : ℕ => w < (q : ℝ))) :
    emitHigh ρ S p = emitHigh ρ T p := by
  have heq : S = T := by
    ext q; by_cases hqw : (q : ℝ) ≤ w
    · exact hST q hqw
    · have := congrArg (fun U => q ∈ U) hgt; simpa [Finset.mem_filter, not_le.mp hqw] using this
  rw [heq]

lemma emitHigh_eq_of_agree_ge {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {S T : Finset ℕ} {p : ℕ}
    (hge : ∀ q : ℕ, p ≤ q → (q ∈ S ↔ q ∈ T)) :
    emitHigh ρ S p = emitHigh ρ T p := by
  unfold emitHigh
  have h1 := hge p le_rfl
  by_cases hp : p ∈ S
  · simp only [hp, h1.mp hp, ↓reduceIte]; refine congrArg (fun U => some (emittedDigit ρ (toPPWord (primeWord U)) p 1)) ?_
    ext q; simp only [Finset.mem_filter]; exact and_congr_left fun h => hge q h.le
  · simp [hp, show p ∉ T from fun h => hp (h1.mpr h)]

lemma insStateAux_invariants {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ w₀ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (hw0 : 0 ≤ w₀) (hwy : w₀ ≤ yScale X θ D s)
    {ch : Fin s → Fin (HParam A k C)} {props : Fin s → (ℕ → Option ℕ)} {d : Finset ℕ}
    (hd : d ⊆ primesIoc w₀ (X : ℝ)) :
    let I : Fin s → Finset ℕ := fun l => insInt ρ A k C X θ D l.val (ch l)
    let b := insBit ρ A k C X θ D s ch props d
    ∀ m : ℕ, m ≤ s →
      let cur := insStateAux ρ A k C X θ D s ch props d m
      d ⊆ cur ∧ cur ⊆ primesIoc w₀ (X : ℝ) ∧
      (∀ p ∈ cur, p ∉ d → ∃ r : Fin s, r.val < m ∧ b r = true ∧ p ∈ I r) ∧
      (∀ r : Fin s, r.val < m →
        if b r = true then
          d ∩ I r = ∅ ∧ cur ∩ I r = suppPat (I r) (props r) ∧
          IsEligible ρ A k C (yScale X θ D (r.val + 1))
            (cur.filter (fun p : ℕ => blockCut ρ A k C X θ D r.val (ch r) < (p : ℝ)))
            (cur ∩ I r) (cur ∩ finBand X θ D r.val)
        else cur ∩ I r = d ∩ I r) ∧
      (∀ r : Fin s, m ≤ r.val → cur ∩ I r = d ∩ I r) ∧
      (∀ r : Fin s, cur ∩ finBand X θ D r.val = d ∩ finBand X θ D r.val) ∧
      (∀ p ∈ d, p ∈ cur) := by
  intro I b
  have hI_disj := insInt_pairwise_disjoint hpal hC hD hX hθ hθ1 hy2 hyH ch
  have hI_sub : ∀ r : Fin s, I r ⊆ primesIoc w₀ (X : ℝ) := fun r p hp => by
    have hb := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH r.isLt (ch r) hp
    exact (mem_primesIoc hw0 (by linarith)).mpr ⟨hb.1, by linarith, hb.2.2.2.2.2.2.2⟩
  have hI_fb : ∀ i j : Fin s, Disjoint (I i) (finBand X θ D j.val) := fun i j =>
    insInt_disjoint_finBand hpal hC hD hX hθ hθ1 hy2 hyH i.isLt j.isLt (ch i)
  have hI_le_cut : ∀ i j : Fin s, i.val < j.val → ∀ p ∈ I j,
      (p : ℝ) ≤ blockCut ρ A k C X θ D i.val (ch i) := fun i j hij p hp => by
    have hbj := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH j.isLt (ch j) hp
    obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := block_chain hpal hC hD hX hθ hθ1 hy2 hyH i.isLt (ch i)
    have := yScale_antitone hX hθ hD (show i.val + 1 ≤ j.val by omega); linarith
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Finset.Subset.rfl, hd, fun _ h1 h2 => absurd h1 h2, fun _ hr => by omega,
      fun _ _ => rfl, fun _ => rfl, fun _ h => h⟩
  | succ t ih =>
    intro hts
    obtain ⟨hd_sub, hcur_sub, hdiff, hlt, hge, hfb, _⟩ := ih (by omega)
    let cur := insStateAux ρ A k C X θ D s ch props d t
    let lt : Fin s := ⟨t, by omega⟩
    have hstep_def : insStateAux ρ A k C X θ D s ch props d (t + 1) =
        if canInsert ρ A k C X θ D t (ch lt) cur (props lt) then cur ∪ suppPat (I lt) (props lt) else cur := by
      dsimp only [insStateAux]; simp only [show t < s by omega, ↓reduceDIte]; rfl
    have hbt_def : b lt = decide (canInsert ρ A k C X θ D t (ch lt) cur (props lt)) := rfl
    rw [show insStateAux ρ A k C X θ D s ch props d (t + 1) = _ from hstep_def]
    by_cases hcan : canInsert ρ A k C X θ D t (ch lt) cur (props lt)
    · simp only [hcan, ↓reduceIte]
      have hbt : b lt = true := by rw [hbt_def]; simp [hcan]
      set E := suppPat (I lt) (props lt)
      have hE_sub : E ⊆ I lt := Finset.filter_subset _ _
      refine ⟨hd_sub.trans Finset.subset_union_left,
        Finset.union_subset hcur_sub (hE_sub.trans (hI_sub lt)), ?_, ?_, ?_, ?_,
        fun p hp => Finset.mem_union_left _ (hd_sub hp)⟩
      · intro p hp hpd
        rcases Finset.mem_union.mp hp with hpc | hpE
        · rcases hdiff p hpc hpd with ⟨r, hrt, hbr, hpr⟩
          exact ⟨r, by omega, hbr, hpr⟩
        · exact ⟨lt, by dsimp [lt]; omega, hbt, hE_sub hpE⟩
      · intro r hr
        by_cases hrt : r.val = t
        · have hre : r = lt := Fin.ext hrt; subst hre
          simp only [hbt, ↓reduceIte]
          have hdI : d ∩ I lt = ∅ := by rw [← hge lt le_rfl]; exact hcan.1
          have hcurEI : (cur ∪ E) ∩ I lt = E := by
            rw [Finset.union_inter_distrib_right, hcan.1, Finset.empty_union, Finset.inter_eq_left.mpr hE_sub]
          have hfilt_eq : (cur ∪ E).filter (fun p : ℕ => blockCut ρ A k C X θ D lt.val (ch lt) < (p : ℝ)) =
              cur.filter (fun p : ℕ => blockCut ρ A k C X θ D lt.val (ch lt) < (p : ℝ)) := by
            ext p; simp only [Finset.mem_filter, Finset.mem_union]
            refine and_congr_left fun hpw => or_iff_left_iff_imp.mpr fun hpE => ?_
            have := (insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH lt.isLt (ch lt) (hE_sub hpE)).2.2.1
            linarith
          have hfb_eq : (cur ∪ E) ∩ finBand X θ D lt.val = cur ∩ finBand X θ D lt.val := by
            rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp ((hI_fb lt lt).mono_left hE_sub), Finset.union_empty]
          exact ⟨hdI, hcurEI, by rw [hfilt_eq, hcurEI, hfb_eq]; exact hcan.2.1⟩
        · have hne : r ≠ lt := fun h => hrt (congrArg Fin.val h)
          have hdisj := hI_disj hne.symm
          have hIr : (cur ∪ E) ∩ I r = cur ∩ I r := by
            rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hE_sub), Finset.union_empty]
          have hfb_eq : (cur ∪ E) ∩ finBand X θ D r.val = cur ∩ finBand X θ D r.val := by
            rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp ((hI_fb lt r).mono_left hE_sub), Finset.union_empty]
          have hfilt_eq : (cur ∪ E).filter (fun p : ℕ => blockCut ρ A k C X θ D r.val (ch r) < (p : ℝ)) =
              cur.filter (fun p : ℕ => blockCut ρ A k C X θ D r.val (ch r) < (p : ℝ)) := by
            ext p; simp only [Finset.mem_filter, Finset.mem_union]
            refine and_congr_left fun hpw => or_iff_left_iff_imp.mpr fun hpE => ?_
            have := hI_le_cut r lt (by dsimp [lt]; omega) p (hE_sub hpE); linarith
          rw [hIr, hfb_eq, hfilt_eq]; exact hlt r (by omega)
      · intro r hr
        have hne : lt ≠ r := fun h => by have := congrArg Fin.val h; dsimp [lt] at this; omega
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp ((hI_disj hne).mono_left hE_sub), Finset.union_empty]
        exact hge r (by omega)
      · intro r
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp ((hI_fb lt r).mono_left hE_sub), Finset.union_empty]
        exact hfb r
    · simp only [hcan, ↓reduceIte]
      have hbf : b lt = false := by rw [hbt_def]; simp [hcan]
      refine ⟨hd_sub, hcur_sub, fun p hp hpd => ?_, fun r hr => ?_, fun r hr => hge r (by omega), hfb, hd_sub⟩
      · rcases hdiff p hp hpd with ⟨r, hrt, hbr, hpr⟩; exact ⟨r, by omega, hbr, hpr⟩
      · by_cases hrt : r.val = t
        · have hre : r = lt := Fin.ext hrt; subst hre; simp only [hbf, Bool.false_eq_true, ↓reduceIte]; exact hge lt le_rfl
        · exact hlt r (by omega)

lemma insState_eraseCompatible {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ w₀ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (hw0 : 0 ≤ w₀) (hwy : w₀ ≤ yScale X θ D s)
    {ch : Fin s → Fin (HParam A k C)} {props : Fin s → (ℕ → Option ℕ)} {d : Finset ℕ}
    (hd : d ⊆ primesIoc w₀ (X : ℝ)) :
    let I : Fin s → Finset ℕ := fun l => insInt ρ A k C X θ D l.val (ch l)
    let DFin := insState ρ A k C X θ D s ch props d
    let b := insBit ρ A k C X θ D s ch props d
    DFin ⊆ primesIoc w₀ (X : ℝ) ∧
    d = dOrig I DFin b ∧
    (∀ l : Fin s, eligAt ρ A k C X θ D s ch DFin l = false → b l = false) ∧
    EraseCompatible ρ A k C X θ D s ch d DFin := by
  intro I DFin b
  obtain ⟨hd_sub, hDF_sub, hdiff, hlt, _, _, _⟩ :=
    insStateAux_invariants hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy hd s le_rfl
  refine ⟨hDF_sub, ?_, ?_, hd_sub, fun p hp => prime_of_mem_primesIoc (hDF_sub hp),
    fun p hp hpd => by rcases hdiff p hp hpd with ⟨r, _, _, hpr⟩; exact ⟨r, hpr⟩, ?_⟩
  · ext p; simp only [dOrig, erasedFrom, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Nat.zero_le]
    constructor
    · intro hpd; refine ⟨hd_sub hpd, fun ⟨r, hbr, hpr⟩ => ?_⟩
      have hlr := hlt r r.isLt; dsimp only [b] at hbr; rw [ite_eq_left hbr] at hlr
      have : p ∈ d ∩ I r := Finset.mem_inter.mpr ⟨hpd, hpr⟩
      rw [hlr.1] at this; exact Finset.notMem_empty p this
    · rintro ⟨hpD, hnot⟩
      by_contra hpd
      rcases hdiff p hpD hpd with ⟨r, _, hbr, hpr⟩
      exact hnot ⟨r, hbr, hpr⟩
  · intro l helig
    by_contra hne
    have hbl : b l = true := Bool.eq_true_of_not_eq_false hne
    have hlr := hlt l l.isLt; dsimp only [b] at hbl; rw [ite_eq_left hbl] at hlr
    have : eligAt ρ A k C X θ D s ch DFin l = true := decide_eq_true hlr.2.2
    rw [this] at helig; exact Bool.noConfusion helig
  · intro l
    cases hbl : b l
    · left; have hlr := hlt l l.isLt; dsimp only [b] at hbl; rw [ite_eq_right (by simp [hbl])] at hlr; exact hlr
    · right; have hlr := hlt l l.isLt; dsimp only [b] at hbl; rw [ite_eq_left hbl] at hlr; exact ⟨hlr.1, hlr.2.2⟩

/-- Erasing `erasedBefore I m b` from `DFin` preserves `EraseCompatible` and `emitHigh`. -/
lemma eraseBefore_eraseCompatible {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ w₀ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (_hw0 : 0 ≤ w₀) (_hwy : w₀ ≤ yScale X θ D s)
    {ch : Fin s → Fin (HParam A k C)} {DFin : Finset ℕ}
    (hDF : DFin ⊆ primesIoc w₀ (X : ℝ)) {b : Fin s → Bool}
    (hb : ∀ l : Fin s, eligAt ρ A k C X θ D s ch DFin l = false → b l = false) (m : ℕ) :
    let I : Fin s → Finset ℕ := fun l => insInt ρ A k C X θ D l.val (ch l)
    let T := erasedBefore I m b
    EraseCompatible ρ A k C X θ D s ch (DFin \ T) DFin ∧
    erasePat T (emitHigh ρ DFin) = emitHigh ρ (DFin \ T) := by
  intro I T
  have hI_disj := insInt_pairwise_disjoint hpal hC hD hX hθ hθ1 hy2 hyH ch
  have hec : EraseCompatible ρ A k C X θ D s ch (DFin \ T) DFin := by
    refine ⟨Finset.sdiff_subset, fun p hp => prime_of_mem_primesIoc (hDF hp), ?_, ?_⟩
    · intro p hpD hpn
      have hpT : p ∈ T := by by_contra h; exact hpn (Finset.mem_sdiff.mpr ⟨hpD, h⟩)
      rcases Finset.mem_biUnion.mp hpT with ⟨l, _, hpl⟩; exact ⟨l, hpl⟩
    · intro l
      by_cases hlm : l.val < m ∧ b l = true
      · right
        have hel : eligAt ρ A k C X θ D s ch DFin l = true := by
          by_contra h; rw [hb l (Bool.eq_false_iff.mpr h)] at hlm; exact Bool.noConfusion hlm.2.symm
        refine ⟨?_, by simpa [eligAt] using hel⟩
        ext p; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
        intro ⟨_, hpn⟩ hpl
        exact hpn (Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlm⟩, hpl⟩)
      · left; ext p; simp only [Finset.mem_inter, Finset.mem_sdiff]
        refine and_congr_left fun hpl => (and_iff_left_iff_imp.mpr fun _ hpT => ?_).symm
        rcases Finset.mem_biUnion.mp hpT with ⟨r, hr, hpr⟩
        have hrm := (Finset.mem_filter.mp hr).2
        have hne : r ≠ l := fun h => by subst h; exact hlm hrm
        exact Finset.disjoint_left.mp (hI_disj hne) hpr hpl
  refine ⟨hec, ?_⟩
  funext p; dsimp [erasePat]
  by_cases hpT : p ∈ T
  · simp [hpT, emitHigh]
  · simp only [hpT, ↓reduceIte]
    by_cases hpD : p ∈ DFin
    · exact (eraseCompatible_emitHigh_eq hpal hC hD hX hθ hθ1 hy2 hyH hec (Finset.mem_sdiff.mpr ⟨hpD, hpT⟩)).symm
    · simp [emitHigh, hpD]

/-- Forward characterization of `insState (dOrig I DFin b) props = DFin ∧ insBit ... = b`. -/
lemma insState_eq_iff {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ w₀ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (hw0 : 0 ≤ w₀) (hwy : w₀ ≤ yScale X θ D s)
    {ch : Fin s → Fin (HParam A k C)} {DFin : Finset ℕ}
    (hDF : DFin ⊆ primesIoc w₀ (X : ℝ)) {b : Fin s → Bool}
    (hb : ∀ l : Fin s, eligAt ρ A k C X θ D s ch DFin l = false → b l = false)
    {props : Fin s → (ℕ → Option ℕ)}
    (hprops : props ∈ propSpace ρ (fun l : Fin s => insInt ρ A k C X θ D l.val (ch l))) :
    let I : Fin s → Finset ℕ := fun l => insInt ρ A k C X θ D l.val (ch l)
    let d := dOrig I DFin b
    (insState ρ A k C X θ D s ch props d = DFin ∧ insBit ρ A k C X θ D s ch props d = b) ↔
      ∀ l : Fin s, propAccepts ρ A k C X θ D s ch DFin b l (props l) := by
  intro I d
  have hI_disj := insInt_pairwise_disjoint hpal hC hD hX hθ hθ1 hy2 hyH ch
  have hI_fb : ∀ i j : Fin s, Disjoint (I i) (finBand X θ D j.val) := fun i j =>
    insInt_disjoint_finBand hpal hC hD hX hθ hθ1 hy2 hyH i.isLt j.isLt (ch i)
  have hI_sub : ∀ l : Fin s, I l ⊆ primesIoc w₀ (X : ℝ) := fun l p hp => by
    have hbm := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l) hp
    exact (mem_primesIoc hw0 (by linarith)).mpr ⟨hbm.1, by linarith, hbm.2.2.2.2.2.2.2⟩
  have hI_le_cut : ∀ i j : Fin s, i.val ≤ j.val → ∀ p ∈ I j,
      (p : ℝ) ≤ blockCut ρ A k C X θ D i.val (ch i) := fun i j hij p hp => by
    have hbj := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH j.isLt (ch j) hp
    rcases eq_or_lt_of_le hij with heq | hlt
    · have hje : j = i := Fin.ext heq.symm; subst hje; exact hbj.2.2.1
    · obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := block_chain hpal hC hD hX hθ hθ1 hy2 hyH i.isLt (ch i)
      have := yScale_antitone hX hθ hD (show i.val + 1 ≤ j.val by omega); linarith
  have hstep_agree : ∀ (l : Fin s),
      let cur := DFin \ erasedFrom I l.val b
      cur.filter (fun p : ℕ => blockCut ρ A k C X θ D l.val (ch l) < (p : ℝ)) =
        DFin.filter (fun p : ℕ => blockCut ρ A k C X θ D l.val (ch l) < (p : ℝ)) ∧
      cur ∩ finBand X θ D l.val = DFin ∩ finBand X θ D l.val ∧
      cur ∩ I l = (if b l = true then ∅ else DFin ∩ I l) ∧
      ∀ E : Finset ℕ, E ⊆ I l → cur ∩ I l = ∅ → ∀ p ∈ E,
        emitHigh ρ (cur ∪ E) p =
          emitHigh ρ (DFin.filter (fun q : ℕ => blockCut ρ A k C X θ D l.val (ch l) < (q : ℝ)) ∪ E) p := by
    intro l cur
    have h1 : cur.filter (fun p : ℕ => blockCut ρ A k C X θ D l.val (ch l) < (p : ℝ)) =
        DFin.filter (fun p : ℕ => blockCut ρ A k C X θ D l.val (ch l) < (p : ℝ)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, cur, erasedFrom, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      refine and_congr_left fun hpw => and_iff_left_iff_imp.mpr fun _ ⟨r, hrm, hpr⟩ => ?_
      have := hI_le_cut l r hrm.1 p hpr; linarith
    have h2 : cur ∩ finBand X θ D l.val = DFin ∩ finBand X θ D l.val := by
      ext p; simp only [Finset.mem_inter, Finset.mem_sdiff, cur, erasedFrom, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_left fun hpf => and_iff_left_iff_imp.mpr fun _ ⟨r, _, hpr⟩ =>
        Finset.disjoint_left.mp (hI_fb r l) hpr hpf
    have h3 : cur ∩ I l = if b l = true then ∅ else DFin ∩ I l := by
      cases hbl : b l
      · simp only [Bool.false_eq_true, ↓reduceIte]
        ext p; simp only [Finset.mem_inter, Finset.mem_sdiff, cur, erasedFrom, Finset.mem_biUnion,
          Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_left fun hpl => and_iff_left_iff_imp.mpr fun _ ⟨r, hrm, hpr⟩ => ?_
        have hne : r ≠ l := fun h => by subst h; rw [hbl] at hrm; exact Bool.noConfusion hrm.2
        exact Finset.disjoint_left.mp (hI_disj hne) hpr hpl
      · simp only [↓reduceIte]
        ext p; simp only [Finset.mem_inter, Finset.mem_sdiff, cur, erasedFrom, Finset.mem_biUnion,
          Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro ⟨_, hpn⟩ hpl; exact hpn ⟨l, ⟨le_rfl, hbl⟩, hpl⟩
    refine ⟨h1, h2, h3, fun E hE hcurE p hpE => ?_⟩
    have hbc := block_chain hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l)
    have hbp := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l) (hE hpE)
    refine emitHigh_eq_of_agree_ge fun q hqp => ?_
    rw [← h1]; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (hqc | hqE)
      · by_cases hqw : blockCut ρ A k C X θ D l.val (ch l) < (q : ℝ)
        · exact Or.inl ⟨hqc, hqw⟩
        · exfalso
          have hqI : q ∈ I l := (mem_primesIoc (by linarith) (by linarith)).mpr
            ⟨prime_of_mem_primesIoc (hDF (Finset.mem_sdiff.mp hqc).1),
              lt_of_lt_of_le hbp.2.1 (by exact_mod_cast hqp), not_lt.mp hqw⟩
          have : q ∈ cur ∩ I l := Finset.mem_inter.mpr ⟨hqc, hqI⟩
          rw [hcurE] at this; exact Finset.notMem_empty q this
      · exact Or.inr hqE
    · rintro (⟨hqc, _⟩ | hqE); exact Or.inl hqc; exact Or.inr hqE
  have herase_succ : ∀ (m : ℕ) (hm : m < s),
      let l : Fin s := ⟨m, hm⟩
      DFin \ erasedFrom I (m + 1) b =
        if b l = true then (DFin \ erasedFrom I m b) ∪ (DFin ∩ I l) else DFin \ erasedFrom I m b := by
    intro m hm l; ext p
    cases hbl : b l
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_sdiff, erasedFrom, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun _ => not_congr ⟨fun ⟨r, hr, hp⟩ => ⟨r, ⟨by omega, hr.2⟩, hp⟩,
        fun ⟨r, hr, hp⟩ => ⟨r, ⟨by
          by_contra hlt; have : r = l := Fin.ext (by dsimp [l]; omega); subst this
          rw [hbl] at hr; exact Bool.noConfusion hr.2, hr.2⟩, hp⟩⟩
    · simp only [↓reduceIte, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, erasedFrom,
        Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpD, hnot⟩
        by_cases hpl : p ∈ I l
        · exact Or.inr ⟨hpD, hpl⟩
        · exact Or.inl ⟨hpD, fun ⟨r, hr, hpr⟩ => by
            by_cases hrm : m + 1 ≤ r.val
            · exact hnot ⟨r, ⟨hrm, hr.2⟩, hpr⟩
            · have : r = l := Fin.ext (by dsimp [l]; omega); subst this; exact hpl hpr⟩
      · rintro (⟨hpD, hnot⟩ | ⟨hpD, hpl⟩)
        · exact ⟨hpD, fun ⟨r, hr, hpr⟩ => hnot ⟨r, ⟨by omega, hr.2⟩, hpr⟩⟩
        · exact ⟨hpD, fun ⟨r, hr, hpr⟩ =>
            Finset.disjoint_left.mp (hI_disj (show r ≠ l from fun h => by subst h; dsimp [l] at hr; omega)) hpr hpl⟩
  have hrestrict_spec : ∀ l : Fin s,
      restrictPat (I l) (emitHigh ρ DFin) ∈ patSet ρ (I l) ∧
      suppPat (I l) (restrictPat (I l) (emitHigh ρ DFin)) = DFin ∩ I l ∧
      ∀ p ∈ DFin ∩ I l, restrictPat (I l) (emitHigh ρ DFin) p = emitHigh ρ DFin p := by
    intro l
    have hem := emitHigh_mem_patSet ρ (fun p hp => prime_of_mem_primesIoc hp) hDF
    refine ⟨restrictPat_mem_patSet (hI_sub l) hem, ?_, fun p hp => by simp [restrictPat, (Finset.mem_inter.mp hp).2]⟩
    ext p; simp only [suppPat]; rw [Finset.mem_filter, Finset.mem_inter]; simp only [restrictPat, emitHigh]
    constructor
    · rintro ⟨hpl, hs⟩; simp only [hpl, ↓reduceIte] at hs; split_ifs at hs with hpD; exact ⟨hpD, hpl⟩; simp at hs
    · rintro ⟨hpD, hpl⟩; simp [hpl, hpD]
  have hDFin_emit : ∀ l : Fin s, ∀ p ∈ DFin ∩ I l,
      emitHigh ρ (DFin.filter (fun q : ℕ => blockCut ρ A k C X θ D l.val (ch l) < (q : ℝ)) ∪ (DFin ∩ I l)) p =
        emitHigh ρ DFin p := by
    intro l p hp
    have hbc := block_chain hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l)
    have hbp := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l) (Finset.mem_inter.mp hp).2
    refine emitHigh_eq_of_agree_ge fun q hqp => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    · intro hqD
      by_cases hqw : blockCut ρ A k C X θ D l.val (ch l) < (q : ℝ)
      · exact Or.inl ⟨hqD, hqw⟩
      · exact Or.inr ⟨hqD, (mem_primesIoc (by linarith) (by linarith)).mpr
          ⟨prime_of_mem_primesIoc (hDF hqD), lt_of_lt_of_le hbp.2.1 (by exact_mod_cast hqp),
            not_lt.mp hqw⟩⟩
  constructor
  · rintro ⟨hstate, hbit⟩ l
    have hpmem : props l ∈ patSet ρ (I l) := Fintype.mem_piFinset.mp hprops l
    have hcur_eq : insStateAux ρ A k C X θ D s ch props d l.val = DFin \ erasedFrom I l.val b := by
      have haux : ∀ m : ℕ, m ≤ s → insStateAux ρ A k C X θ D s ch props d m = DFin \ erasedFrom I m b := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ t ih =>
          intro hts
          have hcur := ih (by omega)
          let lt : Fin s := ⟨t, by omega⟩
          rw [herase_succ t (by omega)]
          dsimp only [insStateAux]; simp only [show t < s by omega, ↓reduceDIte]
          have hblt : decide (canInsert ρ A k C X θ D t (ch lt)
              (insStateAux ρ A k C X θ D s ch props d t) (props lt)) = b lt := congrFun hbit lt
          obtain ⟨_, _, _, hinv_lt, _, _, _⟩ :=
            insStateAux_invariants hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy (ch := ch) (props := props) (d := d) (Finset.sdiff_subset.trans hDF) s le_rfl
          by_cases hcan : canInsert ρ A k C X θ D t (ch lt) (insStateAux ρ A k C X θ D s ch props d t) (props lt)
          · have hbt : b lt = true := by rw [← hblt]; exact decide_eq_true hcan
            have hE_eq : DFin ∩ I lt = suppPat (I lt) (props lt) := by
              have hr := hinv_lt lt lt.isLt
              have hbit_lt : insBit ρ A k C X θ D s ch props d lt = true := hblt.trans hbt
              rw [ite_eq_left hbit_lt, show insStateAux ρ A k C X θ D s ch props d s = DFin from hstate] at hr
              exact hr.2.1
            rw [hcur] at hcan ⊢
            rw [show (⟨t, by omega⟩ : Fin s) = lt from rfl,
              show insInt ρ A k C X θ D t (ch lt) = I lt from rfl, hE_eq]
            simp only [hcan, hbt, ↓reduceIte]
          · have hbf : b lt = false := by rw [← hblt]; exact decide_eq_false hcan
            rw [hcur] at hcan ⊢
            rw [show (⟨t, by omega⟩ : Fin s) = lt from rfl]
            simp only [hcan, hbf, Bool.false_eq_true, ↓reduceIte]
      exact haux l.val l.isLt.le
    obtain ⟨hf_eq, hfb_eq, hI_eq, hem_eq⟩ := hstep_agree l
    have hbl_eq : decide (canInsert ρ A k C X θ D l.val (ch l) (DFin \ erasedFrom I l.val b) (props l)) = b l := by
      rw [← hcur_eq]; exact congrFun hbit l
    dsimp only [propAccepts]
    split_ifs with hel hbl
    · have hcan : canInsert ρ A k C X θ D l.val (ch l) (DFin \ erasedFrom I l.val b) (props l) := by
        rw [hbl] at hbl_eq; exact of_decide_eq_true hbl_eq
      obtain ⟨_, _, _, hinv_lt, _, _, _⟩ :=
        insStateAux_invariants hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy (ch := ch) (props := props) (d := d) (Finset.sdiff_subset.trans hDF) s le_rfl
      have hE_eq : suppPat (I l) (props l) = DFin ∩ I l := by
        have hr := hinv_lt l l.isLt
        have hbit_l : insBit ρ A k C X θ D s ch props d l = true := (congrFun hbit l).trans hbl
        rw [ite_eq_left hbit_l, show insStateAux ρ A k C X θ D s ch props d s = DFin from hstate] at hr
        exact hr.2.1.symm
      funext p; dsimp only [restrictPat]
      split_ifs with hpl
      · change p ∈ I l at hpl
        by_cases hpD : p ∈ DFin
        · have hpE : p ∈ suppPat (I l) (props l) := by rw [hE_eq]; exact Finset.mem_inter.mpr ⟨hpD, hpl⟩
          have hpD' : p ∈ DFin ∩ I l := Finset.mem_inter.mpr ⟨hpD, hpl⟩
          have hem0 : emitHigh ρ (DFin \ erasedFrom I l.val b ∪ suppPat (insInt ρ A k C X θ D l.val (ch l)) (props l)) p =
              emitHigh ρ (DFin \ erasedFrom I l.val b ∪ (DFin ∩ I l)) p := by
            rw [show insInt ρ A k C X θ D l.val (ch l) = I l from rfl, hE_eq]
          rw [hcan.2.2 p hpE, hem0, hem_eq (DFin ∩ I l) Finset.inter_subset_right (by rw [hI_eq, hbl]; rfl) p hpD',
            hDFin_emit l p hpD']
        · have hpnot : p ∉ suppPat (I l) (props l) := by rw [hE_eq]; simp [hpD]
          have hpn : props l p = none := by
            cases h : props l p with
            | none => rfl
            | some v => exact absurd (Finset.mem_filter.mpr ⟨hpl, by simp [h]⟩) hpnot
          simp [hpn, emitHigh, hpD]
      · exact (mem_patSet.mp hpmem).2 p hpl
    · intro hemp hins
      have hbf : b l = false := hb l (Bool.eq_false_iff.mpr hel)
      rw [hbf] at hbl_eq
      have hncan := of_decide_eq_false hbl_eq
      apply hncan
      refine ⟨by rw [hI_eq, hbf]; exact hemp, by rw [hf_eq, hfb_eq]; exact hins.1, fun p hpE => ?_⟩
      have hem' := hem_eq (suppPat (I l) (props l)) (Finset.filter_subset _ _)
        (by rw [hI_eq, ite_eq_right (by simp [hbf])]; exact hemp) p hpE
      exact (hins.2 p hpE).trans hem'.symm
  · intro hacc
    have haux : ∀ m : ℕ, m ≤ s → insStateAux ρ A k C X θ D s ch props d m = DFin \ erasedFrom I m b ∧
        ∀ r : Fin s, r.val < m → insBit ρ A k C X θ D s ch props d r = b r := by
      intro m; induction m with
      | zero => intro _; exact ⟨rfl, fun _ hr => by omega⟩
      | succ t ih =>
        intro hts
        obtain ⟨hcur, hprev⟩ := ih (by omega)
        let l : Fin s := ⟨t, by omega⟩
        obtain ⟨hf_eq, hfb_eq, hI_eq, hem_eq⟩ := hstep_agree l
        have haccl := hacc l
        dsimp only [propAccepts] at haccl
        have hstep : insStateAux ρ A k C X θ D s ch props d (t + 1) = DFin \ erasedFrom I (t + 1) b ∧
            decide (canInsert ρ A k C X θ D t (ch l) (DFin \ erasedFrom I t b) (props l)) = b l := by
          dsimp only [insStateAux]; simp only [show t < s by omega, ↓reduceDIte, hcur]; rw [herase_succ t (by omega)]
          by_cases hel : eligAt ρ A k C X θ D s ch DFin l = true
          · rw [ite_eq_left hel] at haccl
            cases hbl : b l
            · have hel_p := of_decide_eq_true hel
              have hne : DFin ∩ I l ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp hel_p.1)
              have hnc : ¬ canInsert ρ A k C X θ D t (ch l) (DFin \ erasedFrom I t b) (props l) := fun hc =>
                hne (by have := hc.1; rw [show insInt ρ A k C X θ D t (ch l) = I l from rfl, hI_eq, ite_eq_right (by simp [hbl])] at this; exact this)
              rw [show (⟨t, by omega⟩ : Fin s) = l from rfl]
              simp only [hnc, Bool.false_eq_true, ↓reduceIte, decide_false, and_self]
            · rw [ite_eq_left hbl] at haccl
              obtain ⟨_, hsupp, hdig⟩ := hrestrict_spec l
              have hcan : canInsert ρ A k C X θ D t (ch l) (DFin \ erasedFrom I t b) (props l) := by
                refine ⟨by rw [show insInt ρ A k C X θ D t (ch l) = I l from rfl, hI_eq, ite_eq_left hbl], ?_, ?_⟩
                · rw [show insInt ρ A k C X θ D t (ch l) = I l from rfl, haccl, hsupp, hf_eq, hfb_eq]
                  exact of_decide_eq_true hel
                · intro p hpE
                  rw [show insInt ρ A k C X θ D t (ch l) = I l from rfl, haccl, hsupp] at hpE ⊢
                  rw [hdig p hpE, hem_eq _ Finset.inter_subset_right (by rw [hI_eq, ite_eq_left hbl]) p hpE,
                    hDFin_emit l p hpE]
              rw [show (⟨t, by omega⟩ : Fin s) = l from rfl]
              simp only [hcan, ↓reduceIte, decide_true, and_true]
              rw [show insInt ρ A k C X θ D t (ch l) = I l from rfl, haccl, hsupp]
          · rw [ite_eq_right hel] at haccl
            have hbf : b l = false := hb l (Bool.eq_false_iff.mpr hel)
            have hnc : ¬ canInsert ρ A k C X θ D t (ch l) (DFin \ erasedFrom I t b) (props l) := by
              intro hc
              have hemp : DFin ∩ I l = ∅ := by
                have := hc.1; rw [show insInt ρ A k C X θ D t (ch l) = I l from rfl, hI_eq, ite_eq_right (by simp [hbf])] at this; exact this
              apply haccl hemp
              refine ⟨by rw [← hf_eq, ← hfb_eq]; exact hc.2.1, fun p hpE => ?_⟩
              have hem' := hem_eq (suppPat (I l) (props l)) (Finset.filter_subset _ _)
                (by rw [hI_eq, ite_eq_right (by simp [hbf])]; exact hemp) p hpE
              exact (hc.2.2 p hpE).trans hem'
            rw [show (⟨t, by omega⟩ : Fin s) = l from rfl]
            simp only [hnc, hbf, Bool.false_eq_true, ↓reduceIte, decide_false, and_self]
        refine ⟨hstep.1, fun r hr => ?_⟩
        by_cases hrt : r.val = t
        · have hre : r = l := Fin.ext hrt; subst hre; unfold insBit; rw [hcur]; exact hstep.2
        · exact hprev r (by omega)
    obtain ⟨hs_eq, hb_eq⟩ := haux s le_rfl
    refine ⟨?_, funext fun r => hb_eq r r.isLt⟩
    unfold insState; rw [hs_eq]
    have hemp : erasedFrom I s b = ∅ := by
      ext p; simp only [erasedFrom, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false, not_exists]
      intro r hr; omega
    simp [hemp]

/-- Exact conditional factorization `(7)`: total weight landing on `(DFin, b)`. -/
theorem ins_joint_weight_eq {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ w₀ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (hw0 : 0 ≤ w₀) (hwy : w₀ ≤ yScale X θ D s)
    (ch : Fin s → Fin (HParam A k C))
    {DFin : Finset ℕ} (hDF : DFin ⊆ primesIoc w₀ (X : ℝ)) (b : Fin s → Bool) :
    let S_hi := primesIoc w₀ (X : ℝ)
    let I : Fin s → Finset ℕ := fun l => insInt ρ A k C X θ D l.val (ch l)
    let δ : Fin s → ℝ := fun l => deltaL l.val
    ∑ d ∈ S_hi.powerset, ∑ props ∈ propSpace ρ I,
      (if insState ρ A k C X θ D s ch props d = DFin ∧ insBit ρ A k C X θ D s ch props d = b
        then bernWeight S_hi d * propProdWeight ρ I δ props else 0) =
    insBaseWeight ρ A k C X θ D s ch S_hi DFin *
      ∏ l : Fin s, if eligAt ρ A k C X θ D s ch DFin l = true then
        (if b l = true then insRatio ρ A k C X θ D s ch DFin l else 1)
      else (if b l = true then 0 else 1) := by
  intro S_hi I δ
  by_cases hsupp : ∀ l : Fin s, eligAt ρ A k C X θ D s ch DFin l = false → b l = false
  · -- Only `d = dOrig I DFin b` contributes
    have hd_mem : dOrig I DFin b ∈ S_hi.powerset := Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hDF)
    rw [Finset.sum_eq_single (dOrig I DFin b)]
    · have hcongr : ∑ props ∈ propSpace ρ I,
          (if insState ρ A k C X θ D s ch props (dOrig I DFin b) = DFin ∧
              insBit ρ A k C X θ D s ch props (dOrig I DFin b) = b
            then bernWeight S_hi (dOrig I DFin b) * propProdWeight ρ I δ props else 0) =
          bernWeight S_hi (dOrig I DFin b) *
            ∑ props ∈ propSpace ρ I, ∏ l : Fin s,
              propWeight ρ (I l) (δ l) (props l) *
                (if propAccepts ρ A k C X θ D s ch DFin b l (props l) then 1 else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun props hprops => ?_
        have hiff := insState_eq_iff hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy hDF hsupp hprops
        dsimp only at hiff
        rw [if_congr hiff rfl rfl, Finset.prod_mul_distrib, ← mul_assoc]
        dsimp only [propProdWeight]
        by_cases hall : ∀ l : Fin s, propAccepts ρ A k C X θ D s ch DFin b l (props l)
        · simp [hall]
        · simp only [hall, ↓reduceIte]
          push Not at hall; rcases hall with ⟨l, hl⟩
          rw [Finset.prod_eq_zero (f := fun x => if propAccepts ρ A k C X θ D s ch DFin b x (props x) then 1 else 0) (Finset.mem_univ l) (by simp [hl]), mul_zero]
      rw [hcongr, propSpace, sum_piFinset_prod_fin s (fun l => patSet ρ (I l)) (fun l η => propWeight ρ (I l) (δ l) η * if propAccepts ρ A k C X θ D s ch DFin b l η then 1 else 0)]
      have hI_disj := insInt_pairwise_disjoint hpal hC hD hX hθ hθ1 hy2 hyH ch
      have hI_sub : ∀ l : Fin s, I l ⊆ S_hi := fun l p hp => by
        have hb := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l) hp
        exact (mem_primesIoc hw0 (by linarith)).mpr ⟨hb.1, by linarith, hb.2.2.2.2.2.2.2⟩
      have hI1 : ∀ l : Fin s, ∀ p ∈ I l, 1 ≤ p := fun l p hp => (prime_of_mem_primesIoc (hI_sub l hp)).one_le
      set U := Finset.univ.biUnion I
      have hU_sub : U ⊆ S_hi := Finset.biUnion_subset.mpr fun l _ => hI_sub l
      have hbw_split : ∀ T : Finset ℕ, bernWeight S_hi T = bernWeight (S_hi \ U) T * ∏ l : Fin s, bernWeight (I l) T := by
        intro T; conv_lhs => rw [← Finset.sdiff_union_of_subset hU_sub]
        rw [bernWeight_union Finset.sdiff_disjoint]
        congr 1; exact Finset.prod_biUnion fun i _ j _ hij => hI_disj hij
      have hbw_rem : bernWeight (S_hi \ U) (dOrig I DFin b) = bernWeight (S_hi \ U) DFin := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpU : p ∉ U := (Finset.mem_sdiff.mp hp).2
        have hpE : p ∉ erasedFrom I 0 b := fun h => hpU (by
          rcases Finset.mem_biUnion.mp h with ⟨l, _, hpl⟩; exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hpl⟩)
        simp [dOrig, hpE]
      have hbw_I : ∀ l : Fin s, bernWeight (I l) (dOrig I DFin b) =
          if b l = true then bernWeight (I l) ∅ else bernWeight (I l) DFin := by
        intro l; cases hbl : b l
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine Finset.prod_congr rfl fun p hpl => ?_
          have hpE : p ∉ erasedFrom I 0 b := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨r, hr, hpr⟩
            have hne : r ≠ l := fun he => by subst he; simp only [Finset.mem_filter] at hr; rw [hbl] at hr; exact Bool.noConfusion hr.2.2
            exact Finset.disjoint_left.mp (hI_disj hne) hpr hpl
          simp [dOrig, hpE]
        · simp only [↓reduceIte]
          refine Finset.prod_congr rfl fun p hpl => ?_
          have hpE : p ∈ erasedFrom I 0 b :=
            Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, hbl⟩, hpl⟩
          simp [dOrig, hpE]
      rw [hbw_split (dOrig I DFin b), hbw_rem, mul_assoc, ← Finset.prod_mul_distrib]
      unfold insBaseWeight
      rw [hbw_split DFin, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun l _ => ?_
      rw [hbw_I l]; dsimp only [propAccepts, nonInsProb, insRatio]
      by_cases hel : eligAt ρ A k C X θ D s ch DFin l = true
      · simp only [hel, ↓reduceIte, one_mul]
        cases hbl : b l
        · simp [sum_propWeight_eq_one ρ (hI1 l)]
        · simp only [↓reduceIte]
          set η0 := restrictPat (I l) (emitHigh ρ DFin)
          have hη0_mem : η0 ∈ patSet ρ (I l) :=
            restrictPat_mem_patSet (hI_sub l) (emitHigh_mem_patSet ρ (fun p hp => prime_of_mem_primesIoc hp) hDF)
          have hη0_supp : suppPat (I l) η0 = DFin ∩ I l := by
            ext p; simp only [suppPat]; rw [Finset.mem_filter, Finset.mem_inter]; simp only [η0, restrictPat, emitHigh]
            constructor
            · rintro ⟨hpl, hs⟩; simp only [hpl, ↓reduceIte] at hs; split_ifs at hs with hpD; exact ⟨hpD, hpl⟩; simp at hs
            · rintro ⟨hpD, hpl⟩; simp [hpl, hpD]
          have hne : (suppPat (I l) η0).Nonempty := by
            rw [hη0_supp]; exact Finset.card_pos.mp (of_decide_eq_true hel).1
          rw [Finset.sum_eq_single η0 (fun η _ hne0 => by simp [hne0]) (fun h => absurd hη0_mem h)]
          simp only [↓reduceIte, mul_one]
          rw [propWeight_of_nonempty_supp ρ (δ l) hne, trialWeight_eq_bernWeight_mul ρ hη0_mem, hη0_supp,
            ← bernWeight_eq_inter (I l) DFin]; ring
      · have hbf : b l = false := hsupp l (Bool.eq_false_iff.mpr hel)
        simp only [hel, hbf, Bool.false_eq_true, ↓reduceIte, mul_one]
        congr 1; split_ifs with hemp
        · refine Finset.sum_congr rfl fun η _ => ?_; simp [hemp]; rfl
        · simp [hemp, sum_propWeight_eq_one ρ (hI1 l)]
    · intro d hd hne
      refine Finset.sum_eq_zero fun props _ => ?_
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        exact absurd (insState_eraseCompatible hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy (Finset.mem_powerset.mp hd)).2.1 hne
      · rfl
    · intro h; exact absurd hd_mem h
  · push Not at hsupp; rcases hsupp with ⟨l, hel, hbl_ne⟩
    have hbl : b l = true := Bool.eq_true_of_not_eq_false hbl_ne
    have hlhs : ∑ d ∈ S_hi.powerset, ∑ props ∈ propSpace ρ I,
        (if insState ρ A k C X θ D s ch props d = DFin ∧ insBit ρ A k C X θ D s ch props d = b
          then bernWeight S_hi d * propProdWeight ρ I δ props else 0) = 0 := by
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun props _ => ?_
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        have := (insState_eraseCompatible hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy (Finset.mem_powerset.mp hd)).2.2.1 l hel
        exact absurd this hbl_ne
      · rfl
    rw [hlhs, Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hel, hbl]), mul_zero]

lemma insRatio_nonneg (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {A : ℝ} {k C X D s : ℕ} {θ w₀ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (_hw0 : 0 ≤ w₀) (_hwy : w₀ ≤ yScale X θ D s)
    (ch : Fin s → Fin (HParam A k C)) (DFin : Finset ℕ) (l : Fin s) :
    0 ≤ insRatio ρ A k C X θ D s ch DFin l := by
  have hI1 : ∀ p ∈ insInt ρ A k C X θ D l.val (ch l), 1 ≤ p := fun p hp =>
    (insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l) hp).1.one_le
  exact mul_nonneg (mul_nonneg (bernWeight_nonneg hI1 ∅) (deltaL_pos l.val).le)
    (Finset.prod_nonneg fun p _ => by positivity)

lemma insZWeight_nonneg {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ w₀ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (hw0 : 0 ≤ w₀) (hwy : w₀ ≤ yScale X θ D s)
    (ch : Fin s → Fin (HParam A k C)) (DFin : Finset ℕ) :
    0 ≤ insZWeight ρ A k C X θ D s ch (primesIoc w₀ (X : ℝ)) DFin := by
  have hS1 : ∀ p ∈ primesIoc w₀ (X : ℝ), 1 ≤ p := fun _ hp => (prime_of_mem_primesIoc hp).one_le
  refine mul_nonneg (mul_nonneg (bernWeight_nonneg hS1 DFin) (Finset.prod_nonneg fun l _ => ?_))
    (Finset.prod_nonneg fun l _ => ?_)
  · split_ifs
    · norm_num
    · dsimp [nonInsProb]; split_ifs
      · refine Finset.sum_nonneg fun η _ => mul_nonneg
          (propWeight_nonneg ρ (fun _ hp => (insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l) hp).1.one_le)
            (deltaL_pos _).le (deltaL_le_one _) η) (by split_ifs <;> norm_num)
      · norm_num
  · split_ifs
    · linarith [insRatio_nonneg ρ hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy ch DFin l]
    · norm_num

lemma ins_expectation_reweight {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ w₀ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (hw0 : 0 ≤ w₀) (hwy : w₀ ≤ yScale X θ D s)
    (ch : Fin s → Fin (HParam A k C))
    (g : Finset ℕ → (Fin s → Bool) → ℝ) :
    let S_hi := primesIoc w₀ (X : ℝ)
    let I : Fin s → Finset ℕ := fun l => insInt ρ A k C X θ D l.val (ch l)
    let δ : Fin s → ℝ := fun l => deltaL l.val
    let pmf : Finset ℕ → ∀ _ : Fin s, Bool → ℝ := fun DFin l x =>
      if eligAt ρ A k C X θ D s ch DFin l = true then
        let r := insRatio ρ A k C X θ D s ch DFin l
        if x = true then r / (1 + r) else 1 / (1 + r)
      else if x = true then 0 else 1
    ∑ d ∈ S_hi.powerset, ∑ props ∈ propSpace ρ I,
      bernWeight S_hi d * propProdWeight ρ I δ props *
        g (insState ρ A k C X θ D s ch props d) (insBit ρ A k C X θ D s ch props d) =
    ∑ DFin ∈ S_hi.powerset, insZWeight ρ A k C X θ D s ch S_hi DFin *
      ∑ b : Fin s → Bool, (∏ l : Fin s, pmf DFin l (b l)) * g DFin b := by
  intro S_hi I δ pmf
  have hpart : ∀ d ∈ S_hi.powerset, ∀ props ∈ propSpace ρ I,
      bernWeight S_hi d * propProdWeight ρ I δ props *
        g (insState ρ A k C X θ D s ch props d) (insBit ρ A k C X θ D s ch props d) =
      ∑ DFin ∈ S_hi.powerset, ∑ b : Fin s → Bool,
        (if insState ρ A k C X θ D s ch props d = DFin ∧ insBit ρ A k C X θ D s ch props d = b
          then bernWeight S_hi d * propProdWeight ρ I δ props else 0) * g DFin b := by
    intro d hd props _
    have hmem : insState ρ A k C X θ D s ch props d ∈ S_hi.powerset :=
      Finset.mem_powerset.mpr (insState_eraseCompatible hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy (Finset.mem_powerset.mp hd)).1
    symm; rw [Finset.sum_eq_single (insState ρ A k C X θ D s ch props d)]
    · rw [Finset.sum_eq_single (insBit ρ A k C X θ D s ch props d)]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro DFin _ hDne; exact Finset.sum_eq_zero fun b _ => by simp [hDne.symm]
    · intro h; exact absurd hmem h
  trans ∑ d ∈ S_hi.powerset, ∑ props ∈ propSpace ρ I, ∑ DFin ∈ S_hi.powerset, ∑ b : Fin s → Bool,
      (if insState ρ A k C X θ D s ch props d = DFin ∧ insBit ρ A k C X θ D s ch props d = b
        then bernWeight S_hi d * propProdWeight ρ I δ props else 0) * g DFin b
  · exact Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun props hprops => hpart d hd props hprops
  -- Swap sums: `(d, props)` inside `(DFin, b)`
  simp_rw [Finset.sum_comm (s := propSpace ρ I)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun DFin hDF => ?_
  rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [← Finset.sum_mul]
  rw [ins_joint_weight_eq hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy ch (Finset.mem_powerset.mp hDF) b,
    ← mul_assoc]
  congr 1; unfold insZWeight; rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun l _ => ?_
  dsimp only [pmf]
  split_ifs with hel hbl
  · have hr := insRatio_nonneg ρ hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy ch DFin l
    field_simp [(show (1 : ℝ) + insRatio ρ A k C X θ D s ch DFin l ≠ 0 by linarith)]
  · have hr := insRatio_nonneg ρ hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy ch DFin l
    field_simp [(show (1 : ℝ) + insRatio ρ A k C X θ D s ch DFin l ≠ 0 by linarith)]
  · ring
  · ring

lemma sum_insZWeight_eq_one {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ w₀ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (hw0 : 0 ≤ w₀) (hwy : w₀ ≤ yScale X θ D s)
    (ch : Fin s → Fin (HParam A k C)) :
    ∑ DFin ∈ (primesIoc w₀ (X : ℝ)).powerset,
      insZWeight ρ A k C X θ D s ch (primesIoc w₀ (X : ℝ)) DFin = 1 := by
  have h := ins_expectation_reweight hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy ch (fun _ _ => 1)
  dsimp only at h
  have hpmf_sum : ∀ DFin : Finset ℕ, ∑ b : Fin s → Bool, ∏ l : Fin s,
      (if eligAt ρ A k C X θ D s ch DFin l = true then
        if b l = true then insRatio ρ A k C X θ D s ch DFin l / (1 + insRatio ρ A k C X θ D s ch DFin l)
        else 1 / (1 + insRatio ρ A k C X θ D s ch DFin l)
      else if b l = true then 0 else 1) = 1 := by
    intro DFin
    have hpi : (Finset.univ : Finset (Fin s → Bool)) = Fintype.piFinset (fun _ : Fin s => (Finset.univ : Finset Bool)) := by
      ext b; simp
    rw [hpi, sum_piFinset_prod_fin s (fun _ => (Finset.univ : Finset Bool)) (fun l x => if eligAt ρ A k C X θ D s ch DFin l = true then if x = true then insRatio ρ A k C X θ D s ch DFin l / (1 + insRatio ρ A k C X θ D s ch DFin l) else 1 / (1 + insRatio ρ A k C X θ D s ch DFin l) else if x = true then 0 else 1)]
    refine Finset.prod_eq_one fun l _ => ?_
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    split_ifs
    · have hr := insRatio_nonneg ρ hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy ch DFin l
      field_simp [(show (1 : ℝ) + insRatio ρ A k C X θ D s ch DFin l ≠ 0 by linarith)]; ring
    · norm_num
  have hI1 : ∀ l : Fin s, ∀ p ∈ insInt ρ A k C X θ D l.val (ch l), 1 ≤ p := fun l p hp =>
    (insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l) hp).1.one_le
  simp_rw [mul_one, hpmf_sum, mul_one] at h
  simp_rw [← Finset.mul_sum, sum_propProdWeight_eq_one ρ hI1, mul_one] at h
  have hbw1 : ∑ d ∈ (primesIoc w₀ (X : ℝ)).powerset, bernWeight (primesIoc w₀ (X : ℝ)) d = 1 := by
    unfold bernWeight; rw [sum_powerset_prod]; exact Finset.prod_eq_one fun p _ => by ring
  rw [hbw1] at h; exact h.symm

/-! ### 4. Ratio lower bound and supermartingale `(8)` -/

/-- Constant `c₁ = min(1, (cMert * D * LBand * B_*(A)^H)⁻¹) > 0` in `(7)`. -/
noncomputable def c1Param (A : ℝ) (k C D : ℕ) : ℝ :=
  min 1 (cMert * (D : ℝ) * (LBand : ℝ) * ((BStar A : ℝ) ^ (HParam A k C)))⁻¹

lemma c1Param_pos (A : ℝ) (k C : ℕ) {D : ℕ} (hD : 1 ≤ D) : 0 < c1Param A k C D := by
  refine lt_min zero_lt_one (inv_pos.mpr (mul_pos (mul_pos (mul_pos cMert_pos (Nat.cast_pos.mpr hD))
    (by norm_num [LBand])) (pow_pos (by have := BStar_ge_two A; positivity) _)))

lemma c1Param_le_one (A : ℝ) (k C D : ℕ) : c1Param A k C D ≤ 1 := min_le_left _ _

/-- Constant `c₂ = c₁ * κ / (8 D) > 0` in `(8)`. -/
noncomputable def c2Param (A : ℝ) (k C D : ℕ) : ℝ :=
  c1Param A k C D * (kappaParam A k C / (4 * (D : ℝ))) / 2

lemma c2Param_pos (A : ℝ) {k C D : ℕ} (hC : 1 ≤ C) (hD : 1 ≤ D) : 0 < c2Param A k C D := by
  exact div_pos (mul_pos (c1Param_pos A k C hD)
    (div_pos (kappaParam_pos A k hC) (mul_pos (by norm_num) (Nat.cast_pos.mpr hD)))) (by norm_num)

lemma insRatio_ge_c1_mul_deltaL {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (ch : Fin s → Fin (HParam A k C)) {DFin : Finset ℕ} {l : Fin s}
    (hel : eligAt ρ A k C X θ D s ch DFin l = true) :
    c1Param A k C D * deltaL l.val ≤ insRatio ρ A k C X θ D s ch DFin l := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := block_chain hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l)
  have hel_p := of_decide_eq_true hel
  set Il := insInt ρ A k C X θ D l.val (ch l)
  have hz2 : 2 ≤ zPt X θ D l.val := by linarith
  have hlogz : 0 < Real.log (zPt X θ D l.val) := Real.log_pos (by linarith)
  have hlogw : 0 < Real.log (blockCut ρ A k C X θ D l.val (ch l)) := Real.log_pos (by linarith)
  have hlr := insInt_log_ratio_le hD (by linarith) (ch l) h6 (by linarith)
  have hbw_ge : (cMert * (D : ℝ) * (LBand : ℝ))⁻¹ ≤ bernWeight Il ∅ := by
    have hm := prod_one_sub_inv_primesIoc_ge hz2 (show zPt X θ D l.val ≤ blockCut ρ A k C X θ D l.val (ch l) by linarith)
    have hbw_eq : bernWeight Il ∅ = ∏ p ∈ primesIoc (zPt X θ D l.val) (blockCut ρ A k C X θ D l.val (ch l)), (1 - (p : ℝ)⁻¹) := by
      simp [bernWeight, Il, insInt]
    rw [hbw_eq]; refine le_trans ?_ hm
    have hD0 : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD; have hL0 : (0 : ℝ) < (LBand : ℝ) := by exact_mod_cast (by have := LBand_ge_two; omega : 0 < LBand)
    rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos (mul_pos cMert_pos hD0) hL0) (mul_pos cMert_pos hlogw)]
    have hlog_le := (div_le_iff₀ hlogz).mp hlr
    nlinarith [cMert_pos]
  have hB2 : (2 : ℝ) ≤ (BStar A : ℝ) := by exact_mod_cast BStar_ge_two A
  have hpal_ge : ((BStar A : ℝ) ^ (HParam A k C))⁻¹ ≤ ∏ p ∈ DFin ∩ Il, (paletteCard ρ p 1 : ℝ)⁻¹ := by
    have h1_le : ∀ p ∈ DFin ∩ Il, (BStar A : ℝ)⁻¹ ≤ (paletteCard ρ p 1 : ℝ)⁻¹ := fun p hp => by
      have hp1 : 1 ≤ p := (insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l) (Finset.mem_inter.mp hp).2).1.one_le
      exact inv_anti₀ (by exact_mod_cast paletteCard_pos ρ 1 hp1) (by exact_mod_cast hel_p.2.2.1 p hp)
    calc ((BStar A : ℝ) ^ (HParam A k C))⁻¹
        = ((BStar A : ℝ)⁻¹) ^ (HParam A k C) := by rw [inv_pow]
      _ ≤ ((BStar A : ℝ)⁻¹) ^ (DFin ∩ Il).card :=
          pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) hel_p.2.1
      _ = ∏ _p ∈ DFin ∩ Il, (BStar A : ℝ)⁻¹ := by simp
      _ ≤ ∏ p ∈ DFin ∩ Il, (paletteCard ρ p 1 : ℝ)⁻¹ := Finset.prod_le_prod₀ (fun _ _ => by positivity) h1_le
  have hc1_le : c1Param A k C D ≤ (cMert * (D : ℝ) * (LBand : ℝ))⁻¹ * ((BStar A : ℝ) ^ (HParam A k C))⁻¹ := by
    rw [← mul_inv]; exact min_le_right _ _
  have hprod_ge := mul_le_mul hbw_ge hpal_ge (by positivity)
    (bernWeight_nonneg (fun p hp => (insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l) hp).1.one_le) ∅)
  unfold insRatio
  nlinarith [deltaL_pos l.val]

/-- Predictable demand bit at step `r` given history `hist : Fin r.val → Bool`. -/
noncomputable def demBit (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (Q : Finset ℕ) (a : ℕ → ℤ) (Y : ℕ)
    (A : ℝ) (k C X : ℕ) (θ : ℝ) (D s : ℕ) (ch : Fin s → Fin (HParam A k C))
    (DFin : Finset ℕ) (r₀ : ℕ) (σ_supp : ℕ → Option ℕ)
    (r : Fin s) (hist : ∀ _ : Fin r.val, Bool) : Bool :=
  let I : Fin s → Finset ℕ := fun l => insInt ρ A k C X θ D l.val (ch l)
  let erased := (Finset.univ.filter (fun j : Fin r.val => hist j = true)).biUnion
    (fun j => I ⟨j.val, by omega⟩)
  let Pr := fillPat (erasePat erased (emitHigh ρ DFin)) σ_supp
  decide (eligAt ρ A k C X θ D s ch DFin r = true ∧
    testMatches Q a Y r₀ Pr ∧ ¬ testMatches Q a Y r₀ (erasePat (I r) Pr))

/-- Demand holds at step `r` along full bit vector `b`. -/
def DemAt (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (Q : Finset ℕ) (a : ℕ → ℤ) (Y : ℕ)
    (A : ℝ) (k C X : ℕ) (θ : ℝ) (D s : ℕ) (ch : Fin s → Fin (HParam A k C))
    (DFin : Finset ℕ) (r₀ : ℕ) (σ_supp : ℕ → Option ℕ) (b : Fin s → Bool) (r : Fin s) : Prop :=
  let I : Fin s → Finset ℕ := fun l => insInt ρ A k C X θ D l.val (ch l)
  let Pr := fillPat (erasePat (erasedBefore I r.val b) (emitHigh ρ DFin)) σ_supp
  eligAt ρ A k C X θ D s ch DFin r = true ∧
    testMatches Q a Y r₀ Pr ∧ ¬ testMatches Q a Y r₀ (erasePat (I r) Pr)

lemma demBit_eq_decide_demAt (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (Q : Finset ℕ) (a : ℕ → ℤ) (Y : ℕ)
    (A : ℝ) (k C X : ℕ) (θ : ℝ) (D s : ℕ) (ch : Fin s → Fin (HParam A k C))
    (DFin : Finset ℕ) (r₀ : ℕ) (σ_supp : ℕ → Option ℕ) (b : Fin s → Bool) (r : Fin s) :
    demBit ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp r (fun j => b ⟨j.val, by omega⟩) = true ↔
      DemAt ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp b r := by
  let I : Fin s → Finset ℕ := fun l => insInt ρ A k C X θ D l.val (ch l)
  have heq : (Finset.univ.filter (fun j : Fin r.val => b ⟨j.val, by omega⟩ = true)).biUnion
      (fun j => I ⟨j.val, by omega⟩) = erasedBefore I r.val b := by
    ext p; simp only [erasedBefore, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hp⟩; exact ⟨⟨j.val, by omega⟩, ⟨j.isLt, hj⟩, hp⟩
    · rintro ⟨l, ⟨hlr, hbl⟩, hp⟩; exact ⟨⟨l.val, hlr⟩, hbl, hp⟩
  unfold demBit DemAt; simp only [decide_eq_true_eq]
  rw [show (Finset.univ.filter (fun j : Fin r.val => b ⟨j.val, by omega⟩ = true)).biUnion
    (fun j => insInt ρ A k C X θ D j.val (ch ⟨j.val, by omega⟩)) = erasedBefore I r.val b from heq]

/-- Supermartingale bad event `(8)`: at least `κ s / (4 D)` demands and every demand met (`b r = false`). -/
def BadDemandEvent (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (Q : Finset ℕ) (a : ℕ → ℤ) (Y : ℕ)
    (A : ℝ) (k C X : ℕ) (θ : ℝ) (D s : ℕ) (ch : Fin s → Fin (HParam A k C))
    (DFin : Finset ℕ) (r₀ : ℕ) (σ_supp : ℕ → Option ℕ) (b : Fin s → Bool) : Prop :=
  (∀ r : Fin s, DemAt ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp b r → b r = false) ∧
  kappaParam A k C * (s : ℝ) / (4 * (D : ℝ)) ≤
    ((Finset.univ.filter (fun r : Fin s => DemAt ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp b r)).card : ℝ)

/-- Equation `(8)` under the `s`-block reference law, for fixed `(ch, r₀, σ_supp)`. -/
theorem badDemand_ref_prob_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Finset ℕ} {a : ℕ → ℤ} {Y : ℕ}
    {A : ℝ} {k C X D s : ℕ} {θ w₀ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X) (hs : 1 ≤ s)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (hw0 : 0 ≤ w₀) (hwy : w₀ ≤ yScale X θ D s)
    (ch : Fin s → Fin (HParam A k C)) (r₀ : ℕ) (σ_supp : ℕ → Option ℕ) :
    let S_hi := primesIoc w₀ (X : ℝ)
    let I : Fin s → Finset ℕ := fun l => insInt ρ A k C X θ D l.val (ch l)
    let δ : Fin s → ℝ := fun l => deltaL l.val
    ∑ d ∈ S_hi.powerset, ∑ props ∈ propSpace ρ I,
      bernWeight S_hi d * propProdWeight ρ I δ props *
        (if BadDemandEvent ρ Q a Y A k C X θ D s ch
              (insState ρ A k C X θ D s ch props d) r₀ σ_supp
              (insBit ρ A k C X θ D s ch props d) then 1 else 0) ≤
    Real.exp (-c2Param A k C D * Real.sqrt (Real.sqrt (s : ℝ))) := by
  intro S_hi I δ
  rw [ins_expectation_reweight hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy ch
    (fun DFin b => if BadDemandEvent ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp b then 1 else 0)]
  set δm := c1Param A k C D * deltaL (s - 1)
  have hδm0 : 0 ≤ δm := mul_nonneg (c1Param_pos A k C hD).le (deltaL_pos _).le
  have hδm1 : δm ≤ 1 := by
    have := c1Param_le_one A k C D; have := deltaL_le_one (s - 1); nlinarith [c1Param_pos A k C hD]
  have hthresh : ∀ m : ℕ, kappaParam A k C * (s : ℝ) / (4 * (D : ℝ)) ≤ (m : ℝ) →
      Real.exp (c2Param A k C D * Real.sqrt (Real.sqrt (s : ℝ))) ≤ (1 + δm) ^ m := by
    intro m hm
    have hlog := log_one_add_ge_half hδm0 hδm1
    have hpos : 0 < (1 + δm) ^ m := pow_pos (by linarith) m
    rw [← Real.exp_log hpos]; refine Real.exp_le_exp.mpr ?_
    rw [Real.log_pow]
    have hmul := mul_deltaL_pred_eq hs
    unfold c2Param
    have hstep1 : (kappaParam A k C * (s : ℝ) / (4 * (D : ℝ))) * (δm / 2) ≤ (m : ℝ) * Real.log (1 + δm) :=
      mul_le_mul hm hlog (by linarith) (Nat.cast_nonneg m)
    have heq : (kappaParam A k C * (s : ℝ) / (4 * (D : ℝ))) * (δm / 2) =
        c1Param A k C D * (kappaParam A k C / (4 * (D : ℝ))) / 2 * ((s : ℝ) * deltaL (s - 1)) := by
      dsimp [δm]; ring
    rw [heq, hmul] at hstep1; exact hstep1
  have hcond : ∀ DFin ∈ S_hi.powerset,
      ∑ b : Fin s → Bool,
        (∏ l : Fin s, if eligAt ρ A k C X θ D s ch DFin l = true then
          if b l = true then insRatio ρ A k C X θ D s ch DFin l / (1 + insRatio ρ A k C X θ D s ch DFin l)
          else 1 / (1 + insRatio ρ A k C X θ D s ch DFin l)
        else if b l = true then 0 else 1) *
        (if BadDemandEvent ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp b then 1 else 0) ≤
      Real.exp (-c2Param A k C D * Real.sqrt (Real.sqrt (s : ℝ))) := by
    intro DFin _
    let pmf : Fin s → Bool → ℝ := fun l x =>
      if eligAt ρ A k C X θ D s ch DFin l = true then
        let r := insRatio ρ A k C X θ D s ch DFin l
        if x = true then r / (1 + r) else 1 / (1 + r)
      else if x = true then 0 else 1
    have hsm := fin_supermartingale_le_one s (fun _ => Bool) pmf
      (fun l x => by
        dsimp [pmf]; split_ifs
        · exact div_nonneg (insRatio_nonneg ρ hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy ch DFin l)
            (by linarith [insRatio_nonneg ρ hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy ch DFin l])
        · exact div_nonneg zero_le_one
            (by linarith [insRatio_nonneg ρ hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy ch DFin l])
        · norm_num
        · norm_num)
      (fun l => by
        simp only [Fintype.sum_bool, pmf, ↓reduceIte, Bool.false_eq_true]; split_ifs
        · have hr := insRatio_nonneg ρ hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy ch DFin l
          field_simp [(show (1 : ℝ) + insRatio ρ A k C X θ D s ch DFin l ≠ 0 by linarith)]; ring
        · norm_num)
      (fun _ => δm) (fun _ => hδm0)
      (demBit ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp)
      (fun _ _ x => !x)
      (fun r hist hdem => by
        have hel : eligAt ρ A k C X θ D s ch DFin r = true := (of_decide_eq_true hdem).1
        simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
          zero_add, pmf, hel, one_div]
        refine inv_anti₀ (by linarith) ?_
        have hge := insRatio_ge_c1_mul_deltaL hpal hC hD hX hθ hθ1 hy2 hyH ch hel
        have hant : deltaL (s - 1) ≤ deltaL r.val := deltaL_antitone (by omega)
        have : δm ≤ c1Param A k C D * deltaL r.val :=
          mul_le_mul_of_nonneg_left hant (c1Param_pos A k C hD).le
        linarith)
    have hE_pos : 0 < Real.exp (c2Param A k C D * Real.sqrt (Real.sqrt (s : ℝ))) := Real.exp_pos _
    rw [show -c2Param A k C D * Real.sqrt (Real.sqrt (s : ℝ)) = -(c2Param A k C D * Real.sqrt (Real.sqrt (s : ℝ))) by ring,
      Real.exp_neg, ← one_div, le_div_iff₀ hE_pos, mul_comm, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun b _ => ?_) hsm
    have hpmf_nn : 0 ≤ ∏ l : Fin s, pmf l (b l) := Finset.prod_nonneg fun l _ => by
      dsimp [pmf]; split_ifs
      · exact div_nonneg (insRatio_nonneg ρ hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy ch DFin l)
          (by linarith [insRatio_nonneg ρ hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy ch DFin l])
      · exact div_nonneg zero_le_one
          (by linarith [insRatio_nonneg ρ hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy ch DFin l])
      · norm_num
      · norm_num
    rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hpmf_nn
    split_ifs with hbad
    · rw [mul_one]
      have hprod_eq : (∏ r : Fin s,
            if demBit ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp r (fun j => b ⟨j.val, by omega⟩) = true then
              if (!b r) = true then 1 + δm else 0
            else 1) =
          (1 + δm) ^ (Finset.univ.filter (fun r : Fin s => DemAt ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp b r)).card := by
        rw [← Finset.prod_const, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun r : Fin s => DemAt ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp b r)]
        have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin s => DemAt ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp b r),
            (if demBit ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp r (fun j => b ⟨j.val, by omega⟩) = true then
              if (!b r) = true then 1 + δm else 0 else 1) =
            ∏ _r ∈ Finset.univ.filter (fun r : Fin s => DemAt ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp b r), (1 + δm) := by
          refine Finset.prod_congr rfl fun r hr => ?_
          have hdm := (Finset.mem_filter.mp hr).2
          have hdb := (demBit_eq_decide_demAt ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp b r).mpr hdm
          have hbf := hbad.1 r hdm
          simp [hdb, hbf]
        have h2 : ∏ r ∈ Finset.univ.filter (fun r : Fin s => ¬ DemAt ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp b r),
            (if demBit ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp r (fun j => b ⟨j.val, by omega⟩) = true then
              if (!b r) = true then 1 + δm else 0 else 1) = 1 := by
          refine Finset.prod_eq_one fun r hr => ?_
          have hndm := (Finset.mem_filter.mp hr).2
          have hndb : ¬ demBit ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp r (fun j => b ⟨j.val, by omega⟩) = true :=
            fun h => hndm ((demBit_eq_decide_demAt ρ Q a Y A k C X θ D s ch DFin r₀ σ_supp b r).mp h)
          simp [hndb]
        rw [h1, h2, mul_one]
      rw [hprod_eq]; exact hthresh _ hbad.2
    · rw [mul_zero]; exact Finset.prod_nonneg fun r _ => by dsimp only; split_ifs <;> linarith
  calc _ ≤ ∑ DFin ∈ S_hi.powerset, insZWeight ρ A k C X θ D s ch S_hi DFin *
            Real.exp (-c2Param A k C D * Real.sqrt (Real.sqrt (s : ℝ))) :=
          Finset.sum_le_sum fun DFin hDF =>
            mul_le_mul_of_nonneg_left (hcond DFin hDF)
              (insZWeight_nonneg hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy ch DFin)
    _ = (∑ DFin ∈ S_hi.powerset, insZWeight ρ A k C X θ D s ch S_hi DFin) *
          Real.exp (-c2Param A k C D * Real.sqrt (Real.sqrt (s : ℝ))) := (Finset.sum_mul _ _ _).symm
    _ = Real.exp (-c2Param A k C D * Real.sqrt (Real.sqrt (s : ℝ))) := by
          rw [sum_insZWeight_eq_one hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy ch, one_mul]

/-- Equation `(8)` lifted to the full `(r₀, d, σ, props : Fin J)` space with `s ≤ start ≤ J`. -/
theorem badDemand_full_ref_prob_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Finset ℕ} {a : ℕ → ℤ}
    {Y F : ℕ} {A : ℝ} {k C X D s start J : ℕ} {θ z w₀ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hF : 1 ≤ F) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hs : 1 ≤ s) (hsst : s ≤ start) (hstJ : start ≤ J)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D J) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D J)
    (hw0 : 0 ≤ w₀) (hwy : w₀ ≤ yScale X θ D s)
    (ch : Fin J → Fin (HParam A k C)) :
    let S_hi := primesIoc w₀ (X : ℝ)
    let S_lo := primesIoc (Y : ℝ) z
    let IJ : Fin J → Finset ℕ := fun l => insInt ρ A k C X θ D l.val (ch l)
    let δJ : Fin J → ℝ := fun l => deltaL l.val
    let chs : Fin s → Fin (HParam A k C) := fun l => ch ⟨l.val, by omega⟩
    ∑ r₀ ∈ Finset.range F, ∑ d ∈ S_hi.powerset, ∑ σ ∈ patSet ρ S_lo, ∑ props ∈ propSpace ρ IJ,
      (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ * propProdWeight ρ IJ δJ props *
        (if BadDemandEvent ρ Q a Y A k C X θ D s chs
              (insState ρ A k C X θ D s chs (fun l => props ⟨l.val, by omega⟩) d) r₀
              (fillPat σ (foldFillFrom start props))
              (insBit ρ A k C X θ D s chs (fun l => props ⟨l.val, by omega⟩) d) then 1 else 0) ≤
    Real.exp (-c2Param A k C D * Real.sqrt (Real.sqrt (s : ℝ))) := by
  intro S_hi S_lo IJ δJ chs
  have hsJ : s ≤ J := hsst.trans hstJ
  have hysJ := yScale_antitone hX hθ hD hsJ
  have hys2 : 2 ≤ yScale X θ D s := hy2.trans hysJ
  have hysH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s := hyH.trans hysJ
  let I₁ : Fin s → Finset ℕ := fun r => IJ ⟨r.val, by omega⟩
  let I₂ : Fin (J - s) → Finset ℕ := fun r => IJ ⟨s + r.val, by omega⟩
  let δ₁ : Fin s → ℝ := fun r => δJ ⟨r.val, by omega⟩
  let δ₂ : Fin (J - s) → ℝ := fun r => δJ ⟨s + r.val, by omega⟩
  have hSlo1 : ∀ p ∈ S_lo, 1 ≤ p := fun _ hp => (prime_of_mem_primesIoc hp).one_le
  have hI₂1 : ∀ r : Fin (J - s), ∀ p ∈ I₂ r, 1 ≤ p := fun r p hp =>
    (insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH (show s + r.val < J by omega) (ch _) hp).1.one_le
  have hinner : ∀ (r₀ : ℕ) (σ : ℕ → Option ℕ),
      ∑ d ∈ S_hi.powerset, ∑ props ∈ propSpace ρ IJ,
        bernWeight S_hi d * propProdWeight ρ IJ δJ props *
          (if BadDemandEvent ρ Q a Y A k C X θ D s chs
                (insState ρ A k C X θ D s chs (fun l => props ⟨l.val, by omega⟩) d) r₀
                (fillPat σ (foldFillFrom start props))
                (insBit ρ A k C X θ D s chs (fun l => props ⟨l.val, by omega⟩) d) then 1 else 0) ≤
      Real.exp (-c2Param A k C D * Real.sqrt (Real.sqrt (s : ℝ))) := by
    intro r₀ σ
    have hrew : ∀ d ∈ S_hi.powerset,
        ∑ props ∈ propSpace ρ IJ,
          bernWeight S_hi d * propProdWeight ρ IJ δJ props *
            (if BadDemandEvent ρ Q a Y A k C X θ D s chs
                  (insState ρ A k C X θ D s chs (fun l => props ⟨l.val, by omega⟩) d) r₀
                  (fillPat σ (foldFillFrom start props))
                  (insBit ρ A k C X θ D s chs (fun l => props ⟨l.val, by omega⟩) d) then 1 else 0) =
        ∑ p₂ ∈ propSpace ρ I₂, propProdWeight ρ I₂ δ₂ p₂ *
          ∑ p₁ ∈ propSpace ρ I₁, bernWeight S_hi d * propProdWeight ρ I₁ δ₁ p₁ *
            (if BadDemandEvent ρ Q a Y A k C X θ D s chs
                  (insState ρ A k C X θ D s chs p₁ d) r₀
                  (fillPat σ (foldFill (fun r : Fin (J - start) => p₂ ⟨start - s + r.val, by omega⟩)))
                  (insBit ρ A k C X θ D s chs p₁ d) then 1 else 0) := by
      intro d _
      simp_rw [mul_assoc (bernWeight S_hi d), ← Finset.mul_sum]
      rw [sum_propSpace_split ρ hsJ IJ δJ]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₁ _ => ?_
      have hp1_eq : (fun l : Fin s => if h : l.val < s then p₁ ⟨l.val, h⟩ else p₂ ⟨l.val - s, by omega⟩) = p₁ := by
        funext l; simp [l.isLt]
      have hp2_eq : foldFillFrom start (fun r : Fin J => if h : r.val < s then p₁ ⟨r.val, h⟩ else p₂ ⟨r.val - s, by omega⟩) =
          foldFill (fun r : Fin (J - start) => p₂ ⟨start - s + r.val, by omega⟩) := by
        unfold foldFillFrom; congr 1; funext r
        have hn : ¬ (start + r.val < s) := by omega
        simp only [hn, ↓reduceDIte]; exact congrArg p₂ (Fin.ext (by dsimp; omega))
      rw [hp1_eq, hp2_eq]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    calc _ ≤ ∑ p₂ ∈ propSpace ρ I₂, propProdWeight ρ I₂ δ₂ p₂ *
              Real.exp (-c2Param A k C D * Real.sqrt (Real.sqrt (s : ℝ))) := by
            refine Finset.sum_le_sum fun p₂ _ => ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (badDemand_ref_prob_le hpal hC hD hX hs hθ hθ1 hys2 hysH hw0 hwy chs r₀ _)
              (propProdWeight_nonneg ρ hI₂1 (fun _ => (deltaL_pos _).le) (fun _ => deltaL_le_one _) p₂)
      _ = Real.exp (-c2Param A k C D * Real.sqrt (Real.sqrt (s : ℝ))) := by
            rw [← Finset.sum_mul, sum_propProdWeight_eq_one ρ hI₂1, one_mul]
  have hswap : ∀ r₀ ∈ Finset.range F,
      ∑ d ∈ S_hi.powerset, ∑ σ ∈ patSet ρ S_lo, ∑ props ∈ propSpace ρ IJ,
        (F : ℝ)⁻¹ * bernWeight S_hi d * patWeight ρ S_lo σ * propProdWeight ρ IJ δJ props *
          (if BadDemandEvent ρ Q a Y A k C X θ D s chs
                (insState ρ A k C X θ D s chs (fun l => props ⟨l.val, by omega⟩) d) r₀
                (fillPat σ (foldFillFrom start props))
                (insBit ρ A k C X θ D s chs (fun l => props ⟨l.val, by omega⟩) d) then 1 else 0) =
      (F : ℝ)⁻¹ * ∑ σ ∈ patSet ρ S_lo, patWeight ρ S_lo σ *
        ∑ d ∈ S_hi.powerset, ∑ props ∈ propSpace ρ IJ,
          bernWeight S_hi d * propProdWeight ρ IJ δJ props *
            (if BadDemandEvent ρ Q a Y A k C X θ D s chs
                  (insState ρ A k C X θ D s chs (fun l => props ⟨l.val, by omega⟩) d) r₀
                  (fillPat σ (foldFillFrom start props))
                  (insBit ρ A k C X θ D s chs (fun l => props ⟨l.val, by omega⟩) d) then 1 else 0) := by
    intro r₀ _
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun props _ => by ring
  rw [Finset.sum_congr rfl hswap]
  have hFr : (0 : ℝ) < F := Nat.cast_pos.mpr hF
  calc _ ≤ ∑ _r₀ ∈ Finset.range F, (F : ℝ)⁻¹ * ∑ σ ∈ patSet ρ S_lo, patWeight ρ S_lo σ *
            Real.exp (-c2Param A k C D * Real.sqrt (Real.sqrt (s : ℝ))) :=
          Finset.sum_le_sum fun r₀ _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hinner r₀ σ) (patWeight_nonneg ρ hSlo1 σ))
            (inv_nonneg.mpr hFr.le)
    _ = Real.exp (-c2Param A k C D * Real.sqrt (Real.sqrt (s : ℝ))) := by
          simp_rw [← Finset.sum_mul, sum_patWeight_eq_one ρ hSlo1, one_mul,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hFr.ne']

/-- Helper: `insState` and `insBit` satisfy `d = DFin \ erasedBefore I s b` and `eligAt` transfers from `IsGoodBlockAt`. -/
lemma isGoodBlockAt_imp_eligAt {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ w₀ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (hw0 : 0 ≤ w₀) (hwy : w₀ ≤ yScale X θ D s)
    {ch : Fin s → Fin (HParam A k C)} {props : Fin s → (ℕ → Option ℕ)} {d : Finset ℕ}
    (hd : d ⊆ primesIoc w₀ (X : ℝ)) {l : Fin s}
    (hgood : IsGoodBlockAt ρ A k C X θ D l.val (ch l) d) :
    let DFin := insState ρ A k C X θ D s ch props d
    let b := insBit ρ A k C X θ D s ch props d
    b l = false ∧ eligAt ρ A k C X θ D s ch DFin l = true := by
  intro DFin b
  obtain ⟨hDF, _, _, hec⟩ := insState_eraseCompatible hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy (ch := ch) (props := props) hd
  obtain ⟨_, _, _, hlt, _, hfb, _⟩ := insStateAux_invariants hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy (ch := ch) (props := props) hd s le_rfl
  have hel_d := hgood.2.1
  have hne : d ∩ insInt ρ A k C X θ D l.val (ch l) ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp hel_d.1)
  have hlr := hlt l l.isLt
  have hbl : b l = false := by
    cases hb : b l
    · rfl
    · dsimp only [b] at hb; rw [ite_eq_left hb] at hlr; exact absurd hlr.1 hne
  have hI_eq : DFin ∩ insInt ρ A k C X θ D l.val (ch l) = d ∩ insInt ρ A k C X θ D l.val (ch l) := by
    dsimp only [b] at hbl; rw [ite_eq_right (by simp [hbl])] at hlr; exact hlr
  have hsa := eraseCompatible_sameAbove_cut hpal hC hD hX hθ hθ1 hy2 hyH hec l
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := block_chain hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l)
  refine ⟨hbl, ?_⟩
  unfold eligAt; rw [decide_eq_true_eq, hI_eq, show DFin ∩ finBand X θ D l.val = d ∩ finBand X θ D l.val from hfb l]
  exact (isEligible_congr (by linarith) (by linarith)
    (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => by
      have hm := insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l) (Finset.mem_inter.mp hp).2
      exact ⟨hm.1, hm.2.2.2.1, hm.2.2.1⟩)
    (fun p hp => by
      have hm := (mem_primesIoc (by linarith) (by linarith)).mp (Finset.mem_inter.mp hp).2
      exact ⟨hm.1, hm.2.1, by linarith⟩)
    (fun p hp q hq => by
      have h1 := ((mem_primesIoc (by linarith) (by linarith)).mp (Finset.mem_inter.mp hp).2).2.2
      have h2 := (insInt_mem_bounds hpal hC hD hX hθ hθ1 hy2 hyH l.isLt (ch l) (Finset.mem_inter.mp hq).2).2.1
      exact_mod_cast h1.trans_lt h2)
    hsa).mp hel_d

/-- Deterministic inclusion `emitHigh ρ d = erasePat (erasedBefore I s b) (emitHigh ρ DFin)`. -/
lemma emitHigh_orig_eq_eraseBefore {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ} {k C X D s : ℕ} {θ w₀ : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy2 : 2 ≤ yScale X θ D s) (hyH : 4 * (HParam A k C : ℝ) ≤ yScale X θ D s)
    (hw0 : 0 ≤ w₀) (hwy : w₀ ≤ yScale X θ D s)
    {ch : Fin s → Fin (HParam A k C)} {props : Fin s → (ℕ → Option ℕ)} {d : Finset ℕ}
    (hd : d ⊆ primesIoc w₀ (X : ℝ)) :
    let I : Fin s → Finset ℕ := fun l => insInt ρ A k C X θ D l.val (ch l)
    let DFin := insState ρ A k C X θ D s ch props d
    let b := insBit ρ A k C X θ D s ch props d
    erasePat (erasedBefore I s b) (emitHigh ρ DFin) = emitHigh ρ d := by
  intro I DFin b
  obtain ⟨hDF, hd_eq, hb, _⟩ := insState_eraseCompatible hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy hd
  have hT_eq : erasedBefore I s b = erasedFrom I 0 b := by
    ext p; simp only [erasedBefore, erasedFrom, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Nat.zero_le]
    exact ⟨fun ⟨l, hl, hp⟩ => ⟨l, hl.2, hp⟩, fun ⟨l, hl, hp⟩ => ⟨l, ⟨l.isLt, hl⟩, hp⟩⟩
  rw [(eraseBefore_eraseCompatible hpal hC hD hX hθ hθ1 hy2 hyH hw0 hwy hDF hb s).2, hT_eq]
  exact congrArg (emitHigh ρ) hd_eq.symm

end Erdos25Kdyj4
