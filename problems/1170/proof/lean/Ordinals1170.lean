import Erdos1170

/-!
# Independent checks on the ordinal and the domain of the colouring

We exhibit a copy of the target in omega two and a configuration to which
the rectangle obstruction applies. We also transport the colouring to the
actual initial segment of ordinals and test it on every increasing copy.
-/

open Set Ordinal
noncomputable section
namespace Erdos1170

private theorem range_type1170 {δ : Ordinal.{0}} (f : δ.ToType → L) (hf : StrictMono f) :
    typeLT (Set.range f) = δ :=
  (Ordinal.type_eq.mpr ⟨(hf.orderIso f).symm.toRelIsoLT⟩).trans (Ordinal.type_toType _)

/-- The target occurs as an inherited order, and the rectangle hypotheses are realizable. -/
theorem nonvacuity :
    (∃ X : Set L, typeLT X = target1170) ∧
    (∃ S : Set L, ¬ Small S ∧ ∃ T : ℕ → ℕ → L, Tower T ∧ ∀ a ∈ S, a < T 0 0) := by
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp
    ((Ordinal.type_toType target1170).trans_le
      (target1170_lt.le.trans_eq (Ordinal.type_toType (Ordinal.omega 2)).symm))
  let f : target1170.ToType → L := fun x => e x
  have h : StrictMono f := fun _ _ h => e.map_rel_iff.mpr h
  have hx := range_type1170 f h
  refine ⟨⟨_, hx⟩, ?_⟩
  obtain ⟨b⟩ := blocks1170 hx.ge
  refine ⟨_, notSmall_blocks1170 b.H b.row b.sep, b.T, b.tower, ?_⟩
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact b.between i j 0 0

/-- The obstruction lies strictly above the fixed side in the Foreman–Hajnal relation. -/
theorem stronger_target :
    Ordinal.omega.{0} 1 * Ordinal.omega 1 + 1 < target1170 := by
  apply add_lt_add_right
  exact one_lt_omega0.trans ((mul_one Ordinal.omega0).symm.trans_lt
    (mul_lt_mul_of_pos_left one_lt_omega0 omega0_pos))

/-- On the ordinals below omega two, one symmetric two-colouring is nonconstant
on the increasing pairs of every strictly increasing copy of the target. -/
theorem no_mono_copy :
    let κ₂ := Ordinal.omega.{0} 2
    let δ := Ordinal.omega.{0} 1 * Ordinal.omega 1 + Ordinal.omega0 * Ordinal.omega0
    δ < κ₂ ∧ ∃ c : Iio κ₂ → Iio κ₂ → Fin 2, (∀ a b, c a b = c b a) ∧
      ∀ f : Iio δ → Iio κ₂, StrictMono f →
        ∀ z : Fin 2, ∃ a b, a < b ∧ c (f a) (f b) ≠ z := by
  obtain ⟨hd, c, hc⟩ := witness_1170
  let e : Iio (Ordinal.omega.{0} 2) ≃o L := Ordinal.ToType.mk
  let d : Iio target1170 ≃o target1170.ToType := Ordinal.ToType.mk
  let k : L → L → Fin 2 := fun a b =>
    if h : a ≠ b then c ⟨{a, b}, Finset.card_pair h⟩ else 0
  have ksymm : ∀ x y, k x y = k y x := by
    intro x y
    by_cases h : x = y
    · rw [h]
    · dsimp [k]
      rw [dif_pos h, dif_pos (Ne.symm h)]
      exact congrArg c (Subtype.ext (Finset.pair_comm _ _))
  refine ⟨hd, fun x y => k (e x) (e y), fun x y => ksymm _ _, ?_⟩
  intro f hf z
  let g : target1170.ToType → L := fun i => e (f (d.symm i))
  have hg : StrictMono g := e.strictMono.comp (hf.comp d.symm.strictMono)
  obtain ⟨⟨p, hp⟩, hsub, hbad⟩ := hc _ (range_type1170 g hg) z
  obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp hp
  obtain ⟨i, hi⟩ := hsub (show x ∈ (↑({x, y} : Finset L) : Set L) from by simp)
  obtain ⟨j, hj⟩ := hsub (show y ∈ (↑({x, y} : Finset L) : Set L) from by simp)
  have hbad' : k (g i) (g j) ≠ z := by
    rw [hi, hj]
    dsimp [k]
    rw [dif_pos hne]
    exact hbad
  have hij : i ≠ j := by
    intro h
    exact hne (hi.symm.trans ((congrArg g h).trans hj))
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨d.symm i, d.symm j, d.symm.strictMono h, hbad'⟩
  · exact ⟨d.symm j, d.symm i, d.symm.strictMono h, fun he => hbad' ((ksymm _ _).trans he)⟩

end Erdos1170
