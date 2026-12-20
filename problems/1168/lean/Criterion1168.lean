module

public import Triples1168
public import Split1168
public import Growth1168
public import Projection1168

/-!
# A sufficient condition for the negative relation in Erdős problem 1168
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace Erdos1168

/-- The condition is pointwise domination on infinitely many levels
by a single member of a catalogue of size at most ℵ_{ω+1}. -/
theorem cover_of_lowCharacter (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) (h : LowCharacter) :
    ∃ H : Ix → Envelope, Covers H := by
  obtain ⟨U, hu, hb⟩ := h
  by_cases hr : IsRegularizing U
  · exact covers_of_power hu hb hr (power_of_smallDom hc (dom_of_regular hu hb hr hc))
  · exact covers_of_irregular hu hb hr

/-- A uniform ultrafilter on ℵ_ω with a base of size at most ℵ_{ω+1}
modulo sets of size less than ℵ_ω suffices. No strong limit assumption. -/
theorem erdos_1168_of_low_character (h : LowCharacter) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  rcases negative_or_small with hn|hc
  · exact hn
  · obtain ⟨_, hh⟩ := cover_of_lowCharacter hc h
    exact negative_of_cover hh

/-- Transport the conclusion to the universe-polymorphic statement. -/
theorem lift_negative.{u} (h : Negative) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{u}) := by
  intro H
  apply h
  unfold CardinalCountableColorRamsey at H ⊢
  rw [ord_aleph] at H ⊢
  let V := (ω_ (ω+1) : Ordinal.{u}).ToType
  have he : Nonempty (V ≃ Ix) := by
    apply Cardinal.lift_mk_eq'.mp
    simp [V]
  obtain ⟨e⟩ := he
  intro col
  rcases H (col ∘ Sym2.map e) with ⟨A, hzero, hcard⟩ | ⟨n, x, y, z, a, b, c, i, j, k⟩
  · refine Or.inl ⟨e '' A, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact hzero x hx y hy (fun h => hxy (congrArg e h))
    · apply Cardinal.lift_inj.{0,u}.mp
      rw [mk_image_eq_of_injOn_lift e A e.injective.injOn, hcard]
      simp
  · exact Or.inr ⟨n, e x, e y, e z, e.injective.ne a, e.injective.ne b, e.injective.ne c,
      i, j, k⟩

/-- The conclusion has the universe parameter of the source formulation. -/
theorem conditional_1168 (h : LowCharacter) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1)) :=
  lift_negative (erdos_1168_of_low_character h)

end Erdos1168
