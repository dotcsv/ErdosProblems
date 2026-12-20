module

public import Words1170
public import Colour1170
public import Order1170

/-!
# The negative answer to the simultaneous ordinal partition question

The statement below is in the ambient mathematical universe. The two cases
of the continuum hypothesis are discharged here. There are no consistency
or large-cardinal hypotheses.
-/

@[expose] public section

open Set Cardinal Ordinal
noncomputable section
namespace Erdos1170

/-- Under CH there is a two-colouring with no monochromatic rectangle
formed by an initial part of type at least omega one squared, followed by
omega many increasing omega blocks. -/
theorem rectangle_obstruction (ch : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ c, NoRect c := by
  obtain ⟨D⟩ := scheme_exists ch
  obtain ⟨W⟩ := words_exist
  exact ⟨Colour.colour D W, Colour.no_rectangle D W⟩

/-- The specific ordinal is smaller than omega two and the arrow fails. -/
theorem explicit_obstruction :
    target1170 < Ordinal.omega 2 ∧ ¬ arrow1170 target1170 :=
  ⟨target1170_lt, negative1170 rectangle_obstruction⟩

/-- The simultaneous positive assertion is false. -/
theorem erdos_1170 : ¬ ∀ α < Ordinal.omega.{0} 2, arrow1170 α :=
  erdos1170 rectangle_obstruction

/-- The obstruction with all mathematical abbreviations expanded. -/
theorem witness_1170 :
    let I := (Ordinal.omega.{0} 2).ToType
    let δ := Ordinal.omega.{0} 1 * Ordinal.omega 1 + Ordinal.omega0 * Ordinal.omega0
    δ < Ordinal.omega 2 ∧
      ∃ c : {p : Finset I // p.card = 2} → Fin 2,
        ∀ X : Set I, typeLT X = δ → ∀ z : Fin 2,
          ∃ p : {p : Finset I // p.card = 2}, (↑p.val : Set I) ⊆ X ∧ c p ≠ z := by
  have h := explicit_obstruction.2
  unfold arrow1170 at h
  push Not at h
  exact ⟨target1170_lt, h⟩

end Erdos1170
