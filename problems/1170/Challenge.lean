module

public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A negative partition relation at the second uncountable ordinal

Erdős problem 1170 asks whether every smaller ordinal can simultaneously be
a homogeneous order type for every two-colouring of unordered pairs from ω₂.
Here is one specific obstruction in the ambient mathematical universe.
The separate metamathematical interpretation in ZFC is outside the statement.
-/

public section

open Set Ordinal
namespace Erdos1170

/-- The ordinal δ = ω₁ · ω₁ + ω · ω is below ω₂. There is a two-colouring of
the two-element subsets of ω₂ such that for each subset of inherited order
type δ and each proposed constant colour, some pair in the subset has a
different colour. The arithmetic defining δ is ordinal arithmetic. -/
theorem witness_1170 :
    let I := (Ordinal.omega.{0} 2).ToType
    let δ := Ordinal.omega.{0} 1 * Ordinal.omega 1 + Ordinal.omega0 * Ordinal.omega0
    δ < Ordinal.omega 2 ∧
      ∃ c : {p : Finset I // p.card = 2} → Fin 2,
        ∀ X : Set I, typeLT X = δ → ∀ z : Fin 2,
          ∃ p : {p : Finset I // p.card = 2}, (↑p.val : Set I) ⊆ X ∧ c p ≠ z := by
  sorry

end Erdos1170
