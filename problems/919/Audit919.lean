module

public import Solution

public section

open Cardinal Ordinal
open scoped Cardinal Ordinal

universe u

/-- Independent spelling of the question from Formal Conjectures, with the exact
definition of the chromatic cardinal unfolded at both occurrences. -/
example :
    ∃ G : SimpleGraph (ω_ 2 ^ 2 : Ordinal.{u}).ToType,
      sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)} = ℵ₁ ∧
      ∀ X : Set (ω_ 2 ^ 2 : Ordinal.{u}).ToType, typeLT X < ω_ 2 ^ 2 →
        sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ),
          Nonempty ((G.induce X).Coloring C)} ≤ ℵ₀ :=
  Erdos919.erdos_919.variants.aleph_1

#print axioms Erdos919.cardinal_result
#print axioms Erdos919.transfer
#print axioms Erdos919.erdos_919.variants.aleph_1
