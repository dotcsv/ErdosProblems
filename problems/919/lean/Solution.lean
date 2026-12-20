module

public import Global919
public import Transfer919

/-!
# Erdős 919, second question

The ambient ordinal is the ordinal square of the second uncountable ordinal.
The quantifier on induced subgraphs is by inherited order type.
The separate question with chromatic cardinal ℵ₂ is not asserted here.
-/

public section

open Cardinal Ordinal
open scoped Cardinal Ordinal
universe u

namespace Erdos919

/-- The ℵ₁ question in Erdős, Problems and results in chromatic graph theory
(1969), p. 29. Matches Formal Conjectures, ErdosProblems/919.lean. -/
theorem erdos_919.variants.aleph_1 :
    ∃ G : SimpleGraph (ω_ 2 ^ 2 : Ordinal.{u}).ToType, G.chromaticCardinal = ℵ₁ ∧
      ∀ X : Set (ω_ 2 ^ 2 : Ordinal.{u}).ToType, typeLT X < ω_ 2 ^ 2 →
        (G.induce X).chromaticCardinal ≤ ℵ₀ := by
  obtain ⟨V, G, hV, hG, hsmall⟩ := cardinal_result.{u}
  exact transfer G hV hG hsmall

end Erdos919
