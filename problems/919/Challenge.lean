module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Erdős 919 · The ℵ₁ question for the ordinal square

The vertex set carries the order of ω₂ · ω₂. Smallness here means strictly
smaller inherited order type. A set may have cardinality ℵ₂ and still qualify.
The separate question with global chromatic number ℵ₂ is outside this claim.
-/

public section

open Cardinal Ordinal
open scoped Cardinal Ordinal
universe u

/-- The graph admits a proper colouring by ω₁ and none by ℕ, so its
chromatic number is exactly ℵ₁. Every subgraph of smaller order type,
including one obtained by deleting edges, admits a proper colouring by ℕ. -/
theorem Erdos919.all_subgraphs :
    ∃ G : SimpleGraph ((ω_ 2 : Ordinal.{u}) * (ω_ 2 : Ordinal.{u})).ToType,
      (∃ f : _ → (ω₁ : Ordinal.{u}).ToType, ∀ x y, G.Adj x y → f x ≠ f y) ∧
      (∀ f : _ → ℕ, ∃ x y, G.Adj x y ∧ f x = f y) ∧
      ∀ H : G.Subgraph, typeLT H.verts < ω_ 2 * ω_ 2 →
        ∃ f : H.verts → ℕ, ∀ x y : H.verts, H.Adj x y → f x ≠ f y := by
  sorry
