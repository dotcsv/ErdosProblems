module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Erdős 918(ii) · Countable colourings below ℵ_{ω+1}

The graph has exactly ℵ_{ω+1} vertices. The local bound applies to every
subgraph with at most ℵ_ω vertices, even when some edges have been omitted.
This concerns only the second question. No GCH assumption is made.
-/

public section

open Cardinal Ordinal
open scoped Cardinal Ordinal
universe u

/-- There is a proper colouring by ω₁, while every assignment of natural
numbers to the vertices gives some edge equal colours. Thus the chromatic
number is exactly ℵ₁. Each allowed subgraph has a proper colouring by ℕ. -/
theorem Erdos918.direct :
    ∃ (V : Type u) (G : SimpleGraph V), Cardinal.mk V = Cardinal.aleph (Ordinal.omega0 + 1) ∧
      (∃ f : V → (ω₁ : Ordinal.{u}).ToType, ∀ x y, G.Adj x y → f x ≠ f y) ∧
      (∀ f : V → ℕ, ∃ x y, G.Adj x y ∧ f x = f y) ∧
      ∀ H : G.Subgraph, Cardinal.mk H.verts ≤ Cardinal.aleph Ordinal.omega0 →
        ∃ f : H.verts → ℕ, ∀ x y : H.verts, H.Adj x y → f x ≠ f y := by
  sorry
