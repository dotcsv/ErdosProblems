module
public import Solution
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public section
open Cardinal Ordinal
open scoped Cardinal Ordinal
universe u
namespace Erdos919

/-- The original formulation for all subgraphs with explicit proper colourings. -/
theorem all_subgraphs :
    ∃ G : SimpleGraph ((ω_ 2 : Ordinal.{u}) * (ω_ 2 : Ordinal.{u})).ToType,
      (∃ f : _ → (ω₁ : Ordinal.{u}).ToType, ∀ x y, G.Adj x y → f x ≠ f y) ∧
      (∀ f : _ → ℕ, ∃ x y, G.Adj x y ∧ f x = f y) ∧
      ∀ H : G.Subgraph, typeLT H.verts < ω_ 2 * ω_ 2 →
        ∃ f : H.verts → ℕ, ∀ x y : H.verts, H.Adj x y → f x ≠ f y := by
  have hpow : (ω_ 2 ^ 2 : Ordinal.{u}) = ω_ 2 * ω_ 2 := by rw [pow_two]
  rw [← hpow]
  obtain ⟨G, h, hs⟩ := Erdos919.erdos_919.variants.aleph_1.{u}
  obtain ⟨⟨f⟩,hn⟩ := Erdos919.eq_aleph1_iff.mp h
  refine ⟨G, ⟨f, fun x y e => f.valid e⟩, ?_, ?_⟩
  · intro g
    by_contra! hb
    exact hn ⟨.mk g fun {x y} e => hb x y e⟩
  · intro H hH
    obtain ⟨c⟩ := Erdos919.le_aleph0_iff.mp (hs H.verts hH)
    exact ⟨c, fun _ _ e => c.valid (SimpleGraph.induce_adj.mpr e.adj_sub)⟩
#print axioms all_subgraphs
end Erdos919
