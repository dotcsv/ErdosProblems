module

public import Solution

/-!
# Check the universe-polymorphic statement with the chromatic cardinal unfolded
and derive it again in terms of proper colour functions alone.
-/

public section

open Cardinal Ordinal
open scoped Cardinal Ordinal
universe u

example :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧
      sInf {κ : Cardinal | ∃ (C : Type u) (_ : #C = κ), Nonempty (G.Coloring C)} = ℵ₁ ∧
      ∀ (W : Set V) (_ : #W = ℵ_ ω),
        sInf {κ : Cardinal | ∃ (C : Type u) (_ : #C = κ), Nonempty ((G.induce W).Coloring C)}
        ≤ ℵ₀ := Erdos918.erdos_918.parts.ii

/-- Explicit version, including all subgraphs of every smaller size. -/
theorem Erdos918.direct :
    ∃ (V : Type u) (G : SimpleGraph V), Cardinal.mk V = Cardinal.aleph (Ordinal.omega0 + 1) ∧
      (∃ f : V → (ω₁ : Ordinal.{u}).ToType, ∀ x y, G.Adj x y → f x ≠ f y) ∧
      (∀ f : V → ℕ, ∃ x y, G.Adj x y ∧ f x = f y) ∧
      ∀ H : G.Subgraph, Cardinal.mk H.verts ≤ Cardinal.aleph Ordinal.omega0 →
        ∃ f : H.verts → ℕ, ∀ x y : H.verts, H.Adj x y → f x ≠ f y := by
  obtain ⟨V,G,hv,hg,hs⟩ := Erdos918.result.{u}
  obtain ⟨⟨f⟩,hn⟩ := Erdos918.eq_aleph1_iff.mp hg
  refine ⟨V,G,hv,⟨f,fun _ _ h => f.valid h⟩,?_,?_⟩
  · intro g
    by_contra! he
    exact hn ⟨.mk g fun {x y} e => he x y e⟩
  · intro H hH
    obtain ⟨c⟩ := Erdos918.le_aleph0_iff.mp (hs H hH)
    exact ⟨c, fun _ _ e => c.valid e⟩

#print axioms Erdos918.erdos_918.parts.ii
#print axioms Erdos918.erdos_918.variants.all_subgraphs.parts.ii
#print axioms Erdos918.result
#print axioms Erdos918.direct
#print axioms Erdos918.small_case
#print axioms Erdos918.large_case
#print axioms Erdos918.erdos_918.variants.eq_aleph_0.parts.ii
#print axioms Erdos918.erdos_918.variants.eq_aleph_0_all_subgraphs.parts.ii
