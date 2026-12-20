/-
Source declarations from Formal Conjectures, eba4bb653e77d345ced35adab1a25d20ca460701.
Copyright 2025 The Formal Conjectures Authors. Apache License 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Only the namespace, metadata, imports and proof terms differ from the original questions.
-/
module
public import Erdos918

@[expose] public section
namespace FC918
universe u
open scoped Cardinal Ordinal

#print SimpleGraph.chromaticCardinal

theorem chromaticCardinal_unfold (V : Type u) (G : SimpleGraph V) :
    G.chromaticCardinal =
      sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)} := rfl

#print axioms FC918.chromaticCardinal_unfold

theorem erdos_918.parts.ii :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (W : Set V) (_ : #W = ℵ_ ω), (G.induce W).chromaticCardinal ≤ ℵ₀ := Erdos918.erdos_918.parts.ii.{u}
#print axioms FC918.erdos_918.parts.ii

theorem erdos_918.variants.all_subgraphs.parts.ii :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
    ∀ (H : G.Subgraph) (_ : #H.verts = ℵ_ ω), H.coe.chromaticCardinal ≤ ℵ₀ := Erdos918.erdos_918.variants.all_subgraphs.parts.ii.{u}
#print axioms FC918.erdos_918.variants.all_subgraphs.parts.ii

theorem erdos_918.variants.eq_aleph_0.parts.ii :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (W : Set V) (_ : #W = ℵ_ ω), (G.induce W).chromaticCardinal = ℵ₀ := Erdos918.erdos_918.variants.eq_aleph_0.parts.ii.{u}
#print axioms FC918.erdos_918.variants.eq_aleph_0.parts.ii

theorem erdos_918.variants.eq_aleph_0_all_subgraphs.parts.ii :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (H : G.Subgraph) (_ : #H.verts = ℵ_ ω), H.coe.chromaticCardinal = ℵ₀ := Erdos918.erdos_918.variants.eq_aleph_0_all_subgraphs.parts.ii.{u}
#print axioms FC918.erdos_918.variants.eq_aleph_0_all_subgraphs.parts.ii

end FC918
end
