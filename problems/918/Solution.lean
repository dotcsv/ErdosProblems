module

public import Global918
public import Large918
public import Guess918
public import Rows918
public import Variants918

/-!
# Countable chromatic incompactness at ℵ_{ω+1}

Theorem 'result' gives a single graph for every cardinality ≤ ℵ_ω.
The two final statements have exactly the types of the induced and
arbitrary subgraph formulations in Formal Conjectures, problem 918(ii).
There is no hypothesis on cardinal arithmetic.
-/

public section

open Cardinal Ordinal
open scoped Cardinal Ordinal
universe u
namespace Erdos918

theorem small_case (hd : SmallDom.{u}) : Goal.{u} :=
  Levels.of_rich (rich_of_small guessing hd)

theorem result :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ H : G.Subgraph, #H.verts ≤ ℵ_ ω → H.coe.chromaticCardinal ≤ ℵ₀ := by
  have h : Goal.{u} := by
    by_cases hd : SmallDom.{u}
    · exact small_case hd
    · exact large_case hd
  obtain ⟨V, G, hV, hG, hs⟩ := h
  exact ⟨V, G, hV, hG, on_subgraphs hs⟩

theorem erdos_918.parts.ii :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (W : Set V) (_ : #W = ℵ_ ω), (G.induce W).chromaticCardinal ≤ ℵ₀ := by
  obtain ⟨V, G, hV, hG, hs⟩ := result.{u}
  refine ⟨V, G, hV, hG, fun W hW => ?_⟩
  rw [SimpleGraph.induce_eq_coe_induce_top]
  exact hs _ hW.le

theorem erdos_918.variants.all_subgraphs.parts.ii :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
    ∀ (H : G.Subgraph) (_ : #H.verts = ℵ_ ω), H.coe.chromaticCardinal ≤ ℵ₀ := by
  obtain ⟨V, G, hV, hG, hs⟩ := result.{u}
  exact ⟨V, G, hV, hG, fun H hH => hs H hH.le⟩

end Erdos918
