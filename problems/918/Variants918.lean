module

public import Basics918
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# The wording about subgraphs

Transferring the upper bound to arbitrary subgraphs. For comparison, the
literal equality in the 1969 printing fails even for induced subgraphs.
The equality variants were already known, see the accompanying NOTICE.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

theorem on_subgraphs {V : Type u} {G : SimpleGraph V}
    (h : ∀ W : Set V, #W ≤ ℵ_ ω → (G.induce W).chromaticCardinal ≤ ℵ₀)
    (H : G.Subgraph) (hH : #H.verts ≤ ℵ_ ω) : H.coe.chromaticCardinal ≤ ℵ₀ := by
  obtain ⟨c⟩ := le_aleph0_iff.mp (h H.verts hH)
  exact le_aleph0_iff.mpr ⟨.mk c (fun e => c.valid (SimpleGraph.induce_adj.mpr (H.adj_sub e)))⟩

/-- With the global colour bound fixed, there is a much larger independent
set than one would get by trying the pigeonhole principle at the singular size. -/
theorem independent {V : Type u} (G : SimpleGraph V)
    (hV : #V = ℵ_ (ω + 1)) (hG : G.chromaticCardinal = ℵ₁) :
    ∃ W : Set V, #W = ℵ_ ω ∧ (G.induce W).chromaticCardinal ≤ 1 := by
  obtain ⟨c⟩ := le_aleph1_iff.mp hG.le
  obtain ⟨e⟩ := Cardinal.eq.mp (ix_card.trans hV.symm)
  let S (i : (ω₁ : Ordinal.{u}).ToType) := {x : Ix | c (e x) = i}
  have hall : IsCofinal (⋃ i, S i) := fun x => ⟨x, mem_iUnion.mpr ⟨c (e x),rfl⟩,le_rfl⟩
  have hk : #((ω₁ : Ordinal.{u}).ToType) < Order.cof Ix.{u} := by
    rw [ix_cof]
    simp
    simpa using (Ordinal.natCast_lt_omega0.{u} 1).le
  obtain ⟨i,hi⟩ := isCofinal_of_isCofinal_iUnion hall hk
  have big : ℵ_ ω ≤ #(S i) := by
    refine le_trans ?_ (Order.cof_le hi)
    rw [ix_cof]
    simp
  obtain ⟨U,hU,hsize⟩ := le_mk_iff_exists_subset.mp big
  have eq (x : e '' U) : c x.val = i := by
    obtain ⟨y,hy,he⟩ := x.property
    rw [← he]
    exact hU hy
  refine ⟨e '' U, (mk_image_eq e.injective).trans hsize, ?_⟩
  let f : (G.induce (e '' U)).Coloring PUnit.{u+1} :=
    .mk (fun _ => PUnit.unit) (fun {x y} h =>
      (c.valid (SimpleGraph.induce_adj.mp h) ((eq x).trans (eq y).symm)).elim)
  exact csInf_le (OrderBot.bddBelow _) ⟨_, mk_punit, ⟨f⟩⟩

theorem erdos_918.variants.eq_aleph_0.parts.ii :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (W : Set V) (_ : #W = ℵ_ ω), (G.induce W).chromaticCardinal = ℵ₀ := by
  rintro ⟨V,G,hV,hG,h⟩
  obtain ⟨W,hW,hd⟩ := independent G hV hG
  exact one_lt_aleph0.not_ge ((h W hW).symm.le.trans hd)

theorem erdos_918.variants.eq_aleph_0_all_subgraphs.parts.ii :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (H : G.Subgraph) (_ : #H.verts = ℵ_ ω), H.coe.chromaticCardinal = ℵ₀ := by
  rintro ⟨V,G,hV,hG,h⟩
  apply erdos_918.variants.eq_aleph_0.parts.ii.{u}
  refine ⟨V,G,hV,hG,fun W hW => ?_⟩
  rw [SimpleGraph.induce_eq_coe_induce_top]
  exact h _ hW

end Erdos918
