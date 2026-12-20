module

public import Thinning919
public import Local919

/-!
# A monochromatic edge in any countable coloring
For a fixed pattern the union at one height must be unbounded. A bounded
subfamily already has uncountable union and a later countable set misses
some member of that union.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos919

namespace Pattern
variable {f : Vertex.{u} → ℕ} {z : ℕ × ℕ}
  {J : Set Ix.{u}} {C : Ix.{u} → Set Ht.{u}}

def covered (J : Set Ix.{u}) (C : Ix.{u} → Set Ht.{u}) (c : Ht.{u}) : Set Ix.{u} :=
  {x | ∃ a ∈ J, c ∈ C a ∧ x ∈ pts (a,c)}

theorem high_union (h : Pattern f z J C) : ∃ c, IsCofinal (covered J C c) := by
  have hall : IsCofinal (⋃ c, covered J C c) := by
    intro x
    obtain ⟨a, ha, hxa⟩ := h.rows (isClub_Ioi x)
    obtain ⟨c, hc, he⟩ := (h.data a ha).large (isClub_Ioi (idx a x))
    exact ⟨x, mem_iUnion.mpr ⟨c, a, ha, hc, hxa, he⟩, le_rfl⟩
  apply isCofinal_of_isCofinal_iUnion hall
  rw [ht_card, ix_cof]
  exact a12

theorem crossing (h : Pattern f z J C) :
    ∃ a ∈ J, ∃ b ∈ J, ∃ c ∈ C a, ∃ d ∈ C b, c < d ∧
      (∃ y ∈ pts (b,d), ∀ x ∈ pts (a,c), x < y) ∧ ¬ pts (a,c) ⊆ pts (b,d) := by
  obtain ⟨c, hc⟩ := h.high_union
  have hu : ℵ₁ ≤ #(covered J C c) := by
    apply le_trans _ (Order.cof_le hc)
    rw [ix_cof]
    exact a12.le
  obtain ⟨A,hA,hs⟩ := le_mk_iff_exists_subset.mp hu
  have pick (x : A) : ∃ a ∈ J, c ∈ C a ∧ x.val ∈ pts (a,c) := hA x.property
  choose row hr using pick
  obtain ⟨y, hy⟩ := bound_ix (s := range row) (mk_range_le.trans hs.le)
  obtain ⟨b,hb,hyb⟩ := h.rows (isClub_Ioi y)
  obtain ⟨d, hd, hg⟩ := (h.data b hb).large (isClub_Ioi (max c (idx b y)))
  change max c (idx b y) < d at hg
  obtain ⟨hcd, hed⟩ := max_lt_iff.mp hg
  have hn : ¬ A ⊆ pts (b,d) := by
    intro hsub
    have hw := le_aleph0_iff_set_countable.mpr ((pts_count _).mono hsub)
    rw [hs] at hw
    exact aleph0_lt_aleph_one.not_ge hw
  obtain ⟨x,hx,hout⟩ := not_subset.mp hn
  let t : A := ⟨x,hx⟩
  obtain ⟨ha,hca,hxa⟩ := hr t
  refine ⟨row t, ha, b, hb, c, hca, d, hd, hcd, ⟨y, ⟨hyb,hed⟩, ?_⟩, ?_⟩
  · exact fun w hw => hw.1.trans (hy _ (mem_range_self t))
  · exact fun hsub => hout (hsub hxa)

theorem monochromatic (h : Pattern f z J C) :
    ∃ v w, graph.Adj v w ∧ f v = f w := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hcd,hy,hn⟩ := h.crossing
  obtain ⟨p,_,hp,_,hp0,_⟩ := (h.data a ha).pair c hc
  obtain ⟨_,q,_,hq,_,hq1⟩ := (h.data b hb).pair d hd
  refine ⟨((a,c),p), ((b,d),q), Or.inl ?_, hp.trans hq.symm⟩
  refine ⟨(h.data a ha).good c hc, (h.data b hb).good d hd, hcd, hy, hn,
    z.2, ?_, h.agree a ha b hb c hc d hd⟩
  exact fun e => Bool.false_ne_true (hp0.symm.trans (e.trans hq1))

end Pattern

theorem graph_not_countable : ¬ Nonempty (graph.{u}.Coloring ℕ) := by
  rintro ⟨f⟩
  obtain ⟨z,J,C,h⟩ := pattern_exists (fun v => f v)
  obtain ⟨v,w,e,he⟩ := h.monochromatic
  exact f.valid e he

theorem graph_chromatic : graph.{u}.chromaticCardinal = ℵ₁ :=
  eq_aleph1_iff.mpr ⟨le_aleph1_iff.mp graph_le, graph_not_countable⟩

/-- Cardinal form, with exact size and chromatic cardinal. -/
theorem cardinal_result :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ 2 ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ W : Set V, #W ≤ ℵ₁ → (G.induce W).chromaticCardinal ≤ ℵ₀ :=
  ⟨Vertex, graph, vertex_card, graph_chromatic, graph_small⟩

end Erdos919
