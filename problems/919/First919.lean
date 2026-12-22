module
public import Solution

/-!
# The known equivalence for the first question in Erdős 919

This is an independent proof of the transfer attributed to Manan Gupta.
No consistency results or unconditional witness for chromatic number ℵ₂
are asserted here. This file is separate from the proof of the ℵ₁ question.
-/

public section
open Cardinal Ordinal Set
open scoped Cardinal Ordinal
universe u
namespace Erdos919
namespace Transfer

theorem square_card : #T.{u} = ℵ_ 2 := by
  rw [Cardinal.mk_congr coords, mk_prod, Cardinal.lift_id, cardK,
      mul_eq_self (aleph0_le_aleph 2)]

theorem frequent_ht (f : K.{u} → Ht.{u}) :
    ∃ n, ∀ b : K.{u}, ∃ s, b ≤ s ∧ f s = n := by
  have hc : IsCofinal (⋃ n, {s : K.{u} | f s = n}) := by
    intro s
    exact ⟨s, mem_iUnion.mpr ⟨f s, rfl⟩, le_rfl⟩
  obtain ⟨n,hn⟩ := isCofinal_of_isCofinal_iUnion hc
    (by rw [ht_card, ix_cof]; exact a12)
  exact ⟨n, fun b => by obtain ⟨s,hs,hbs⟩ := hn b; exact ⟨s,hbs,hs⟩⟩

theorem chromatic_two {V : Type u} (G : SimpleGraph V) (e : K.{u} ≃ V)
    (hG : G.chromaticCardinal = ℵ_ 2) : (graph G e).chromaticCardinal = ℵ_ 2 := by
  apply le_antisymm
  · rw [← square_card]
    exact csInf_le (OrderBot.bddBelow _)
      ⟨T, rfl, ⟨.mk id fun h => (graph G e).ne_of_adj h⟩⟩
  · rw [← succ_aleph_one, Order.succ_le_iff]
    by_contra! h
    obtain ⟨D⟩ := le_aleph1_iff.mp h
    choose n hn using fun a : K.{u} => frequent_ht (fun s => D (point a s))
    apply a12.not_ge
    rw [← hG]
    apply le_aleph1_iff.mpr
    refine ⟨.mk (fun v => n (e.symm v)) ?_⟩
    intro v w hvw
    obtain ⟨s, hs, hvs⟩ := hn (e.symm v) (e.symm w)
    obtain ⟨t, ht, hwt⟩ := hn (e.symm w) (e.symm v)
    have hadj : (graph G e).Adj (point (e.symm v) s) (point (e.symm w) t) := by
      simp only [graph, coords_point, Equiv.apply_symm_apply]
      refine ⟨hvw, ?_⟩
      rcases lt_or_gt_of_ne (e.symm.injective.ne hvw.ne) with h | h
      · exact Or.inl ⟨h, hs⟩
      · exact Or.inr ⟨h, ht⟩
    exact fun h => D.valid hadj (hvs.trans (h.trans hwt.symm))

end Transfer

theorem erdos_919.variants.iff_erdos_918_i :
    (∃ G : SimpleGraph (ω_ 2 ^ 2 : Ordinal.{u}).ToType, G.chromaticCardinal = ℵ_ 2 ∧
      ∀ X : Set (ω_ 2 ^ 2 : Ordinal.{u}).ToType, typeLT X < ω_ 2 ^ 2 →
        (G.induce X).chromaticCardinal ≤ ℵ₀) ↔
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ 2 ∧ G.chromaticCardinal = ℵ_ 2 ∧
      ∀ (W : Set V) (_ : #W = ℵ₁), (G.induce W).chromaticCardinal ≤ ℵ₀ := by
  constructor
  · rintro ⟨G, hG, hs⟩
    refine ⟨Transfer.T, G, Transfer.square_card, hG, ?_⟩
    intro W hW
    apply hs
    by_contra! h
    have hc := Ordinal.card_le_card h
    rw [← Cardinal.mk_toType, Transfer.square_card, card_type, hW] at hc
    exact a12.not_ge hc
  · rintro ⟨V, G, hV, hG, hs⟩
    obtain ⟨e⟩ := Cardinal.eq.mp (Transfer.cardK.trans hV.symm)
    refine ⟨Transfer.graph G e, Transfer.chromatic_two G e hG, Transfer.short G e ?_⟩
    intro W hW
    rcases hW.eq_or_lt with he | hl
    · exact hs W he
    · have hc : Countable W := Cardinal.mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp hl)
      obtain ⟨f,hf⟩ := Countable.exists_injective_nat W
      exact le_aleph0_iff.mpr ⟨.mk f fun h => hf.ne h.ne⟩

#print axioms Erdos919.erdos_919.variants.iff_erdos_918_i
end Erdos919
