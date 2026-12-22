module
public import Solution

/-!
# Minimum size for an uncountably chromatic subgraph of EH(ω₂)

Here EH(ω₂) is the graph of functions from ω₂ to ℕ with edges between
functions which disagree on a tail. The map into EH and the evaluation
argument are classical (Erdős and Hajnal).
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set
open scoped Cardinal Ordinal
universe u
namespace Erdos919

def EH : SimpleGraph (Ix.{u} → ℕ) where
  Adj f g := ∃ a, ∀ x, a ≤ x → f x ≠ g x
  symm := by
    constructor
    rintro f g ⟨a,h⟩
    exact ⟨a, fun x hx => (h x hx).symm⟩
  loopless := by
    constructor
    rintro f ⟨a,h⟩
    exact h a le_rfl rfl

theorem EH_small (W : Set (Ix.{u} → ℕ)) (hW : #W ≤ ℵ₁) :
    (EH.induce W).chromaticCardinal ≤ ℵ₀ := by
  have ex (p : W × W) : ∃ a : Ix.{u}, EH.Adj p.1.val p.2.val →
      ∀ x, a ≤ x → p.1.val x ≠ p.2.val x := by
    by_cases h : EH.Adj p.1.val p.2.val
    · obtain ⟨a,ha⟩ := h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨Classical.arbitrary _, fun e => (h e).elim⟩
  choose t ht using ex
  have hprod : #(W × W) ≤ ℵ₁ := by
    rw [mk_prod, Cardinal.lift_id]
    exact (mul_le_mul' hW hW).trans (mul_eq_self (aleph0_le_aleph 1)).le
  obtain ⟨b,hb⟩ := bound_ix (s := range t) (mk_range_le.trans hprod)
  exact le_aleph0_iff.mpr ⟨.mk (fun f => f.val b) fun {f g} h =>
    ht (f,g) (SimpleGraph.induce_adj.mp h) b (hb _ (mem_range_self _)).le⟩

theorem EH_witness :
    ∃ W : Set (Ix.{u} → ℕ), #W = ℵ_ 2 ∧ ℵ₀ < (EH.induce W).chromaticCardinal := by
  obtain ⟨e⟩ := Cardinal.eq.mp (ix_card.trans vertex_card.symm : #Ix.{u} = #Vertex.{u})
  choose p hp using fun a : Ix.{u} =>
    Transfer.localColors graph e graph_small (Iio a)
  let F : Ix.{u} → Ix.{u} → ℕ := fun v a => if v < a then p a v else 0
  have edge {v w : Ix.{u}} (hvw : graph.Adj (e v) (e w)) : EH.Adj (F v) (F w) := by
    obtain ⟨a,ha⟩ := exists_gt (max v w)
    refine ⟨a, fun x hx => ?_⟩
    have hv : v < x := (le_max_left _ _).trans_lt (ha.trans_le hx)
    have hw : w < x := (le_max_right _ _).trans_lt (ha.trans_le hx)
    simp only [F, ite_eq_left hv, ite_eq_left hw]
    exact hp x (ix_init x) v hv w hw hvw
  have hbig : ℵ₀ < (EH.induce (range F)).chromaticCardinal := by
    by_contra! h
    obtain ⟨C⟩ := le_aleph0_iff.mp h
    apply graph_not_countable.{u}
    refine ⟨.mk (fun v => C ⟨F (e.symm v), mem_range_self _⟩) ?_⟩
    intro v w hvw
    apply C.valid
    apply SimpleGraph.induce_adj.mpr
    exact edge (by simpa using hvw)
  refine ⟨range F, le_antisymm (mk_range_le.trans ix_card.le) ?_, hbig⟩
  rw [← Transfer.succ_aleph_one, Order.succ_le_iff]
  exact lt_of_not_ge fun h => hbig.not_ge (EH_small _ h)

#print axioms EH_small
#print axioms EH_witness
end Erdos919
