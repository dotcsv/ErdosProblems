module

public import Square1218

/-!
# The parameters of Erdős problem 1218

Formalization by OpenAI Codex. These are the first target and the
palette in the question of Erdős, Hajnal and Rado. GCH is used only at
ℵ_ω. Both results are conditional on additional combinatorial hypotheses.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace Erdos1218

theorem bloom_cof_mu : (ℵ_ ω : Cardinal.{0}).ord.cof = ℵ₀ := by
  rw [ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0]

theorem bloom_mu_singular : (ℵ_ ω : Cardinal.{0}).IsSingular := by
  refine ⟨aleph0_le_aleph _, ?_⟩
  rw [bloom_cof_mu]
  exact ne_of_lt (by simp)

theorem bloom_cof_lam :
    (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}).ord.cof = Order.succ (ℵ_ ω) := by
  rw [ord_aleph, cof_omega (isSuccLimit_omega _), cof_omega_add_one, succ_aleph]

theorem bloom_lam_singular : (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}).IsSingular := by
  refine ⟨aleph0_le_aleph _, ?_⟩
  rw [bloom_cof_lam, succ_aleph]
  apply ne_of_lt
  rw [aleph_lt_aleph, lt_omega_iff_card_lt]
  simp

/-- The diagonal hypothesis gives the desired negative relation at
the first singular parameters of the problem. -/
theorem bloom_of_traces (hg : ∀ a : Ordinal.{0}, 2 ^ ℵ_ a = ℵ_ (Order.succ a))
    (ht : TraceCondition (ℵ_ ω : Cardinal.{0}) (ℵ_ (ω_ (ω + 1)))) :
    Negative (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) ℵ₀ := by
  have he : (2 : Cardinal.{0}) ^ ℵ_ ω = Order.succ (ℵ_ ω) := by
    rw [hg, succ_aleph, Order.succ_eq_add_one]
  rw [← bloom_cof_mu]
  exact negative_of_traces bloom_mu_singular bloom_lam_singular bloom_cof_lam he ht

/-- Conditional answer to problem 1218 under GCH and either square
hypothesis. The zero target is λ, strictly below the vertex cardinal. -/
theorem bloom_of_square (hg : ∀ a : Ordinal.{0}, 2 ^ ℵ_ a = ℵ_ (Order.succ a))
    (hs : SquareWidth (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) (ℵ_ ω) ∨
      IndexedSquare (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) (ℵ_ ω)) :
    Negative (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) ℵ₀ := by
  apply bloom_of_traces hg
  rcases hs with h|h
  · exact h.traces bloom_mu_singular bloom_lam_singular bloom_cof_lam
  · exact h.traces bloom_mu_singular bloom_lam_singular bloom_cof_lam

end Erdos1218
