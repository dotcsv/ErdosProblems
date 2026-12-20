module

public import Basics918

/-!
# Cardinal estimates and binary labels shared by the two graphs
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

theorem point_card_le : #Point.{u} ≤ ℵ_ ω := by
  rw [Point, mk_sigma]
  refine (sum_le_lift_mk_mul_iSup.{0,u} _).trans ?_
  rw [mk_nat, Cardinal.lift_aleph0]
  refine (mul_le_mul' (aleph0_le_aleph ω) ?_).trans_eq (mul_eq_self (aleph0_le_aleph ω))
  apply ciSup_le'
  intro n
  rw [level_card, aleph_le_aleph]
  simp

/-- Every countable coloring of a row has two labels of one color
whose bits, in the indicated order, are zero and one at some position. -/
theorem tag_pair (c : Ht.{u} → ℕ) :
    ∃ (p q : Ht.{u}) (l : ℕ), c p = c q ∧ tag p l = false ∧ tag q l = true := by
  have hc : ¬ Injective c := by
    intro h
    have hm := mk_le_aleph0_iff.mpr h.countable
    rw [ht_card] at hm
    exact aleph0_lt_aleph_one.not_ge hm
  obtain ⟨p, q, he, hne⟩ := not_injective_iff.mp hc
  have hbit : ¬ ∀ i, tag p i = tag q i :=
    fun h => hne (tag.injective (funext h))
  obtain ⟨l, hl⟩ := not_forall.mp hbit
  cases hp : tag p l <;> cases hq : tag q l
  · exact (hl (hp.trans hq.symm)).elim
  · exact ⟨p, q, l, he, hp, hq⟩
  · exact ⟨q, p, l, he.symm, hq, hp⟩
  · exact (hl (hp.trans hq.symm)).elim

end Erdos918
