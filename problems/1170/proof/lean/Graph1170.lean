import Erdos1170
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# The complementary graph formulation of Erdős problem 1170

The statement follows the diagonal specialization in Formal Conjectures PR
[#4215](https://github.com/google-deepmind/formal-conjectures/pull/4215)
and the binary ordinal relation in
[#4195](https://github.com/google-deepmind/formal-conjectures/pull/4195).
We prove the equivalence for every target and also derive the expanded
negative statement directly from the unordered-pair witness.
-/

open Set Ordinal
noncomputable section
namespace Erdos1170

/-- A clique of order type `α` in one of two complementary graphs on omega two. -/
def graphArrow1170 (α : Ordinal.{0}) : Prop :=
  ∀ G H : SimpleGraph (Ordinal.omega 2).ToType, IsCompl G H →
    (∃ X, G.IsClique X ∧ typeLT X = α) ∨ (∃ X, H.IsClique X ∧ typeLT X = α)

/-- Assign the edges of colour zero to a simple graph. -/
private def zeroGraph (c : Pair1170 → Fin 2) : SimpleGraph L where
  Adj a b := ∃ h : a ≠ b, c ⟨{a, b}, Finset.card_pair h⟩ = 0
  symm := by
    constructor
    rintro a b ⟨h, he⟩
    refine ⟨h.symm, ?_⟩
    have e : (⟨{b, a}, Finset.card_pair h.symm⟩ : Pair1170) =
        ⟨{a, b}, Finset.card_pair h⟩ := Subtype.ext (Finset.pair_comm b a)
    exact (congrArg c e).trans he
  loopless := by
    constructor
    rintro a ⟨h, _⟩
    exact h rfl

/-- Any clique in the graph or its complement is homogeneous on all unordered pairs. -/
private theorem homogeneous_pairs {α : Ordinal.{0}} (h : graphArrow1170 α)
    (c : Pair1170 → Fin 2) :
    ∃ X : Set L, typeLT X = α ∧
      ∃ z : Fin 2, ∀ p : Pair1170, (↑p.val : Set L) ⊆ X → c p = z := by
  rcases h (zeroGraph c) (zeroGraph c)ᶜ isCompl_compl with ⟨X, hG, hX⟩ | ⟨X, hH, hX⟩
  · refine ⟨X, hX, 0, ?_⟩
    rintro ⟨p, hp⟩ sub
    obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp hp
    have ha : a ∈ X := sub (by simp)
    have hb : b ∈ X := sub (by simp)
    exact (hG ha hb hne).choose_spec
  · refine ⟨X, hX, 1, ?_⟩
    rintro ⟨p, hp⟩ sub
    obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp hp
    have ha : a ∈ X := sub (by simp)
    have hb : b ∈ X := sub (by simp)
    have hn := ((SimpleGraph.compl_adj (zeroGraph c) a b).mp (hH ha hb hne)).2
    have hn0 : c ⟨{a, b}, hp⟩ ≠ 0 := fun he => hn ⟨hne, he⟩
    change c ⟨{a, b}, hp⟩ = 1
    omega

/-- The two formulations agree for every ordinal target, including zero and one. -/
theorem graph_iff_arrow1170 (α : Ordinal.{0}) : graphArrow1170 α ↔ arrow1170 α := by
  classical
  refine ⟨homogeneous_pairs, ?_⟩
  intro h G H hc
  let c : L → L → ZMod 2 := fun a b => if G.Adj a b then 0 else 1
  obtain ⟨X, hx, z, hz⟩ := arrow1170_increasing h c
  have ho : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → c a b = z := by
    intro a ha b hb hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact hz _ ha _ hb hab
    · have e : c a b = c b a := by simp only [c, SimpleGraph.adj_comm G a b]
      exact e.trans (hz _ hb _ ha hba)
  by_cases h0 : z = 0
  · refine Or.inl ⟨X, ?_, hx⟩
    intro a ha b hb hne
    by_contra hn
    have h10 := (ho _ ha _ hb hne).trans h0
    simp [c, hn] at h10
  · refine Or.inr ⟨X, ?_, hx⟩
    intro a ha b hb hne
    have hn : ¬G.Adj a b := fun hadj =>
      h0 ((ho _ ha _ hb hne).symm.trans (if_pos hadj))
    have hsup : (G ⊔ H).Adj a b := by
      rw [hc.sup_eq_top, SimpleGraph.top_adj]
      exact hne
    exact ((SimpleGraph.sup_adj G H a b).mp hsup).resolve_left hn

/-- The explicit target fails for complementary graphs. -/
theorem graph_negative1170 : ¬ graphArrow1170 target1170 :=
  fun h => explicit_obstruction.2 ((graph_iff_arrow1170 _).mp h)

/-- The simultaneous assertion in the graph formulation, with all predicates expanded. -/
theorem graph_negative_expanded1170 :
    ¬ ∀ α : Ordinal.{0}, α < Ordinal.omega 2 →
      ∀ G H : SimpleGraph (Ordinal.omega.{0} 2).ToType, IsCompl G H →
        (∃ X, G.IsClique X ∧ typeLT X = α) ∨ (∃ X, H.IsClique X ∧ typeLT X = α) := by
  intro h
  obtain ⟨hlt, c, hc⟩ := witness_1170
  obtain ⟨X, hx, z, hz⟩ := homogeneous_pairs (h _ hlt) c
  obtain ⟨p, hp, hn⟩ := hc X hx z
  exact hn (hz p hp)

end Erdos1170
