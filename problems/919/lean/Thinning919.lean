module

public import Graph919

/-!
# Stabilizing the finite data in a coloring
The two applications of pressing down use different orders. Each row first
gives a stationary set of heights with one finite list. We then fix that list
on a stationary set of rows.
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos919

theorem thin_count {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (hc : Order.cof A ≠ ℵ₀) {S : Set A} (hs : IsStationary S)
    (R : A → ℕ × ℕ → Prop) (hR : ∀ a ∈ S, ∃ z, R a z) :
    ∃ z, IsStationary {a | a ∈ S ∧ R a z} := by
  apply (isStationary_iUnion_iff_of_countable hc).mp
  apply hs.mono
  intro a ha
  obtain ⟨z, hz⟩ := hR a ha
  exact mem_iUnion.mpr ⟨z, ha, hz⟩

/-- Fodor's lemma, once per entry in the fixed finite list. -/
theorem thin_list {A : Type u} [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A]
    (hc : Order.cof A ≠ ℵ₀) {S : Set A} (hs : IsStationary S)
    (g : A → ℕ → A) (n : ℕ) (hg : ∀ a ∈ S, ∀ i < n, g a i < a) :
    ∃ T ⊆ S, IsStationary T ∧ ∀ a ∈ T, ∀ b ∈ T, ∀ i < n, g a i = g b i := by
  induction n with
  | zero => exact ⟨S, Subset.rfl, hs, fun _ _ _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨U, hU, hu, he⟩ := ih fun a ha i hi => hg a ha i (Nat.lt_succ_of_lt hi)
    obtain ⟨v, hv⟩ := exists_isStationary_preimage_singleton (f := fun a => g a n) hc hu
      (fun a ha => hg a (hU ha) n n.lt_succ_self)
    refine ⟨_, inter_subset_left.trans hU, hv, ?_⟩
    intro a ha b hb i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact he a ha.1 b hb.1 i hi
    · exact (show g a i = v from ha.2).trans (show g b i = v from hb.2).symm

/-- A common color at two tags differing at the indicated position. -/
def PairAt (f : Vertex.{u} → ℕ) (r : Cell.{u}) (z : ℕ × ℕ) : Prop :=
  ∃ p q : Ht.{u}, f (r,p) = z.1 ∧ f (r,q) = z.1 ∧
    tag p z.2 = false ∧ tag q z.2 = true

theorem pair_exists (f : Vertex.{u} → ℕ) (r : Cell.{u}) : ∃ z, PairAt f r z := by
  have h : ¬ Injective (fun p => f (r,p)) := by
    intro e
    have hc := mk_le_aleph0_iff.mpr e.countable
    rw [ht_card] at hc
    exact aleph0_lt_aleph_one.not_ge hc
  unfold Injective at h
  push Not at h
  obtain ⟨p,q,he,hpq⟩ := h
  have hdiff : ∃ l, tag p l ≠ tag q l := by
    by_contra! h'
    exact hpq (tag.injective (funext h'))
  obtain ⟨l,hl⟩ := hdiff
  cases hp : tag p l <;> cases hq : tag q l
  · exact (hl (hp.trans hq.symm)).elim
  · exact ⟨(f (r,p),l), p, q, rfl, he.symm, hp, hq⟩
  · exact ⟨(f (r,p),l), q, p, he.symm, rfl, hq, hp⟩
  · exact (hl (hp.trans hq.symm)).elim

structure RowData (f : Vertex.{u} → ℕ) (a : Ix.{u}) (z : ℕ × ℕ)
    (C : Set Ht.{u}) : Prop where
  large : IsStationary C
  good : ∀ c ∈ C, Good (a,c)
  pair : ∀ c ∈ C, PairAt f (a,c) z
  agree : ∀ c ∈ C, ∀ d ∈ C, ∀ i < z.2, entry (a,c) i = entry (a,d) i

theorem row_data (f : Vertex.{u} → ℕ) {x a : Ix.{u}} (h : x < a) :
    ∃ z C, RowData f a z C := by
  obtain ⟨z, hz⟩ := thin_count ht_unc (good_heights h) (fun c => PairAt f (a,c))
    (fun c _ => pair_exists f (a,c))
  obtain ⟨C, hC, hc, he⟩ := thin_list ht_unc hz
    (fun c i => idx a (entry (a,c) i)) z.2 (fun _ ha i _ => (entry_mem ha.1 i).2)
  refine ⟨z, C, hc, fun _ h' => (hC h').1, fun _ h' => (hC h').2, ?_⟩
  intro c hc' d hd' i hi
  exact idx_inj (entry_mem (hC hc').1 i).1 (entry_mem (hC hd').1 i).1 (he c hc' d hd' i hi)

structure Pattern (f : Vertex.{u} → ℕ) (z : ℕ × ℕ)
    (J : Set Ix.{u}) (C : Ix.{u} → Set Ht.{u}) : Prop where
  rows : IsStationary J
  data : ∀ a ∈ J, RowData f a z (C a)
  agree : ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ C a, ∀ d ∈ C b, ∀ i < z.2,
    entry (a,c) i = entry (b,d) i

theorem pattern_exists (f : Vertex.{u} → ℕ) : ∃ z J C, Pattern f z J C := by
  classical
  let x : Ix.{u} := Classical.arbitrary _
  obtain ⟨z, hz⟩ := thin_count ix_unc (IsClub.isStationary ix_unc (isClub_Ioi x))
    (fun a z => ∃ C, RowData f a z C) (fun _ h => row_data f h)
  let I := {a : Ix.{u} | x < a ∧ ∃ C, RowData f a z C}
  have e (a : Ix.{u}) : ∃ C c, a ∈ I → RowData f a z C ∧ c ∈ C := by
    by_cases ha : a ∈ I
    · obtain ⟨C, hC⟩ := ha.2
      obtain ⟨c, hc⟩ := hC.large.nonempty
      exact ⟨C, c, fun _ => ⟨hC,hc⟩⟩
    · exact ⟨∅, Classical.arbitrary _, fun h => (ha h).elim⟩
  choose C t h using e
  obtain ⟨J, hJ, hj, he⟩ := thin_list ix_unc (S := I) hz
    (fun a i => entry (a,t a) i) z.2 (fun a ha i _ =>
      (entry_mem ((h a ha).1.good _ (h a ha).2) i).1)
  refine ⟨z, J, C, hj, fun a ha => (h a (hJ ha)).1, ?_⟩
  intro a ha b hb c hc d hd i hi
  obtain ⟨ra, hta⟩ := h a (hJ ha)
  obtain ⟨rb, htb⟩ := h b (hJ hb)
  exact (ra.agree c hc _ hta i hi).trans
    ((he a ha b hb i hi).trans (rb.agree _ htb d hd i hi))

end Erdos919
