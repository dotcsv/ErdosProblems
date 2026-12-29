import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Lattice

/-!
The stationary last-point argument in omega.tex.
A club on the countable subsets of A is unbounded under inclusion
and closed under unions of increasing omega sequences.
-/
namespace Erdos70.LastPoint

open Set
universe u
variable {A : Type u}

structure Club (C : Set (Set A)) : Prop where
  small : ∀ M ∈ C, M.Countable
  unbounded : ∀ M : Set A, M.Countable → ∃ N ∈ C, M ⊆ N
  closed : ∀ f : ℕ → Set A, Monotone f → (∀ n, f n ∈ C) → (⋃ n, f n) ∈ C

def Stationary (W : Set (Set A)) : Prop :=
  ∀ C, Club C → ∃ M ∈ W, M ∈ C

def diagonal (C : A → Set (Set A)) : Set (Set A) :=
  {M | M.Countable ∧ ∀ a ∈ M, M ∈ C a}

theorem shift_union {s : ℕ → Set A} (hs : Monotone s) (k : ℕ) :
    (⋃ n, s (k + n)) = ⋃ n, s n := by
  apply Subset.antisymm
  · exact iUnion_subset fun n => subset_iUnion s (k + n)
  · exact iUnion_subset fun n => (hs (Nat.le_add_left n k)).trans
      (subset_iUnion (fun m => s (k + m)) n)

theorem diagonal_club (C : A → Set (Set A)) (hc : ∀ a, Club (C a)) :
    Club (diagonal C) := by
  classical
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · intro M hm
    have hex : ∀ (T : Set A) (a : A), ∃ N : Set A,
        T.Countable → N ∈ C a ∧ T ⊆ N := by
      intro T a
      by_cases h : T.Countable
      · obtain ⟨N,hn,ht⟩ := (hc a).unbounded T h
        exact ⟨N, fun _ => ⟨hn,ht⟩⟩
      · exact ⟨∅, fun hh => (h hh).elim⟩
    choose b hb using hex
    let grow (T : Set A) := T ∪ ⋃ a ∈ T, b T a
    let s (n : ℕ) : Set A := Nat.rec (motive := fun _ => Set A) M (fun _ T => grow T) n
    have step (n : ℕ) : s n ⊆ s (n+1) := subset_union_left
    have hs : Monotone s := monotone_nat_of_le_succ step
    have sm (n : ℕ) : (s n).Countable := by
      induction n with
      | zero => exact hm
      | succ n ih =>
        exact ih.union (ih.biUnion (t := fun a _ => b (s n) a)
          fun a _ => (hc a).small _ (hb _ _ ih).1)
    refine ⟨⋃ n, s n, ⟨countable_iUnion sm, ?_⟩, subset_iUnion s 0⟩
    intro a ha
    obtain ⟨k,hk⟩ := mem_iUnion.mp ha
    let f (n : ℕ) := b (s (k+n)) a
    have lower (n : ℕ) : s (k+n) ⊆ f n := (hb _ _ (sm _)).2
    have upper (n : ℕ) : f n ⊆ s (k+n+1) := by
      intro x hx
      exact Or.inr (mem_iUnion_of_mem a (mem_iUnion_of_mem
        (hs (Nat.le_add_right k n) hk) hx))
    have hf : Monotone f := monotone_nat_of_le_succ fun n =>
      (upper n).trans (lower (n+1))
    have heq : (⋃ n, f n) = ⋃ n, s n := by
      apply Subset.antisymm
      · exact iUnion_subset fun n => (upper n).trans (subset_iUnion s (k+n+1))
      · rw [← shift_union hs k]
        exact iUnion_subset fun n => (lower n).trans (subset_iUnion f n)
    rw [← heq]
    exact (hc a).closed f hf fun n => (hb _ _ (sm _)).1
  · intro f hf hfC
    refine ⟨countable_iUnion (fun n => (hfC n).1), ?_⟩
    intro a ha
    obtain ⟨k,hk⟩ := mem_iUnion.mp ha
    rw [← shift_union hf k]
    exact (hc a).closed (fun n => f (k+n))
      (fun _ _ h => hf (Nat.add_le_add_left h k))
      (fun n => (hfC _).2 a (hf (Nat.le_add_right k n) hk))

theorem cone_club (a : A) : Club {M : Set A | M.Countable ∧ a ∈ M} := by
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · exact fun M h => ⟨M ∪ {a}, ⟨h.union (countable_singleton a),
      Or.inr rfl⟩, subset_union_left⟩
  · exact fun _ _ h => ⟨countable_iUnion (fun n => (h n).1),
      mem_iUnion_of_mem 0 (h 0).2⟩

/-- Pressing down in a relational form. -/
theorem press {W : Set (Set A)} (hw : Stationary W) (bad : Set A → A → Prop)
    (pick : ∀ M ∈ W, ∃ q ∈ M, bad M q) :
    ∃ q, Stationary {M ∈ W | q ∈ M ∧ bad M q} := by
  classical
  by_contra h
  have hex : ∀ q, ∃ C, Club C ∧ ¬ ∃ M ∈ W, q ∈ M ∧ bad M q ∧ M ∈ C := by
    intro q
    by_contra hn
    apply h
    refine ⟨q, fun C hc => ?_⟩
    by_contra hmiss
    apply hn
    refine ⟨C,hc,?_⟩
    rintro ⟨M,hM,hq,hb,hcM⟩
    exact hmiss ⟨M,⟨hM,hq,hb⟩,hcM⟩
  choose C hc hmiss using hex
  obtain ⟨M,hm,hdiag⟩ := hw _ (diagonal_club C hc)
  obtain ⟨q,hq,hb⟩ := pick M hm
  exact hmiss q ⟨M,hm,hq,hb,hdiag.2 _ hq⟩

/-- The eligibility predicate includes the domain and height tests.
The response predicate includes membership of the height in the tail.
The block lemma is an explicit hypothesis. -/
theorem response_lemma (W : Set (Set A)) (eligible : Set A → A → Prop)
    (works : Set A → A → A → Prop)
    (block : ∀ q (S : Set (Set A)), S ⊆ W → Stationary S →
      (∀ M ∈ S, q ∈ M ∧ eligible M q) →
      ∃ r, Stationary {M ∈ S | works M q r}) :
    ¬ Stationary {M ∈ W | ∃ q ∈ M, eligible M q ∧
        ¬ ∃ r ∈ M, works M q r} := by
  intro hbad
  obtain ⟨q,hq⟩ := press hbad
    (fun M q => eligible M q ∧ ¬ ∃ r ∈ M, works M q r)
    (fun _ h => h.2)
  obtain ⟨r,hr⟩ := block q _ (fun _ h => h.1.1) hq
      (fun _ h => ⟨h.2.1,h.2.2.1⟩)
  obtain ⟨M,hm,hcone⟩ := hr _ (cone_club r)
  exact hm.1.2.2.2 ⟨r,hcone.2,hm.2⟩

#print axioms diagonal_club
#print axioms press
#print axioms response_lemma

end Erdos70.LastPoint
