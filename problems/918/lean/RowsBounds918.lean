module

public import Scale918
public import Data918

/-!
# Bounds for the row construction

At coordinate n we allow all points of levels below n, as well as
the entries already chosen. This leaves us free to change any lower
coordinate after the estimate at n has been secured.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918.Rows

def below (n : ℕ) : Set Point.{u} := {x | x.1 < n}

/-- At every level from N onwards, the tests can use all earlier levels
freely and any finite selection of entries from the entire row. -/
def FitsAbove (F : Finset Point.{u} → Seq.{u}) (a : Row.{u}) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ s : Finset Point, (s : Set Point) ⊆ below n ∪ entries a →
    ∃ i, F s n < a n i

theorem closed_init {n : ℕ} (b : Level.{u} n) : #(Iic b) ≤ ℵ_ (n : Ordinal) := by
  rw [← Order.lt_succ_iff, succ_aleph, ← level_card]
  exact mk_Iic_lt b (by simp [Level]) (by rw [level_card]; exact aleph0_le_aleph _)

theorem union_small {A : Type u} {S T : Set A} {o : Ordinal.{u}}
    (hs : #S ≤ ℵ_ o) (ht : #T ≤ ℵ_ o) : #(S ∪ T : Set A) ≤ ℵ_ o :=
  (mk_union_le S T).trans (add_le_of_le (aleph0_le_aleph _) hs ht)

theorem prod_small {A B : Type u} {o : Ordinal.{u}} (ha : #A ≤ ℵ_ o) (hb : #B ≤ ℵ_ o) :
    #(A × B) ≤ ℵ_ o := by
  rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_mul' ha hb).trans_eq (mul_eq_self (aleph0_le_aleph _))

private theorem below_card (n : ℕ) : #(below.{u} n) ≤ ℵ_ (n : Ordinal) := by
  induction n with
  | zero =>
    have h : below.{u} 0 = ∅ := by ext x; simp [below]
    simp [h]
  | succ n ih =>
    have h : below.{u} (n + 1) ⊆ below n ∪ range (@Sigma.mk ℕ Level.{u} n) := by
      rintro ⟨m, x⟩ (hm : m < n + 1)
      rcases (Nat.le_of_lt_succ hm).eq_or_lt with rfl|hlt
      · exact Or.inr ⟨x, rfl⟩
      · exact Or.inl hlt
    refine (mk_le_mk_of_subset h).trans (union_small (ih.trans ?_) (mk_range_le.trans ?_))
    · exact aleph_le_aleph.mpr (Nat.cast_le.mpr (Nat.le_succ _))
    · rw [level_card, Nat.cast_succ]

/-- A single bound for all finite tests using a prescribed small set. -/
theorem test_bound (F : Finset Point.{u} → Seq.{u}) (n : ℕ)
    {T : Set Point.{u}} (hT : #T ≤ ℵ_ (n : Ordinal)) :
    ∃ b : Level n, ∀ s : Finset Point, (s : Set Point) ⊆ below n ∪ T → F s n < b := by
  classical
  let U := below n ∪ T
  have hU : #(Finset U) ≤ ℵ_ (n : Ordinal) := by
    rcases finite_or_infinite U with h|h
    · exact (mk_le_aleph0_iff.mpr inferInstance).trans (aleph0_le_aleph _)
    · rw [mk_finset_of_infinite]
      exact union_small (below_card n) hT
  let v (s : Finset U) := F (s.map (Embedding.subtype (· ∈ U))) n
  have hv : #(range v) < ℵ_ ((n : Ordinal) + 1) :=
    (mk_range_le.trans hU).trans_lt (aleph_lt_aleph.mpr (lt_add_one _))
  obtain ⟨b, hb⟩ := exists_level_bound hv
  refine ⟨b, fun s hs => hb _ ⟨s.subtype (· ∈ U), ?_⟩⟩
  unfold v
  rw [Finset.subtype_map_of_mem (p := (· ∈ U)) (s := s) (fun x hx => hs hx)]

/-- A sequence cofinal below t. This allows successor cuts as well. -/
def Covers {n : ℕ} (e : ℕ → Level.{u} n) (t : Level n) : Prop :=
  (∀ j, e j < t) ∧ ∀ x < t, ∃ j, x ≤ e j

/-- Take the least strict upper bound of a countable orbit. No monotonicity
of the orbit is required. -/
theorem cut {n : ℕ} (r : Level.{u} n → Level n) :
    ∃ (t : Level n) (e : ℕ → Level n), Covers e t ∧ ∀ j, r (e j) < t := by
  let e (j : ℕ) := r^[j] (Classical.arbitrary _)
  have h : #(range e) < ℵ_ ((n : Ordinal) + 1) :=
    (le_aleph0_iff_set_countable.mpr (countable_range e)).trans_lt
      (aleph0_lt_aleph.mpr (bot_le.trans_lt (lt_add_one _)))
  obtain ⟨b, hb⟩ := exists_level_bound h
  obtain ⟨t, ht, hmin⟩ := wellFounded_lt.has_min {x | ∀ j, e j < x}
    ⟨b, fun j => hb _ (mem_range_self j)⟩
  refine ⟨t, e, ⟨ht, fun x hx => ?_⟩, fun j => ?_⟩
  · by_contra! h'
    exact hmin x h' hx
  · simpa only [e, iterate_succ_apply'] using ht (j+1)

/-- Finitely many points are captured together before the cut. -/
theorem capture {n : ℕ} {e : ℕ → Level.{u} n} {t : Level n} (hc : Covers e t)
    (Y : Level n → Set Point.{u}) (hm : Monotone Y) (s : Finset Point)
    (hs : ∀ x ∈ s, ∃ b < t, x ∈ Y b) : ∃ j, (s : Set Point) ⊆ Y (e j) := by
  have hd : DirectedOn (fun i j => Y i ⊆ Y j) (Iio t) :=
    fun x hx y hy => ⟨max x y, max_lt (mem_Iio.mp hx) (mem_Iio.mp hy),
      hm (le_max_left ..), hm (le_max_right ..)⟩
  have hsub : (s : Set Point) ⊆ ⋃ b ∈ Iio t, Y b := by
    intro x hx
    obtain ⟨b, hb, hx⟩ := hs x hx
    exact mem_iUnion₂.mpr ⟨b, hb, hx⟩
  obtain ⟨x, hx, h⟩ := hd.exists_mem_subset_of_finset_subset_biUnion ⟨_, hc.1 0⟩ hsub
  obtain ⟨j, hj⟩ := hc.2 x hx
  exact ⟨j, h.trans (hm hj)⟩

end Erdos918.Rows
