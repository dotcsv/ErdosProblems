module

public import Basics919

/-!
# Countable sets with binary tags
A cell consists of a row and a height. Empty or nonclosed cells contribute
only isolated vertices. The edge test uses a bit at which the tags differ.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos919

abbrev Cell := Ix.{u} × Ht.{u}
abbrev Vertex := Cell.{u} × Ht.{u}

theorem vertex_card : #Vertex.{u} = ℵ_ 2 := by
  simp only [Vertex, Cell, mk_prod, Cardinal.lift_id, ix_card, ht_card]
  rw [mul_eq_left (aleph0_le_aleph _) a12.le (aleph_pos _).ne',
    mul_eq_left (aleph0_le_aleph _) a12.le (aleph_pos _).ne']

/-- Inverse on the range of the indexing map, arbitrary elsewhere. -/
def back (a : Ix.{u}) (s : Ht.{u}) : Ix.{u} := by
  classical
  exact if h : ∃ x, x < a ∧ idx a x = s then h.choose else Classical.arbitrary _

theorem back_idx {a x : Ix.{u}} (h : x < a) : back a (idx a x) = x := by
  have he : ∃ y, y < a ∧ idx a y = idx a x := ⟨x, h, rfl⟩
  rw [back, dite_eq_left he]
  exact idx_inj he.choose_spec.1 h he.choose_spec.2

def pts (r : Cell.{u}) : Set Ix.{u} := {z | z < r.1 ∧ idx r.1 z < r.2}

theorem pts_count (r : Cell.{u}) : (pts r).Countable := by
  apply ((ht_init r.2).image (back r.1)).mono
  intro z hz
  exact ⟨idx r.1 z, hz.2, back_idx hz.1⟩

def Good (r : Cell.{u}) : Prop :=
  (pts r).Nonempty ∧
    ∀ y ∈ pts r, ∀ z < y, idx y z < r.2 → z ∈ pts r

theorem good_heights {a x : Ix.{u}} (hx : x < a) :
    IsStationary {c : Ht.{u} | Good (a,c)} := by
  let F : Ht.{u} → Ht.{u} → Ht.{u} :=
    fun i j => idx a (back (back a i) j)
  have hc : IsClub {c : Ht.{u} | ∀ i < c, ∀ j < c, F i j < c} := by
    apply IsClub.diag (f := fun i => {c | ∀ j < c, F i j < c}) ht_unc
    intro i
    exact IsClub.diag (f := fun j => Ioi (F i j)) ht_unc (fun j => isClub_Ioi _)
  refine (IsClub.isStationary ht_unc (hc.inter_Ioi (idx a x))).mono ?_
  intro c hc'
  refine ⟨⟨x, hx, hc'.2⟩, ?_⟩
  intro y hy z hz hj
  have hy' : y < a := hy.1
  have h := hc'.1 (idx a y) hy.2 (idx y z) hj
  dsimp only [F] at h
  rw [back_idx hy', back_idx hz] at h
  exact ⟨hz.trans hy', h⟩

/-- Enumerate each nonempty set, allowing repetition. -/
def entry (r : Cell.{u}) : ℕ → Ix.{u} := by
  classical
  exact if h : (pts r).Nonempty then ((pts_count r).exists_eq_range h).choose
    else fun _ => Classical.arbitrary _

theorem entries {r : Cell.{u}} (h : Good r) : pts r = range (entry r) := by
  rw [entry, dite_eq_left h.1]
  exact ((pts_count r).exists_eq_range h.1).choose_spec

theorem entry_mem {r : Cell.{u}} (h : Good r) (i : ℕ) : entry r i ∈ pts r := by
  rw [entries h]
  exact mem_range_self i

/-- A directed witness to an edge. -/
structure Step (v w : Vertex.{u}) : Prop where
  left : Good v.1
  right : Good w.1
  higher : v.1.2 < w.1.2
  above : ∃ y ∈ pts w.1, ∀ z ∈ pts v.1, z < y
  outside : ¬ pts v.1 ⊆ pts w.1
  bit : ∃ l : ℕ, tag v.2 l ≠ tag w.2 l ∧ ∀ i < l, entry v.1 i = entry w.1 i

def graph : SimpleGraph Vertex.{u} where
  Adj v w := Step v w ∨ Step w v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => lt_irrefl v.1.2 (h.elim Step.higher Step.higher)⟩

theorem graph_le : graph.{u}.chromaticCardinal ≤ ℵ₁ := by
  apply le_aleph1_iff.mpr
  refine ⟨.mk (fun v => v.1.2) ?_⟩
  intro v w h
  exact h.elim (fun e => e.higher.ne) (fun e => e.higher.ne')

end Erdos919
