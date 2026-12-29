import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Lattice

/-!
The local union argument for the triangular iteration. The copied
conditions in this file are already transported onto actual stages.
All tokens retain their stage as first component. There is no assumption
that two different labels at one stage are compatible.
-/
namespace Triangular474
open Set
universe u v w z

abbrev Assignment (X : Type u) (V : Type v) := Set (X × V)
variable {X : Type u} {V : Type v}
variable {I : Type w} {J : Type z}

/-- Exactly the labels at one stage. -/
def cell (p : Assignment X V) (x : X) : Set V := {v | (x,v) ∈ p}

@[simp] theorem cell_union (p q : Assignment X V) (x : X) :
    cell (p ∪ q) x = cell p x ∪ cell q x := rfl

structure Law (X : Type u) (V : Type v) where
  test : X → Set V → Assignment X V → Prop
  empty : ∀ x p, test x ∅ p
  mono : ∀ x s p q, p ⊆ q → test x s p → test x s q

variable {L : Law X V}

/-- The entries in p are legal in the presence of the base b.
No legality is required of entries belonging only to b. -/
def Supported (L : Law X V) (b p : Assignment X V) : Prop :=
  p.Finite ∧ ∀ x, L.test x (cell p x) (b ∪ p)

abbrev Legal (L : Law X V) (p : Assignment X V) := Supported L ∅ p

/-- Two assignments with a simultaneous extension on R. The extension
has no entries outside R and outside R at most one side is nonempty. -/
structure Piece (X : Type u) (V : Type v) where
  left : Assignment X V
  right : Assignment X V
  root : Assignment X V
  R : Set X
  common : ∀ x ∈ R, cell left x ⊆ cell root x ∧ cell right x ⊆ cell root x
  apart : ∀ x ∉ R, cell root x = ∅ ∧ (cell left x = ∅ ∨ cell right x = ∅)

def Piece.all (d : Piece X V) := d.left ∪ d.right ∪ d.root

theorem Piece.value (d : Piece X V) (x : X) :
    cell d.all x = cell d.left x ∨ cell d.all x = cell d.right x ∨
      cell d.all x = cell d.root x := by
  by_cases hx : x ∈ d.R
  · right; right
    rw [Piece.all, cell_union, cell_union]
    exact union_eq_self_of_subset_left (union_subset (d.common x hx).1 (d.common x hx).2)
  · obtain ⟨e, h | h⟩ := d.apart x hx
    · right; left
      simp only [Piece.all, cell_union, e, h, empty_union, union_empty]
    · left
      simp only [Piece.all, cell_union, e, h, union_empty]

theorem Piece.supported {d : Piece X V} {b : Assignment X V}
    (l : Supported L b d.left) (r : Supported L b d.right)
    (a : Supported L b d.root) : Supported L b d.all := by
  refine ⟨(l.1.union r.1).union a.1, ?_⟩
  intro x
  rcases d.value x with e | e | e
  · rw [e]
    exact L.mono _ _ _ _ (union_subset_union_right _ (fun _ h ↦
      Or.inl (Or.inl h))) (l.2 x)
  · rw [e]
    exact L.mono _ _ _ _ (union_subset_union_right _ (fun _ h ↦
      Or.inl (Or.inr h))) (r.2 x)
  · rw [e]
    exact L.mono _ _ _ _ (union_subset_union_right _ (fun _ h ↦ Or.inr h)) (a.2 x)

/-- The different positions and both destinations are bundled in I. -/
def patch (b : Assignment X V) (w : I → Assignment X V) :=
   b ∪ ⋃ i, w i

theorem base_le (b : Assignment X V) (w : I → Assignment X V) :
    b ⊆ patch b w := fun _ h ↦ Or.inl h

theorem column_le (b : Assignment X V) (w : I → Assignment X V) (i : I) :
    w i ⊆ patch b w := fun _ h ↦ Or.inr (mem_iUnion.mpr ⟨i,h⟩)

/-- At each destination the incoming column includes all old values.
The position sets may be larger than the domains of the columns. -/
structure Placement (b : Assignment X V) (w : I → Assignment X V) where
  loc : I → Set X
  unique : ∀ i j x, x ∈ loc i → x ∈ loc j → i = j
  inside : ∀ i x v, (x,v) ∈ w i → x ∈ loc i
  covers : ∀ i x, x ∈ loc i → cell b x ⊆ cell (w i) x

theorem patch_ok [Finite I] {b : Assignment X V} {w : I → Assignment X V}
    (loc : Placement b w) (hb : Legal L b)
    (hw : ∀ i, Supported L b (w i)) : Legal L (patch b w) := by
  refine ⟨hb.1.union (finite_iUnion (fun i ↦ (hw i).1)), ?_⟩
  intro x
  rw [empty_union]
  by_cases hx : ∃ i, x ∈ loc.loc i
  · obtain ⟨i,hi⟩ := hx
    have H : cell (patch b w) x = cell (w i) x := by
      apply Set.Subset.antisymm
      · intro v hv
        change (x,v) ∈ b ∪ ⋃ j, w j at hv
        rcases hv with a | a
        · exact loc.covers i x hi a
        · obtain ⟨j,hj⟩ := mem_iUnion.mp a
          have e := loc.unique i j x hi (loc.inside j x v hj)
          subst j
          exact hj
      · exact fun _ h ↦ column_le b w i h
    rw [H]
    exact L.mono _ _ _ _ (union_subset (base_le b w) (column_le b w i)) ((hw i).2 x)
  · have H : cell (patch b w) x = cell b x := by
      apply Set.Subset.antisymm
      · intro v hv
        change (x,v) ∈ b ∪ ⋃ j, w j at hv
        rcases hv with a | a
        · exact a
        · obtain ⟨j,hj⟩ := mem_iUnion.mp a
          exact False.elim (hx ⟨j,loc.inside j x v hj⟩)
      · exact fun _ h ↦ base_le b w h
    rw [H]
    have h := hb.2 x
    rw [empty_union] at h
    exact L.mono _ _ _ _ (base_le b w) h

/-- Each row carries its diagonal base. For that row's favourable
decisions the second component gives the prefix at any target j,
including the reverse direction. -/
structure Rule (X : Type u) (V : Type v) (J : Type z) where
  start : J → Assignment X V
  good : J → Set (Assignment X V × (J → Assignment X V))

def Hit (R : Rule X V J) (p q : Assignment X V) (i j : J) : Prop :=
  ∃ d ∈ R.good i, d.1 ⊆ p ∧ d.2 j ⊆ q

def Admits (R : Rule X V J) (p : Assignment X V) (u : Set J) : Prop :=
  u.Finite ∧ (∀ i ∈ u, R.start i ⊆ p) ∧
  ∀ i ∈ u, ∀ j ∈ u, i ≠ j → Hit R p p i j

variable {R : Rule X V J} {p q p' q' : Assignment X V} {i j : J}

theorem Hit.grow (h : Hit R p q i j) (a : p ⊆ p') (b : q ⊆ q') :
    Hit R p' q' i j := by
  obtain ⟨d,hd,m,n⟩ := h
  exact ⟨d,hd,m.trans a,n.trans b⟩

/-- All four kinds of pairs, including common vertices. -/
theorem merge_tags {u v : Set J} (a : Admits R p u) (b : Admits R q v)
    (e : p ⊆ p') (f : q ⊆ p')
    (c : ∀ i ∈ u \ v, ∀ j ∈ v \ u, Hit R p' p' i j)
    (d : ∀ i ∈ v \ u, ∀ j ∈ u \ v, Hit R p' p' i j) :
    Admits R p' (u ∪ v) := by
  refine ⟨a.1.union b.1, ?_, ?_⟩
  · rintro i (hi | hi)
    · exact (a.2.1 i hi).trans e
    · exact (b.2.1 i hi).trans f
  · intro i hi j hj ne
    by_cases iu : i ∈ u
    · by_cases ju : j ∈ u
      · exact (a.2.2 i iu j ju ne).grow e e
      · have jv : j ∈ v := hj.resolve_left ju
        by_cases iv : i ∈ v
        · exact (b.2.2 i iv j jv ne).grow f f
        · exact c i ⟨iu,iv⟩ j ⟨jv,ju⟩
    · have iv : i ∈ v := hi.resolve_left iu
      by_cases jv : j ∈ v
      · exact (b.2.2 i iv j jv ne).grow f f
      · have ju : j ∈ u := hj.resolve_right jv
        exact d i ⟨iv,iu⟩ j ⟨ju,jv⟩

theorem Piece.le_left (d : Piece X V) : d.left ⊆ d.all :=
  fun _ h ↦ Or.inl (Or.inl h)

theorem Piece.le_right (d : Piece X V) : d.right ⊆ d.all :=
  fun _ h ↦ Or.inl (Or.inr h)

/-- End of the two-tuple argument. The signs in the two lines are
encoded in the inputs of fwd and rev. We assume that the transported
pieces with the stated supports, tests and common restrictions have
already been obtained. Finiteness is part of the conclusion. -/
theorem amalgamate [Finite I] {u v : Set J}
    (b : Piece X V) (w : I → Piece X V)
    (bl : Legal L b.left) (br : Legal L b.right) (bc : Legal L b.root)
    (wl : ∀ a, Supported L b.all (w a).left)
    (wr : ∀ a, Supported L b.all (w a).right)
    (wc : ∀ a, Supported L b.all (w a).root)
    (loc : Placement b.all (fun a ↦ (w a).all))
    (l : Admits R b.left u) (r : Admits R b.right v)
    (fwd : ∀ i ∈ u \ v, ∀ j ∈ v \ u, ∃ a, Hit R b.left (w a).left i j)
    (rev : ∀ i ∈ v \ u, ∀ j ∈ u \ v, ∃ a, Hit R b.right (w a).right i j) :
    ∃ t, Legal L t ∧ b.left ⊆ t ∧ b.right ⊆ t ∧ Admits R t (u ∪ v) := by
  let W := fun a ↦ (w a).all
  have hb : Legal L b.all := Piece.supported bl br bc
  have hw : ∀ a, Supported L b.all (W a) :=
    fun a ↦ Piece.supported (wl a) (wr a) (wc a)
  have pl := b.le_left.trans (base_le b.all W)
  have pr := b.le_right.trans (base_le b.all W)
  refine ⟨patch b.all W, patch_ok loc hb hw, pl, pr, merge_tags l r pl pr ?_ ?_⟩
  · intro i hi j hj
    obtain ⟨a,ha⟩ := fwd i hi j hj
    exact ha.grow pl ((w a).le_left.trans (column_le b.all W a))
  · intro i hi j hj
    obtain ⟨a,ha⟩ := rev i hi j hj
    exact ha.grow pr ((w a).le_right.trans (column_le b.all W a))

#print axioms amalgamate
end Triangular474
