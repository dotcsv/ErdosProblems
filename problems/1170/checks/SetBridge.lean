import Ordinals1170
import Mathlib.SetTheory.ZFC.Ordinal

open Ordinal Set
namespace SetBridge1170

abbrev V := ZFSet.{0}
noncomputable abbrev topOrd := (Ordinal.omega.{0} 2).toZFSet

-- A graph F enumerates a copy of A in L. The colour of x < y is
-- membership of the ordered pair in R. Values on x >= y are ignored.
def HomCopy (A L R F : V) : Prop :=
  (∀ i ∈ A, ∃! x : V, x ∈ L ∧ ZFSet.pair i x ∈ F) ∧
  ∃ b : Prop, ∀ i ∈ A, ∀ j ∈ A, i ∈ j →
    ∀ x ∈ L, ∀ y ∈ L, ZFSet.pair i x ∈ F → ZFSet.pair j y ∈ F →
      x ∈ y ∧ (ZFSet.pair x y ∈ R ↔ b)

-- M specifies which sets are available. For a transitive M containing
-- L, every element of L and of its elements is already in M.
def AllArrows (M : V → Prop) (L : V) : Prop :=
  ∀ A ∈ L, ∀ R : V, M R → R ⊆ ZFSet.prod L L → ∃ F : V, M F ∧ HomCopy A L R F

private theorem index {o : Ordinal.{0}} {x : V} (hx : x ∈ o.toZFSet) :
    ∃ a : Iio o, a.val.toZFSet = x := by
  obtain ⟨a,ha,e⟩ := Ordinal.mem_toZFSet_iff.mp hx
  exact ⟨⟨a,ha⟩,e⟩

private theorem inside {o : Ordinal.{0}} (a : Iio o) : a.val.toZFSet ∈ o.toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr a.property

theorem bad_relation :
    ∃ R : V, R ⊆ ZFSet.prod topOrd topOrd ∧
      ∀ F : V, ¬ HomCopy Erdos1170.target1170.toZFSet topOrd R F := by
  let L := Ordinal.omega.{0} 2
  let D := Erdos1170.target1170
  obtain ⟨_, c, _, split⟩ := Erdos1170.no_mono_copy
  let P : V → V → Prop := fun x y =>
    ∃ a b : Iio L, a.val.toZFSet = x ∧ b.val.toZFSet = y ∧ c a b = 0
  let R := ZFSet.pairSep P topOrd topOrd
  have colour (a b : Iio L) :
      ZFSet.pair a.val.toZFSet b.val.toZFSet ∈ R ↔ c a b = 0 := by
    constructor
    · intro h
      obtain ⟨x, _, y, _, e, u, v, hu, hv, hc⟩ := ZFSet.mem_pairSep.mp h
      obtain ⟨ex,ey⟩ := ZFSet.pair_inj.mp e
      have ea : a = u := Subtype.ext (Ordinal.toZFSet_injective (ex.trans hu.symm))
      have eb : b = v := Subtype.ext (Ordinal.toZFSet_injective (ey.trans hv.symm))
      exact ea.symm ▸ eb.symm ▸ hc
    · intro h
      exact ZFSet.mem_pairSep.mpr ⟨_,inside a,_,inside b,rfl,a,b,rfl,rfl,h⟩
  refine ⟨R, ?_, ?_⟩
  · intro p hp
    obtain ⟨x,hx,y,hy,e,_⟩ := ZFSet.mem_pairSep.mp hp
    exact ZFSet.mem_prod.mpr ⟨x,hx,y,hy,e⟩
  · rintro F ⟨tot,b,h⟩
    have vals (i : Iio D) : ∃ a : Iio L, ZFSet.pair i.val.toZFSet a.val.toZFSet ∈ F := by
      obtain ⟨x,⟨hx,he⟩,_⟩ := tot _ (inside i)
      obtain ⟨a,rfl⟩ := index hx
      exact ⟨a,he⟩
    choose f hf using vals
    have step (i j : Iio D) (hij : i < j) : f i < f j ∧ (c (f i) (f j) = 0 ↔ b) := by
      obtain ⟨e,g⟩ := h _ (inside i) _ (inside j)
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hij) _ (inside (f i)) _ (inside (f j)) (hf i) (hf j)
      exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mp e,(colour _ _).symm.trans g⟩
    have inc : StrictMono f := fun i j e => (step i j e).1
    by_cases hb : b
    · obtain ⟨i,j,hij,ne⟩ := split f inc 0
      exact ne ((step i j hij).2.mpr hb)
    · obtain ⟨i,j,hij,ne⟩ := split f inc 1
      have hz : c (f i) (f j) ≠ 0 := mt (step i j hij).2.mp hb
      omega

theorem missing_relation :
    ∃ R : V, R ⊆ ZFSet.prod topOrd topOrd ∧
      ∀ M : V → Prop, AllArrows M topOrd → ¬ M R := by
  obtain ⟨R,sub,bad⟩ := bad_relation
  refine ⟨R,sub,?_⟩
  intro M pos hr
  obtain ⟨F,_,hf⟩ := pos _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr Erdos1170.target1170_lt) R hr sub
  exact bad F hf

theorem full_negative (M : V → Prop) (full : ∀ R : V, R ⊆ ZFSet.prod topOrd topOrd → M R) :
    ¬ AllArrows M topOrd := by
  obtain ⟨R,sub,miss⟩ := missing_relation
  exact fun h => miss M h (full R sub)

theorem zfset_negative : ¬ AllArrows (fun _ => True) topOrd :=
  full_negative _ (fun _ _ => trivial)

#print axioms missing_relation
#print axioms zfset_negative
end SetBridge1170
