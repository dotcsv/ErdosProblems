module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.OrderIsoNat

/-!
# Exact and almost bases of an ultrafilter
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace FilterCharacter

universe u
variable {α : Type u}

/-- All members have the cardinality of the underlying set. -/
def Uniform (D : Ultrafilter α) : Prop := ∀ A ∈ D, #A = #α

/-- Almost containment allows fewer points than the cardinality of the
domain, even when those points are unbounded. -/
def Almost (D : Ultrafilter α) (B : Set (Set α)) : Prop :=
  (∀ b ∈ B, b ∈ D) ∧ ∀ A ∈ D, ∃ b ∈ B, #(b \ A : Set α) < #α

def Exact (D : Ultrafilter α) (B : Set (Set α)) : Prop :=
  (∀ b ∈ B, b ∈ D) ∧ ∀ A ∈ D, ∃ b ∈ B, b ⊆ A

def character (D : Ultrafilter α) : Cardinal.{u} :=
  sInf {κ | ∃ B, Exact D B ∧ #B = κ}

def almostCharacter (D : Ultrafilter α) : Cardinal.{u} :=
  sInf {κ | ∃ B, Almost D B ∧ #B = κ}

abbrev Init (κ : Cardinal.{u}) := κ.ord.ToType

theorem init_card (κ : Cardinal.{u}) : #(Init κ) = κ := mk_ord_toType _

theorem init_small {κ : Cardinal.{u}} (i : Init κ) : #(Iio i) < κ := by
  have h := mk_Iio_lt i (by simp [Init])
  exact h.trans_eq (init_card _)

def indexCard {κ : Cardinal.{u}} (i : Init κ) : Cardinal.{u} := i.toOrd.val.card

theorem indexCard_lt {κ : Cardinal.{u}} (i : Init κ) : indexCard i < κ :=
  lt_ord.mp i.toOrd.property

theorem has_index {κ ν : Cardinal.{u}} (h : ν < κ) :
    ∃ i : Init κ, indexCard i = ν := by
  refine ⟨ToType.mk ⟨ν.ord, ord_lt_ord.mpr h⟩, ?_⟩
  simp [indexCard]

def enumerate (X : Type u) : X ≃ Init (#X) :=
  Classical.choice (Cardinal.eq.mp (init_card _).symm)

theorem mem_inter {D : Ultrafilter α} {A B : Set α} (hA : A ∈ D) (hB : B ∈ D) :
    A ∩ B ∈ D :=
  Ultrafilter.mem_coe.mp (Filter.inter_mem (Ultrafilter.mem_coe.mpr hA)
    (Ultrafilter.mem_coe.mpr hB))

theorem mem_up {D : Ultrafilter α} {A B : Set α} (hA : A ∈ D) (h : A ⊆ B) : B ∈ D :=
  Ultrafilter.mem_coe.mp (Filter.mem_of_superset (Ultrafilter.mem_coe.mpr hA) h)

theorem erase_small {D : Ultrafilter α} (hd : Uniform D) {A : Set α} (ha : A ∈ D)
    {Z : Set α} (hz : #Z < #α) : A \ Z ∈ D :=
  mem_inter ha (Ultrafilter.compl_mem_iff_notMem.mpr fun h => hz.ne (hd _ h))

theorem union_lt {I : Type u} {κ ν : Cardinal.{u}} (hi : #I < κ)
    (hk : ℵ₀ ≤ κ) (hl : ν < κ) (s : I → Set α) (hs : ∀ i, #(s i) ≤ ν) :
    #(⋃ i, s i) < κ :=
  (mk_iUnion_le s).trans_lt (mul_lt_of_lt hk hi ((ciSup_le' hs).trans_lt hl))

end FilterCharacter
