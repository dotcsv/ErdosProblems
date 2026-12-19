-- An abstract internal reduction. The classes of available relations need
-- not contain every external graph. No well-foundedness is assumed.
import Mathlib.Order.Monotone.Basic

namespace InternalOrder1170

universe u v w z

-- A is the internal first uncountable ordinal, L the second,
-- D the internal reals, Q a countable dense subset.
-- The four types and all classes below are parameters, not ZFC axioms.
structure Context (A : Type u) (L : Type v) (D : Type w) (Q : Type z)
    [LinearOrder A] [LinearOrder L] [LinearOrder D] where
  next : A → A
  lt_next : ∀ a, a < next a
  next_le : ∀ a b, a < b → next a ≤ b
  point : Q → D
  dense : ∀ x y : D, x < y → ∃ q, x < point q ∧ point q < y
  realMap : (L → D) → Prop
  copyMap : (A → L) → Prop
  colour : (L → L → Prop) → Prop
  available : (A → Q → Prop) → Prop
  smallMap : (A → Q) → Prop

def between {D : Type*} [LinearOrder D] (x y r : D) : Prop :=
  (x < r ∧ r < y) ∨ (y < r ∧ r < x)

variable {A : Type u} {L : Type v} {D : Type w} {Q : Type z}
    [LinearOrder A] [LinearOrder L] [LinearOrder D]

-- Only two fixed definable relations and one instance of internal choice.
structure Closure (C : Context A L D Q) : Prop where
  compare : ∀ g, C.realMap g → C.colour (fun x y => g x < g y)
  intervals : ∀ g f, C.realMap g → C.copyMap f →
    C.available (fun i q => between (g (f i)) (g (f (C.next i))) (C.point q))
  select : ∀ R, C.available R → (∀ i, ∃ q, R i q) →
    ∃ h, C.smallMap h ∧ ∀ i, R i (h i)

def Positive (C : Context A L D Q) : Prop :=
  ∀ r, C.colour r → ∃ f, C.copyMap f ∧ StrictMono f ∧
    ((∀ i j, i < j → r (f i) (f j)) ∨ (∀ i j, i < j → ¬ r (f i) (f j)))

theorem internal_reduction (C : Context A L D Q) (cl : Closure C)
    (unc : ∀ h, C.smallMap h → ¬ Function.Injective h)
    (pos : Positive C) :
    ∀ g, C.realMap g → ¬ Function.Injective g := by
  intro g hg inj
  obtain ⟨f,hf,inc,hom⟩ := pos _ (cl.compare g hg)
  have diff : ∀ i j, i < j → g (f i) ≠ g (f j) :=
    fun _ _ e => inj.ne (inc e).ne
  let R := fun i q => between (g (f i)) (g (f (C.next i))) (C.point q)
  have total : ∀ i, ∃ q, R i q := by
    intro i
    rcases lt_or_gt_of_ne (diff _ _ (C.lt_next i)) with e|e
    · obtain ⟨q,h⟩ := C.dense _ _ e
      exact ⟨q,Or.inl h⟩
    · obtain ⟨q,h⟩ := C.dense _ _ e
      exact ⟨q,Or.inr h⟩
  obtain ⟨h,hh,mem⟩ := cl.select R (cl.intervals g f hg hf) total
  have sep : ∀ i j, i < j → h i ≠ h j := by
    intro i j e eq
    have hi := mem i
    have hj := mem j
    unfold R at hi hj
    rw [eq] at hi
    have chain := C.next_le i j e
    rcases hom with up|down
    · have asc : StrictMono (fun x => g (f x)) := fun _ _ t => up _ _ t
      have right : ∀ a b r : D, a < b → between a b r → a < r ∧ r < b := by
        rintro a b r ab (yes|no)
        · exact yes
        · exact (lt_asymm ab (no.1.trans no.2)).elim
      exact lt_irrefl _ (((right _ _ _ (up _ _ (C.lt_next i)) hi).2.trans_le
        (asc.monotone chain)).trans (right _ _ _ (up _ _ (C.lt_next j)) hj).1)
    · have desc : StrictAnti (fun x => g (f x)) :=
        fun _ _ t => lt_of_le_of_ne (le_of_not_gt (down _ _ t)) (diff _ _ t).symm
      have left : ∀ a b r : D, b < a → between a b r → b < r ∧ r < a := by
        rintro a b r ab (no|yes)
        · exact (lt_asymm ab (no.1.trans no.2)).elim
        · exact yes
      exact lt_irrefl _ (((left _ _ _ (desc (C.lt_next j)) hj).2.trans_le
        (desc.antitone chain)).trans (left _ _ _ (desc (C.lt_next i)) hi).1)
  apply unc h hh
  intro i j e
  rcases lt_trichotomy i j with l|m|r
  · exact (sep i j l e).elim
  · exact m
  · exact (sep j i r e.symm).elim

#print axioms internal_reduction
end InternalOrder1170
