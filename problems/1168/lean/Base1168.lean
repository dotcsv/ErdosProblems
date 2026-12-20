/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Sym.Sym2

/-!
The statement predicate below is from Formal Conjectures, file
FormalConjecturesForMathlib/SetTheory/Ordinal/PartitionRelation.lean (Apache-2.0).
The following infrastructure adapts the DotCSV project proof of Erdos 918(ii).
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal

def CardinalCountableColorRamsey.{u} (κ : Cardinal.{u}) : Prop :=
  ∀ col : Sym2 κ.ord.ToType → ℕ,
    (∃ A : Set κ.ord.ToType,
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → col s(x, y) = 0) ∧
      #A = κ) ∨
    (∃ (n : ℕ) (x y z : κ.ord.ToType),
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      col s(x, y) = n + 1 ∧
      col s(x, z) = n + 1 ∧
      col s(y, z) = n + 1)

namespace Erdos1168

abbrev Level (n : ℕ) := (ω_ ((n : Ordinal.{0}) + 1)).ToType
abbrev Ht := Level 0
abbrev Ix := (ω_ (ω + 1) : Ordinal.{0}).ToType
abbrev Seq := (n : ℕ) → Level n
abbrev Point := Σ n : ℕ, Level n

def EventLT (f g : Seq) : Prop := ∃ N : ℕ, ∀ n ≥ N, f n < g n

def SmallDom : Prop := ∃ f : Ix → Seq, ∀ g, ∃ a, EventLT g (f a)

theorem level_card (n : ℕ) : #(Level n) = ℵ_ ((n : Ordinal) + 1) := by simp [Level]
theorem ix_card : #Ix = ℵ_ (ω + 1) := by simp [Ix]
theorem ht_card : #Ht = ℵ₁ := by simp [Ht]

instance level_regular (n : ℕ) : IsRegularCardinalOrder (Level n) := by
  unfold Level
  rw [← ord_aleph]
  exact (isRegular_aleph_add_one _).isRegularCardinalOrder_toType

instance ix_regular : IsRegularCardinalOrder Ix := by
  unfold Ix
  rw [← ord_aleph]
  exact (isRegular_aleph_add_one _).isRegularCardinalOrder_toType

theorem level_cof (n : ℕ) : Order.cof (Level n) = ℵ_ ((n : Ordinal) + 1) :=
  Order.cof_eq_cardinalMk.trans (level_card n)
theorem ix_cof : Order.cof Ix = ℵ_ (ω + 1) := Order.cof_eq_cardinalMk.trans ix_card
theorem ht_cof : Order.cof Ht = ℵ₁ := Order.cof_eq_cardinalMk.trans ht_card

instance level_nonempty (n : ℕ) : Nonempty (Level n) :=
  mk_ne_zero_iff.mp ((level_card n).trans_ne (aleph_pos _).ne')
instance ix_nonempty : Nonempty Ix :=
  mk_ne_zero_iff.mp (ix_card.trans_ne (aleph_pos _).ne')

instance level_noMax (n : ℕ) : NoMaxOrder (Level n) := by
  rw [← noTopOrder_iff_noMaxOrder, ← Order.one_lt_cof_iff, level_cof]
  exact one_lt_aleph0.trans_le (aleph0_le_aleph _)

instance ix_noMax : NoMaxOrder Ix := by
  rw [← noTopOrder_iff_noMaxOrder, ← Order.one_lt_cof_iff, ix_cof]
  exact one_lt_aleph0.trans_le (aleph0_le_aleph _)

theorem level_init {n : ℕ} (a : Level n) : #(Iio a) ≤ ℵ_ (n : Ordinal) := by
  rw [← Order.lt_succ_iff, succ_aleph, ← level_card]
  exact mk_Iio_lt a (by simp [Level])

theorem ix_init (a : Ix) : #(Iio a) ≤ ℵ_ ω := by
  rw [← Order.lt_succ_iff, succ_aleph, ← ix_card]
  exact mk_Iio_lt a (by simp [Ix])

theorem ht_init (a : Ht) : (Iio a).Countable :=
  le_aleph0_iff_set_countable.mp (by simpa using level_init a)

theorem exists_level_bound {n : ℕ} {s : Set (Level n)}
    (hs : #s < ℵ_ ((n : Ordinal) + 1)) : ∃ b, ∀ x ∈ s, x < b := by
  apply not_isCofinal_iff.mp
  rw [← level_cof] at hs
  exact fun h => hs.not_ge (Order.cof_le h)

/-- Every point lies in all sufficiently late sets of the cover.
The set at stage n has size at most ℵₙ. -/
theorem small_cover {A : Type} (hA : #A ≤ ℵ_ ω) :
    ∃ S : ℕ → Set A, (∀ n, #(S n) ≤ ℵ_ (n : Ordinal)) ∧
      ∀ x, ∃ N : ℕ, ∀ n ≥ N, x ∈ S n := by
  have ha : #A ≤ #((ω_ ω : Ordinal.{0}).ToType) := by simpa using hA
  obtain ⟨e⟩ := (Cardinal.le_def ..).mp ha
  let S (n : ℕ) : Set A := {x | (e x).toOrd.val < ω_ (n : Ordinal)}
  refine ⟨S, ?_, ?_⟩
  · intro n
    let j : S n → (ω_ (n : Ordinal.{0})).ToType :=
      fun x => ToType.mk ⟨(e x.val).toOrd.val, x.property⟩
    have hj : Injective j := by
      intro x y h
      apply Subtype.ext
      apply e.injective
      apply ToType.mk.symm.injective
      have hxy := (ToType.mk (o := ω_ (n : Ordinal.{0}))).injective h
      have hval := congrArg Subtype.val hxy
      exact Subtype.ext hval
    simpa using mk_le_of_injective hj
  · intro x
    have hx : (e x).toOrd.val < ω_ ω := (e x).toOrd.property
    obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup'
      (hx.trans_eq (apply_omega0_of_isNormal isNormal_omega).symm)
    exact ⟨N, fun n hn => hN.trans_le (omega_le_omega.mpr (Nat.cast_le.mpr hn))⟩

theorem diagonal_bound {A : Type} (hA : #A ≤ ℵ_ ω) (g : A → Seq) :
    ∃ b : Seq, ∀ x, EventLT (g x) b := by
  obtain ⟨S, hS, hcover⟩ := small_cover hA
  have hs (n : ℕ) : #((fun x => g x n) '' S n) < ℵ_ ((n : Ordinal) + 1) :=
    (mk_image_le.trans (hS n)).trans_lt (aleph_lt_aleph.mpr (lt_add_one _))
  choose b hb using fun n => exists_level_bound (hs n)
  refine ⟨b, fun x => ?_⟩
  obtain ⟨N, hN⟩ := hcover x
  exact ⟨N, fun n hn => hb n _ ⟨x, hN n hn, rfl⟩⟩

/-- Build an increasing family, satisfying a requirement at each stage
that can be met above any given pointwise lower bound. -/
theorem increasing_family
    (P : (a : Ix) → (Iio a → Seq) → Seq → Prop)
    (step : ∀ a g (b : Seq), ∃ z, b ≤ z ∧ P a g z) :
    ∃ f : Ix → Seq, (∀ a b, a < b → EventLT (f a) (f b)) ∧
      ∀ a, P a (fun x => f x.val) (f a) := by
  have aux (a : Ix) (g : Iio a → Seq) :
      ∃ z, (∀ x, EventLT (g x) z) ∧ P a g z := by
    obtain ⟨b, hb⟩ := diagonal_bound (ix_init a) g
    obtain ⟨z, hz, hp⟩ := step a g b
    refine ⟨z, fun x => ?_, hp⟩
    obtain ⟨N, hN⟩ := hb x
    exact ⟨N, fun n hn => (hN n hn).trans_le (hz n)⟩
  choose F hF using aux
  let G (a : Ix) (g : (x : Ix) → x < a → Seq) : Seq :=
    F a (fun x => g x.val x.property)
  let f := wellFounded_lt.fix (C := fun _ => Seq) G
  have hf (a : Ix) : f a = F a (fun x => f x.val) :=
    wellFounded_lt.fix_eq G a
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    rw [hf b]
    exact (hF b (fun x => f x.val)).1 ⟨a, hab⟩
  · intro a
    rw [hf a]
    exact (hF a (fun x => f x.val)).2

theorem has_scale (hd : SmallDom) :
    ∃ f : Ix → Seq, (∀ a b, a < b → EventLT (f a) (f b)) ∧
      ∀ g, ∃ a, EventLT g (f a) := by
  obtain ⟨d, hd⟩ := hd
  obtain ⟨f, hf, hfd⟩ := increasing_family (fun a _ z => d a ≤ z)
    (fun a _ b => ⟨b ⊔ d a, le_sup_left, le_sup_right⟩)
  refine ⟨f, hf, fun g => ?_⟩
  obtain ⟨a, N, hN⟩ := hd g
  exact ⟨a, N, fun n hn => (hN n hn).trans_le (hfd a n)⟩


abbrev Ground := (ω_ ω : Ordinal.{0}).ToType
abbrev Envelope := (n : ℕ) → Level n → Level n
abbrev Negative := ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0})

def IsUniform (U : Ultrafilter Ground) : Prop := ∀ A ∈ U, #A = ℵ_ ω

def SmallBase (U : Ultrafilter Ground) : Prop :=
  ∃ B : Ix → Set Ground, (∀ a, B a ∈ U) ∧
    ∀ A ∈ U, ∃ a, #(B a \ A : Set Ground) < ℵ_ ω

def LowCharacter : Prop := ∃ U : Ultrafilter Ground, IsUniform U ∧ SmallBase U

def IsRegularizing (U : Ultrafilter Ground) : Prop :=
  ∃ r : Ground → Set Ground, (∀ x, (r x).Finite) ∧ ∀ i, {x | i ∈ r x} ∈ U

def Covers (H : Ix → Envelope) : Prop :=
  ∀ F : Envelope, ∃ a, ∀ N : ℕ, ∃ n ≥ N, ∀ t, F n t ≤ H a n t

theorem ground_card : #Ground = ℵ_ ω := by simp [Ground]
theorem ground_infinite : ℵ₀ ≤ #Ground := by rw [ground_card]; exact aleph0_le_aleph _
end Erdos1168
