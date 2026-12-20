/-
Erdős problem 1168, conditional theorem. DotCSV project.
Developed with OpenAI Codex. Lean 4.37.1 and Mathlib v4.37.1.
Run 'lake env lean --trust=0 -DwarningAsError=true Erdos1168.lean'.
The predicate CardinalCountableColorRamsey is from Formal Conjectures,
Copyright 2026 The Formal Conjectures Authors. Apache License 2.0.
https://github.com/google-deepmind/formal-conjectures/tree/e93ae72c224b7bcab07254724846a14fb5a1ee9e
https://www.apache.org/licenses/LICENSE-2.0
Generated from the companion modules by lean/bundle.py.
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.OrderIsoNat
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Regular

-- Base1168.lean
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
end
end

-- Pairs1168.lean
/-!
# Reducing the negative arrow to a countable family of triangle-free relations
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace Erdos1168

/-- The union need not be disjoint. The color selects one witness per unordered pair. -/
theorem negative_of_pieces
    (E : ℕ → Ix → Ix → Prop)
    (sym : ∀ n x y, E n x y → E n y x)
    (tri : ∀ n x y z, E n x y → E n x z → E n y z → False)
    (hit : ∀ A : Set Ix, #A = ℵ_ (ω + 1) → ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∃ n, E n x y) :
    Negative := by
  classical
  unfold Negative CardinalCountableColorRamsey
  rw [ord_aleph]
  let R (n : ℕ) : Sym2 Ix → Prop :=
    Sym2.lift ⟨E n, fun x y => propext ⟨sym n x y, sym n y x⟩⟩
  let col (p : Sym2 Ix) := if h : ∃ n, R n p then Nat.find h + 1 else 0
  have pos {n : ℕ} {x y : Ix} (h : col s(x, y) = n + 1) : E n x y := by
    change R n s(x, y)
    unfold col at h
    split at h
    · rename_i hex
      rw [← Nat.succ.inj h]
      exact Nat.find_spec hex
    · exact (Nat.succ_ne_zero n h.symm).elim
  intro ram
  rcases ram col with ⟨A, hz, hA⟩ | ⟨n, x, y, z, _, _, _, h, k, l⟩
  · obtain ⟨x, hx, y, hy, hne, i, he⟩ := hit A hA
    have hex : ∃ j, R j s(x, y) := ⟨i, he⟩
    have hh := hz x hx y hy hne
    rw [show col s(x, y) = Nat.find hex + 1 from dite_eq_left hex] at hh
    exact Nat.succ_ne_zero _ hh
  · exact tri n x y z (pos h) (pos k) (pos l)

/-- If there are enough reals, separate any two vertex labels by a bit. -/
theorem negative_of_large_continuum (hc : (ℵ_ (ω + 1) : Cardinal.{0}) ≤ 𝔠) : Negative := by
  have hi : #Ix ≤ #(ℕ → Bool) := by
    simpa only [ix_card, mk_arrow, Cardinal.lift_id, mk_nat, mk_bool, two_power_aleph0] using hc
  obtain ⟨f⟩ := (Cardinal.le_def ..).mp hi
  apply negative_of_pieces (fun n x y => f x n ≠ f y n)
  · exact fun _ _ _ h => Ne.symm h
  · intro n x y z h k l
    generalize f x n = a at *
    generalize f y n = b at *
    generalize f z n = c at *
    cases a <;> cases b <;> cases c <;> contradiction
  · intro A hA
    obtain ⟨x, hx, y, hy, hxy⟩ : A.Nontrivial := by
      by_contra hn
      have h := not_nontrivial_iff.mp hn
      have hle : #A ≤ 1 := h.cardinalMk_le_one
      exact (one_lt_aleph0.trans_le (aleph0_le_aleph _)).not_ge (hA ▸ hle)
    refine ⟨x, hx, y, hy, hxy, ?_⟩
    exact not_forall.mp fun he => hxy (f.injective (funext he))

theorem negative_or_small : Negative ∨ 𝔠 < (ℵ_ ω : Cardinal.{0}) := by
  rcases lt_or_ge 𝔠 (ℵ_ ω : Cardinal.{0}) with h|h
  · exact Or.inr h
  have hne : ℵ_ ω ≠ 𝔠 := by
    intro he
    have hco : (ℵ_ ω : Cardinal.{0}).ord.cof = ℵ₀ := by simp
    rw [he] at hco
    have hlt : ℵ₀ < (𝔠 : Cardinal.{0}).ord.cof :=
      lt_cof_ord_power le_rfl (by simp : (1 : Cardinal.{0}) < 2)
    exact hlt.ne hco.symm
  left
  apply negative_of_large_continuum
  rw [← succ_aleph, Order.succ_le_iff]
  exact lt_of_le_of_ne h hne

end Erdos1168
end
end

-- Triples1168.lean
/-!
# The Erdős–Rado triple graph and a simultaneous domination criterion
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace Erdos1168

structure Triple (L : Type) [LinearOrder L] where
  a : L
  b : L
  c : L
  ab : a < b
  bc : b < c

namespace Triple

variable {L : Type} [LinearOrder L]

def Step (x y : Triple L) : Prop := x.b < y.a ∧ y.a < x.c ∧ x.c < y.b
def Edge (x y : Triple L) : Prop := Step x y ∨ Step y x

theorem Edge.flip {x y : Triple L} (e : Edge x y) : Edge y x := e.symm

theorem no_shortcut {x y z : Triple L} (h : Step x y) (k : Step y z) :
    ¬ Edge x z := by
  rintro (e|e)
  · exact lt_asymm e.2.1 (h.2.2.trans k.1)
  · exact lt_asymm e.1 (x.ab.trans (h.1.trans (y.ab.trans (k.1.trans z.ab))))

theorem no_triangle {x y z : Triple L} (h : Edge x y) (k : Edge x z) (l : Edge y z) :
    False := by
  rcases h with h|h
  · rcases l with l|l
    · exact no_shortcut h l k
    · rcases k with k|k
      · exact no_shortcut k l (Or.inl h)
      · exact no_shortcut k h (Or.inl l)
  · rcases k with k|k
    · exact no_shortcut h k l
    · rcases l with l|l
      · exact no_shortcut l k (Or.inl h)
      · exact no_shortcut l h (Or.inl k)

def Escapes (x : Triple L) (F : L → L) (z : L) : Prop :=
  F z < x.a ∧ F x.a < x.b ∧ F x.b < x.c

theorem escapes_mono {F H : L → L} (h : ∀ t, F t ≤ H t) {z : L} {x : Triple L}
    (hx : Escapes x H z) : Escapes x F z :=
  ⟨(h z).trans_lt hx.1, (h x.a).trans_lt hx.2.1, (h x.b).trans_lt hx.2.2⟩

theorem independent_bound [NoMaxOrder L] (J : Set (Triple L)) (z : L)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ Step x y) :
    ∃ F : L → L, ∀ x ∈ J, ¬ Escapes x F z := by
  let W (t : L) := {u | ∃ x ∈ J, x.b < t ∧ x.c = u}
  by_cases h : ∃ t, IsCofinal (W t)
  · obtain ⟨t, ht⟩ := h
    have hgt (s : L) : ∃ x ∈ J, x.b < t ∧ s < x.c := by
      obtain ⟨v, hv⟩ := exists_gt s
      obtain ⟨u, ⟨x, hx, hb, hc⟩, hu⟩ := ht v
      exact ⟨x, hx, hb, hc.symm ▸ hv.trans_le hu⟩
    choose x hx hxt using hgt
    refine ⟨fun s => max t (x s).c, ?_⟩
    intro y hy he
    exact hJ _ (hx y.a) y hy
      ⟨(hxt y.a).1.trans ((le_max_left _ _).trans_lt he.1), (hxt y.a).2,
        (le_max_right _ _).trans_lt he.2.1⟩
  · have hbd (s : L) : ∃ u, ∀ x ∈ J, x.b = s → x.c < u := by
      obtain ⟨t, ht⟩ := exists_gt s
      obtain ⟨u, hu⟩ := not_isCofinal_iff.mp (fun k => h ⟨t, k⟩)
      exact ⟨u, fun x hx he => hu _ ⟨x, hx, he.symm ▸ ht, rfl⟩⟩
    choose F hF using hbd
    exact ⟨F, fun x hx he => lt_asymm (hF x.b x hx rfl) he.2.2⟩

end Triple

/-- A single coordinate can accommodate any small family of requirements. -/
theorem triple_bound {n : ℕ} {A : Type} (s : Set A)
    (hs : #s ≤ ℵ_ (n : Ordinal)) (H : A → Level n → Level n) (z : Level n) :
    ∃ x : Triple (Level n), ∀ i ∈ s, x.Escapes (H i) z := by
  have up (v : Level n) : ∃ w, v < w ∧ ∀ i ∈ s, H i v < w := by
    have hsmall : #((fun i => H i v) '' s) < ℵ_ ((n : Ordinal) + 1) :=
      (mk_image_le.trans hs).trans_lt (aleph_lt_aleph.mpr (lt_add_one _))
    obtain ⟨u, hu⟩ := exists_level_bound hsmall
    obtain ⟨w, hw⟩ := exists_gt (max v u)
    exact ⟨w, (le_max_left _ _).trans_lt hw,
      fun i hi => (hu _ ⟨i, hi, rfl⟩).trans ((le_max_right _ _).trans_lt hw)⟩
  obtain ⟨a, _, ha⟩ := up z
  obtain ⟨b, hab, hb⟩ := up a
  obtain ⟨c, hbc, hc⟩ := up b
  exact ⟨⟨a,b,c,hab,hbc⟩, fun i hi => ⟨ha i hi, hb i hi, hc i hi⟩⟩

theorem negative_of_cover {H : Ix → Envelope} (hh : Covers H) : Negative := by
  classical
  let z : Seq := fun n => Classical.choice (level_nonempty n)
  have hrow (a : Ix) :
      ∃ r : (n : ℕ) → Triple (Level n), ∀ i < a, ∃ N : ℕ,
        ∀ n ≥ N, (r n).Escapes (H i n) (z n) := by
    obtain ⟨S, hs, hall⟩ := small_cover (ix_init a)
    choose r hr using fun n =>
      triple_bound (S n) (hs n) (fun i => H i.val n) (z n)
    refine ⟨r, ?_⟩
    intro i hi
    obtain ⟨N, hN⟩ := hall ⟨i,hi⟩
    exact ⟨N, fun n hn => hr n _ (hN n hn)⟩
  choose r hr using hrow
  apply negative_of_pieces (fun n a b => (r a n).Edge (r b n))
  · exact fun _ _ _ e => e.flip
  · exact fun _ _ _ _ => Triple.no_triangle
  · intro A hA
    by_contra hnot
    have single (n : ℕ) : ∃ F : Level n → Level n,
        ∀ a ∈ A, ¬ (r a n).Escapes F (z n) := by
      let J := (fun a => r a n) '' A
      have hind : ∀ x ∈ J, ∀ y ∈ J, ¬ x.Step y := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
        have hn : a ≠ b := by
          rintro rfl
          exact lt_asymm (r a n).ab e.1
        exact hnot ⟨a, ha, b, hb, hn, n, Or.inl e⟩
      obtain ⟨F, hF⟩ := Triple.independent_bound J (z n) hind
      exact ⟨F, fun a ha => hF _ ⟨a,ha,rfl⟩⟩
    choose F hF using single
    obtain ⟨i, hi⟩ := hh F
    have hc : IsCofinal A := by
      by_contra h
      obtain ⟨b, hb⟩ := not_isCofinal_iff.mp h
      have hle := (mk_le_mk_of_subset (show A ⊆ Iio b from fun x hx => hb x hx)).trans (ix_init b)
      rw [hA] at hle
      exact (aleph_lt_aleph.mpr (lt_add_one _)).not_ge hle
    obtain ⟨j, hij⟩ := exists_gt i
    obtain ⟨a, ha, hja⟩ := hc j
    obtain ⟨N, hN⟩ := hr a i (hij.trans_le hja)
    obtain ⟨n, hn, hdom⟩ := hi N
    exact hF n a ha (Triple.escapes_mono hdom (hN n hn))

end Erdos1168
end
end

-- Floors1168.lean
/-!
# Dominating on a regular level from an unsplittable family
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace Erdos1168

/-- Every member is cofinal. For every partition into two pieces a whole
member is contained in one piece. -/
def Refines {n : ℕ} (Y : Ix → Set (Level n)) : Prop :=
  (∀ a t, ∃ x ∈ Y a, t < x) ∧
  ∀ A : Set (Level n), (∃ a, Y a ⊆ A) ∨ (∃ a, Y a ⊆ Aᶜ)

structure FloorMap (n : ℕ) where
  fn : Level n → Level n
  mono : Monotone fn
  down : ∀ x, fn x ≤ x
  high : ∀ t, ∃ x, t < fn x

namespace FloorMap
variable {n : ℕ}

def after (q p : FloorMap n) : FloorMap n where
  fn x := q.fn (p.fn x)
  mono := q.mono.comp p.mono
  down x := (q.down _).trans (p.down _)
  high t := by
    obtain ⟨y, hy⟩ := q.high t
    obtain ⟨x, hx⟩ := p.high y
    exact ⟨x, hy.trans_le (q.mono hx.le)⟩

theorem closure (f : Level n → Level n) :
    ∃ p : FloorMap n, (∀ t x, t < p.fn x → f t < p.fn x) ∧
      ∀ x t, p.fn x ≤ t → p.fn x ≤ p.fn t := by
  let inst := WellFoundedLT.toOrderBot (Level n)
  let C : Set (Level n) := {x | ∀ t < x, f t < x}
  have hc : IsClub C := by
    apply IsClub.diag (f := fun t => Ioi (f t))
    · rw [level_cof]
      exact (aleph0_lt_aleph.mpr ((zero_le : (0 : Ordinal) ≤ n) |>.trans_lt (lt_add_one _))).ne'
    · intro t
      exact isClub_Ioi _
  have hfloor (x : Level n) : ∃ p ∈ C, p ≤ x ∧ ∀ y ∈ C, y ≤ x → y ≤ p := by
    have hbot : (⊥ : Level n) ∈ C := fun _ h => False.elim (not_lt_bot h)
    obtain ⟨l, hl, r, _, hle, hxr, hr⟩ := hc.exists_between (x := x) ⟨⊥, hbot, bot_le⟩
    exact ⟨l, hl, hle, fun y hy hyx => le_of_not_gt fun h =>
      hxr.not_ge ((hr y hy h).trans hyx)⟩
  choose p hp using hfloor
  have hmono : Monotone p := fun x y h =>
    (hp y).2.2 _ (hp x).1 ((hp x).2.1.trans h)
  have hh (t : Level n) : ∃ x, t < p x := by
    obtain ⟨s, hs⟩ := exists_gt t
    obtain ⟨x, hx, hsx⟩ := hc.isCofinal s
    exact ⟨x, hs.trans_le (hsx.trans ((hp x).2.2 x hx le_rfl))⟩
  exact ⟨⟨p, hmono, fun x => (hp x).2.1, hh⟩, (fun t x h => (hp x).1 t h),
    fun x t h => (hp t).2.2 _ (hp x).1 h⟩
end FloorMap

theorem index_list {A : Type} [Nonempty A] (ha : #A ≤ #Ix) : ∃ f : Ix → A, Surjective f := by
  obtain ⟨e⟩ := (Cardinal.le_def ..).mp ha
  exact ⟨invFun e, (leftInverse_invFun e.injective).surjective⟩

/-- A pointwise version of the club argument of Raghavan–Shelah
and Fischer–Soukup in the case of an exact refinement. -/
theorem functions_of_refines {n : ℕ} {Y : Ix → Set (Level n)} (hy : Refines Y)
    (hpw : #(ℕ → Ix) ≤ #Ix) :
    ∃ H : Ix → Level n → Level n, ∀ f : Level n → Level n, ∃ a, ∀ t, f t ≤ H a t := by
  classical
  choose s hs using hy.1
  by_cases h : ∃ p : FloorMap n, ∀ q : FloorMap n, ∃ a,
      ∀ x ∈ Y a, p.fn x ≤ q.fn x
  · obtain ⟨p, hp⟩ := h
    choose u hu using p.high
    refine ⟨fun a t => s a (u t), fun f => ?_⟩
    obtain ⟨q, hq, _⟩ := FloorMap.closure f
    obtain ⟨a, ha⟩ := hp q
    refine ⟨a, fun t => ?_⟩
    obtain ⟨he, hlt⟩ := hs a (u t)
    exact ((hq t _ (((hu t).trans_le (p.mono hlt.le)).trans_le
      (ha _ he))).le.trans (q.down _))
  have key (p : FloorMap n) : ∃ q : FloorMap n, ∃ a,
      ∀ x ∈ Y a, q.fn x < p.fn x := by
    by_contra! hk
    apply h
    refine ⟨p, fun q => ?_⟩
    rcases hy.2 {x | p.fn x ≤ q.fn x} with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨a, fun _ hx => ha hx⟩
    · obtain ⟨x, hx, hl⟩ := hk q a
      exact False.elim (ha hx hl)
  choose q a hq using key
  obtain ⟨v, hv⟩ := index_list hpw
  have aux (b : Ix) (t : Level n) :
      ∃ y, ∀ i, s (v b i) t < y := by
    have hk : #(range (fun i => s (v b i) t)) < ℵ_ ((n : Ordinal) + 1) := by
      apply mk_range_le.trans_lt
      rw [mk_nat]
      exact aleph0_lt_aleph.mpr (((zero_le : (0 : Ordinal) ≤ n)).trans_lt (lt_add_one _))
    obtain ⟨y, hy'⟩ := exists_level_bound hk
    exact ⟨y, fun i => hy' _ ⟨i, rfl⟩⟩
  choose H hH using aux
  refine ⟨H, fun f => ?_⟩
  obtain ⟨p, hp, hfix⟩ := FloorMap.closure f
  let P : ℕ → FloorMap n := Nat.rec p (fun _ r => (q r).after r)
  have hP (t x : Level n) (h : p.fn x = p.fn t) (i : ℕ) :
      (P i).fn x = (P i).fn t := by
    induction i with
    | zero => exact h
    | succ i ih => exact congrArg (q (P i)).fn ih
  obtain ⟨b, hb⟩ := hv (fun i => a (P i))
  refine ⟨b, fun t => ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, hmin⟩ := wellFounded_lt.has_min
    (range fun i => (P i).fn t) ⟨_, ⟨0, rfl⟩⟩
  let x := s (a (P i)) t
  have hx : x ∈ Y (a (P i)) := (hs _ _).1
  have ht : t < x := (hs _ _).2
  have hxt : f t < x := by
    by_contra! hf
    have hpt : p.fn x ≤ t := le_of_not_gt fun hlt =>
      (hp t x hlt).not_ge ((p.down x).trans hf)
    have he : p.fn x = p.fn t := by
      exact le_antisymm (hfix x t hpt) (p.mono ht.le)
    have hj : (P (i+1)).fn x < (P i).fn x := by
      exact ((q (P i)).mono ((P i).down x)).trans_lt (hq _ _ hx)
    rw [hP t x he (i+1), hP t x he i] at hj
    exact hmin _ ⟨i+1, rfl⟩ hj
  have hb' := hH b t i
  rw [hb] at hb'
  exact hxt.le.trans hb'.le

end Erdos1168
end
end

-- Heavy1168.lean
/-!
# Exact refinement by large fibers of projections
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace Erdos1168

variable {U : Ultrafilter Ground}

theorem finite_level_small (n : ℕ) : ℵ_ (n : Ordinal.{0}) < ℵ_ ω :=
  aleph_lt_aleph.mpr (natCast_lt_omega0 n)

theorem small_exception {c : Cardinal.{0}} (hc : c < ℵ_ ω) :
    ∃ m : ℕ, c < ℵ_ (m : Ordinal) := by
  rw [← ord_lt_ord, ord_aleph, ← apply_omega0_of_isNormal isNormal_omega] at hc
  obtain ⟨m, hm⟩ := exists_lt_of_lt_ciSup' hc
  exact ⟨m, ord_lt_ord.mp (hm.trans_eq (ord_aleph _).symm)⟩

theorem union_bound {I A : Type} {c : Cardinal.{0}} (hc : ℵ₀ ≤ c)
    (hi : #I ≤ c) (s : I → Set A) (hs : ∀ i, #(s i) ≤ c) :
    #(⋃ i, s i) ≤ c :=
  (mk_iUnion_le s).trans ((mul_le_mul' hi (ciSup_le' hs)).trans_eq (mul_eq_self hc))

theorem ix_times_nat : #(Ix × ℕ) ≤ #Ix := by
  rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_nat, ix_card]
  exact (mul_eq_left (aleph0_le_aleph _) (aleph0_le_aleph _) aleph0_ne_zero).le

theorem point_rows (hr : IsRegularizing U) :
    ∃ r : Ground → Set Point, (∀ x, (r x).Finite) ∧ ∀ i, {x | i ∈ r x} ∈ U := by
  have small : #Point ≤ #Ground := by
    rw [ground_card, Point, mk_sigma]
    refine (sum_le_mk_mul_iSup _).trans ((mul_le_mul' ?_ (ciSup_le' ?_)).trans_eq
      (mul_eq_self (aleph0_le_aleph _)))
    · rw [mk_nat]
      exact aleph0_le_aleph _
    · intro n
      rw [level_card, ← Nat.cast_succ]
      exact (finite_level_small _).le
  obtain ⟨e⟩ := (Cardinal.le_def ..).mp small
  obtain ⟨r, hr, hmem⟩ := hr
  exact ⟨fun x => e ⁻¹' r x, fun x => (hr x).preimage e.injective.injOn, fun i => hmem (e i)⟩

theorem regular_grows (hr : IsRegularizing U) (n : ℕ) :
    ∃ g : Ground → Level n, ∀ t, {x | t < g x} ∈ U := by
  obtain ⟨r, hr, hmem⟩ := point_rows hr
  have hbd (x : Ground) : BddAbove (Sigma.mk n ⁻¹' r x) :=
    ((hr x).preimage sigma_mk_injective.injOn).bddAbove
  choose g hg using hbd
  refine ⟨g, fun t => ?_⟩
  obtain ⟨v, hv⟩ := exists_gt t
  apply Ultrafilter.mem_coe.mp
  exact Filter.mem_of_superset (Ultrafilter.mem_coe.mpr (hmem ⟨n, v⟩))
    (fun x hx => hv.trans_le (hg x (show v ∈ Sigma.mk n ⁻¹' r x from hx)))

/-- The projection has an exact refining family, even though errors
of size less than aleph-omega were allowed in the original base. -/
theorem refines_of_regular (hu : IsUniform U) (hb : SmallBase U) (hr : IsRegularizing U)
    (n : ℕ) : ∃ Y : Ix → Set (Level n), Refines Y := by
  obtain ⟨g, hg⟩ := regular_grows hr n
  obtain ⟨B, hB, hb⟩ := hb
  obtain ⟨e, he⟩ := index_list ix_times_nat
  let fiber (a : Ix) (t : Level n) := {x ∈ B a | g x = t}
  let Y (z : Ix × ℕ) : Set (Level n) :=
    {t | ℵ_ (z.2 : Ordinal) ≤ #(fiber z.1 t)}
  have refineSide (A : Set (Level n)) (hA : g ⁻¹' A ∈ U) : ∃ a, Y (e a) ⊆ A := by
    obtain ⟨i, hi⟩ := hb _ hA
    obtain ⟨m, hm⟩ := small_exception hi
    obtain ⟨a, ha⟩ := he (i, m)
    refine ⟨a, ?_⟩
    rw [ha]
    intro t ht
    by_contra hn
    have hsub : fiber i t ⊆ B i \ (g ⁻¹' A) := by
      rintro x ⟨hx, heq⟩
      exact ⟨hx, fun h => hn (heq ▸ (show g x ∈ A from h))⟩
    exact hm.not_ge (le_trans ht (mk_le_mk_of_subset hsub))
  refine ⟨fun a => Y (e a), ?_, fun A => ?_⟩
  · intro a t
    let z := e a
    let T : Set Ground := B z.1 ∩ {x | t < g x}
    let c := (ℵ_ (↑(max (n+1) z.2) : Ordinal.{0}))
    let R (u : Level n) : Set Ground := {x ∈ T | g x = u}
    have hc : c < ℵ_ ω := finite_level_small _
    have hT : #T = ℵ_ ω := hu _ (Ultrafilter.mem_coe.mp
      (Filter.inter_mem (Ultrafilter.mem_coe.mpr (hB z.1)) (Ultrafilter.mem_coe.mpr (hg t))))
    by_contra! h
    have hsmall (u : Level n) : #(R u) ≤ c := by
      by_cases htu : t < u
      · have hthin : #(fiber z.1 u) < ℵ_ (z.2 : Ordinal) :=
          lt_of_not_ge fun hbig => h u hbig |>.not_gt htu
        exact (mk_le_mk_of_subset (show R u ⊆ fiber z.1 u from
          fun _ hx => ⟨hx.1.1, hx.2⟩)).trans (hthin.le.trans
            (aleph_le_aleph.mpr (Nat.cast_le.mpr (le_max_right _ _))))
      · have heq : R u = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          rintro x ⟨⟨_, htx⟩, hu'⟩
          exact htu (hu' ▸ (show t < g x from htx))
        simp [heq]
    have hn : #(Level n) ≤ c := by
      rw [level_card, ← Nat.cast_succ]
      exact aleph_le_aleph.mpr (Nat.cast_le.mpr (le_max_left _ _))
    have hsub : T ⊆ ⋃ u, R u := fun x hx => mem_iUnion.mpr ⟨g x, hx, rfl⟩
    exact hc.not_ge (hT ▸ (mk_le_mk_of_subset hsub).trans
      (union_bound (aleph0_le_aleph _) hn R hsmall))
  · rcases U.mem_or_compl_mem (g ⁻¹' A) with hp|hp
    · exact Or.inl (refineSide A hp)
    · exact Or.inr (refineSide Aᶜ hp)

theorem covers_of_power (hu : IsUniform U) (hb : SmallBase U) (hr : IsRegularizing U)
    (hp : #(ℕ → Ix) ≤ #Ix) : ∃ H : Ix → Envelope, Covers H := by
  have aux (n : ℕ) : ∃ H : Ix → Level n → Level n, ∀ f : Level n → Level n,
      ∃ a, ∀ t, f t ≤ H a t := by
    obtain ⟨Y, hY⟩ := refines_of_regular hu hb hr n
    exact functions_of_refines hY hp
  choose H hH using aux
  obtain ⟨e, he⟩ := index_list hp
  refine ⟨fun a n => H n (e a n), fun F => ?_⟩
  choose p hp' using fun n => hH n (F n)
  obtain ⟨a, ha⟩ := he p
  exact ⟨a, fun N => ⟨N, le_rfl, by dsimp only; rw [ha]; exact hp' N⟩⟩
end Erdos1168
end
end

-- Split1168.lean
/-!
# Simultaneous bounds and the regularizing-family argument
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace Erdos1168

/-- From failure of eventual domination extract, for an arbitrary list
of κ functions, a common bound along one infinite set of levels. -/
theorem common_levels (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) (hd : ¬ SmallDom)
    (h : Ix → Seq) :
    ∃ (v : ℕ → ℕ) (z : Seq), StrictMono v ∧
      ∀ a, ∃ N : ℕ, ∀ i ≥ N, h a (v i) < z (v i) := by
  obtain ⟨f, hf, hdom⟩ := increasing_family (fun a _ b => h a ≤ b)
    (fun a _ b => ⟨b ⊔ h a, le_sup_left, le_sup_right⟩)
  have hn : ¬ ∀ g, ∃ a, EventLT g (f a) := fun H => hd ⟨f, H⟩
  obtain ⟨z, hz⟩ := not_forall.mp hn
  let J (a : Ix) : Set ℕ := {n | f a n ≤ z n}
  let S (I : Set ℕ) : Set Ix := {a | J a = I}
  have hall : IsCofinal (⋃ I, S I) := fun a =>
    ⟨a, mem_iUnion.mpr ⟨J a, rfl⟩, le_rfl⟩
  have hsmall : #(Set ℕ) < Order.cof Ix := by
    rw [mk_set_nat, ix_cof]
    exact hc.trans (aleph_lt_aleph.mpr (lt_add_one _))
  obtain ⟨I, hi⟩ := isCofinal_of_isCofinal_iUnion hall hsmall
  have hI : IsCofinal I := by
    obtain ⟨a, ha⟩ := hi.nonempty
    rw [← show J a = I from ha]
    intro n
    by_contra! hn'
    exact hz ⟨a, n, fun m hm => lt_of_not_ge fun h => (hn' m h).not_ge hm⟩
  let := hI.nonempty.to_subtype
  let := hI.noMaxOrder
  obtain ⟨r, hr⟩ := Nat.exists_strictMono I
  let v (i : ℕ) := (r i).val
  have hv : StrictMono v := fun _ _ h => hr h
  refine ⟨v, z, hv, fun a => ?_⟩
  obtain ⟨a', ha'⟩ := exists_gt a
  obtain ⟨b, hb, hb'⟩ := hi a'
  obtain ⟨N, hN⟩ := hf a b (ha'.trans_le hb')
  refine ⟨N, fun i hi' => ?_⟩
  have hmem : v i ∈ J b := by
    rw [show J b = I from hb]
    exact (r i).property
  exact ((hdom a _).trans_lt (hN _ (hi'.trans (hv.id_le i)))).trans_le hmem

namespace Split

/-- At level n forbid all hits of points sampled at lower levels.
We only need this bound once the sample size is below the level. -/
theorem bounds (r : Ground → Set Point) (hr : ∀ x, (r x).Finite)
    (m : ℕ) (E : Point → Set Ground) (he : ∀ p, #(E p) = ℵ_ (m : Ordinal)) :
    ∃ h : Seq, ∀ n ≥ m, ∀ i < n, ∀ t : Level i, ∀ x ∈ E ⟨i,t⟩,
      ∀ u : Level n, ⟨n,u⟩ ∈ r x → u < h n := by
  suffices ∀ n : ℕ, ∃ b : Level n, n ≥ m → ∀ i < n, ∀ t : Level i, ∀ x ∈ E ⟨i,t⟩,
      ∀ u : Level n, ⟨n,u⟩ ∈ r x → u < b by
    choose h hh using this
    exact ⟨h, hh⟩
  intro n
  by_cases hnm : m ≤ n
  case neg => exact ⟨Classical.arbitrary _, fun h => False.elim (hnm h)⟩
  let A (x : Ground) := Sigma.mk n ⁻¹' r x
  let T (i : Fin n) (t : Level i.val) :=
    ⋃ x : E ⟨i.val, t⟩, A x.val
  let W (i : Fin n) := ⋃ t, T i t
  have hlo : ℵ₀ ≤ ℵ_ (n : Ordinal.{0}) := aleph0_le_aleph _
  have hA (x : Ground) : #(A x) ≤ ℵ_ (n : Ordinal) :=
    ((hr x).preimage sigma_mk_injective.injOn).mk_lt_aleph0.le.trans hlo
  have hT (i : Fin n) (t : Level i.val) : #(T i t) ≤ ℵ_ (n : Ordinal) := by
    refine union_bound hlo ?_ (fun x : E ⟨i.val, t⟩ => A x.val) (fun x => hA x.val)
    rw [he]
    exact aleph_le_aleph.mpr (Nat.cast_le.mpr hnm)
  have hW (i : Fin n) : #(W i) ≤ ℵ_ (n : Ordinal) := by
    refine union_bound hlo ?_ _ (hT i)
    rw [level_card, ← Nat.cast_succ]
    exact aleph_le_aleph.mpr (Nat.cast_le.mpr i.isLt)
  have hsize := union_bound hlo (mk_le_aleph0.trans hlo) W hW
  obtain ⟨b, hb⟩ := exists_level_bound (hsize.trans_lt (aleph_lt_aleph.mpr (lt_add_one _)))
  refine ⟨b, fun _ i hi t x hx u hu => hb u ?_⟩
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, mem_iUnion.mpr
    ⟨t, mem_iUnion.mpr ⟨⟨x, hx⟩, hu⟩⟩⟩

/-- A set and its complement both meet each member of the base in
arbitrarily large samples. -/
theorem partition (r : Ground → Set Point) (p : ℕ → Point)
    (B : Ix → Set Ground) (E : Ix → ℕ → Point → Set Ground)
    (hs : ∀ a m i, E a m i ⊆ B a ∩ {x | i ∈ r x})
    (he : ∀ a m i, #(E a m i) = ℵ_ (m : Ordinal))
    (h : ∀ a m, ∃ N : ℕ, ∀ i ≥ N, ∀ j > i, ∀ x ∈ E a m (p i), p j ∉ r x) :
    ∃ A : Set Ground, ∀ a (m : ℕ), ℵ_ (m : Ordinal) ≤ #(B a \ A : Set Ground) ∧
      ℵ_ (m : Ordinal) ≤ #(B a \ Aᶜ : Set Ground) := by
  let last (i : ℕ) (x : Ground) := p i ∈ r x ∧ ∀ j > i, p j ∉ r x
  have unique (i j : ℕ) (x : Ground) (hi : last i x) (hj : last j x) : i = j := by
    exact le_antisymm (le_of_not_gt fun hlt => hj.2 i hlt hi.1)
      (le_of_not_gt fun hlt => hi.2 j hlt hj.1)
  let A := {x | ∃ i : ℕ, last (2*i) x}
  refine ⟨A, fun a m => ?_⟩
  obtain ⟨N, hN⟩ := h a m
  have hl (i : ℕ) (hi : N ≤ i) (x : Ground) (hx : x ∈ E a m (p i)) :
      x ∈ B a ∧ last i x :=
    ⟨(hs _ _ _ hx).1, (hs _ _ _ hx).2, fun j hj => hN i hi j hj x hx⟩
  constructor
  · rw [← he a m (p (2*N+1))]
    apply mk_le_mk_of_subset
    intro x hx
    have hl' := hl (2*N+1) (by omega) x hx
    refine ⟨hl'.1, ?_⟩
    rintro ⟨j, hj⟩
    have := unique _ _ _ hl'.2 hj
    omega
  · rw [← he a m (p (2*N))]
    apply mk_le_mk_of_subset
    intro x hx
    have hl' := hl (2*N) (by omega) x hx
    exact ⟨hl'.1, fun hn => hn ⟨N, hl'.2⟩⟩

end Split


/-- Wu's regularizing-family argument, with the common set of levels
chosen after the family of bounds. -/
theorem dom_of_regular {U : Ultrafilter Ground} (hu : IsUniform U) (hb : SmallBase U)
    (hr : IsRegularizing U) (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) : SmallDom := by
  by_contra hd
  obtain ⟨B, hB, hbase⟩ := hb
  obtain ⟨r, hr, hmem⟩ := point_rows hr
  have aux (a : Ix) (m : ℕ) (p : Point) :
      ∃ E ⊆ B a ∩ {x | p ∈ r x}, #E = ℵ_ (m : Ordinal) := by
    apply le_mk_iff_exists_subset.mp
    have mem := Ultrafilter.mem_coe.mp
      (Filter.inter_mem (Ultrafilter.mem_coe.mpr (hB a)) (Ultrafilter.mem_coe.mpr (hmem p)))
    rw [hu _ mem]
    exact (finite_level_small m).le
  choose E hs he using aux
  choose h hh using fun a m => Split.bounds r hr m (E a m) (he a m)
  obtain ⟨e, he'⟩ := index_list ix_times_nat
  obtain ⟨v, z, hv, hz⟩ := common_levels hc hd (fun b => h (e b).1 (e b).2)
  let p (i : ℕ) : Point := ⟨v i, z (v i)⟩
  have later (a : Ix) (m : ℕ) : ∃ N : ℕ, ∀ i ≥ N, ∀ j > i,
      ∀ x ∈ E a m (p i), p j ∉ r x := by
    obtain ⟨b, hb'⟩ := he' (a, m)
    obtain ⟨N, hN⟩ := hz b
    rw [hb'] at hN
    refine ⟨max N m, fun i hi j hj x hx hp => ?_⟩
    have h1 := hi.trans hj.le
    have h2 : m ≤ v j := (le_of_max_le_right h1).trans (hv.id_le j)
    exact (hN j (le_of_max_le_left h1)).not_ge
      (hh a m (v j) h2 (v i) (hv hj) (z (v i)) x hx (z (v j)) hp).le
  obtain ⟨A, hA⟩ := Split.partition r p B E hs he later
  rcases U.mem_or_compl_mem A with h|h
  · obtain ⟨a, ha⟩ := hbase _ h
    obtain ⟨m, hm⟩ := small_exception ha
    exact hm.not_ge (hA a m).1
  · obtain ⟨a, ha⟩ := hbase _ h
    obtain ⟨m, hm⟩ := small_exception ha
    exact hm.not_ge (hA a m).2

end Erdos1168
end
end

-- Growth1168.lean
/-!
# Countable powers from a small dominating family

At each of ω₁ stages we dominate the countable closure under the earlier
downward maps. A common cutoff N and a countable sequence of indices
from one small piece confine the starting points to a set of size at
most ℵ_{N+1}.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal

namespace Erdos1168
namespace Growth

private theorem ix_infinite : ℵ₀ ≤ #Ix := by
  rw [ix_card]
  exact aleph0_le_aleph _

private theorem nat_power (A : Type) : #(ℕ → A) = #A ^ ℵ₀ := by
  simp only [mk_arrow, Cardinal.lift_id, mk_nat]

private theorem union_bound {A I : Type} {κ : Cardinal} (hinf : ℵ₀ ≤ κ)
    (hi : #I ≤ κ) (s : I → Set A) (hs : ∀ i, #(s i) ≤ κ) : #(⋃ i, s i) ≤ κ :=
  (mk_iUnion_le s).trans ((mul_le_mul' hi (ciSup_le' hs)).trans_eq (mul_eq_self hinf))

private theorem cover_bound {A I : Type} (hi : #I ≤ #Ix)
    (s : I → Set A) (hs : ∀ i, #(s i) ≤ #Ix) (h : ∀ x, ∃ i, x ∈ s i) : #A ≤ #Ix := by
  have hu : (univ : Set A) ⊆ ⋃ i, s i := fun x _ => mem_iUnion.mpr (h x)
  rw [← mk_univ]
  exact (mk_le_mk_of_subset hu).trans (union_bound ix_infinite hi s hs)

private def seqs {A : Type} (s : Set A) : Set (ℕ → A) := {z | ∀ i, z i ∈ s}

private theorem seqs_le {A : Type} (s : Set A) : #(seqs s) ≤ #s ^ ℵ₀ := by
  let j (z : seqs s) : ℕ → s := fun i => ⟨z.val i, z.property i⟩
  rw [← nat_power]
  apply mk_le_of_injective (f := j)
  intro z w h
  exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

private theorem bounded_power {A : Type} [LinearOrder A] (ha : #A ≤ #Ix)
    (hc : ℵ₀ < Order.cof A) (hi : ∀ a : A, #(Iio a) ^ ℵ₀ ≤ #Ix) :
    #A ^ ℵ₀ ≤ #Ix := by
  rw [← nat_power]
  refine cover_bound ha (fun a => seqs (Iio a)) (fun a => (seqs_le _).trans (hi a)) ?_
  intro z
  have hz : #(range z) < Order.cof A := mk_range_le.trans_lt (mk_nat.trans_lt hc)
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp (fun h => hz.not_ge (Order.cof_le h))
  exact ⟨b, fun i => hb _ (mem_range_self i)⟩

private theorem finite_power (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) (n : ℕ) :
    (ℵ_ (n : Ordinal)) ^ ℵ₀ ≤ #Ix := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, aleph_zero, aleph0_power_aleph0, ix_card]
    exact hc.le.trans (aleph_le_aleph.mpr (lt_add_one _).le)
  | succ n ih =>
    rw [Nat.cast_succ, ← level_card]
    apply bounded_power
    · rw [level_card, ix_card, aleph_le_aleph, ← Nat.cast_succ]
      exact ((Ordinal.natCast_lt_omega0 _).trans (lt_add_one _)).le
    · rw [level_cof]
      exact aleph0_lt_aleph.mpr (bot_le.trans_lt (lt_add_one _))
    · exact fun a => (power_le_power_right (level_init a)).trans ih

private theorem ground_le_point : (ℵ_ ω : Cardinal.{0}) ≤ #Point := by
  apply Cardinal.ord_le_ord.mp
  rw [ord_aleph, ← apply_omega0_of_isNormal isNormal_omega]
  refine ciSup_le' (fun n => ?_)
  rw [← ord_aleph, Cardinal.ord_le_ord]
  have h : #(Level n) ≤ #Point := mk_le_of_injective (f := Sigma.mk n) sigma_mk_injective
  exact le_trans (aleph_le_aleph.mpr (lt_add_one _).le) ((level_card n).symm.trans_le h)

/-- A countable coloring of the stages has a strictly increasing
sequence of stages of one color. -/
private theorem monochromatic {I : Type} [Countable I] (c : Ht → I) :
    ∃ (k : I) (r : ℕ → Ht), StrictMono r ∧ ∀ j, c (r j) = k := by
  let s (k : I) : Set Ht := {i | c i = k}
  have hall : IsCofinal (⋃ k, s k) := fun i =>
    ⟨i, mem_iUnion.mpr ⟨c i, rfl⟩, le_rfl⟩
  have hsmall : #I < Order.cof Ht :=
    mk_le_aleph0.trans_lt (aleph0_lt_aleph_one.trans_eq ht_cof.symm)
  obtain ⟨k, hk⟩ := isCofinal_of_isCofinal_iUnion hall hsmall
  let := hk.nonempty.to_subtype
  let := hk.noMaxOrder
  obtain ⟨r, hr⟩ := Nat.exists_strictMono (s k)
  exact ⟨k, fun j => (r j).val, fun _ _ h => hr h, fun j => (r j).property⟩

/-- A list of index sequences. It permits repeated indices, so the
dominating family need not be thinned to a scale or reindexed. -/
private theorem index_list (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) :
    ∃ C : Set (ℕ → Ix), #C ≤ #Ix ∧
      ∀ (a : Ht → Ix) (N : Ht → ℕ), ∃ (r : ℕ → Ht) (k : ℕ),
        StrictMono r ∧ (a ∘ r) ∈ C ∧ ∀ j, N (r j) = k := by
  choose S hS hcover using fun b : Ix => small_cover (ix_init b)
  let T (b : Ix) (m : ℕ) : Set Ix := Subtype.val '' S b m
  refine ⟨⋃ b, ⋃ m, seqs (T b m), ?_, ?_⟩
  · apply union_bound ix_infinite le_rfl
    intro b
    apply union_bound ix_infinite (mk_nat.trans_le ix_infinite)
    intro m
    exact (seqs_le _).trans ((power_le_power_right (mk_image_le.trans (hS b m))).trans
      (finite_power hc m))
  · intro a N
    have hs : #(range a) < Order.cof Ix := by
      refine mk_range_le.trans_lt ?_
      rw [ht_card, ix_cof, aleph_lt_aleph]
      exact one_lt_omega0.trans (lt_add_one _)
    obtain ⟨b, hb⟩ := not_isCofinal_iff.mp (fun h => hs.not_ge (Order.cof_le h))
    have hmem (i : Ht) : ∃ m, a i ∈ T b m := by
      let x : Iio b := ⟨a i, hb _ (mem_range_self i)⟩
      obtain ⟨m, hm⟩ := hcover b x
      exact ⟨m, x, hm m le_rfl, rfl⟩
    choose m hm using hmem
    obtain ⟨⟨u, k⟩, r, hr, hcol⟩ := monochromatic (fun i => (m i, N i))
    refine ⟨r, k, hr, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨u, ?_⟩⟩,
      fun j => congrArg Prod.snd (hcol j)⟩
    intro j
    have h : m (r j) = u := congrArg Prod.fst (hcol j)
    rw [← h]
    exact hm (r j)

private def reduction {n : ℕ} (t : Level (n + 1)) : Iio t ↪ Level n :=
  Classical.choice ((Cardinal.le_def ..).mp (by
    exact (level_init t).trans_eq (by rw [level_card, Nat.cast_succ])))

private def lower {n : ℕ} (t x : Level (n + 1)) : Level n :=
  if h : x < t then reduction t ⟨x, h⟩ else Classical.arbitrary _

private theorem lower_inj {n : ℕ} (t : Level (n + 1)) : InjOn (lower t) (Iio t) := by
  intro x hx y hy h
  rw [lower, dite_eq_left (mem_Iio.mp hx), lower, dite_eq_left (mem_Iio.mp hy)] at h
  exact congrArg Subtype.val ((reduction t).injective h)

private def step (f : Seq) : Point → Point
  | ⟨0, x⟩ => ⟨0, x⟩
  | ⟨n + 1, x⟩ => ⟨n, lower (f (n + 1)) x⟩

/-- Points which descend successfully to level N or already lie below it.
The cutoff refers to levels, while the sequence advances at each descent. -/
private def valid (N : ℕ) : (n : ℕ) → (ℕ → Seq) → Set (Level n)
  | 0, _ => univ
  | n + 1, F =>
      if n < N then univ else
        {x | x < F 0 (n + 1) ∧ lower (F 0 (n + 1)) x ∈ valid N n (fun j => F (j + 1))}

private theorem valid_bound (N n : ℕ) (F : ℕ → Seq) : #(valid N n F) ≤ #(Level N) := by
  induction n generalizing F with
  | zero =>
    refine (mk_set_le _).trans ?_
    rw [level_card, level_card, aleph_le_aleph]
    exact add_le_add_left (Nat.cast_le.mpr (Nat.zero_le N)) _
  | succ n ih =>
    by_cases h : n < N
    · refine (mk_set_le _).trans ?_
      rw [level_card, level_card, aleph_le_aleph]
      exact add_le_add_left (Nat.cast_le.mpr (Nat.succ_le_of_lt h)) _
    rw [valid, ite_eq_right h]
    have hinj := (lower_inj (F 0 (n + 1))).mono
      (show {x | x < F 0 (n + 1) ∧ lower (F 0 (n + 1)) x ∈ valid N n (fun j => F (j + 1))}
        ⊆ Iio (F 0 (n + 1)) from fun _ hx => hx.1)
    rw [← mk_image_eq_of_injOn _ _ hinj]
    refine (mk_le_mk_of_subset ?_).trans (ih (fun j => F (j + 1)))
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2

private def pool (N : ℕ) (F : ℕ → Seq) : Set Point :=
  ⋃ n, Sigma.mk n '' valid N n F

private theorem pool_bound (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) (N : ℕ) (F : ℕ → Seq) :
    #(seqs (pool N F)) ≤ #Ix := by
  have h : ℵ₀ ≤ #(Level N) := (aleph0_le_aleph _).trans_eq (level_card N).symm
  have hp : #(pool N F) ≤ #(Level N) :=
    union_bound h (mk_nat.trans_le h) _ (fun n => mk_image_le.trans (valid_bound N n F))
  refine (seqs_le _).trans ((power_le_power_right hp).trans ?_)
  rw [level_card, ← Nat.cast_succ]
  exact finite_power hc (N + 1)

/-- Close the starting points under all finite strings of earlier maps.
Out-of-domain steps may be arbitrary; they only enlarge the closure. -/
private def orbit (z : ℕ → Point) {i : Ht} (g : Iio i → Seq) : Set Point :=
  range (fun p : ℕ × List (Iio i) => p.2.foldl (fun x j => step (g j) x) (z p.1))

private def past (z : ℕ → Point) (f : Ht → Seq) (i : Ht) : Set Point :=
  orbit z (fun j : Iio i => f j.val)

private theorem start_mem (z : ℕ → Point) (f : Ht → Seq) (i : Ht) (j : ℕ) :
    z j ∈ past z f i := ⟨(j, []), rfl⟩

private theorem step_mem {z : ℕ → Point} {f : Ht → Seq} {i k : Ht} {p : Point}
    (hik : i < k) (hp : p ∈ past z f i) : step (f i) p ∈ past z f k := by
  obtain ⟨⟨m, l⟩, rfl⟩ := hp
  let inc : Iio i → Iio k := inclusion (Iio_subset_Iio hik.le)
  refine ⟨(m, l.map inc ++ [⟨i, hik⟩]), ?_⟩
  simp only [List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
  rfl

private theorem stage (D : Ix → Seq) (hd : ∀ g, ∃ a, EventLT g (D a))
    (z : ℕ → Point) (i : Ht) (g : Iio i → Ix) :
    ∃ a : Ix, ∃ N : ℕ, ∀ n ≥ N, ∀ x : Level n,
      (⟨n, x⟩ : Point) ∈ orbit z (D ∘ g) → x < D a n := by
  let := (ht_init i).to_subtype
  have hs : (orbit z (D ∘ g)).Countable := countable_range _
  have hb (n : ℕ) : ∃ t : Level n, ∀ x : Level n,
      (⟨n, x⟩ : Point) ∈ orbit z (D ∘ g) → x < t := by
    have hc : ((@Sigma.mk ℕ Level n) ⁻¹' orbit z (D ∘ g)).Countable :=
      hs.preimage sigma_mk_injective
    exact exists_level_bound ((le_aleph0_iff_set_countable.mpr hc).trans_lt
      (aleph0_lt_aleph.mpr (bot_le.trans_lt (lt_add_one _))))
  choose b hbound using hb
  obtain ⟨a, N, ha⟩ := hd b
  exact ⟨a, N, fun n hn x hx => (hbound n x hx).trans (ha n hn)⟩

/-- At stage i the entire earlier history is countable. -/
private theorem stages (D : Ix → Seq) (hd : ∀ g, ∃ a, EventLT g (D a)) (z : ℕ → Point) :
    ∃ a : Ht → Ix, ∀ i, ∃ N : ℕ, ∀ n ≥ N, ∀ x : Level n,
      (⟨n, x⟩ : Point) ∈ past z (D ∘ a) i → x < D (a i) n := by
  choose J hJ using stage D hd z
  let G (i : Ht) (g : (j : Ht) → j < i → Ix) := J i (fun x => g x.val x.property)
  let a := wellFounded_lt.fix (C := fun _ => Ix) G
  have he (i : Ht) : a i = J i (fun j => a j.val) := wellFounded_lt.fix_eq G i
  refine ⟨a, fun i => ?_⟩
  rw [he i]
  exact hJ i (fun j => a j.val)

/-- Every descent uses a strictly later stage, so its new value is
among the points considered before the next stage. -/
private theorem descend (z : ℕ → Point) (f : Ht → Seq) (r : ℕ → Ht)
    (hr : StrictMono r) (N : ℕ)
    (h : ∀ j, ∀ n ≥ N, ∀ x : Level n, (⟨n, x⟩ : Point) ∈ past z f (r j) → x < f (r j) n)
    (n j : ℕ) (x : Level n) (hx : (⟨n, x⟩ : Point) ∈ past z f (r j)) :
    x ∈ valid N n (fun k => f (r (j + k))) := by
  induction n generalizing j with
  | zero => exact mem_univ _
  | succ n ih =>
    by_cases hn : n < N
    · rw [valid, ite_eq_left hn]
      exact mem_univ _
    rw [valid, ite_eq_right hn]
    have hl := h j _ ((not_lt.mp hn).trans (Nat.le_succ n)) x hx
    refine ⟨hl, ?_⟩
    have hm := step_mem (hr (Nat.lt_succ_self j)) hx
    have ht := ih (j + 1) (lower (f (r j) (n + 1)) x) hm
    simp only [Nat.succ_add] at ht
    exact ht

private theorem point_power (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) (hd : SmallDom) :
    #Point ^ ℵ₀ ≤ #Ix := by
  rw [← nat_power]
  obtain ⟨D, hD⟩ := hd
  obtain ⟨C, hC, hhit⟩ := index_list hc
  refine cover_bound hC (fun a => ⋃ N, seqs (pool N (D ∘ a.val))) ?_ ?_
  · intro a
    apply union_bound ix_infinite (mk_nat.trans_le ix_infinite)
    exact fun N => pool_bound hc N _
  intro z
  obtain ⟨a, ha⟩ := stages D hD z
  choose N hN using ha
  obtain ⟨r, k, hr, hc', hk⟩ := hhit a N
  refine ⟨⟨a ∘ r, hc'⟩, mem_iUnion.mpr ⟨k, ?_⟩⟩
  have h (j : ℕ) : ∀ n ≥ k, ∀ x : Level n,
      (⟨n, x⟩ : Point) ∈ past z (D ∘ a) (r j) → x < D (a (r j)) n := by
    rw [← hk j]
    exact hN (r j)
  intro j
  refine mem_iUnion.mpr ⟨(z j).1, (z j).2, ?_, rfl⟩
  simpa only [Nat.zero_add, Function.comp_def] using
    descend z (D ∘ a) r hr k h _ 0 (z j).2 (start_mem z (D ∘ a) (r 0) j)

end Growth

/-- A family of at most ℵ_{ω+1} countably infinite sets, one of which
is contained in any given uncountable subset of the index ordinal. -/
theorem countable_patterns (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) :
    ∃ C : Set (Set Ix), #C ≤ #Ix ∧ (∀ s ∈ C, #s = ℵ₀) ∧
      ∀ t : Set Ix, ℵ₀ < #t → ∃ s ∈ C, s ⊆ t := by
  obtain ⟨A, hA, hhit⟩ := Growth.index_list hc
  let B := {x ∈ A | Injective x}
  have hb : B ⊆ A := fun _ hx => hx.1
  refine ⟨Set.range '' B, mk_image_le.trans ((mk_le_mk_of_subset hb).trans hA), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (mk_range_eq x hx.2).trans mk_nat
  · intro t ht
    have hh : #Ht ≤ #t := ht_card.trans_le (aleph_one_le_iff.mpr ht)
    obtain ⟨e⟩ := (Cardinal.le_def ..).mp hh
    let a : Ht → Ix := fun i => (e i).val
    have ha : Injective a := Subtype.val_injective.comp e.injective
    obtain ⟨r, _, hr, hmem, _⟩ := hhit a (fun _ => 0)
    refine ⟨range (a ∘ r), ⟨a ∘ r, ⟨hmem, ha.comp hr.injective⟩, rfl⟩, ?_⟩
    exact range_subset_iff.mpr fun i => (e (r i)).property

/-- A dominating family of size at most ℵ_{ω+1} forces closure of
ℵ_{ω+1} under countable powers when the continuum is below ℵ_ω. -/
theorem power_of_smallDom (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) (hd : SmallDom) :
    #(ℕ → Ix) ≤ #Ix := by
  rw [Growth.nat_power]
  apply Growth.bounded_power le_rfl
  · rw [ix_cof]
    exact aleph0_lt_aleph.mpr (bot_le.trans_lt (lt_add_one _))
  · intro a
    exact (power_le_power_right ((ix_init a).trans Growth.ground_le_point)).trans
      (Growth.point_power hc hd)

/-- The corresponding equality at the singular cardinal. The lower
bound uses König's theorem with cofinality ω. -/
theorem ground_power_of_smallDom (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) (hd : SmallDom) :
    (ℵ_ ω : Cardinal.{0}) ^ ℵ₀ = ℵ_ (ω + 1) := by
  apply le_antisymm
  · have hh := power_of_smallDom hc hd
    rw [Growth.nat_power, ix_card] at hh
    exact (power_le_power_right (aleph_le_aleph.mpr (lt_add_one _).le)).trans hh
  · have hh := lt_power_cof_ord (aleph0_le_aleph.{0} ω)
    rw [ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0] at hh
    rw [← succ_aleph]
    exact Order.succ_le_of_lt hh

end Erdos1168
end
end

-- Projection1168.lean
/-!
# Projection of a nonregular uniform ultrafilter

We use two instances of the same descent, indexed by the initial ordinal
of ℵω. The first compresses sparse sections to the preceding level.
The second lowers points within their levels until almost every point is
closed under a prescribed sequence of functions.

At any stage we take a point of least rank among the initial point and
the previous outputs. Preimages of small sets stay small by induction
and regularity, since they lie in a union indexed by the earlier stages.
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal

namespace Erdos1168
namespace Projection

abbrev size (n : ℕ) : Cardinal.{0} := ℵ_ ((n : Ordinal) + 1)

theorem size_lt (n : ℕ) : size n < ℵ_ ω :=
  aleph_lt_aleph.mpr (by simpa using natCast_lt_omega0 (n + 1))

theorem eventual_bound {b : Cardinal.{0}} (hb : b < ℵ_ ω) :
    ∃ N : ℕ, ∀ n ≥ N, b < ℵ_ (n : Ordinal) := by
  obtain ⟨o, ho, hN⟩ := (isNormal_aleph.lt_iff_exists_lt isSuccLimit_omega0).mp hb
  obtain ⟨N, rfl⟩ := lt_omega0.mp ho
  exact ⟨N, fun n hn => hN.trans_le (aleph_le_aleph.mpr (Nat.cast_le.mpr hn))⟩

theorem prev_lt (n : ℕ) : ℵ_ (n : Ordinal) < size n :=
  aleph_lt_aleph.mpr (lt_add_one _)

variable {Z : ℕ → Type} {R : Type*} [LinearOrder R] [WellFoundedLT R]

/-- Test smallness globally in the first descent and on each level in the second. -/
def Preserves (v : (n : ℕ) → Z n → Point) (n : ℕ) (f : Point → Point) : Prop :=
  ∀ Y : Set Point, #(v n ⁻¹' Y) < size n → #(v n ⁻¹' (f ⁻¹' Y)) < size n

theorem finite_drops (S : Set Ground) (r : Ground → R)
    (h : ∀ i ∈ S, ∀ j ∈ S, i < j → r j < r i) : S.Finite := by
  have : WellFoundedGT S := (InvImage.wf (fun i : S => r i) wellFounded_lt).mono
    (fun i j hij => h j j.property i i.property hij)
  exact finite_coe_iff.mp (Finite.of_wellFoundedLT_of_wellFoundedGT S)

/-- Form the input at stage i from outputs at all stages strictly below i. -/
theorem least_input (rank : Point → R) (i : Ground) (g : Iio i → Point → Point) :
    ∃ f : Point → Point,
      (∀ x, f x = x ∨ ∃ j : Iio i, f x = g j x) ∧
      ∀ x (j : Iio i), rank (f x) ≤ rank (g j x) := by
  have wf := InvImage.wf rank wellFounded_lt
  have aux (x : Point) : ∃ y : Point, (y = x ∨ ∃ j : Iio i, y = g j x) ∧
      ∀ j, rank y ≤ rank (g j x) := by
    obtain ⟨y, hy, hmin⟩ := wf.has_min {y | y = x ∨ ∃ j : Iio i, y = g j x}
      ⟨x, Or.inl rfl⟩
    exact ⟨y, hy, fun j => not_lt.mp (hmin _ (Or.inr ⟨j, rfl⟩))⟩
  choose f hf using aux
  exact ⟨f, fun x => (hf x).1, fun x => (hf x).2⟩

theorem iterate (rank : Point → R) (e : (Point → Point) → Point → Point) :
    ∃ f : Ground → Point → Point,
      (∀ i x, f i x = x ∨ ∃ j < i, f i x = e (f j) (f j x)) ∧
      ∀ i j, j < i → ∀ x, rank (f i x) ≤ rank (e (f j) (f j x)) := by
  choose L hL using least_input rank
  let G (i : Ground) (g : (j : Ground) → j < i → Point → Point) :=
    L i (fun j => let a := g j.val j.property; e a ∘ a)
  let f := wellFounded_lt.fix (C := fun _ => Point → Point) G
  let outputs (i : Ground) (j : Iio i) := e (f j.val) ∘ f j.val
  have hf (i : Ground) : f i = L i (outputs i) := wellFounded_lt.fix_eq G i
  refine ⟨f, ?_, ?_⟩
  · intro i x
    rw [hf i]
    rcases (hL i (outputs i)).1 x with h | ⟨j, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨j.val, j.property, h⟩
  · intro i j hji x
    rw [hf i]
    exact (hL i (outputs i)).2 x ⟨j, hji⟩

/-- The regularity argument applies directly to preimages, without enumerating
finite histories or requiring injectivity of the individual lowering maps. -/
theorem preserves_iterate (v : (n : ℕ) → Z n → Point)
    (e : (Point → Point) → Point → Point) (he : ∀ f n, Preserves v n (e f))
    (f : Ground → Point → Point)
    (hf : ∀ i x, f i x = x ∨ ∃ j < i, f i x = e (f j) (f j x))
    (i : Ground) (n : ℕ) (hi : #(Iio i) < size n) : Preserves v n (f i) := by
  revert hi
  refine wellFounded_lt.induction (C := fun i : Ground =>
    #(Iio i) < size n → Preserves v n (f i)) i ?_
  · intro i ih hi Y hY
    let T (j : Iio i) := v n ⁻¹' (f j.val ⁻¹' (e (f j.val) ⁻¹' Y))
    have ht (j : Iio i) : #(T j) < size n := by
      have hj := (mk_le_mk_of_subset (Iio_subset_Iio j.property.le)).trans_lt hi
      exact ih j.val j.property hj _ (he (f j.val) n Y hY)
    have hu : #(⋃ j, T j) < size n :=
      (card_iUnion_lt_iff_forall_of_isRegular (isRegular_aleph_add_one _) hi).mpr ht
    have sub : v n ⁻¹' (f i ⁻¹' Y) ⊆ (v n ⁻¹' Y) ∪ ⋃ j, T j := by
      intro x hx
      change f i (v n x) ∈ Y at hx
      rcases hf i (v n x) with h | ⟨j, hj, h⟩
      · exact Or.inl (show v n x ∈ Y from h ▸ hx)
      · rw [h] at hx
        exact Or.inr (mem_iUnion.mpr ⟨⟨j,hj⟩, hx⟩)
    exact ((mk_le_mk_of_subset sub).trans (mk_union_le _ _)).trans_lt
      (add_lt_of_lt (aleph0_le_aleph _) hY hu)

/-- Some projection admits no further strict drop on a large set by a map
preserving the small sets on every level. -/
theorem terminal {U : Ultrafilter Ground} (hir : ¬ IsRegularizing U)
    (s : Ground → Point) (v : (n : ℕ) → Z n → Point) (rank : Point → R) :
    ∃ f : Point → Point, (∃ N : ℕ, ∀ n ≥ N, Preserves v n f) ∧
      ∀ e : Point → Point, (∀ n, Preserves v n e) →
        {x | rank (e (f (s x))) < rank (f (s x))} ∉ U := by
  classical
  by_contra hn
  have step (a : Point → Point) :
      ∃ e : Point → Point, (∀ n, Preserves v n e) ∧
        ((∃ N : ℕ, ∀ n ≥ N, Preserves v n a) →
          {x | rank (e (a (s x))) < rank (a (s x))} ∈ U) := by
    by_cases ha : ∃ N : ℕ, ∀ n ≥ N, Preserves v n a
    · by_contra h
      exact hn ⟨a, ha, fun e he hmem => h ⟨e, he, fun _ => hmem⟩⟩
    · exact ⟨id, fun _ _ hy => hy, fun h => (ha h).elim⟩
  choose e he using step
  obtain ⟨f, hf, hle⟩ := iterate rank e
  let r (x : Ground) := {i | rank (e (f i) (f i (s x))) < rank (f i (s x))}
  apply hir
  refine ⟨r, fun x => ?_, fun i => ?_⟩
  · exact finite_drops _ (fun i => rank (f i (s x))) fun i hi j _ hij =>
      (hle j i hij (s x)).trans_lt hi
  · apply (he (f i)).2
    have hi : #(Iio i) < ℵ_ ω := (mk_Iio_lt i (by simp [Ground])).trans_eq ground_card
    obtain ⟨N,hN⟩ := eventual_bound hi
    exact ⟨N, fun n hn => preserves_iterate v e (fun a => (he a).1) f hf i n
      ((hN n hn).trans (prev_lt n))⟩

def whole (_ : ℕ) : Point → Point := id

def ray (n : ℕ) : Level n → Point := Sigma.mk n

def slice (S : Set Point) (n : ℕ) := ray n ⁻¹' S

def Strong (U : Ultrafilter Ground) (p : Ground → Point) : Prop :=
  ∀ A ∈ U, ∀ N : ℕ, ∃ n ≥ N, size n ≤ #(slice (p '' A) n)

theorem seed : Nonempty (Ground ↪ Point) := by
  apply (Cardinal.le_def ..).mp
  rw [ground_card]
  by_contra! h
  obtain ⟨N, hN⟩ := eventual_bound h
  have hpoint : #(Level N) ≤ #Point := mk_le_of_injective
    (show Injective (ray N) from sigma_mk_injective)
  rw [level_card] at hpoint
  exact (hN N le_rfl).not_ge ((prev_lt N).le.trans hpoint)

theorem prefix_small (N : ℕ) : #({p : Point | p.fst ≤ N} : Set Point) < ℵ_ ω := by
  let T (n : Iic N) := range (ray n.val)
  have hi : #(Iic N) < size (N + 1) := by
    refine (mk_set_le _).trans_lt ?_
    rw [mk_nat]
    exact (aleph0_le_aleph _).trans_lt (prev_lt _)
  have ht (n : Iic N) : #(T n) < size (N + 1) := by
    refine mk_range_le.trans_lt ?_
    rw [level_card]
    apply aleph_lt_aleph.mpr
    rw [← Nat.cast_add_one, ← Nat.cast_add_one]
    exact Nat.cast_lt.mpr (Nat.succ_lt_succ (Nat.lt_succ_of_le n.property))
  have hu : #(⋃ n, T n) < size (N + 1) :=
    (card_iUnion_lt_iff_forall_of_isRegular (isRegular_aleph_add_one _) hi).mpr ht
  have sub : {p : Point | p.fst ≤ N} ⊆ ⋃ n, T n := by
    rintro ⟨n,y⟩ hn
    exact mem_iUnion.mpr ⟨⟨n,hn⟩, y, rfl⟩
  exact (mk_le_mk_of_subset sub).trans_lt (hu.trans (size_lt _))

/-- A sparse set avoiding level zero embeds into the preceding levels. -/
theorem compression (S : Set Point) (hz : ∀ x : Level 0, ray 0 x ∉ S)
    (hs : ∀ n, #(slice S n) < size n) :
    ∃ e : Point → Point, (∀ n, Preserves whole n e) ∧
      ∀ x ∈ S, (e x).fst < x.fst := by
  classical
  have hj (n : ℕ) : Nonempty (slice S (n+1) ↪ Level n) := by
    apply (Cardinal.le_def ..).mp
    rw [level_card, ← Order.lt_succ_iff, succ_aleph]
    simpa [size] using hs (n+1)
  let j n := Classical.choice (hj n)
  let a : S → Point
    | ⟨⟨0, x⟩, hx⟩ => False.elim (hz x hx)
    | ⟨⟨n+1, x⟩, hx⟩ => ⟨n, j n ⟨x,hx⟩⟩
  have ha : Injective a := by
    rintro ⟨⟨_|n,x⟩,hx⟩ ⟨⟨_|m,y⟩,hy⟩ h
    · exact (hz _ hx).elim
    · exact (hz _ hx).elim
    · exact (hz _ hy).elim
    · have hnm : n = m := congrArg Sigma.fst h
      subst m
      have hxy : j n ⟨x,hx⟩ = j n ⟨y,hy⟩ := sigma_mk_injective h
      have hval : x = y := congrArg Subtype.val ((j n).injective hxy)
      subst y
      rfl
  let e (x : Point) := if h : x ∈ S then a ⟨x,h⟩ else x
  refine ⟨e, ?_, ?_⟩
  · intro n Y hY
    change #Y < size n at hY
    change #(e ⁻¹' Y) < size n
    have sub : e ⁻¹' Y ⊆ (Subtype.val '' (a ⁻¹' Y)) ∪ Y := by
      intro x hx
      change e x ∈ Y at hx
      by_cases h : x ∈ S
      · rw [show e x = a ⟨x,h⟩ from dite_eq_left h] at hx
        exact Or.inl ⟨⟨x,h⟩, hx, rfl⟩
      · rw [show e x = x from dite_eq_right h] at hx
        exact Or.inr hx
    exact ((mk_le_mk_of_subset sub).trans (mk_union_le _ _)).trans_lt
      (add_lt_of_lt (aleph0_le_aleph _)
        ((mk_image_le.trans (mk_preimage_of_injective a Y ha)).trans_lt hY) hY)
  · intro x hx
    rw [show e x = a ⟨x,hx⟩ from dite_eq_left hx]
    rcases x with ⟨_|n,y⟩
    · exact (hz _ hx).elim
    · exact Nat.lt_succ_self n

/-- First descent, by level. The compressed ultrafilter remains represented
on the original ground set, so any regularization lifts directly. -/
theorem first {U : Ultrafilter Ground} (hu : IsUniform U) (hir : ¬ IsRegularizing U) :
    ∃ p : Ground → Point, Strong U p := by
  obtain ⟨s⟩ := seed
  obtain ⟨f, ⟨K,hK⟩, hterm⟩ := terminal hir s whole Sigma.fst
  let p := f ∘ s
  have small (Y : Set Point) (hY : #Y < ℵ_ ω) : p ⁻¹' Y ∉ U := by
    intro h
    obtain ⟨M,hM⟩ := eventual_bound hY
    let n := max K M
    have hy : #Y < size n := (hM n (le_max_right _ _)).trans (prev_lt n)
    have hs : #(f ⁻¹' Y) < size n := hK n (le_max_left _ _) Y hy
    have hb : #(p ⁻¹' Y) < ℵ_ ω :=
      (mk_preimage_of_injective s (f ⁻¹' Y) s.injective).trans_lt (hs.trans (size_lt n))
    exact hb.ne (hu _ h)
  refine ⟨p, ?_⟩
  intro A hA N
  by_contra hn
  let T := {x : Point | x.fst ≤ N}
  let S := p '' A \ T
  have hz (x : Level 0) (hx : ray 0 x ∈ S) : False := hx.2 (Nat.zero_le N)
  have hs (n : ℕ) : #(slice S n) < size n := by
    by_cases h : n ≤ N
    · have hempty : slice S n = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun _ hy => hy.2 h)
      simp [hempty, size, aleph_pos]
    · have sub : slice S n ⊆ slice (p '' A) n := fun _ hy => hy.1
      exact (mk_le_mk_of_subset sub).trans_lt
        (lt_of_not_ge fun hle => hn ⟨n, (not_le.mp h).le, hle⟩)
  obtain ⟨e,he,hd⟩ := compression S hz hs
  apply hterm e he
  have htail := Ultrafilter.compl_mem_iff_notMem.mpr (small T (prefix_small N))
  exact Filter.mem_of_superset (Filter.inter_mem hA htail) fun x hx =>
    hd (p x) ⟨⟨x,hx.1,rfl⟩, hx.2⟩

/-- The least t with y ≤ max(t,F(t)). If y fails closure this lowers y
strictly. For each t its fiber is bounded above by max(t,F(t)). -/
def lower {n : ℕ} (F : Level n → Level n) (y : Level n) : Level n :=
  wellFounded_lt.min {t | y ≤ max t (F t)} ⟨y, le_max_left y (F y)⟩

theorem lower_bound {n : ℕ} (F : Level n → Level n) (y : Level n) :
    y ≤ max (lower F y) (F (lower F y)) :=
  wellFounded_lt.min_mem {t | y ≤ max t (F t)} ⟨y, le_max_left y (F y)⟩

def lowerEach (F : Envelope) (y : Point) : Point := ⟨y.fst, lower (F y.fst) y.snd⟩

def closedPoints (F : Envelope) : Set Point :=
  {y | ∀ t < y.snd, F y.fst t < y.snd}

def altitude (y : Point) : Ordinal.{0} := y.snd.toOrd.val

theorem lower_strict (F : Envelope) (y : Point) (hy : y ∉ closedPoints F) :
    altitude (lowerEach F y) < altitude y := by
  change ¬ ∀ t < y.snd, F y.fst t < y.snd at hy
  push Not at hy
  obtain ⟨t,ht,hft⟩ := hy
  have h : lower (F y.fst) y.snd ≤ t :=
    WellFoundedLT.min_le (show t ∈ {s | y.snd ≤ max s (F y.fst s)}
      from hft.trans (le_max_right _ _))
  exact h.trans_lt ht

theorem lower_preserves (F : Envelope) (n : ℕ) : Preserves ray n (lowerEach F) := by
  intro Y hY
  let b (t : Level n) := max t (F n t)
  have hs : #(b '' (ray n ⁻¹' Y)) < size n := mk_image_le.trans_lt hY
  obtain ⟨a,ha⟩ := exists_level_bound hs
  have sub : ray n ⁻¹' (lowerEach F ⁻¹' Y) ⊆ Iio a := by
    intro y hy
    exact (lower_bound (F n) y).trans_lt (ha _ ⟨lower (F n) y, hy, rfl⟩)
  exact ((mk_le_mk_of_subset sub).trans (level_init a)).trans_lt (prev_lt n)

/-- Second descent, now by ordinal within each level. The resulting projection
contains the union of the closure sets for every sequence of functions. -/
theorem second {U : Ultrafilter Ground} (hir : ¬ IsRegularizing U)
    {s : Ground → Point} (hs : Strong U s) :
    ∃ p : Ground → Point, Strong U p ∧ ∀ F : Envelope, p ⁻¹' closedPoints F ∈ U := by
  obtain ⟨f, ⟨K,hK⟩, hterm⟩ := terminal hir s ray altitude
  let p := f ∘ s
  refine ⟨p, ?_, ?_⟩
  · intro A hA N
    obtain ⟨n,hn,hnA⟩ := hs A hA (max K N)
    refine ⟨n, (le_max_right _ _).trans hn, le_of_not_gt fun h => ?_⟩
    have hu := hK n ((le_max_left _ _).trans hn) (p '' A) h
    have sub : slice (s '' A) n ⊆ ray n ⁻¹' (f ⁻¹' (p '' A)) := by
      rintro y ⟨x,hx,hxy⟩
      exact ⟨x, hx, congrArg f hxy⟩
    exact hnA.not_gt ((mk_le_mk_of_subset sub).trans_lt hu)
  · intro F
    by_contra hn
    apply hterm (lowerEach F) (lower_preserves F)
    exact Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hn)
      fun x hx => lower_strict F (p x) hx

/-- On a full section, put enough points above each t to survive deletion
of fewer than ℵₙ exceptional points. Their supremum is bounded on this level. -/
theorem local_envelope {n : ℕ} (S : Set (Level n)) :
    ∃ H : Level n → Level n, size n ≤ #S →
      ∀ T : Set (Level n), #T < ℵ_ (n : Ordinal) →
        ∀ t, ∃ y ∈ S, y ∉ T ∧ t < y ∧ y < H t := by
  by_cases hS : size n ≤ #S
  · have witnesses (t : Level n) :
        ∃ b : Level n, ∀ T : Set (Level n), #T < ℵ_ (n : Ordinal) →
          ∃ y ∈ S, y ∉ T ∧ t < y ∧ y < b := by
      obtain ⟨u,hu⟩ := exists_gt t
      have hi : #(Iio u) < #S := ((level_init u).trans_lt (prev_lt n)).trans_le hS
      have hinf : S.Infinite := aleph0_le_mk_set.mp ((aleph0_le_aleph _).trans hS)
      have hl : ℵ_ (n : Ordinal) ≤ #(S \ Iio u : Set (Level n)) := by
        rw [mk_sdiff_eq_left hinf hi]
        exact (prev_lt n).le.trans hS
      obtain ⟨D,hD,hcard⟩ := le_mk_iff_exists_subset.mp hl
      obtain ⟨b,hb⟩ := exists_level_bound (hcard.trans_lt (prev_lt n))
      refine ⟨b, fun T ht => ?_⟩
      obtain ⟨y,hy,hyt⟩ := sdiff_nonempty_of_mk_lt_mk (ht.trans_eq hcard.symm)
      exact ⟨y, (hD hy).1, hyt, hu.trans_le (not_lt.mp (hD hy).2), hb _ hy⟩
    choose H hH using witnesses
    exact ⟨H, fun _ T ht t => hH t T ht⟩
  · exact ⟨id, fun h => (hS h).elim⟩

theorem capture {U : Ultrafilter Ground} (hb : SmallBase U)
    {p : Ground → Point} (hp : Strong U p)
    (hc : ∀ F : Envelope, p ⁻¹' closedPoints F ∈ U) :
    ∃ H : Ix → Envelope, Covers H := by
  obtain ⟨B,hB,hbase⟩ := hb
  choose H hH using fun (a : Ix) (n : ℕ) => local_envelope (slice (p '' B a) n)
  refine ⟨H, ?_⟩
  intro F
  obtain ⟨a,ha⟩ := hbase _ (hc F)
  let E := B a \ (p ⁻¹' closedPoints F)
  obtain ⟨M,hM⟩ := eventual_bound ha
  refine ⟨a, fun N => ?_⟩
  obtain ⟨n,hn,hfull⟩ := hp _ (hB a) (max M N)
  have he : #(slice (p '' E) n) < ℵ_ (n : Ordinal) :=
    ((mk_preimage_of_injective (ray n) _ sigma_mk_injective).trans mk_image_le).trans_lt
      (hM n ((le_max_left _ _).trans hn))
  refine ⟨n, (le_max_right _ _).trans hn, fun t => ?_⟩
  obtain ⟨y,⟨x,hx,hxy⟩,hy,hty,hyH⟩ := hH a n hfull _ he t
  have hclose : ray n y ∈ closedPoints F := by
    by_contra hyc
    exact hy ⟨x, ⟨hx, fun hx' => hyc (hxy ▸ (show p x ∈ closedPoints F from hx'))⟩, hxy⟩
  exact ((hclose t hty).trans hyH).le

end Projection

/-- A small base modulo sets of size less than ℵω gives simultaneous
domination on infinitely many levels in the nonregular case. -/
theorem covers_of_irregular {U : Ultrafilter Ground} (hu : IsUniform U) (hb : SmallBase U)
    (hir : ¬ IsRegularizing U) : ∃ H : Ix → Envelope, Covers H := by
  obtain ⟨s,hs⟩ := Projection.first hu hir
  obtain ⟨p,hp,hc⟩ := Projection.second hir hs
  exact Projection.capture hb hp hc

end Erdos1168
end
end

-- Criterion1168.lean
/-!
# A sufficient condition for the negative relation in Erdős problem 1168
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace Erdos1168

/-- The condition is pointwise domination on infinitely many levels
by a single member of a catalogue of size at most ℵ_{ω+1}. -/
theorem cover_of_lowCharacter (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) (h : LowCharacter) :
    ∃ H : Ix → Envelope, Covers H := by
  obtain ⟨U, hu, hb⟩ := h
  by_cases hr : IsRegularizing U
  · exact covers_of_power hu hb hr (power_of_smallDom hc (dom_of_regular hu hb hr hc))
  · exact covers_of_irregular hu hb hr

/-- A uniform ultrafilter on ℵ_ω with a base of size at most ℵ_{ω+1}
modulo sets of size less than ℵ_ω suffices. No strong limit assumption. -/
theorem erdos_1168_of_low_character (h : LowCharacter) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  rcases negative_or_small with hn|hc
  · exact hn
  · obtain ⟨_, hh⟩ := cover_of_lowCharacter hc h
    exact negative_of_cover hh

/-- Transport the conclusion to the universe-polymorphic statement. -/
theorem lift_negative.{u} (h : Negative) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{u}) := by
  intro H
  apply h
  unfold CardinalCountableColorRamsey at H ⊢
  rw [ord_aleph] at H ⊢
  let V := (ω_ (ω+1) : Ordinal.{u}).ToType
  have he : Nonempty (V ≃ Ix) := by
    apply Cardinal.lift_mk_eq'.mp
    simp [V]
  obtain ⟨e⟩ := he
  intro col
  rcases H (col ∘ Sym2.map e) with ⟨A, hzero, hcard⟩ | ⟨n, x, y, z, a, b, c, i, j, k⟩
  · refine Or.inl ⟨e '' A, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact hzero x hx y hy (fun h => hxy (congrArg e h))
    · apply Cardinal.lift_inj.{0,u}.mp
      rw [mk_image_eq_of_injOn_lift e A e.injective.injOn, hcard]
      simp
  · exact Or.inr ⟨n, e x, e y, e z, e.injective.ne a, e.injective.ne b, e.injective.ne c,
      i, j, k⟩

/-- The conclusion has the universe parameter of the source formulation. -/
theorem conditional_1168 (h : LowCharacter) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1)) :=
  lift_negative (erdos_1168_of_low_character h)

end Erdos1168
end
end

-- Audit1168.lean
/-!
# The hypothesis and conclusion with predicates expanded
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace Erdos1168

/-- Use symmetric functions on ordered pairs. The diagonal is immaterial.
Both cardinals in the hypothesis and all quantifiers are explicit. -/
theorem symmetric_witness
    (U : Ultrafilter (ω_ ω : Ordinal.{0}).ToType)
    (uniform : ∀ A ∈ U, #A = ℵ_ ω)
    (B : (ω_ (ω + 1) : Ordinal.{0}).ToType → Set (ω_ ω : Ordinal.{0}).ToType)
    (base : ∀ i, B i ∈ U)
    (refineBase : ∀ A ∈ U, ∃ i, #(B i \ A : Set (ω_ ω : Ordinal.{0}).ToType) < ℵ_ ω) :
    ∃ c : (ω_ (ω + 1) : Ordinal.{0}).ToType → (ω_ (ω + 1) : Ordinal.{0}).ToType → ℕ,
      (∀ x y, c x y = c y x) ∧
      (∀ A : Set (ω_ (ω + 1) : Ordinal.{0}).ToType, #A = ℵ_ (ω + 1) →
        ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ 0 < c x y) ∧
      ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
        c x y = n + 1 → c x z = n + 1 → c y z ≠ n + 1 := by
  have h := erdos_1168_of_low_character ⟨U, uniform, B, base, refineBase⟩
  unfold CardinalCountableColorRamsey at h
  rw [ord_aleph] at h
  obtain ⟨col, hn⟩ := not_forall.mp h
  refine ⟨fun x y => col s(x,y), fun x y => congrArg col Sym2.eq_swap, ?_, ?_⟩
  · intro A hA
    by_contra! hz
    apply hn
    exact Or.inl ⟨A, fun x hx y hy hxy => Nat.eq_zero_of_le_zero (hz x hx y hy hxy), hA⟩
  · intro n x y z hxy hxz hyz xy xz yz
    exact hn (Or.inr ⟨n, x, y, z, hxy, hxz, hyz, xy, xz, yz⟩)

#print axioms erdos_1168_of_low_character
#print axioms symmetric_witness
#print axioms conditional_1168

end Erdos1168
end
end
