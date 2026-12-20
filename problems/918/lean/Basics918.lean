module

public import Chromatic918
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Regular levels, the row index and eventual domination
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

abbrev Level (n : ℕ) := (ω_ ((n : Ordinal.{u}) + 1)).ToType
abbrev Ht := Level.{u} 0
abbrev Ix := (ω_ (ω + 1) : Ordinal.{u}).ToType
abbrev Seq := (n : ℕ) → Level.{u} n
abbrev Point := Σ n : ℕ, Level.{u} n

def EventLT (f g : Seq.{u}) : Prop := ∃ N : ℕ, ∀ n ≥ N, f n < g n

def SmallDom : Prop := ∃ f : Ix.{u} → Seq.{u}, ∀ g, ∃ a, EventLT g (f a)

def Goal : Prop :=
  ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
    ∀ W : Set V, #W ≤ ℵ_ ω → (G.induce W).chromaticCardinal ≤ ℵ₀

theorem level_card (n : ℕ) : #(Level.{u} n) = ℵ_ ((n : Ordinal) + 1) := by simp [Level]
theorem ix_card : #Ix.{u} = ℵ_ (ω + 1) := by simp [Ix]
theorem ht_card : #Ht.{u} = ℵ₁ := by simp [Ht]

instance level_regular (n : ℕ) : IsRegularCardinalOrder (Level.{u} n) := by
  unfold Level
  rw [← ord_aleph]
  exact (isRegular_aleph_add_one _).isRegularCardinalOrder_toType

instance ix_regular : IsRegularCardinalOrder Ix.{u} := by
  unfold Ix
  rw [← ord_aleph]
  exact (isRegular_aleph_add_one _).isRegularCardinalOrder_toType

theorem level_cof (n : ℕ) : Order.cof (Level.{u} n) = ℵ_ ((n : Ordinal) + 1) :=
  Order.cof_eq_cardinalMk.trans (level_card n)
theorem ix_cof : Order.cof Ix.{u} = ℵ_ (ω + 1) := Order.cof_eq_cardinalMk.trans ix_card
theorem ht_cof : Order.cof Ht.{u} = ℵ₁ := Order.cof_eq_cardinalMk.trans ht_card

instance level_nonempty (n : ℕ) : Nonempty (Level.{u} n) :=
  mk_ne_zero_iff.mp ((level_card n).trans_ne (aleph_pos _).ne')
instance ix_nonempty : Nonempty Ix.{u} :=
  mk_ne_zero_iff.mp (ix_card.trans_ne (aleph_pos _).ne')

instance level_noMax (n : ℕ) : NoMaxOrder (Level.{u} n) := by
  rw [← noTopOrder_iff_noMaxOrder, ← Order.one_lt_cof_iff, level_cof]
  exact one_lt_aleph0.trans_le (aleph0_le_aleph _)

instance ix_noMax : NoMaxOrder Ix.{u} := by
  rw [← noTopOrder_iff_noMaxOrder, ← Order.one_lt_cof_iff, ix_cof]
  exact one_lt_aleph0.trans_le (aleph0_le_aleph _)

theorem level_init {n : ℕ} (a : Level.{u} n) : #(Iio a) ≤ ℵ_ (n : Ordinal) := by
  rw [← Order.lt_succ_iff, succ_aleph, ← level_card]
  exact mk_Iio_lt a (by simp [Level])

theorem ix_init (a : Ix.{u}) : #(Iio a) ≤ ℵ_ ω := by
  rw [← Order.lt_succ_iff, succ_aleph, ← ix_card]
  exact mk_Iio_lt a (by simp [Ix])

theorem ht_init (a : Ht.{u}) : (Iio a).Countable :=
  le_aleph0_iff_set_countable.mp (by simpa using level_init a)

theorem tag_exists : Nonempty (Ht.{u} ↪ (ℕ → Bool)) := by
  apply Cardinal.lift_mk_le'.mp
  simp only [ht_card, mk_arrow, Cardinal.lift_id, mk_nat, mk_bool, two_power_aleph0]
  simpa using (aleph_one_le_continuum.{u})

def tag : Ht.{u} ↪ (ℕ → Bool) := Classical.choice tag_exists

end Erdos918
