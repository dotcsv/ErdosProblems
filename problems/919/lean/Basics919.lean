module

public import Chromatic919
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# The two regular orders used for Erdős 919
The first uncountable ordinal indexes the heights and tags. The second indexes rows.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos919

abbrev Ht := (ω₁ : Ordinal.{u}).ToType
abbrev Ix := (ω_ 2 : Ordinal.{u}).ToType

theorem ht_card : #Ht.{u} = ℵ₁ := by simp [Ht]
theorem ix_card : #Ix.{u} = ℵ_ 2 := by simp [Ix]

theorem a12 : (ℵ₁ : Cardinal.{u}) < ℵ_ 2 := aleph_lt_aleph.mpr one_lt_two

instance ht_regular : IsRegularCardinalOrder Ht.{u} := by
  unfold Ht
  rw [← ord_aleph]
  exact isRegular_aleph_one.isRegularCardinalOrder_toType

instance ix_regular : IsRegularCardinalOrder Ix.{u} := by
  unfold Ix
  rw [← ord_aleph]
  apply Cardinal.IsRegular.isRegularCardinalOrder_toType
  simpa only [one_add_one_eq_two] using (isRegular_aleph_add_one.{u} 1)

theorem ht_cof : Order.cof Ht.{u} = ℵ₁ := Order.cof_eq_cardinalMk.trans ht_card
theorem ix_cof : Order.cof Ix.{u} = ℵ_ 2 := Order.cof_eq_cardinalMk.trans ix_card

theorem ht_unc : Order.cof Ht.{u} ≠ ℵ₀ := by rw [ht_cof]; exact aleph0_lt_aleph_one.ne'
theorem ix_unc : Order.cof Ix.{u} ≠ ℵ₀ := by
  rw [ix_cof]
  exact (aleph0_lt_aleph_one.trans a12).ne'

instance ht_nonempty : Nonempty Ht.{u} :=
  mk_ne_zero_iff.mp (ht_card.trans_ne (aleph_pos _).ne')
instance ix_nonempty : Nonempty Ix.{u} :=
  mk_ne_zero_iff.mp (ix_card.trans_ne (aleph_pos _).ne')

instance ht_noMax : NoMaxOrder Ht.{u} := by
  rw [← noTopOrder_iff_noMaxOrder, ← Order.one_lt_cof_iff, ht_cof]
  exact one_lt_aleph0.trans aleph0_lt_aleph_one

instance ix_noMax : NoMaxOrder Ix.{u} := by
  rw [← noTopOrder_iff_noMaxOrder, ← Order.one_lt_cof_iff, ix_cof]
  exact one_lt_aleph0.trans (aleph0_lt_aleph_one.trans a12)

theorem ht_init (c : Ht.{u}) : (Iio c).Countable := by
  apply le_aleph0_iff_set_countable.mp
  apply lt_aleph_one_iff.mp
  rw [← ht_card]
  exact mk_Iio_lt c (by simp [Ht])

theorem ix_init (a : Ix.{u}) : #(Iio a) ≤ ℵ₁ := by
  rw [← Order.lt_succ_iff, succ_aleph, one_add_one_eq_two, ← ix_card]
  exact mk_Iio_lt a (by simp [Ix])

theorem bound_ht {s : Set Ht.{u}} (hs : s.Countable) :
    ∃ b, ∀ c ∈ s, c < b := by
  apply not_isCofinal_iff.mp
  intro h
  have hn := (Order.cof_le h).trans (le_aleph0_iff_set_countable.mpr hs)
  rw [ht_cof] at hn
  exact aleph0_lt_aleph_one.not_ge hn

theorem bound_ix {s : Set Ix.{u}} (hs : #s ≤ ℵ₁) :
    ∃ b, ∀ a ∈ s, a < b := by
  apply not_isCofinal_iff.mp
  intro h
  have hn := (Order.cof_le h).trans hs
  rw [ix_cof] at hn
  exact a12.not_ge hn

theorem tag_exists : Nonempty (Ht.{u} ↪ (ℕ → Bool)) := by
  apply Cardinal.lift_mk_le'.mp
  simp only [ht_card, mk_arrow, Cardinal.lift_id, mk_nat, mk_bool, two_power_aleph0]
  simpa using (aleph_one_le_continuum.{u})

def tag : Ht.{u} ↪ (ℕ → Bool) := Classical.choice tag_exists

theorem exists_index (a : Ix.{u}) : Nonempty (Iio a ↪ Ht.{u}) :=
  (Cardinal.le_def ..).mp ((ix_init a).trans_eq ht_card.symm)

def index (a : Ix.{u}) : Iio a ↪ Ht.{u} := Classical.choice (exists_index a)

/-- Total notation for the injection e_a below a. Values at other inputs are irrelevant. -/
def idx (a x : Ix.{u}) : Ht.{u} :=
  if h : x < a then index a ⟨x, h⟩ else Classical.arbitrary _

theorem idx_inj {a x z : Ix.{u}} (hx : x < a) (hz : z < a)
    (he : idx a x = idx a z) : x = z := by
  simp only [idx, hx, hz, ↓reduceDIte] at he
  exact congrArg Subtype.val ((index a).injective he)

end Erdos919
