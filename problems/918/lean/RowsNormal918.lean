module

public import Basics918

/-!
# Normal recursion with bounds depending on the initial segment

At each index y take the least upper bound of the raises requested
at all x below y. A raise exceeds both the current value and the bound
computed from the sequence up to and including x. At limit indices each
raise has already been met at some intermediate index, giving continuity.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

/-- Strictly exceed every earlier bound while retaining continuity at limits. -/
theorem rows_normal (B : (x : Level.{u} 2) → (Iic x → Ix.{u}) → Ix.{u}) :
    ∃ d : Level.{u} 2 → Ix.{u}, Order.IsNormal d ∧
      ∀ x y, x < y → B x (fun i => d i.val) < d y := by
  have hsize : #(Level.{u} 2) < Order.cof Ix.{u} := by
    rw [level_card, ix_cof, aleph_lt_aleph, ← Nat.cast_succ]
    exact (Ordinal.natCast_lt_omega0 _).trans (lt_add_one _)
  choose next hnext using fun a : Ix.{u} => exists_gt a
  let step (x : Level.{u} 2) (g : Iic x → Ix.{u}) : Ix.{u} :=
    next (max (g ⟨x, mem_Iic.mpr le_rfl⟩) (B x g))
  let requests (y : Level.{u} 2) (g : (x : Level.{u} 2) → x < y → Ix.{u}) :
      Iio y → Ix.{u} :=
    fun x => step x.val (fun i => g i.val (i.property.trans_lt x.property))
  have pick (y : Level.{u} 2) (g : (x : Level.{u} 2) → x < y → Ix.{u}) :
      ∃ a, IsLUB (range (requests y g)) a := by
    have hsmall : #(range (requests y g)) < Order.cof Ix.{u} :=
      (mk_range_le.trans (mk_set_le _)).trans_lt hsize
    have hb : BddAbove (range (requests y g)) :=
      .of_not_isCofinal fun h => hsmall.not_ge (Order.cof_le h)
    obtain ⟨a, ha⟩ := WellFoundedLT.exists_minimal inferInstance _ hb
    exact ⟨a, minimal_iff_isLeast.mp ha⟩
  choose F hF using pick
  let d := wellFounded_lt.fix (C := fun _ => Ix.{u}) F
  let r (x : Level.{u} 2) := step x (fun i => d i.val)
  have hd (y : Level.{u} 2) : IsLUB (range fun x : Iio y => r x.val) (d y) := by
    have heq : d y = F y (fun x _ => d x) := wellFounded_lt.fix_eq F y
    rw [heq]
    exact hF y (fun x _ => d x)
  have hle (x y : Level.{u} 2) (hxy : x < y) : r x ≤ d y :=
    (hd y).1 ⟨⟨x, hxy⟩, rfl⟩
  refine ⟨d, Order.isNormal_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    exact ((le_max_left ..).trans_lt (hnext _)).trans_le (hle x y hxy)
  · intro y hy b hb
    apply (hd y).2
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hxz, hzy⟩ := hy.lt_iff_nonempty_Ioo.mp x.property
    exact (hle x.val z hxz).trans (hb z hzy)
  · intro x y hxy
    exact ((le_max_right ..).trans_lt (hnext _)).trans_le (hle x y hxy)

end Erdos918
