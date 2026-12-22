module

public import Fibre918

/-!
# Extending the tests by one more level

The two lower patterns have unbounded last fibres. In the first we need only
as many last entries as the size of the preceding level. One injection at a
higher entry of the second fibre cannot send all of them below a fixed cut.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

namespace Levels

theorem cross_last {n : ℕ} {A B : Set Row.{u}} (ha : High A (n+1)) (hb : High B (n+1))
    (cut : Level n) :
    ∃ a ∈ A, ∃ b ∈ B, height a (n+1) < height b (n+1) ∧
      ∃ i j, a (n+1) i < b (n+1) j ∧ cut ≤ code (b (n+1) j) (a (n+1) i) := by
  let U := {x : Level (n+1) | ∃ a ∈ A, ∃ i, a (n+1) i = x}
  have hu : IsCofinal U := by
    intro x
    obtain ⟨a, hA, hh⟩ := ha x
    obtain ⟨i, hi⟩ := above hh
    exact ⟨_, ⟨a,hA,i,rfl⟩,hi.le⟩
  have hl : #(Level n) ≤ #U :=
    (level_next n).le.trans (Order.cof_eq_cardinalMk.symm.le.trans (Order.cof_le hu))
  obtain ⟨D,hd,hsize⟩ := le_mk_iff_exists_subset.mp hl
  have pick (x : D) : ∃ a ∈ A, ∃ i, a (n+1) i = x.val := hd x.property
  choose a ha' i hi using pick
  let f (x : D) := height (a x) (n+1)
  have hs : #(range f) < #(Level (n+1)) :=
    mk_range_le.trans_lt (hsize.trans_lt (level_next n))
  obtain ⟨z,hz⟩ := bound hs
  obtain ⟨b, hB, hh⟩ := hb z
  obtain ⟨j,hj⟩ := above hh
  have hx (x : D) : x.val < b (n+1) j := by
    rw [← hi x]
    exact (entry_le _ _ _).trans_lt ((hz (f x) (mem_range_self x)).trans hj)
  have good : ∃ x : D, cut ≤ code (b (n+1) j) x.val := by
    by_contra! hbad
    let e (x : D) : Iio cut := ⟨_, hbad x⟩
    have he : Injective e := fun x y eq =>
      Subtype.ext (code_inj (hx x) (hx y) (congrArg Subtype.val eq))
    have hcut := mk_Iio_lt cut (by simp [Level])
    exact hcut.not_ge (hsize.symm.le.trans (mk_le_of_injective he))
  obtain ⟨x,hc⟩ := good
  refine ⟨a x, ha' x, b, hB, (hz _ (mem_range_self x)).trans hh, i x, j, ?_⟩
  rw [hi x]
  exact ⟨hx x,hc⟩

theorem find_pair {n : ℕ} {A : Set Row.{u}} (h : Cof A n) :
    ∃ a ∈ A, ∃ b ∈ A, Test n a b := by
  induction n generalizing A with
  | zero =>
    obtain ⟨a,ha,-⟩ := h (fun _ => Classical.arbitrary _)
    obtain ⟨b,hb,hh⟩ := h (height a)
    exact ⟨a,ha,b,hb,hh,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨B, -, hB, hh⟩ := thin h
    obtain ⟨a,ha,b,hb,ht⟩ := ih hB
    obtain ⟨p,q,hp,hq,hkeep⟩ := retain ht
    obtain ⟨a',⟨ha',hp'⟩,b',⟨hb',hq'⟩,hlt,hc⟩ :=
      cross_last (hh a ha p hp) (hh b hb q hq) (height b n)
    obtain ⟨ht', he⟩ := hkeep a' b' hp' hq'
    refine ⟨a',ha',b',hb',⟨?_,?_⟩⟩
    · intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl|hlt'
      · exact hlt
      · exact ht'.higher k (Nat.le_of_lt_succ hlt')
    · intro k hk
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|hlt'
      · rw [he]
        exact hc
      · exact ht'.cross k hlt'

end Levels

end Erdos918
