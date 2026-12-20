module

public import Graph918

/-!
# Cofinal families contain pairs passing the finite tests

We remember only one point at each earlier level, together with its height.
This makes the number of conditions small regardless of the continuum.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

namespace Levels

def Cof (A : Set Row.{u}) (n : ℕ) : Prop :=
  ∀ d : Seq.{u}, ∃ a ∈ A, ∀ j ≤ n, d j < height a j

abbrev Pattern (n : ℕ) := (j : Fin (n+1)) → Level.{u} j × Level.{u} j

variable {n : ℕ} {A : Set Row.{u}}

theorem pattern_small (n : ℕ) : #(Pattern.{u} n) ≤ #(Level.{u} n) := by
  have h (j : Fin (n+1)) : Nonempty (Level.{u} j ↪ Level.{u} n) := by
    apply (Cardinal.le_def ..).mp
    rw [level_card, level_card, aleph_le_aleph]
    rw [← Nat.cast_succ, ← Nat.cast_succ]
    exact Nat.cast_le.mpr (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))
  let e j := Classical.choice (h j)
  let f (p : Pattern n) (j : Fin (n+1)) := (e j (p j).1, e j (p j).2)
  have hf : Injective f := by
    intro p q he
    funext j
    have hh := Prod.mk.inj (congrFun he j)
    exact Prod.ext ((e j).injective hh.1) ((e j).injective hh.2)
  refine (mk_le_of_injective hf).trans ?_
  rw [mk_arrow, mk_prod, Cardinal.lift_id, Cardinal.lift_uzero, lift_mk_fin,
      mul_eq_self (level_large n).le, power_natCast]
  exact power_nat_le (level_large n).le

def Fits (p : Pattern.{u} n) (a : Row.{u}) : Prop :=
  ∀ j : Fin (n+1), height a j = (p j).1 ∧ ∃ i, a j i = (p j).2

def fibre (A : Set Row.{u}) (p : Pattern.{u} n) : Set Row.{u} := {a | a ∈ A ∧ Fits p a}

def High (A : Set Row.{u}) (k : ℕ) : Prop :=
  ∀ x : Level k, ∃ a ∈ A, x < height a k

/-- Discard all bounded last fibres at once. -/
theorem thin (h : Cof A (n+1)) :
    ∃ B ⊆ A, Cof B n ∧ ∀ a ∈ B, ∀ p : Pattern n, Fits p a → High (fibre A p) (n+1) := by
  classical
  have hb (p : Pattern n) : ∃ b : Level (n+1), ¬High (fibre A p) (n+1) →
      ∀ a ∈ fibre A p, height a (n+1) ≤ b := by
    by_cases hp : High (fibre A p) (n+1)
    · exact ⟨Classical.arbitrary _, fun h' => (h' hp).elim⟩
    unfold High at hp
    push Not at hp
    obtain ⟨x,hx⟩ := hp
    exact ⟨x,fun _ => hx⟩
  choose b hb' using hb
  obtain ⟨z,hz⟩ := bound (mk_range_le.trans_lt ((pattern_small n).trans_lt (level_next n)))
    (s := range b)
  let B := {a | a ∈ A ∧ z < height a (n+1)}
  refine ⟨B, fun a ha => ha.1, ?_, ?_⟩
  · intro d
    obtain ⟨a,ha,hd⟩ := h (Function.update d (n+1) z)
    refine ⟨a, ⟨ha, ?_⟩, fun j hj => ?_⟩
    · simpa using hd (n+1) le_rfl
    · have hj' := Nat.lt_succ_of_le hj
      simpa only [Function.update_of_ne hj'.ne] using hd j hj'.le
  · intro a ha p hp
    by_contra hn
    exact (hb' p hn a ⟨ha.1,hp⟩).not_gt ((hz _ (mem_range_self p)).trans ha.2)

theorem retain {a b : Row.{u}} (h : Test n a b) :
    ∃ p q : Pattern n, Fits p a ∧ Fits q b ∧
      ∀ a' b', Fits p a' → Fits q b' → Test n a' b' ∧ height b' n = height b n := by
  have hw (k : ℕ) : ∃ i j : ℕ, k < n → a (k+1) i < b (k+1) j ∧
      height b k ≤ code (b (k+1) j) (a (k+1) i) := by
    by_cases hk : k < n
    · obtain ⟨i,j,hh⟩ := h.cross k hk
      exact ⟨i,j,fun _ => hh⟩
    · exact ⟨0,0,fun h' => (hk h').elim⟩
  choose i j hij using hw
  let p : Pattern n := fun k => (height a k, a k (i (k.val - 1)))
  let q : Pattern n := fun k => (height b k, b k (j (k.val - 1)))
  refine ⟨p, q, fun k => ⟨rfl, _, rfl⟩, fun k => ⟨rfl, _, rfl⟩, ?_⟩
  intro a' b' ha hb
  have ha' (k) (hk : k ≤ n) : height a' k = height a k := (ha ⟨k,Nat.lt_succ_of_le hk⟩).1
  have hb' (k) (hk : k ≤ n) : height b' k = height b k := (hb ⟨k,Nat.lt_succ_of_le hk⟩).1
  refine ⟨⟨?_, ?_⟩, hb' n le_rfl⟩
  · intro k hk
    rw [ha' k hk, hb' k hk]
    exact h.higher k hk
  · intro k hk
    obtain ⟨r, hr⟩ := (ha ⟨k+1,Nat.succ_lt_succ hk⟩).2
    obtain ⟨s, hs⟩ := (hb ⟨k+1,Nat.succ_lt_succ hk⟩).2
    change a' (k+1) r = a (k+1) (i k) at hr
    change b' (k+1) s = b (k+1) (j k) at hs
    refine ⟨r,s,?_⟩
    rw [hr, hs, hb' k hk.le]
    exact hij k hk

end Levels

end Erdos918
