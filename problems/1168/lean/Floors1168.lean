module

public import Base1168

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
