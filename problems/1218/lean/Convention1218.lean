module

public import Triples1218

/-!
# Equivalence with the finite-subset convention

This file identifies the abstract coloring theorem with the negation of
the partition arrow on Finsets. It works in an arbitrary universe.
The comparison in checks/Compare1218.lean tests it against the predicate
and targets of Formal Conjectures. Formalization by OpenAI Codex.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

def Arrow (lam theta : Cardinal.{u}) : Prop :=
  ∀ (X : Type u), #X = Order.succ lam →
    ∀ c : {s : Finset X // s.card = 3} → theta.ord.ToType,
      ∃ (p : theta.ord.ToType) (H : Set X),
        #H = (if typein LT.lt p = 0 then lam else 4) ∧
        ∀ (s : Finset X) (hs : s.card = 3), (↑s : Set X) ⊆ H → c ⟨s, hs⟩ = p

variable {lam theta : Cardinal.{u}}

theorem Negative.not_arrow (h : Negative lam theta) : ¬Arrow lam theta := by
  obtain ⟨c, hc⟩ := h
  intro h'
  obtain ⟨p, H, hH, hm⟩ := h' (Points lam) (points_card lam) (fun s ↦ c ↑s.val)
  obtain ⟨A, ha, hcard, hne⟩ := hc H p hH.ge
  obtain ⟨s, rfl, hs⟩ := (mk_set_eq_nat_iff_finset (n := 3)).mp (by simpa using hcard)
  exact hne (hm s hs ha)

theorem negative_iff (ht : 0 < theta) : Negative lam theta ↔ ¬Arrow lam theta := by
  classical
  refine ⟨Negative.not_arrow, fun hn ↦ ?_⟩
  by_contra h
  apply hn
  intro X hx c
  obtain ⟨f⟩ := Cardinal.eq.mp ((points_card lam).trans hx.symm)
  have hne : Nonempty theta.ord.ToType :=
    mk_ne_zero_iff.mp (by simpa using ht.ne')
  let d (A : Set (Points lam)) :=
    if hA : ∃ s : Finset X, (s : Set X) = f '' A ∧ s.card = 3 then
      c ⟨hA.choose, hA.choose_spec.2⟩
    else Classical.choice hne
  by_contra no
  apply h
  refine ⟨d, ?_⟩
  intro H p hH
  obtain ⟨B, hb, hB⟩ := subset_card hH
  by_contra all
  apply no
  refine ⟨p, f '' B, (mk_image_eq f.injective).trans hB, ?_⟩
  intro s hs ha
  let A := f.symm '' (s : Set X)
  have hu : f '' A = (s : Set X) := by simp [A, Set.image_image]
  have hsub : A ⊆ H := by
    apply Subset.trans _ hb
    rintro _ ⟨x, hx', rfl⟩
    obtain ⟨y, hy, rfl⟩ := ha hx'
    simpa using hy
  have hcard : #A = 3 := by
    rw [← mk_image_eq f.injective, hu]
    exact (mk_set_eq_nat_iff_finset (n := 3)).mpr ⟨s, rfl, hs⟩ |>.trans (by simp)
  have hc : d A = p := by
    by_contra hd
    exact all ⟨A, hsub, hcard, hd⟩
  have he : ∃ t : Finset X, (t : Set X) = f '' A ∧ t.card = 3 := ⟨s, hu.symm, hs⟩
  have heq : he.choose = s := Finset.coe_injective (he.choose_spec.1.trans hu)
  rw [show d A = c ⟨s,hs⟩ by
    unfold d
    rw [dite_eq_left he]
    exact congrArg c (Subtype.ext heq)] at hc
  exact hc

end Erdos1218
