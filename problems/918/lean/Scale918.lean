module

public import Basics918

/-!
# Diagonal bounds and increasing families in the product

At coordinate n we need only bound the first ℵₙ members of the family.
Regularity of ℵₙ₊₁ makes the bound strict. The recursion below allows
additional requirements, including the ones used in the large cofinality case.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

theorem exists_level_bound {n : ℕ} {s : Set (Level.{u} n)}
    (hs : #s < ℵ_ ((n : Ordinal) + 1)) : ∃ b, ∀ x ∈ s, x < b := by
  apply not_isCofinal_iff.mp
  rw [← level_cof] at hs
  exact fun h => hs.not_ge (Order.cof_le h)

/-- Every point lies in all sufficiently late sets of the cover.
The set at stage n has size at most ℵₙ. -/
theorem small_cover {A : Type u} (hA : #A ≤ ℵ_ ω) :
    ∃ S : ℕ → Set A, (∀ n, #(S n) ≤ ℵ_ (n : Ordinal)) ∧
      ∀ x, ∃ N : ℕ, ∀ n ≥ N, x ∈ S n := by
  have ha : #A ≤ #((ω_ ω : Ordinal.{u}).ToType) := by simpa using hA
  obtain ⟨e⟩ := (Cardinal.le_def ..).mp ha
  let S (n : ℕ) : Set A := {x | (e x).toOrd.val < ω_ (n : Ordinal)}
  refine ⟨S, ?_, ?_⟩
  · intro n
    let j : S n → (ω_ (n : Ordinal.{u})).ToType :=
      fun x => ToType.mk ⟨(e x.val).toOrd.val, x.property⟩
    have hj : Injective j := by
      intro x y h
      apply Subtype.ext
      apply e.injective
      apply ToType.mk.symm.injective
      have hxy := (ToType.mk (o := ω_ (n : Ordinal.{u}))).injective h
      have hval := congrArg Subtype.val hxy
      exact Subtype.ext hval
    simpa using mk_le_of_injective hj
  · intro x
    have hx : (e x).toOrd.val < ω_ ω := (e x).toOrd.property
    obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup'
      (hx.trans_eq (apply_omega0_of_isNormal isNormal_omega).symm)
    exact ⟨N, fun n hn => hN.trans_le (omega_le_omega.mpr (Nat.cast_le.mpr hn))⟩

theorem diagonal_bound {A : Type u} (hA : #A ≤ ℵ_ ω) (g : A → Seq.{u}) :
    ∃ b : Seq.{u}, ∀ x, EventLT (g x) b := by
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
    (P : (a : Ix.{u}) → (Iio a → Seq.{u}) → Seq.{u} → Prop)
    (step : ∀ a g (b : Seq.{u}), ∃ z, b ≤ z ∧ P a g z) :
    ∃ f : Ix.{u} → Seq.{u}, (∀ a b, a < b → EventLT (f a) (f b)) ∧
      ∀ a, P a (fun x => f x.val) (f a) := by
  have aux (a : Ix.{u}) (g : Iio a → Seq.{u}) :
      ∃ z, (∀ x, EventLT (g x) z) ∧ P a g z := by
    obtain ⟨b, hb⟩ := diagonal_bound (ix_init a) g
    obtain ⟨z, hz, hp⟩ := step a g b
    refine ⟨z, fun x => ?_, hp⟩
    obtain ⟨N, hN⟩ := hb x
    exact ⟨N, fun n hn => (hN n hn).trans_le (hz n)⟩
  choose F hF using aux
  let G (a : Ix.{u}) (g : (x : Ix.{u}) → x < a → Seq.{u}) : Seq.{u} :=
    F a (fun x => g x.val x.property)
  let f := wellFounded_lt.fix (C := fun _ => Seq.{u}) G
  have hf (a : Ix.{u}) : f a = F a (fun x => f x.val) :=
    wellFounded_lt.fix_eq G a
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    rw [hf b]
    exact (hF b (fun x => f x.val)).1 ⟨a, hab⟩
  · intro a
    rw [hf a]
    exact (hF a (fun x => f x.val)).2

theorem has_scale (hd : SmallDom.{u}) :
    ∃ f : Ix.{u} → Seq.{u}, (∀ a b, a < b → EventLT (f a) (f b)) ∧
      ∀ g, ∃ a, EventLT g (f a) := by
  obtain ⟨d, hd⟩ := hd
  obtain ⟨f, hf, hfd⟩ := increasing_family (fun a _ z => d a ≤ z)
    (fun a _ b => ⟨b ⊔ d a, le_sup_left, le_sup_right⟩)
  refine ⟨f, hf, fun g => ?_⟩
  obtain ⟨a, N, hN⟩ := hd g
  exact ⟨a, N, fun n hn => (hN n hn).trans_le (hfd a n)⟩

end Erdos918
