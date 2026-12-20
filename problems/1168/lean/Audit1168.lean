module

public import Criterion1168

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
