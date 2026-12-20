module

public import CharIdeals

/-!
# Check the quantified base replacement statement with definitions unfolded
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace FilterCharacter

universe u

theorem raw_replacement {X : Type u} (D : Ultrafilter X)
    (infinite : ℵ₀ ≤ #X) (hu : ∀ A ∈ D, #A = #X)
    (B : Set (Set X)) (members : ∀ b ∈ B, b ∈ D)
    (almost : ∀ A ∈ D, ∃ b ∈ B, #(b \ A : Set X) < #X) :
    ∃ C : Set (Set X), (∀ c ∈ C, c ∈ D) ∧
      (∀ A ∈ D, ∃ c ∈ C, c ⊆ A) ∧ #C ≤ #B := by
  obtain ⟨C, hc, hle⟩ := exact_of_almost infinite (D := D) hu (B := B) ⟨members, almost⟩
  exact ⟨C,hc.1,hc.2,hle⟩

theorem raw_equality {X : Type u} (D : Ultrafilter X)
    (infinite : ℵ₀ ≤ #X) (hu : ∀ A ∈ D, #A = #X) :
    sInf {κ | ∃ B : Set (Set X), ((∀ b ∈ B, b ∈ D) ∧
      ∀ A ∈ D, ∃ b ∈ B, b ⊆ A) ∧ #B = κ} =
    sInf {κ | ∃ B : Set (Set X), ((∀ b ∈ B, b ∈ D) ∧
      ∀ A ∈ D, ∃ b ∈ B, #(b \ A : Set X) < #X) ∧ #B = κ} :=
  character_eq_almostCharacter (D := D) infinite hu

#print axioms lower_bound
#print axioms stable_partition
#print axioms exact_of_almost
#print axioms character_eq_almostCharacter
#print axioms raw_replacement
#print axioms raw_equality
#print axioms Ideals.dichotomy

end FilterCharacter
