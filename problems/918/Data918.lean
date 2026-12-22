module

public import Basics918

/-!
# The closure property used by the finite-level graph

The positions within a level need not be in order, and repetitions are harmless.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

abbrev Row := (n : ℕ) → ℕ → Level.{u} n

def entries (a : Row.{u}) : Set Point.{u} :=
  {x | ∃ i : ℕ, a x.1 i = x.2}

def Hits (a : Row.{u}) (F : Finset Point.{u} → Seq.{u}) : Prop :=
  ∀ (s : Finset Point.{u}), (↑s : Set Point) ⊆ entries a →
    ∀ n : ℕ, ∃ i : ℕ, F s n < a n i

def Rich : Prop :=
  ∃ A : Set Row.{u}, #A ≤ ℵ_ (ω + 1) ∧
    ∀ F : Finset Point.{u} → Seq.{u}, ∃ a ∈ A, Hits a F

end Erdos918
