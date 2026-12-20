module

public import Basics918

/-!
# The weak guessing principle needed to select rows
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

/-- A family of κ increasing ω₁-sequences. One member lies in the range of each
continuous increasing map from ω₃ to κ. -/
def Guessing : Prop :=
  ∃ C : Ix.{u} → Ht.{u} → Ix.{u}, ∀ d : Level.{u} 2 → Ix.{u}, Order.IsNormal d →
    ∃ i, StrictMono (C i) ∧ range (C i) ⊆ range d

end Erdos918
