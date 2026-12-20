module

public import Convention1218
public import Bloom1218

/-!
# Conditional versions of the finite-subset statement of Erdős problem 1218

See ../checks/Compare1218.lean for the comparison with Formal Conjectures.
-/

@[expose] public section

open Cardinal Ordinal
open scoped Cardinal Ordinal
namespace Erdos1218

theorem finset_of_square
    (additional : SquareWidth (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) (ℵ_ ω) ∨
      IndexedSquare (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) (ℵ_ ω))
    (gch : ∀ a : Ordinal.{0}, 2 ^ ℵ_ a = ℵ_ (Order.succ a)) :
    ¬ Arrow (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) ℵ₀ :=
  (bloom_of_square gch additional).not_arrow

theorem finset_of_traces
    (additional : TraceCondition (ℵ_ ω : Cardinal.{0}) (ℵ_ (ω_ (ω + 1))))
    (gch : ∀ a : Ordinal.{0}, 2 ^ ℵ_ a = ℵ_ (Order.succ a)) :
    ¬ Arrow (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) ℵ₀ :=
  (bloom_of_traces gch additional).not_arrow

end Erdos1218

#print axioms Erdos1218.negative_of_square
#print axioms Erdos1218.negative_of_traces
#print axioms Erdos1218.negative_iff
#print axioms Erdos1218.SquareWidth.traces
#print axioms Erdos1218.IndexedSquare.traces
#print axioms Erdos1218.BoundedIndexed.traces
#print axioms Erdos1218.bloom_of_square
#print axioms Erdos1218.bloom_of_traces
#print axioms Erdos1218.finset_of_square
#print axioms Erdos1218.finset_of_traces
