import Ordinals1170

open Set Ordinal

-- Positive assertion stated using arbitrary symmetric Boolean functions
-- and strictly increasing enumerations, without the project's definitions.
theorem check_question :
    ¬ ∀ α < Ordinal.omega.{0} 2,
      ∀ c : Iio (Ordinal.omega.{0} 2) → Iio (Ordinal.omega.{0} 2) → Bool,
        (∀ x y, c x y = c y x) →
        ∃ f : Iio α → Iio (Ordinal.omega.{0} 2), StrictMono f ∧
          ∃ b : Bool, ∀ i j, i < j → c (f i) (f j) = b := by
  intro positive
  obtain ⟨hd, c, symm, split⟩ := Erdos1170.no_mono_copy
  obtain ⟨f, hf, b, same⟩ := positive _ hd (fun x y => decide (c x y = 0))
    (fun x y => by rw [symm x y])
  cases b with
  | false =>
    obtain ⟨i,j,hij,h⟩ := split f hf 1
    have hz : c (f i) (f j) ≠ 0 := of_decide_eq_false (same i j hij)
    omega
  | true =>
    obtain ⟨i,j,hij,h⟩ := split f hf 0
    exact h (of_decide_eq_true (same i j hij))

#print axioms check_question
