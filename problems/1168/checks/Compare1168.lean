/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Extracted from Formal Conjectures revision e93ae72c224b7bcab07254724846a14fb5a1ee9e.
-- Only the predicate and conclusion are used, under the additional hypothesis.
import Criterion1168
open Cardinal Ordinal
open scoped Cardinal Ordinal
namespace External
universe u

def CardinalCountableColorRamsey (κ : Cardinal.{u}) : Prop :=
  ∀ col : Sym2 κ.ord.ToType → ℕ,
    (∃ A : Set κ.ord.ToType,
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → col s(x, y) = 0) ∧
      #A = κ) ∨
    (∃ (n : ℕ) (x y z : κ.ord.ToType),
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      col s(x, y) = n + 1 ∧
      col s(x, z) = n + 1 ∧
      col s(y, z) = n + 1)

example (k : Cardinal.{u}) :
    CardinalCountableColorRamsey k = _root_.CardinalCountableColorRamsey k := rfl

theorem comparison (h : Erdos1168.LowCharacter) : ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1)) :=
  Erdos1168.conditional_1168 h
#print axioms comparison
end External
