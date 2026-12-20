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
module

public import Convention1218
public import Bloom1218

/-!
# Test against the exact partition predicate for problem 1218

The definitions of cardinalPartitionRel, GCH and targets are excerpts
from google-deepmind/formal-conjectures at 1888ddd409b7063999cf825847611f92f786f481.
See LICENSE in this directory. Imports and surrounding declarations
have been changed. This file does not import any unproved conjectures.
The equivalence and conditional proofs are by OpenAI Codex.
-/

@[expose] public section

open Cardinal Ordinal
open scoped Cardinal Ordinal
universe u
namespace Combinatorics

def cardinalPartitionRel (μ : Cardinal.{u}) (r : ℕ) (γ : Ordinal.{u})
    (ν : γ.ToType → Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A = μ →
    ∀ col : {s : Finset A // s.card = r} → γ.ToType,
      ∃ (i : γ.ToType) (H : Set A),
        #H = ν i ∧
        ∀ (s : Finset A) (hs : s.card = r), (↑s : Set A) ⊆ H → col ⟨s, hs⟩ = i

end Combinatorics

namespace Cardinal

def GCH : Prop := ∀ o : Ordinal.{0}, (2 : Cardinal.{0}) ^ ℵ_ o = ℵ_ (Order.succ o)

end Cardinal

open Combinatorics
namespace Erdos1218

noncomputable def targets (κ₀ κ : Cardinal.{0}) : (ω : Ordinal.{0}).ToType → Cardinal.{0} :=
  fun i ↦ if typein (α := (ω : Ordinal.{0}).ToType) (· < ·) i = 0 then κ₀ else κ

theorem catalogue_iff (lam : Cardinal.{0}) :
    Negative lam ℵ₀ ↔ ¬cardinalPartitionRel (Order.succ lam) 3 ω (targets lam 4) := by
  have h := negative_iff (lam := lam) (theta := ℵ₀) aleph0_pos
  let P (o : Ordinal.{0}) : Prop := cardinalPartitionRel (Order.succ lam) 3 o
    (fun p ↦ if typein LT.lt p = 0 then lam else 4)
  change Negative lam ℵ₀ ↔ ¬ P (ℵ₀).ord at h
  rw [ord_aleph0] at h
  exact h

theorem erdos_1218_of_square
    (additional : SquareWidth (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) (ℵ_ ω) ∨
      IndexedSquare (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) (ℵ_ ω)) :
    GCH → ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1))) 4) := by
  intro hg
  rw [← succ_aleph]
  exact (catalogue_iff _).mp (bloom_of_square hg additional)

theorem erdos_1218_of_traces
    (additional : TraceCondition (ℵ_ ω : Cardinal.{0}) (ℵ_ (ω_ (ω + 1)))) :
    GCH → ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1))) 4) := by
  intro hg
  rw [← succ_aleph]
  exact (catalogue_iff _).mp (bloom_of_traces hg additional)

end Erdos1218

#print axioms Erdos1218.catalogue_iff
#print axioms Erdos1218.erdos_1218_of_square
#print axioms Erdos1218.erdos_1218_of_traces
