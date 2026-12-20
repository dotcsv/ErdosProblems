module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Set Cardinal Ordinal
noncomputable section
namespace Erdos1170

abbrev K := (Ordinal.omega.{0} 1).ToType
abbrev L := (Ordinal.omega.{0} 2).ToType
abbrev Tag := ℕ × K × K
abbrev Pat := Finset (ℕ × K)
abbrev Test := ℕ → Finset Tag

def parity (g : Tag → ZMod 2) (B : Finset Tag) : ZMod 2 :=
  ∑ w ∈ B, g w

def marks (f : L → K → K) (t : L) (p : Pat) : Finset Tag := by
  classical
  exact p.image (fun w => (w.1, w.2, f t w.2))

structure Scheme where
  f : L → K → K
  h : L → K → K
  g : K → Tag → ZMod 2
  code : Test → K
  apart : ∀ s t : L, s < t → ∃ b : K, ∀ y ≥ b, f s y ≠ f t y
  grow : ∀ s t : L, s < t → ∃ b : K, ∀ y ≥ b, h s y < h t y
  guard : ∀ (t : L) (s : ℕ → L) (B : Test), (∀ i, s i < t) →
    ∃ b : K, ∀ y ≥ b, ∀ p : Pat, (∀ w ∈ p, w.2 ≤ y) →
      code (fun i => B i ∪ marks f (s i) p) < h t y
  split : ∀ (m : K) (B : Test), Function.Injective B → code B ≤ m →
    ∃ i j : ℕ, parity (g m) (B i) ≠ parity (g m) (B j)

end Erdos1170
