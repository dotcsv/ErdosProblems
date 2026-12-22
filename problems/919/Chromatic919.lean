/-
The definition of SimpleGraph.chromaticCardinal follows Formal Conjectures,
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean.
Copyright 2025 The Formal Conjectures Authors. Apache License 2.0.
This standalone file imports only Mathlib. The lemmas below are independent.
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

open Cardinal Ordinal
open scoped Cardinal Ordinal

/-- The least cardinal of an available palette in the vertex universe. -/
noncomputable def SimpleGraph.chromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

universe u
namespace Erdos919

variable {V : Type u} {G : SimpleGraph V}

private theorem palette :
    ∃ (C : Type u) (_ : #C = G.chromaticCardinal), Nonempty (G.Coloring C) := by
  unfold SimpleGraph.chromaticCardinal
  exact csInf_mem (s := {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)})
    ⟨#V, V, rfl, ⟨.mk id fun h => G.ne_of_adj h⟩⟩

private theorem palette_le {C : Type u} (f : G.Coloring C) :
    G.chromaticCardinal ≤ #C :=
  csInf_le (OrderBot.bddBelow _) ⟨C, rfl, ⟨f⟩⟩

theorem le_aleph0_iff :
    G.chromaticCardinal ≤ ℵ₀ ↔ Nonempty (G.Coloring ℕ) := by
  constructor
  · intro h
    obtain ⟨C, hc, ⟨f⟩⟩ := palette (G := G)
    have : Countable C := mk_le_aleph0_iff.mp (hc.le.trans h)
    obtain ⟨g, hg⟩ := Countable.exists_injective_nat C
    exact ⟨.mk (fun v => g (f v)) fun e a => f.valid e (hg a)⟩
  · rintro ⟨f⟩
    let g : G.Coloring (ULift.{u} ℕ) :=
      .mk (fun v => ⟨f v⟩) fun e a => f.valid e (congrArg ULift.down a)
    exact (palette_le g).trans mk_le_aleph0

theorem le_aleph1_iff :
    G.chromaticCardinal ≤ ℵ₁ ↔ Nonempty (G.Coloring (ω₁ : Ordinal.{u}).ToType) := by
  constructor
  · intro h
    obtain ⟨C, hc, ⟨f⟩⟩ := palette (G := G)
    have hc' : #C ≤ #(ω₁ : Ordinal.{u}).ToType := by simpa using hc.le.trans h
    obtain ⟨g⟩ := (Cardinal.le_def ..).mp hc'
    exact ⟨.mk (fun v => g (f v)) fun e a => f.valid e (g.injective a)⟩
  · rintro ⟨f⟩
    simpa using palette_le f

theorem eq_aleph1_iff :
    G.chromaticCardinal = ℵ₁ ↔ Nonempty (G.Coloring (ω₁ : Ordinal.{u}).ToType) ∧
      ¬ Nonempty (G.Coloring ℕ) := by
  rw [← le_aleph1_iff, ← le_aleph0_iff, not_le, ← aleph_one_le_iff]
  exact le_antisymm_iff

end Erdos919
