/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 DotCSV.
Licensed under the Apache License, Version 2.0. See LICENSE in this directory.

The definition of Set.HasLogDensity and the target set below follow
google-deepmind/formal-conjectures at da446a3765f9750a958671ba4df4a0f2499ae8a2,
FormalConjecturesForMathlib/Data/Set/Density.lean, lines 297-299, and
FormalConjectures/ErdosProblems/25.lean. This is a standalone comparison
of statements, using the restricted theorem main_survivor_log_density.
-/
import Solution

open Filter Finset Real
open scoped Topology

def Set.HasLogDensity (A : Set ℕ) (d : ℝ) : Prop :=
  open scoped Classical in
  Tendsto (fun n : ℕ => (∑ k ≤ n with k ∈ A, (k : ℝ)⁻¹ / .log n : ℝ)) atTop (𝓝 d)

namespace Sequence25
open Erdos25_9kdyj4

noncomputable def residue (n : ℕ → ℕ) (a : ℕ → ℤ) (q : ℕ) : ℤ := by
  classical
  exact if h : ∃ i, n i = q then a h.choose else 0

lemma residue_eq {n : ℕ → ℕ} (a : ℕ → ℤ) (h : StrictMono n) (i : ℕ) :
    residue n a (n i) = a i := by
  have hex : ∃ j, n j = n i := ⟨i, rfl⟩
  rw [residue, dite_eq_left hex, h.injective hex.choose_spec]

lemma survivors (n : ℕ → ℕ) (a : ℕ → ℤ) (hp : ∀ i, 0 < n i) (hs : StrictMono n) :
    (delayedHit (Set.range n) (residue n a))ᶜ =
      {x : ℕ | ∀ i, (x : ℤ) < n i ∨ ¬((x : ℤ) ≡ a i [ZMOD n i])} := by
  ext x
  change ¬ (1 ≤ x ∧ ∃ q ∈ Set.range n, q ≤ x ∧ (x : ℤ) ≡ residue n a q [ZMOD q]) ↔ _
  constructor
  · intro h i
    by_cases hix : n i ≤ x
    · right
      intro hx
      exact h ⟨(hp i).trans_le hix, n i, ⟨i, rfl⟩, hix, by rw [residue_eq a hs]; exact hx⟩
    · exact Or.inl (Int.ofNat_lt.mpr (lt_of_not_ge hix))
  · rintro h ⟨_, q, ⟨i, rfl⟩, hi, hx⟩
    rw [residue_eq a hs] at hx
    exact (h i).elim (fun hl => (not_lt.mpr (Int.ofNat_le.mpr hi)) hl) (fun hn => hn hx)

lemma density_of_logMass (A : Set ℕ) (d : ℝ)
    (h : Tendsto (fun X => logMass X A) atTop (𝓝 d)) : A.HasLogDensity d := by
  classical
  unfold Set.HasLogDensity
  apply h.congr'
  filter_upwards with n
  have he : (∑ k ∈ (Icc 1 n).filter (fun k => k ∈ A), (k : ℝ)⁻¹) =
      ∑ k ∈ (Iic n).filter (fun k => k ∈ A), (k : ℝ)⁻¹ := by
    apply Finset.sum_subset
    · intro k hk
      obtain ⟨hi, ha⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_Iic.mpr (mem_Icc.mp hi).2, ha⟩
    · intro k hk hout
      obtain ⟨hi, ha⟩ := mem_filter.mp hk
      have hk0 : k = 0 := by
        by_contra hn
        exact hout (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn, mem_Iic.mp hi⟩, ha⟩)
      simp [hk0]
  simp only [logMass, he, div_eq_mul_inv, ← Finset.sum_mul, mul_comm]

theorem restricted (seq_n : ℕ → ℕ) (seq_a : ℕ → ℤ)
    (hp : ∀ i, 0 < seq_n i) (hs : StrictMono seq_n)
    (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) (k C : ℕ) (hC : 1 ≤ C)
    (hpal : HasBoundedPrimePalette ρ A)
    (hpow : HasSummablePowerPalette ρ)
    (hcont : HasBoundedContinuations ρ k C)
    (hreal : Realizes ρ (Set.range seq_n) (residue seq_n seq_a)) :
    ∃ d, Set.HasLogDensity
      {x : ℕ | ∀ i, (x : ℤ) < seq_n i ∨ ¬((x : ℤ) ≡ seq_a i [ZMOD seq_n i])} d := by
  have hQ : ∀ q ∈ Set.range seq_n, 1 ≤ q := by
    rintro q ⟨i, rfl⟩
    exact hp i
  rw [← survivors seq_n seq_a hp hs]
  exact ⟨_, density_of_logMass _ _ (main_survivor_log_density (Set.range seq_n) (residue seq_n seq_a) ρ A k C hQ hC hpal hpow hcont hreal)⟩

#print axioms restricted
end Sequence25
