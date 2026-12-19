/-
Copyright 2026 Formalization of Erdős Problem 25 Submission 9kdyj4.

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

public import Erdos25Kdyj4.Arith
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Elementary Mertens Corollaries, and Finite Pattern Laws

Defines the public objects of DotCSV's note `25/9kdyj4` (*Logarithmic density for
congruences with memory of previous prime factors*), proves basic lemmas on
decreasing prime-power words, continuations, Mertens bounds on prime intervals,
palette sums, Bernoulli support weights, finite pattern spaces, the descending
high-law domination coupling, CRT on prime sets, and the finite-product
predictable supermartingale inequality.
-/

@[expose] public section

open scoped BigOperators Classical
open Filter Topology Erdos25Arith

namespace Erdos25Kdyj4

/-! ### 1. Public mathematical definitions (mirrored verbatim in `Challenge.lean`) -/

/-- Delayed congruence set `B = {n ≥ 1 : ∃ q ∈ Q, q ≤ n ∧ n ≡ a q (mod q)}`. -/
def delayedHit (Q : Set ℕ) (a : ℕ → ℤ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∃ q ∈ Q, q ≤ n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)]}

/-- Strict delayed congruence set `{n ≥ 1 : ∃ q ∈ Q, q < n ∧ n ≡ a q (mod q)}`. -/
def strictDelayedHit (Q : Set ℕ) (a : ℕ → ℤ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∃ q ∈ Q, q < n ∧ (n : ℤ) ≡ a q [ZMOD (q : ℤ)]}

/-- Full (undelayed) congruence union `{n : ∃ q ∈ Q₀, n ≡ a q (mod q)}`. -/
def fullCong (Q₀ : Finset ℕ) (a : ℕ → ℤ) : Set ℕ :=
  {n : ℕ | ∃ q ∈ Q₀, (n : ℤ) ≡ a q [ZMOD (q : ℤ)]}

/-- Ordinary periodic density modulo `M` (for `M ≥ 1`; `0` if `M = 0`). -/
noncomputable def periodicDensityOf (M : ℕ) (E : Set ℕ) : ℝ :=
  (((Finset.range M).filter (fun n => n ∈ E)).card : ℝ) / (M : ℝ)

/-- Finite prefix `Q ∩ [1, N]`. -/
noncomputable def truncQ (Q : Set ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun q => q ∈ Q)

/-- Periodic density (Haar probability) of a finite congruence union `Q`. -/
noncomputable def prefixHaar (Q : Finset ℕ) (a : ℕ → ℤ) : ℝ :=
  periodicDensityOf (Q.lcm id) (fullCong Q a)

/-- Periodic density (Haar probability) of a finite difference `U \ U₀`. -/
noncomputable def tailHaar (Q Q₀ : Finset ℕ) (a : ℕ → ℤ) : ℝ :=
  periodicDensityOf ((Q ∪ Q₀).lcm id) (fullCong Q a \ fullCong Q₀ a)

/-- Profinite Haar probability `μ(U) = sup_N μ(U_{≤ N}) = lim_{N → ∞} μ(U_{≤ N})`. -/
noncomputable def haarMeasure (Q : Set ℕ) (a : ℕ → ℤ) : ℝ :=
  ⨆ N : ℕ, prefixHaar (truncQ Q N) a

/-- Normalized logarithmic mass `ν_X(E) = (1 / log X) * ∑_{1 ≤ n ≤ X, n ∈ E} 1 / n`. -/
noncomputable def logMass (X : ℕ) (E : Set ℕ) : ℝ :=
  (Real.log (X : ℝ))⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ∈ E), (n : ℝ)⁻¹

/-- Natural counting ratio `d_X(E) = #{1 ≤ n ≤ X : n ∈ E} / X`. -/
noncomputable def natMass (X : ℕ) (E : Set ℕ) : ℝ :=
  (((Finset.Icc 1 X).filter (fun n => n ∈ E)).card : ℝ) / (X : ℝ)

/-- Periodicity of a subset of `ℕ` modulo `M`. -/
def IsPeriodic (M : ℕ) (E : Set ℕ) : Prop :=
  ∀ x y : ℕ, x % M = y % M → (x ∈ E ↔ y ∈ E)

/-- A word of exact prime powers `(p, e)` (`p` prime, `e ≥ 1`) in strictly decreasing prime order. -/
def IsDecPPWord (h : List (ℕ × ℕ)) : Prop :=
  (∀ pe ∈ h, Nat.Prime pe.1 ∧ 1 ≤ pe.2) ∧ h.Pairwise (fun x y => y.1 < x.1)

/-- A word of primes in strictly decreasing order. -/
def IsDecPrimeWord (h : List ℕ) : Prop :=
  (∀ p ∈ h, Nat.Prime p) ∧ h.Pairwise (fun x y => y < x)

/-- Exact prime-power factorization of `q` in strictly decreasing prime order. -/
noncomputable def ppWord (q : ℕ) : List (ℕ × ℕ) :=
  (q.primeFactors.sort (fun x y => y ≤ x)).map (fun p => (p, q.factorization p))

/-- Canonical residue in `{0, ..., p^e - 1}` emitted by rule `ρ` at `(h, p^e)`. -/
def emittedDigit (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (h : List (ℕ × ℕ)) (p e : ℕ) : ℕ :=
  (ρ h p e % ((p ^ e : ℕ) : ℤ)).toNat

/-- Set of possible residues modulo `p^e` emitted by `ρ` over all valid histories strictly above `p`. -/
noncomputable def palette (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (p e : ℕ) : Finset ℕ :=
  (Finset.range (p ^ e)).filter (fun r =>
    ∃ h : List (ℕ × ℕ), IsDecPPWord h ∧ (∀ pe ∈ h, p < pe.1) ∧
      ρ h p e ≡ (r : ℤ) [ZMOD ((p ^ e : ℕ) : ℤ)])

/-- Palette cardinality `r_{p,e}` at prime power `p^e`. -/
noncomputable def paletteCard (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (p e : ℕ) : ℕ :=
  (palette ρ p e).card

/-- Rule `ρ` realizes the prescribed residues `(a q)_{q ∈ Q}` when reading prime powers downward. -/
def Realizes (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (Q : Set ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ q ∈ Q, ∀ (j : ℕ) (hj : j < (ppWord q).length),
    let pe := (ppWord q)[j]
    a q ≡ ρ ((ppWord q).take j) pe.1 pe.2 [ZMOD ((pe.1 ^ pe.2 : ℕ) : ℤ)]

/-- First half of condition `(1)`: `sup_{v ≥ 2} ∑_{v < p ≤ v^2} r_p / p ≤ A`. -/
def HasBoundedPrimePalette (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (A : ℝ) : Prop :=
  ∀ v : ℝ, 2 ≤ v →
    ∑ p ∈ (Finset.Ioc ⌊v⌋₊ ⌊v ^ 2⌋₊).filter Nat.Prime,
      (paletteCard ρ p 1 : ℝ) / (p : ℝ) ≤ A

/-- Second half of condition `(1)`: `∑_p ∑_{e ≥ 2} r_{p,e} / p^e < ∞`. -/
def HasSummablePowerPalette (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) : Prop :=
  Summable (fun pe : ℕ × ℕ =>
    if Nat.Prime pe.1 ∧ 2 ≤ pe.2 then
      (paletteCard ρ pe.1 pe.2 : ℝ) / ((pe.1 ^ pe.2 : ℕ) : ℝ)
    else 0)

/-- Continuation of prime-only history `h` through cutoff `z`. -/
noncomputable def continuation (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (z : ℕ) (h : List ℕ) :
    List ℕ → List ℕ :=
  fun u =>
    if IsDecPrimeWord u ∧ ∀ p ∈ u, p ≤ z then
      (List.range u.length).map (fun j =>
        let p := u.getD j 0
        emittedDigit ρ ((h ++ u.take j).map (fun q => (q, 1))) p 1)
    else []

/-- Bounded-continuation hypothesis on prime-only words with suffix length `k` and bound `C`. -/
def HasBoundedContinuations (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (k C : ℕ) : Prop :=
  ∀ (z : ℕ) (G : List ℕ),
    IsDecPrimeWord G → G.length = k → (∀ p ∈ G, z < p) →
    ∃ F : Finset (List ℕ → List ℕ), F.card ≤ C ∧
      ∀ h' : List ℕ, IsDecPrimeWord h' → (∀ p ∈ h', z < p ∧ ∀ q ∈ G, q < p) →
        continuation ρ z (h' ++ G) ∈ F

/-- A modulus `q` is reduced relative to `(Y, F)` if `q ≥ 1`, its `≤ Y` part divides `F`,
and its `> Y` part is squarefree. -/
def IsReducedModulus (Y F q : ℕ) : Prop :=
  1 ≤ q ∧
    (∀ p ∈ q.primeFactors, p ≤ Y → p ^ q.factorization p ∣ F) ∧
    (∀ p ∈ q.primeFactors, Y < p → q.factorization p = 1)

/-! ### 2. Basic helpers on lists, sums, `emittedDigit`, and `palette` -/

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι} {t : ι → Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (sum_union_le_of_nonneg hf).trans (by linarith)

lemma sum_prod_swap_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → κ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, f i j = ∑ j ∈ t, ∑ i ∈ s, f i j :=
  Finset.sum_comm

/-- Lift a prime word to a prime-power word with exponent `1`. -/
def toPPWord (h : List ℕ) : List (ℕ × ℕ) :=
  h.map (fun p => (p, 1))

/-- Sort a finite set of natural numbers in strictly decreasing order. -/
noncomputable def primeWord (S : Finset ℕ) : List ℕ :=
  S.sort (fun x y => y ≤ x)

lemma mem_primeWord {S : Finset ℕ} {p : ℕ} : p ∈ primeWord S ↔ p ∈ S :=
  Finset.mem_sort _

lemma length_primeWord (S : Finset ℕ) : (primeWord S).length = S.card :=
  Finset.length_sort _

lemma primeWord_empty : primeWord ∅ = [] := by
  simp [primeWord]

lemma primeWord_pairwise_gt (S : Finset ℕ) : (primeWord S).Pairwise (fun x y => y < x) := by
  have hle : (primeWord S).Pairwise (fun x y => y ≤ x) := S.pairwise_sort (fun x y => y ≤ x)
  have hnd : (primeWord S).Nodup := S.sort_nodup (fun x y => y ≤ x)
  rw [List.pairwise_iff_getElem] at hle ⊢
  rw [List.Nodup, List.pairwise_iff_getElem] at hnd
  intro i j hi hj hij
  have h1 := hle i j hi hj hij
  have h2 : (primeWord S)[i] ≠ (primeWord S)[j] := hnd i j hi hj hij
  omega

lemma isDecPrimeWord_primeWord {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    IsDecPrimeWord (primeWord S) :=
  ⟨fun p hp => hS p (mem_primeWord.mp hp), primeWord_pairwise_gt S⟩

lemma isDecPrimeWord_nil : IsDecPrimeWord [] := ⟨by simp, by simp⟩

lemma isDecPPWord_nil : IsDecPPWord [] := ⟨by simp, by simp⟩

lemma isDecPPWord_toPPWord {h : List ℕ} (hh : IsDecPrimeWord h) : IsDecPPWord (toPPWord h) := by
  constructor
  · intro pe hpe
    rcases List.mem_map.mp hpe with ⟨p, hp, rfl⟩
    exact ⟨hh.1 p hp, le_rfl⟩
  · unfold toPPWord
    rw [List.pairwise_map]
    exact hh.2

lemma isDecPrimeWord_append {h₁ h₂ : List ℕ} (h1 : IsDecPrimeWord h₁) (h2 : IsDecPrimeWord h₂)
    (hgt : ∀ p ∈ h₁, ∀ q ∈ h₂, q < p) : IsDecPrimeWord (h₁ ++ h₂) := by
  refine ⟨fun p hp => by rcases List.mem_append.mp hp with h | h <;> [exact h1.1 p h; exact h2.1 p h],
    List.pairwise_append.mpr ⟨h1.2, h2.2, hgt⟩⟩

lemma isDecPrimeWord_take {h : List ℕ} (hh : IsDecPrimeWord h) (j : ℕ) :
    IsDecPrimeWord (h.take j) :=
  ⟨fun p hp => hh.1 p (List.mem_of_mem_take hp), hh.2.sublist (List.take_sublist j h)⟩

lemma toPPWord_append (h₁ h₂ : List ℕ) : toPPWord (h₁ ++ h₂) = toPPWord h₁ ++ toPPWord h₂ :=
  List.map_append

lemma primeWord_eq_of_perm {l₁ l₂ : List ℕ}
    (h1 : l₁.Pairwise (fun x y => y < x)) (h2 : l₂.Pairwise (fun x y => y < x))
    (hp : l₁.Perm l₂) : l₁ = l₂ :=
  hp.eq_of_pairwise' h1 h2

lemma primeWord_union_of_gt {S₁ S₂ : Finset ℕ} (hgt : ∀ p ∈ S₁, ∀ q ∈ S₂, q < p) :
    primeWord (S₁ ∪ S₂) = primeWord S₁ ++ primeWord S₂ := by
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p h1 h2 =>
    lt_irrefl p (hgt p h1 p h2)
  refine primeWord_eq_of_perm (primeWord_pairwise_gt _) ?_ ?_
  · refine List.pairwise_append.mpr ⟨primeWord_pairwise_gt S₁, primeWord_pairwise_gt S₂, ?_⟩
    intro p hp q hq
    exact hgt p (mem_primeWord.mp hp) q (mem_primeWord.mp hq)
  · have hnd1 : (primeWord (S₁ ∪ S₂)).Nodup := (S₁ ∪ S₂).sort_nodup _
    have hnd2 : (primeWord S₁ ++ primeWord S₂).Nodup := by
      rw [List.nodup_append]
      refine ⟨S₁.sort_nodup _, S₂.sort_nodup _, fun p hp q hq heq => ?_⟩
      subst heq
      exact Finset.disjoint_left.mp hdisj (mem_primeWord.mp hp) (mem_primeWord.mp hq)
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro p
    simp [mem_primeWord]

lemma primeWord_singleton (p : ℕ) : primeWord {p} = [p] := by
  simp [primeWord]

lemma emittedDigit_lt {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {h : List (ℕ × ℕ)} {p e : ℕ}
    (hp : 1 ≤ p) : emittedDigit ρ h p e < p ^ e := by
  unfold emittedDigit
  have hpos : (0 : ℤ) < ((p ^ e : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos hp
  have hlt := Int.emod_lt_of_pos (ρ h p e) hpos
  omega

lemma emittedDigit_modEq {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {h : List (ℕ × ℕ)} {p e : ℕ}
    (hp : 1 ≤ p) : ρ h p e ≡ (emittedDigit ρ h p e : ℤ) [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  unfold emittedDigit
  have hpos : (0 : ℤ) < ((p ^ e : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos hp
  have hnn := Int.emod_nonneg (ρ h p e) hpos.ne'
  rw [Int.ModEq, Int.toNat_of_nonneg hnn, Int.emod_emod]

lemma emittedDigit_eq_iff {ρ₁ ρ₂ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {h₁ h₂ : List (ℕ × ℕ)} {p e : ℕ}
    (hp : 1 ≤ p) :
    emittedDigit ρ₁ h₁ p e = emittedDigit ρ₂ h₂ p e ↔
      ρ₁ h₁ p e ≡ ρ₂ h₂ p e [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  have hpos : (0 : ℤ) < ((p ^ e : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos hp
  constructor
  · intro heq
    exact (emittedDigit_modEq hp).trans (heq ▸ (emittedDigit_modEq hp).symm)
  · intro hmod
    unfold emittedDigit
    rw [Int.ModEq] at hmod
    rw [hmod]

lemma nat_modEq_emittedDigit_iff {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {h : List (ℕ × ℕ)} {p e n : ℕ}
    (hp : 1 ≤ p) :
    n % (p ^ e) = emittedDigit ρ h p e ↔ (n : ℤ) ≡ ρ h p e [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  have hpos : 0 < p ^ e := Nat.pow_pos hp
  have hposz : (0 : ℤ) < ((p ^ e : ℕ) : ℤ) := by exact_mod_cast hpos
  unfold emittedDigit
  rw [Int.ModEq]
  have hnn := Int.emod_nonneg (ρ h p e) hposz.ne'
  constructor
  · intro heq
    have : ((n % p ^ e : ℕ) : ℤ) = ρ h p e % ((p ^ e : ℕ) : ℤ) := by
      rw [heq, Int.toNat_of_nonneg hnn]
    simpa [Int.natCast_emod] using this
  · intro hmod
    have : ((n % p ^ e : ℕ) : ℤ) = ρ h p e % ((p ^ e : ℕ) : ℤ) := by
      simpa [Int.natCast_emod] using hmod
    omega

lemma emittedDigit_mem_palette {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {h : List (ℕ × ℕ)}
    {p e : ℕ} (hp : 1 ≤ p) (hh : IsDecPPWord h) (hgt : ∀ pe ∈ h, p < pe.1) :
    emittedDigit ρ h p e ∈ palette ρ p e := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (emittedDigit_lt hp), h, hh, hgt,
    emittedDigit_modEq hp⟩

lemma paletteCard_pos (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {p : ℕ} (e : ℕ) (hp : 1 ≤ p) :
    1 ≤ paletteCard ρ p e := by
  refine Finset.card_pos.mpr ⟨emittedDigit ρ [] p e, ?_⟩
  exact emittedDigit_mem_palette hp isDecPPWord_nil (by simp)

lemma paletteCard_le (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (p e : ℕ) :
    paletteCard ρ p e ≤ p ^ e := by
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma palette_subset_range (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (p e : ℕ) :
    palette ρ p e ⊆ Finset.range (p ^ e) :=
  Finset.filter_subset _ _

lemma realizes_high_prime {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {Q : Set ℕ} {a : ℕ → ℤ}
    (hreal : Realizes ρ Q a) {Y F q p : ℕ} (hqQ : q ∈ Q) (hred : IsReducedModulus Y F q)
    (hp : p ∈ q.primeFactors) (hpY : Y < p) :
    (a q % (p : ℤ)).toNat =
      emittedDigit ρ (toPPWord (primeWord (q.primeFactors.filter (fun r => p < r)))) p 1 := by
  have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hsort_mem : p ∈ q.primeFactors.sort (fun x y => y ≤ x) := (Finset.mem_sort _).mpr hp
  rcases List.getElem_of_mem hsort_mem with ⟨j, hj, hgj⟩
  have hj_pp : j < (ppWord q).length := by simpa [ppWord, Finset.length_sort] using hj
  have hrel := hreal q hqQ j hj_pp
  have hpe_eq : (ppWord q)[j] = (p, q.factorization p) := by simp [ppWord, hgj]
  dsimp only at hrel
  rw [hpe_eq] at hrel
  have hexp : q.factorization p = 1 := hred.2.2 p hp hpY
  rw [hexp] at hrel; simp only [pow_one] at hrel
  have hpw := primeWord_pairwise_gt q.primeFactors
  have htake_eq : (q.primeFactors.sort (fun x y => y ≤ x)).take j =
      primeWord (q.primeFactors.filter (fun r => p < r)) := by
    refine primeWord_eq_of_perm (hpw.sublist (List.take_sublist j _)) (primeWord_pairwise_gt _) ?_
    have hnd1 : ((q.primeFactors.sort (fun x y => y ≤ x)).take j).Nodup :=
      (q.primeFactors.sort_nodup _).take
    have hnd2 : (primeWord (q.primeFactors.filter (fun r => p < r))).Nodup :=
      Finset.sort_nodup _ _
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro r
    rw [mem_primeWord, Finset.mem_filter, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [List.length_take] at hi
      have hij : i < j := by omega
      have hil : i < (q.primeFactors.sort (fun x y => y ≤ x)).length := by omega
      rw [List.getElem_take]
      refine ⟨(Finset.mem_sort _).mp (List.getElem_mem hil), ?_⟩
      rw [← hgj]
      exact (List.pairwise_iff_getElem.mp hpw) i j hil hj hij
    · rintro ⟨hrq, hpr_lt⟩
      have hrm' : r ∈ q.primeFactors.sort (fun x y : ℕ => y ≤ x) := (Finset.mem_sort (fun x y : ℕ => y ≤ x)).mpr hrq
      rcases List.getElem_of_mem hrm' with ⟨i, hi, hgi⟩
      have hij : i < j := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hji
        · omega
        · have := (List.pairwise_iff_getElem.mp hpw) j i hj hi hji
          simp only [primeWord] at this; omega
      refine ⟨i, by rw [List.length_take]; omega, by rw [List.getElem_take, hgi]⟩
  have htake_pp : (ppWord q).take j =
      toPPWord (primeWord (q.primeFactors.filter (fun r => p < r))) := by
    simp only [ppWord, toPPWord]; rw [← List.map_take, htake_eq]
    refine List.map_congr_left fun r hr => ?_
    have hrm := Finset.mem_filter.mp (mem_primeWord.mp hr)
    rw [hred.2.2 r hrm.1 (hpY.trans hrm.2)]
  rw [htake_pp] at hrel
  unfold emittedDigit
  rw [pow_one]
  rw [Int.ModEq] at hrel
  rw [hrel]

/-! ### 3. Continuation preservation lemmas -/

lemma continuation_apply_valid {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {z : ℕ} {h u : List ℕ}
    (hu : IsDecPrimeWord u) (huz : ∀ p ∈ u, p ≤ z) {j : ℕ} (hj : j < u.length) :
    (continuation ρ z h u).getD j 0 =
      emittedDigit ρ (toPPWord (h ++ u.take j)) u[j] 1 := by
  unfold continuation
  split_ifs with hc
  · simp [List.getD_eq_getElem?_getD, hj, toPPWord]
  · exact absurd ⟨hu, huz⟩ hc

lemma emittedDigit_eq_of_continuation_eq {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {z : ℕ}
    {h₁ h₂ u : List ℕ} {p : ℕ} (hcont : continuation ρ z h₁ = continuation ρ z h₂)
    (hu : IsDecPrimeWord u) (huz : ∀ q ∈ u, q ≤ z) (hp : Nat.Prime p) (hpz : p ≤ z)
    (hgt : ∀ q ∈ u, p < q) :
    emittedDigit ρ (toPPWord (h₁ ++ u)) p 1 = emittedDigit ρ (toPPWord (h₂ ++ u)) p 1 := by
  have hup : IsDecPrimeWord (u ++ [p]) :=
    isDecPrimeWord_append hu ⟨by simp [hp], by simp⟩ (fun q hq r hr => by simp at hr; subst hr; exact hgt q hq)
  have hupz : ∀ q ∈ u ++ [p], q ≤ z := fun q hq => by
    rcases List.mem_append.mp hq with h | h
    · exact huz q h
    · simp at h; subst h; exact hpz
  have hj : u.length < (u ++ [p]).length := by simp
  have h1 := continuation_apply_valid (ρ := ρ) (h := h₁) hup hupz hj
  have h2 := continuation_apply_valid (ρ := ρ) (h := h₂) hup hupz hj
  rw [hcont] at h1
  have hres := h1.symm.trans h2
  simp at hres
  exact hres

lemma continuation_append_of_eq {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {z z' : ℕ}
    {h₁ h₂ u : List ℕ} (hcont : continuation ρ z h₁ = continuation ρ z h₂)
    (hzz : z' ≤ z) (hu : IsDecPrimeWord u) (huz : ∀ q ∈ u, z' < q ∧ q ≤ z) :
    continuation ρ z' (h₁ ++ u) = continuation ρ z' (h₂ ++ u) := by
  funext v
  unfold continuation
  split_ifs with hv
  · refine List.map_congr_left fun j hj => ?_
    have hjlt : j < v.length := List.mem_range.mp hj
    have hvj_eq : v.getD j 0 = v[j] := by simp [List.getD_eq_getElem?_getD, hjlt]
    rw [hvj_eq]
    have hp : Nat.Prime v[j] := hv.1.1 _ (List.getElem_mem hjlt)
    have hpz' : v[j] ≤ z' := hv.2 _ (List.getElem_mem hjlt)
    have huv : IsDecPrimeWord (u ++ v.take j) :=
      isDecPrimeWord_append hu (isDecPrimeWord_take hv.1 j) fun q hq r hr =>
        (hv.2 r (List.mem_of_mem_take hr)).trans_lt (huz q hq).1
    have huvz : ∀ q ∈ u ++ v.take j, q ≤ z := fun q hq => by
      rcases List.mem_append.mp hq with h | h
      · exact (huz q h).2
      · exact (hv.2 q (List.mem_of_mem_take h)).trans hzz
    have hgt : ∀ q ∈ u ++ v.take j, v[j] < q := fun q hq => by
      rcases List.mem_append.mp hq with h | h
      · exact hpz'.trans_lt (huz q h).1
      · rcases List.mem_iff_getElem.mp h with ⟨i, hi, rfl⟩
        rw [List.length_take] at hi
        rw [List.getElem_take]
        exact (List.pairwise_iff_getElem.mp hv.1.2) i j (by omega) hjlt (by omega)
    have heq := emittedDigit_eq_of_continuation_eq hcont huv huvz hp (hpz'.trans hzz) hgt
    simpa [toPPWord, List.append_assoc] using heq
  · rfl

/-- Erasing `E` after `hIn` preserves emitted digits on `G` and the continuation through `z`. -/
def PreservesAfter (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (hIn E G : Finset ℕ) (z : ℕ) : Prop :=
  (∀ p ∈ G,
    emittedDigit ρ (toPPWord (primeWord (hIn ∪ E ∪ G.filter (fun r => p < r)))) p 1 =
    emittedDigit ρ (toPPWord (primeWord (hIn ∪ G.filter (fun r => p < r)))) p 1) ∧
  continuation ρ z (primeWord (hIn ∪ E ∪ G)) = continuation ρ z (primeWord (hIn ∪ G))

/-! ### 4. Elementary real inequalities and Mertens corollaries -/

lemma exp_one_lt_four : Real.exp 1 < 4 := by
  linarith [Real.exp_one_lt_d9]

lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
    exact exp_one_lt_four
  have h2 : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) h2

lemma log_two_lt_one : Real.log 2 < 1 := by
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
    _ = 1 := Real.log_exp 1

lemma exp_sub_one_le_three_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 3 * x := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 1) (by omega)
  simp [abs_of_nonneg hx0] at h
  linarith [(abs_le.mp h).2]

lemma log_one_add_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have h := Real.add_one_le_exp (-(x / 2))
  have h1 : Real.exp (x / 2) ≤ 1 + x := by
    rw [Real.exp_neg] at h
    have hexp_pos : 0 < Real.exp (x / 2) := Real.exp_pos _
    have h2 : (1 - x / 2) * Real.exp (x / 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h hexp_pos.le
      rw [inv_mul_cancel₀ hexp_pos.ne'] at this
      linarith
    have h3 : 1 ≤ (1 - x / 2) * (1 + x) := by nlinarith
    nlinarith
  calc x / 2 = Real.log (Real.exp (x / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log (1 + x) := Real.log_le_log (Real.exp_pos _) h1

lemma neg_log_one_sub_le {p k : ℕ} (hp : 2 ≤ p) (hk : k < p) :
    -Real.log (1 - (k : ℝ) / (p : ℝ)) ≤ 4 * ((k : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hkr : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsub_pos : (0 : ℝ) < 1 - (k : ℝ) / (p : ℝ) := by
    rw [sub_pos, div_lt_one hpr]; exact_mod_cast hk
  have hlogp : (1 / 2 : ℝ) < Real.log (p : ℝ) :=
    log_two_gt_half.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hp))
  by_cases h2k : 2 * k ≤ p
  · have hx_le : (k : ℝ) / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpr (by norm_num)]; linarith [show (2 : ℝ) * k ≤ p by exact_mod_cast h2k]
    have hinv : -Real.log (1 - (k : ℝ) / (p : ℝ)) = Real.log ((1 - (k : ℝ) / (p : ℝ))⁻¹) :=
      (Real.log_inv _).symm
    have hle1 : Real.log ((1 - (k : ℝ) / (p : ℝ))⁻¹) ≤ (1 - (k : ℝ) / (p : ℝ))⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hsub_pos)
    have hle2 : (1 - (k : ℝ) / (p : ℝ))⁻¹ - 1 ≤ 2 * ((k : ℝ) / (p : ℝ)) := by
      have hdiv_nn : 0 ≤ (k : ℝ) / (p : ℝ) := div_nonneg hkr hpr.le
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hsub_pos]; nlinarith
    have hdiv_nn : 0 ≤ (k : ℝ) / (p : ℝ) := div_nonneg hkr hpr.le
    nlinarith
  · have hge : (p : ℝ)⁻¹ ≤ 1 - (k : ℝ) / (p : ℝ) := by
      rw [show (1 : ℝ) - (k : ℝ) / (p : ℝ) = ((p : ℝ) - k) / p by field_simp [hpr.ne'],
        inv_eq_one_div]
      refine div_le_div_of_nonneg_right ?_ hpr.le
      have : (k : ℝ) + 1 ≤ p := by exact_mod_cast (by omega : k + 1 ≤ p)
      linarith
    have h1 : -Real.log (1 - (k : ℝ) / (p : ℝ)) ≤ Real.log (p : ℝ) := by
      have := Real.log_le_log (inv_pos.mpr hpr) hge
      rw [Real.log_inv] at this
      linarith
    have h2 : (1 / 2 : ℝ) ≤ (k : ℝ) / (p : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hpr]; linarith [show (p : ℝ) ≤ 2 * k by exact_mod_cast (by omega : p ≤ 2 * k)]
    nlinarith

/-- Primes in the half-open real interval `(a, b]`. -/
noncomputable def primesIoc (a b : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime

lemma mem_primesIoc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} :
    p ∈ primesIoc a b ↔ Nat.Prime p ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
  simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff hb]
  tauto

lemma prime_of_mem_primesIoc {a b : ℝ} {p : ℕ} (hp : p ∈ primesIoc a b) : Nat.Prime p :=
  (Finset.mem_filter.mp hp).2

lemma primesIoc_subset {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    primesIoc a₁ b₁ ⊆ primesIoc a₂ b₂ := fun p hp => by
  rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
  rcases Finset.mem_Ioc.mp hI with ⟨h1, h2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
    ⟨(Nat.floor_mono ha).trans_lt h1, h2.trans (Nat.floor_mono hb)⟩, hpr⟩

lemma primesIoc_disjoint {a b c d : ℝ} (hbc : b ≤ c) :
    Disjoint (primesIoc a b) (primesIoc c d) :=
  Finset.disjoint_left.mpr fun p h1 h2 => by
    have p1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1
    have p2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1
    have hfl : ⌊b⌋₊ ≤ ⌊c⌋₊ := Nat.floor_mono hbc
    omega

lemma primesIoc_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    primesIoc a b ∪ primesIoc b c = primesIoc a c := by
  ext p
  simp only [primesIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
  have h1 : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have h2 : ⌊b⌋₊ ≤ ⌊c⌋₊ := Nat.floor_mono hbc
  constructor
  · rintro (⟨⟨_, _⟩, hp⟩ | ⟨⟨_, _⟩, hp⟩) <;> exact ⟨by omega, hp⟩
  · rintro ⟨⟨_, _⟩, hp⟩
    by_cases h : p ≤ ⌊b⌋₊
    · exact Or.inl ⟨by omega, hp⟩
    · exact Or.inr ⟨by omega, hp⟩

lemma primesIoc_eq_sdiff {a b : ℝ} (hab : a ≤ b) :
    primesIoc a b = Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊ := by
  ext p
  simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
  have _ := Nat.floor_mono hab
  constructor
  · rintro ⟨⟨h1a, h1b⟩, hp⟩
    exact ⟨⟨h1b, hp⟩, fun ⟨hpa, _⟩ => by omega⟩
  · rintro ⟨⟨h1b, hp⟩, h2⟩
    exact ⟨⟨by by_contra hle; exact h2 ⟨by omega, hp⟩, h1b⟩, hp⟩

/-- Explicit absolute Mertens constant `3 * 4^6 = 12288`. -/
def cMert : ℝ := 12288

lemma cMert_pos : 0 < cMert := by norm_num [cMert]

lemma exp_six_log_four : Real.exp (6 * Real.log 4) = 4096 := by
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  norm_num

lemma eulerProd_pos (N : ℕ) : 0 < eulerProd N := by
  refine Finset.prod_pos fun p hp => inv_pos.mpr ?_
  have h2 : 2 ≤ p := (Nat.mem_primesLE.mp hp).2.two_le
  rw [sub_pos]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < p))

lemma prod_one_sub_inv_primesIoc_eq {a b : ℝ} (hab : a ≤ b) :
    ∏ p ∈ primesIoc a b, (1 - (p : ℝ)⁻¹) = eulerProd ⌊a⌋₊ / eulerProd ⌊b⌋₊ := by
  have hsub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono hab), (Nat.mem_primesLE.mp hp).2⟩
  rw [primesIoc_eq_sdiff hab, eulerProd, eulerProd,
    ← Finset.prod_sdiff hsub]
  have hne : (∏ p ∈ Nat.primesLE ⌊a⌋₊, (1 - (p : ℝ)⁻¹)⁻¹) ≠ 0 := (eulerProd_pos _).ne'
  rw [Finset.prod_inv_distrib] at hne
  have hne : (∏ p ∈ Nat.primesLE ⌊a⌋₊, (1 - (p : ℝ)⁻¹)) ≠ 0 := fun h => hne (by simp [h])
  simp only [Finset.prod_inv_distrib]
  have hsne : (∏ p ∈ Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊, (1 - (p : ℝ)⁻¹)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have h2 : 2 ≤ p := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2.two_le
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < p))
    linarith
  field_simp [hne, hsne]

lemma prod_one_sub_inv_primesIoc_ge {w x : ℝ} (hw : 2 ≤ w) (hwx : w ≤ x) :
    Real.log w / (cMert * Real.log x) ≤ ∏ p ∈ primesIoc w x, (1 - (p : ℝ)⁻¹) := by
  rw [prod_one_sub_inv_primesIoc_eq hwx]
  have hfw : 2 ≤ ⌊w⌋₊ := Nat.le_floor (by exact_mod_cast hw)
  have hfx : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast (hw.trans hwx))
  have hbw := (eulerProd_bounds ⌊w⌋₊ hfw).1
  have hbx := (eulerProd_bounds ⌊x⌋₊ hfx).2
  rw [exp_six_log_four] at hbx
  have hw_lt : w < ((⌊w⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one w
  have hfx_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlogw_le : Real.log w ≤ Real.log ((⌊w⌋₊ + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) hw_lt.le
  have hlogfx_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊x⌋₊)) hfx_le
  have hlogx_gt : (1 / 2 : ℝ) < Real.log x :=
    log_two_gt_half.trans_le (Real.log_le_log (by norm_num) (hw.trans hwx))
  have hlogw_nn : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
  have hnum : Real.log w ≤ eulerProd ⌊w⌋₊ := hlogw_le.trans hbw
  have hden : eulerProd ⌊x⌋₊ ≤ cMert * Real.log x := by
    unfold cMert; linarith
  calc Real.log w / (cMert * Real.log x)
      ≤ eulerProd ⌊w⌋₊ / (cMert * Real.log x) := div_le_div_of_nonneg_right hnum (mul_nonneg cMert_pos.le (by linarith))
    _ ≤ eulerProd ⌊w⌋₊ / eulerProd ⌊x⌋₊ := div_le_div_of_nonneg_left (hlogw_nn.trans hnum) (eulerProd_pos _) hden

lemma prod_one_add_inv_primesIoc_le {w x : ℝ} (hw : 2 ≤ w) (hwx : w ≤ x) :
    ∏ p ∈ primesIoc w x, (1 + (p : ℝ)⁻¹) ≤ cMert * Real.log x / Real.log w := by
  have hle : ∏ p ∈ primesIoc w x, (1 + (p : ℝ)⁻¹) ≤ ∏ p ∈ primesIoc w x, (1 - (p : ℝ)⁻¹)⁻¹ := by
    refine Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p hp => ?_)
    have h2 : 2 ≤ p := (prime_of_mem_primesIoc hp).two_le
    have hpos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < p)))
    rw [inv_eq_one_div (1 - (p : ℝ)⁻¹), le_div_iff₀ hpos]; nlinarith [sq_nonneg ((p : ℝ)⁻¹)]
  rw [Finset.prod_inv_distrib] at hle
  have hge := prod_one_sub_inv_primesIoc_ge hw hwx
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hinv : (∏ p ∈ primesIoc w x, (1 - (p : ℝ)⁻¹))⁻¹ ≤ (Real.log w / (cMert * Real.log x))⁻¹ :=
    inv_anti₀ (div_pos hlogw_pos (mul_pos cMert_pos hlogx_pos)) hge
  rw [inv_div] at hinv
  exact hle.trans hinv

/-- Band exponent `L = 2^20 = 1048576` ensuring `∑_{v < p ≤ v^L} 1/p ≥ 1` for all `v ≥ 2`. -/
def LBand : ℕ := 2 ^ 20

lemma sum_inv_primesIoc_LBand_ge {v : ℝ} (hv : 2 ≤ v) :
    1 ≤ ∑ p ∈ primesIoc v (v ^ LBand), (p : ℝ)⁻¹ := by
  have hvL : v ≤ v ^ LBand := le_self_pow₀ (by linarith) (by norm_num [LBand])
  have hsub : Nat.primesLE ⌊v⌋₊ ⊆ Nat.primesLE ⌊v ^ LBand⌋₊ := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono hvL), (Nat.mem_primesLE.mp hp).2⟩
  rw [primesIoc_eq_sdiff hvL, Finset.sum_sdiff_eq_sub hsub]
  have h1 := (sum_inv_primes_le_log_eulerProd_and_upper ⌊v ^ LBand⌋₊).2
  have h2 := (sum_inv_primes_le_log_eulerProd_and_upper ⌊v⌋₊).1
  have hfw : 2 ≤ ⌊v⌋₊ := Nat.le_floor (by exact_mod_cast hv)
  have hfx : 2 ≤ ⌊v ^ LBand⌋₊ := Nat.le_floor (by exact_mod_cast (hv.trans hvL))
  have hbw := (eulerProd_bounds ⌊v⌋₊ hfw).2
  have hbx := (eulerProd_bounds ⌊v ^ LBand⌋₊ hfx).1
  rw [exp_six_log_four] at hbw
  have hlogv_gt : (1 / 2 : ℝ) < Real.log v :=
    log_two_gt_half.trans_le (Real.log_le_log (by norm_num) hv)
  have hlogv_pos : 0 < Real.log v := by linarith
  have hlogfv_le : Real.log (⌊v⌋₊ : ℝ) ≤ Real.log v :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊v⌋₊)) (Nat.floor_le (by linarith))
  have hupper_w : eulerProd ⌊v⌋₊ ≤ cMert * Real.log v := by unfold cMert; linarith
  have hlower_x : (LBand : ℝ) * Real.log v ≤ eulerProd ⌊v ^ LBand⌋₊ := by
    have hvL_lt : v ^ LBand < ((⌊v ^ LBand⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    calc (LBand : ℝ) * Real.log v = Real.log (v ^ LBand) := (Real.log_pow v LBand).symm
      _ ≤ Real.log ((⌊v ^ LBand⌋₊ + 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) hvL_lt.le
      _ ≤ eulerProd ⌊v ^ LBand⌋₊ := hbx
  have hexp2 : Real.exp 2 < 16 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    nlinarith [exp_one_lt_four, Real.exp_pos 1]
  have hratio : Real.exp 2 * eulerProd ⌊v⌋₊ ≤ eulerProd ⌊v ^ LBand⌋₊ := by
    have hconst : (16 : ℝ) * cMert ≤ (LBand : ℝ) := by norm_num [cMert, LBand]
    nlinarith [eulerProd_pos ⌊v⌋₊]
  have hlog_diff : 2 ≤ Real.log (eulerProd ⌊v ^ LBand⌋₊) - Real.log (eulerProd ⌊v⌋₊) := by
    have := Real.log_le_log (mul_pos (Real.exp_pos 2) (eulerProd_pos ⌊v⌋₊)) hratio
    rw [Real.log_mul (Real.exp_pos 2).ne' (eulerProd_pos _).ne', Real.log_exp] at this
    linarith
  linarith

/-! ### 5. Palette sums from condition `(1)` -/

lemma sum_palette_div_band {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) {v : ℝ} (hv : 2 ≤ v) :
    ∑ p ∈ primesIoc v (v ^ 2), (paletteCard ρ p 1 : ℝ) / (p : ℝ) ≤ A :=
  hpal v hv

lemma palette_A_nonneg {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) : 0 ≤ A :=
  (Finset.sum_nonneg fun _ _ => by positivity).trans (hpal 2 le_rfl)

lemma sum_palette_div_iter {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) {v : ℝ} (hv : 2 ≤ v) (m : ℕ) :
    ∑ p ∈ primesIoc v (v ^ (2 ^ m)), (paletteCard ρ p 1 : ℝ) / (p : ℝ) ≤ (m : ℝ) * A := by
  induction m with
  | zero =>
    simp [primesIoc]
  | succ k ih =>
    have hv1 : 1 ≤ v := by linarith
    have hpow_ge : 2 ≤ v ^ (2 ^ k) := hv.trans (le_self_pow₀ hv1 (by positivity))
    have hpow_le1 : v ≤ v ^ (2 ^ k) := le_self_pow₀ hv1 (by positivity)
    have hpow_le2 : v ^ (2 ^ k) ≤ v ^ (2 ^ (k + 1)) :=
      pow_le_pow_right₀ hv1 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
    have hsq : v ^ (2 ^ (k + 1)) = (v ^ (2 ^ k)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    rw [← primesIoc_union hpow_le1 hpow_le2,
      Finset.sum_union (primesIoc_disjoint le_rfl), hsq]
    have hband : ∑ p ∈ primesIoc (v ^ (2 ^ k)) ((v ^ (2 ^ k)) ^ 2), (paletteCard ρ p 1 : ℝ) / (p : ℝ) ≤ A := hpal (v ^ (2 ^ k)) hpow_ge
    push_cast
    linarith

lemma sum_palette_div_LBand {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) {v : ℝ} (hv : 2 ≤ v) :
    ∑ p ∈ primesIoc v (v ^ LBand), (paletteCard ρ p 1 : ℝ) / (p : ℝ) ≤ 20 * A := by
  simpa [LBand] using sum_palette_div_iter hpal hv 20

/-- Admissibility threshold `B_* = max 2 (⌈40 A⌉ + 1)`. -/
noncomputable def BStar (A : ℝ) : ℕ :=
  max 2 (Nat.ceil (40 * A) + 1)

lemma BStar_ge_two (A : ℝ) : 2 ≤ BStar A := le_max_left _ _

lemma sum_inv_admissible_LBand_ge {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) {v : ℝ} (hv : 2 ≤ v) :
    1 / 2 ≤ ∑ p ∈ (primesIoc v (v ^ LBand)).filter (fun p => paletteCard ρ p 1 ≤ BStar A),
      (p : ℝ)⁻¹ := by
  set S := primesIoc v (v ^ LBand)
  set Sgood := S.filter (fun p => paletteCard ρ p 1 ≤ BStar A)
  set Sbad := S.filter (fun p => ¬ paletteCard ρ p 1 ≤ BStar A)
  have hsplit : ∑ p ∈ S, (p : ℝ)⁻¹ = ∑ p ∈ Sgood, (p : ℝ)⁻¹ + ∑ p ∈ Sbad, (p : ℝ)⁻¹ :=
    (Finset.sum_filter_add_sum_filter_not S _ _).symm
  have htot := sum_inv_primesIoc_LBand_ge hv
  have hBpos : (0 : ℝ) < (BStar A : ℝ) := by exact_mod_cast (by have := BStar_ge_two A; omega : 0 < BStar A)
  have hBge : 40 * A ≤ (BStar A : ℝ) := by
    have h1 := Nat.le_ceil (40 * A)
    have h2 : (Nat.ceil (40 * A) + 1 : ℝ) ≤ (BStar A : ℝ) := by exact_mod_cast le_max_right 2 _
    linarith
  have hbad : (BStar A : ℝ) * ∑ p ∈ Sbad, (p : ℝ)⁻¹ ≤ 20 * A := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ Sbad, (BStar A : ℝ) * (p : ℝ)⁻¹
        ≤ ∑ p ∈ Sbad, (paletteCard ρ p 1 : ℝ) / (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt : BStar A < paletteCard ρ p 1 := not_le.mp (Finset.mem_filter.mp hp).2
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt.le) (by positivity)
      _ ≤ ∑ p ∈ S, (paletteCard ρ p 1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ 20 * A := sum_palette_div_LBand hpal hv
  have hbad_half : ∑ p ∈ Sbad, (p : ℝ)⁻¹ ≤ 1 / 2 := by
    nlinarith [Finset.sum_nonneg (s := Sbad) fun p _ => (inv_nonneg.mpr (Nat.cast_nonneg p) : (0 : ℝ) ≤ (p : ℝ)⁻¹)]
  linarith

lemma sum_palette_log_div_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) {z : ℝ} (hz : 2 ≤ z) :
    ∑ p ∈ Nat.primesLE ⌊z⌋₊, (paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ) ≤
      (4 * A + 1) * Real.log z := by
  have hA0 := palette_A_nonneg hpal
  have hsub2 : Nat.primesLE 2 = {2} := by
    ext p; simp only [Nat.mem_primesLE, Finset.mem_singleton]
    exact ⟨fun ⟨hle, hp⟩ => by have := hp.two_le; omega, fun h => by subst h; exact ⟨le_rfl, Nat.prime_two⟩⟩
  have h2le : Nat.primesLE 2 ⊆ Nat.primesLE ⌊z⌋₊ := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.le_floor (by exact_mod_cast hz)),
      (Nat.mem_primesLE.mp hp).2⟩
  have hsplit : Nat.primesLE ⌊z⌋₊ = {2} ∪ primesIoc 2 z := by
    rw [primesIoc_eq_sdiff hz, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num, ← hsub2, Finset.union_sdiff_of_subset h2le]
  have hdisj : Disjoint ({2} : Finset ℕ) (primesIoc 2 z) := by
    rw [primesIoc_eq_sdiff hz, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num, ← hsub2]
    exact disjoint_sdiff_self_right
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
  have hp2 : (paletteCard ρ 2 1 : ℝ) * Real.log (2 : ℝ) / (2 : ℝ) ≤ Real.log z := by
    have hrc : (paletteCard ρ 2 1 : ℝ) ≤ 2 := by exact_mod_cast paletteCard_le ρ 2 1
    have hlog2_le : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) hz
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have hgt_bound : ∀ K : ℕ,
      ∑ p ∈ primesIoc 2 ((2 : ℝ) ^ (2 ^ (K + 1))),
        (paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ) ≤
      4 * A * ((2 : ℝ) ^ K * Real.log 2) := by
    intro K
    induction K with
    | zero =>
      have h1 : (2 : ℝ) ^ (2 ^ 1) = (2 : ℝ) ^ 2 := by norm_num
      rw [h1]
      calc ∑ p ∈ primesIoc 2 ((2 : ℝ) ^ 2), (paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ primesIoc 2 ((2 : ℝ) ^ 2), ((paletteCard ρ p 1 : ℝ) / (p : ℝ)) * (2 * Real.log 2) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp4 : (p : ℝ) ≤ 2 ^ 2 := (mem_primesIoc (by norm_num) (by norm_num)).mp hp |>.2.2
            have hlp : Real.log (p : ℝ) ≤ 2 * Real.log 2 := by
              calc Real.log (p : ℝ) ≤ Real.log ((2 : ℝ) ^ 2) :=
                    Real.log_le_log (by exact_mod_cast (prime_of_mem_primesIoc hp).pos) hp4
                _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
            rw [mul_div_right_comm]
            exact mul_le_mul_of_nonneg_left hlp (by positivity)
        _ = (∑ p ∈ primesIoc 2 ((2 : ℝ) ^ 2), (paletteCard ρ p 1 : ℝ) / (p : ℝ)) * (2 * Real.log 2) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ A * (2 * Real.log 2) := mul_le_mul_of_nonneg_right (hpal 2 le_rfl) (by positivity)
        _ ≤ 4 * A * ((2 : ℝ) ^ 0 * Real.log 2) := by
            have : 0 ≤ A * Real.log 2 := mul_nonneg hA0 (Real.log_nonneg (by norm_num))
            norm_num; linarith
    | succ m ih =>
      set v := (2 : ℝ) ^ (2 ^ (m + 1))
      have hv2 : 2 ≤ v := le_self_pow₀ (by norm_num) (by positivity)
      have hv_sq : (2 : ℝ) ^ (2 ^ (m + 2)) = v ^ 2 := by dsimp [v]; rw [← pow_mul, pow_succ]
      have hvv2 : v ≤ v ^ 2 := by nlinarith
      rw [hv_sq, ← primesIoc_union hv2 hvv2, Finset.sum_union (primesIoc_disjoint le_rfl)]
      have htail : ∑ p ∈ primesIoc v (v ^ 2),
          (paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ) ≤
          A * ((2 : ℝ) ^ (m + 2) * Real.log 2) := by
        calc _ ≤ ∑ p ∈ primesIoc v (v ^ 2),
              ((paletteCard ρ p 1 : ℝ) / (p : ℝ)) * ((2 : ℝ) ^ (m + 2) * Real.log 2) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpv : (p : ℝ) ≤ (2 : ℝ) ^ (2 ^ (m + 2)) :=
                hv_sq.symm ▸ ((mem_primesIoc (by linarith) (by positivity)).mp hp).2.2
              have hlp : Real.log (p : ℝ) ≤ (2 : ℝ) ^ (m + 2) * Real.log 2 := by
                calc Real.log (p : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 ^ (m + 2))) :=
                      Real.log_le_log (by exact_mod_cast (prime_of_mem_primesIoc hp).pos) hpv
                  _ = (2 : ℝ) ^ (m + 2) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
              rw [mul_div_right_comm]
              exact mul_le_mul_of_nonneg_left hlp (by positivity)
          _ = (∑ p ∈ primesIoc v (v ^ 2), (paletteCard ρ p 1 : ℝ) / (p : ℝ)) *
                ((2 : ℝ) ^ (m + 2) * Real.log 2) := (Finset.sum_mul _ _ _).symm
          _ ≤ A * ((2 : ℝ) ^ (m + 2) * Real.log 2) :=
              mul_le_mul_of_nonneg_right (hpal v hv2) (by positivity)
      have hpow_id : (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m := by ring
      have hpow_id2 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
      rw [hpow_id] at htail
      rw [hpow_id2]
      linarith
  have hex : ∃ K : ℕ, (2 : ℝ) ^ (2 ^ K) ≤ z ∧ z < (2 : ℝ) ^ (2 ^ (K + 1)) := by
    have hle0 : (2 : ℝ) ^ (2 ^ 0) ≤ z := by norm_num; exact hz
    have hgt_ex : ∃ n : ℕ, z < (2 : ℝ) ^ (2 ^ n) := by
      refine ⟨⌊z⌋₊ + 1, ?_⟩
      have h1 : z < ((⌊z⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one z
      have h2 : ⌊z⌋₊ + 1 < 2 ^ (⌊z⌋₊ + 1) := Nat.lt_two_pow_self
      have h3 : 2 ^ (⌊z⌋₊ + 1) < 2 ^ (2 ^ (⌊z⌋₊ + 1)) := Nat.lt_two_pow_self
      exact h1.trans (by exact_mod_cast h2.trans h3)
    classical
    let n := Nat.find hgt_ex
    have hn : z < (2 : ℝ) ^ (2 ^ n) := Nat.find_spec hgt_ex
    have hn0 : n ≠ 0 := by intro h; rw [h] at hn; linarith
    refine ⟨n - 1, ?_, ?_⟩
    · exact not_lt.mp (Nat.find_min hgt_ex (by omega))
    · rwa [Nat.sub_add_cancel (by omega)]
  rcases hex with ⟨K, hKlo, hKhi⟩
  have hKlog : (2 : ℝ) ^ K * Real.log 2 ≤ Real.log z := by
    calc (2 : ℝ) ^ K * Real.log 2 = Real.log ((2 : ℝ) ^ (2 ^ K)) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ Real.log z := Real.log_le_log (by positivity) hKlo
  have hsub := primesIoc_subset (le_refl (2 : ℝ)) hKhi.le
  have hhi : ∑ p ∈ primesIoc 2 z, (paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ) ≤
      4 * A * Real.log z := by
    calc _ ≤ ∑ p ∈ primesIoc 2 ((2 : ℝ) ^ (2 ^ (K + 1))),
            (paletteCard ρ p 1 : ℝ) * Real.log (p : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
            div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (prime_of_mem_primesIoc hp).one_le))) (Nat.cast_nonneg _)
      _ ≤ 4 * A * ((2 : ℝ) ^ K * Real.log 2) := hgt_bound K
      _ ≤ 4 * A * Real.log z := by nlinarith
  linarith

lemma sum_palette_div_sq_le {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {A : ℝ}
    (hpal : HasBoundedPrimePalette ρ A) {Ys X : ℝ} (hYs : 3 ≤ Ys) (_hX : Ys ≤ X) :
    ∑ p ∈ primesIoc Ys X, (paletteCard ρ p 1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 * A / Ys := by
  have hA0 := palette_A_nonneg hpal
  have hbound : ∀ m : ℕ,
      ∑ p ∈ primesIoc Ys (Ys ^ (2 ^ m)), (paletteCard ρ p 1 : ℝ) / ((p : ℝ) ^ 2) ≤
      (2 * A / Ys) * (1 - (1 / 2 : ℝ) ^ m) := by
    intro m
    induction m with
    | zero => simp [primesIoc]
    | succ k ih =>
      set v := Ys ^ (2 ^ k)
      have hv_ge : Ys ≤ v := le_self_pow₀ (by linarith) (by positivity)
      have hv2 : 2 ≤ v := by linarith
      have hsq : Ys ^ (2 ^ (k + 1)) = v ^ 2 := by dsimp [v]; rw [← pow_mul, pow_succ]
      rw [hsq, ← primesIoc_union hv_ge (by nlinarith), Finset.sum_union (primesIoc_disjoint le_rfl)]
      have hpiece : ∑ p ∈ primesIoc v (v ^ 2), (paletteCard ρ p 1 : ℝ) / ((p : ℝ) ^ 2) ≤
          A / v := by
        calc _ ≤ ∑ p ∈ primesIoc v (v ^ 2), ((paletteCard ρ p 1 : ℝ) / (p : ℝ)) / v := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpv : v < (p : ℝ) := ((mem_primesIoc (by linarith) (by positivity)).mp hp).2.1
              rw [div_div, sq]
              have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr (prime_of_mem_primesIoc hp).pos
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hppos (by linarith))
                (mul_le_mul_of_nonneg_left hpv.le hppos.le)
          _ = (∑ p ∈ primesIoc v (v ^ 2), (paletteCard ρ p 1 : ℝ) / (p : ℝ)) / v := by
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          _ ≤ A / v := div_le_div_of_nonneg_right (hpal v hv2) (by linarith)
      have hv_pow : Ys * (2 : ℝ) ^ k ≤ v := by
        have hk : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
        calc Ys * (2 : ℝ) ^ k ≤ Ys * Ys ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) k) (by linarith)
          _ = Ys ^ (k + 1) := by ring
          _ ≤ Ys ^ (2 ^ k) := pow_le_pow_right₀ (by linarith) hk
      have hpiece2 : A / v ≤ A / (Ys * (2 : ℝ) ^ k) :=
        div_le_div_of_nonneg_left hA0 (by positivity) hv_pow
      have hring : (2 * A / Ys) * (1 - (1 / 2 : ℝ) ^ k) + A / (Ys * (2 : ℝ) ^ k) =
          (2 * A / Ys) * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
        have hYsne : Ys ≠ 0 := by linarith
        have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        rw [one_div_pow, pow_succ, one_div_pow]
        field_simp [hYsne, h2ne]; ring
      linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, X ≤ Ys ^ (2 ^ m) := by
    refine ⟨⌊X⌋₊ + 1, ?_⟩
    have h1 : X < ((⌊X⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one X
    have h2 : ⌊X⌋₊ + 1 < 2 ^ (⌊X⌋₊ + 1) := Nat.lt_two_pow_self
    have h3 : ((2 ^ (⌊X⌋₊ + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 ^ (⌊X⌋₊ + 1)) := by
      exact_mod_cast Nat.lt_two_pow_self.le
    calc X ≤ (2 : ℝ) ^ (2 ^ (⌊X⌋₊ + 1)) := (h1.trans (by exact_mod_cast h2)).le.trans h3
      _ ≤ Ys ^ (2 ^ (⌊X⌋₊ + 1)) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  calc ∑ p ∈ primesIoc Ys X, (paletteCard ρ p 1 : ℝ) / ((p : ℝ) ^ 2)
      ≤ ∑ p ∈ primesIoc Ys (Ys ^ (2 ^ m)), (paletteCard ρ p 1 : ℝ) / ((p : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (primesIoc_subset le_rfl hm) fun _ _ _ => by positivity
    _ ≤ (2 * A / Ys) * (1 - (1 / 2 : ℝ) ^ m) := hbound m
    _ ≤ 2 * A / Ys := by
        have : 0 ≤ (2 * A / Ys) * (1 / 2 : ℝ) ^ m := by positivity
        linarith

/-! ### 6. CRT and injective prime-set products -/

lemma coprime_prod_of_forall {S : Finset ℕ} {m : ℕ} (h : ∀ p ∈ S, Nat.Coprime p m) :
    Nat.Coprime (S.prod id) m := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    rw [Finset.prod_insert hp, id_eq]
    exact (h p (Finset.mem_insert_self _ _)).mul_left (ih fun q hq => h q (Finset.mem_insert_of_mem hq))

lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (S.prod id).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    have hpr := hS p (Finset.mem_insert_self _ _)
    have hT := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hTpos : T.prod id ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hT q hq).ne_zero
    rw [Finset.prod_insert hp, id_eq, Nat.primeFactors_mul hpr.ne_zero hTpos,
      hpr.primeFactors, ih hT, Finset.singleton_union]

lemma prod_primes_pos {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) : 1 ≤ S.prod id :=
  Finset.one_le_prod fun p hp => (hS p hp).one_le

lemma card_crt_range_mul {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (P₁ P₂ : ℕ → Prop) (hP₁ : IsPeriodic m₁ {n | P₁ n}) (hP₂ : IsPeriodic m₂ {n | P₂ n}) :
    ((Finset.range (m₁ * m₂)).filter (fun n => P₁ n ∧ P₂ n)).card =
      ((Finset.range m₁).filter P₁).card * ((Finset.range m₂).filter P₂).card := by
  by_cases hm₁ : m₁ = 0
  · simp [hm₁]
  by_cases hm₂ : m₂ = 0
  · simp [hm₂]
  have h1 : 0 < m₁ := Nat.pos_of_ne_zero hm₁
  have h2 : 0 < m₂ := Nat.pos_of_ne_zero hm₂
  rw [← Finset.card_product]
  refine Finset.card_bij (fun n _ => (n % m₁, n % m₂)) ?_ ?_ ?_
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨_, hp1, hp2⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ h1),
      (hP₁ n (n % m₁) (Nat.mod_mod _ _).symm).mp hp1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ h2),
      (hP₂ n (n % m₂) (Nat.mod_mod _ _).symm).mp hp2⟩⟩
  · intro x hx y hy heq
    have h1x := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have h1y := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    have hpair := Prod.mk.inj heq
    have hmod : x ≡ y [MOD m₁ * m₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp hpair
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1x, Nat.mod_eq_of_lt h1y] at hmod
    exact hmod
  · rintro ⟨r₁, r₂⟩ hr
    rcases Finset.mem_product.mp hr with ⟨hr1, hr2⟩
    rcases Finset.mem_filter.mp hr1 with ⟨hr1lt, hp1⟩
    rcases Finset.mem_filter.mp hr2 with ⟨hr2lt, hp2⟩
    let cr := Nat.chineseRemainder hcop r₁ r₂
    refine ⟨cr.val % (m₁ * m₂), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos h1 h2)), ?_, ?_⟩
      · have hcm1 : (cr.val % (m₁ * m₂)) % m₁ = r₁ := by
          rw [Nat.mod_mul_right_mod, cr.property.1, Nat.mod_eq_of_lt (Finset.mem_range.mp hr1lt)]
        exact (hP₁ _ _ (by rw [hcm1, Nat.mod_eq_of_lt (Finset.mem_range.mp hr1lt)])).mpr hp1
      · have hcm2 : (cr.val % (m₁ * m₂)) % m₂ = r₂ := by
          rw [Nat.mod_mul_left_mod, cr.property.2, Nat.mod_eq_of_lt (Finset.mem_range.mp hr2lt)]
        exact (hP₂ _ _ (by rw [hcm2, Nat.mod_eq_of_lt (Finset.mem_range.mp hr2lt)])).mpr hp2
    · ext
      · dsimp; rw [Nat.mod_mul_right_mod, cr.property.1, Nat.mod_eq_of_lt (Finset.mem_range.mp hr1lt)]
      · dsimp; rw [Nat.mod_mul_left_mod, cr.property.2, Nat.mod_eq_of_lt (Finset.mem_range.mp hr2lt)]

lemma card_crt_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (R : ℕ → Finset ℕ)
    (hR : ∀ p ∈ S, R p ⊆ Finset.range p) :
    ((Finset.range (S.prod id)).filter (fun n => ∀ p ∈ S, n % p ∈ R p)).card =
      ∏ p ∈ S, (R p).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    have hpr := hS p (Finset.mem_insert_self _ _)
    have hT := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (T.prod id) :=
      (coprime_prod_of_forall fun q hq =>
        (Nat.coprime_primes (hT q hq) hpr).mpr (fun heq => hp (heq ▸ hq))).symm
    rw [Finset.prod_insert hp, id_eq, Finset.prod_insert hp]
    have hfilt : (Finset.range (p * T.prod id)).filter (fun n => ∀ q ∈ insert p T, n % q ∈ R q) =
        (Finset.range (p * T.prod id)).filter (fun n => n % p ∈ R p ∧ ∀ q ∈ T, n % q ∈ R q) := by
      ext n; simp
    have hmul_c := card_crt_range_mul hcop
      (fun n => n % p ∈ R p) (fun n => ∀ q ∈ T, n % q ∈ R q)
      (fun x y hxy => by simp [hxy])
      (fun x y hxy => by
        simp only [Set.mem_ofPred_eq]
        refine forall₂_congr fun q hq => ?_
        have hqd : q ∣ T.prod id := Finset.dvd_prod_of_mem id hq
        have : x % q = y % q := Nat.ModEq.of_dvd hqd hxy
        rw [this])
    rw [hfilt]
    have hmul_c' : {n ∈ Finset.range (p * T.prod id) | n % p ∈ R p ∧ ∀ q ∈ T, n % q ∈ R q}.card =
        {n ∈ Finset.range p | n % p ∈ R p}.card * {n ∈ Finset.range (T.prod id) | ∀ q ∈ T, n % q ∈ R q}.card := by
      convert hmul_c
    rw [hmul_c']
    have hih : {n ∈ Finset.range (T.prod id) | ∀ q ∈ T, n % q ∈ R q}.card = ∏ q ∈ T, (R q).card := by
      convert ih hT (fun q hq => hR q (Finset.mem_insert_of_mem hq))
    rw [hih]
    congr 1
    have heq : (Finset.range p).filter (fun n => n % p ∈ R p) = R p := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨hn, hr⟩ => by rwa [Nat.mod_eq_of_lt hn] at hr,
        fun hr => ⟨Finset.mem_range.mp (hR p (Finset.mem_insert_self _ _) hr),
          by rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp (hR p (Finset.mem_insert_self _ _) hr))]⟩⟩
    rw [heq]

lemma exists_crt_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (c : ℕ → ℕ)
    (hc : ∀ p ∈ S, c p < p) :
    ∃ n₀ < S.prod id, ∀ p ∈ S, n₀ % p = c p := by
  have h := card_crt_primes hS (fun p => {c p}) (fun p hp =>
    Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (hc p hp)))
  simp only [Finset.card_singleton, Finset.prod_const_one] at h
  obtain ⟨n₀, hn₀⟩ := Finset.card_pos.mp (h.symm ▸ Nat.zero_lt_one)
  rcases Finset.mem_filter.mp hn₀ with ⟨hlt, hmod⟩
  exact ⟨n₀, Finset.mem_range.mp hlt, fun p hp => Finset.mem_singleton.mp (hmod p hp)⟩

/-! ### 7. Bernoulli weights and finite pattern spaces -/

/-- Bernoulli support weight `∏_{p ∈ d} (1/p) * ∏_{p ∈ S \ d} (1 - 1/p)` on `S`. -/
noncomputable def bernWeight (S d : Finset ℕ) : ℝ :=
  ∏ p ∈ S, if p ∈ d then (p : ℝ)⁻¹ else 1 - (p : ℝ)⁻¹

lemma bernWeight_nonneg {S : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p) (d : Finset ℕ) :
    0 ≤ bernWeight S d := by
  refine Finset.prod_nonneg fun p hp => ?_
  split_ifs
  · positivity
  · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hS p hp))

lemma bernWeight_eq_inter (S d : Finset ℕ) : bernWeight S d = bernWeight S (d ∩ S) :=
  Finset.prod_congr rfl fun p hp => by simp [hp]

lemma bernWeight_union {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂) (d : Finset ℕ) :
    bernWeight (S₁ ∪ S₂) d = bernWeight S₁ d * bernWeight S₂ d :=
  Finset.prod_union hdisj

lemma bernWeight_empty_set (d : Finset ℕ) : bernWeight ∅ d = 1 := by
  simp [bernWeight]

lemma sum_powerset_prod {α : Type*} [DecidableEq α] (S : Finset α) (f g : α → ℝ) :
    ∑ d ∈ S.powerset, ∏ x ∈ S, (if x ∈ d then f x else g x) = ∏ x ∈ S, (f x + g x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha, ← ih, add_mul,
      Finset.mul_sum, Finset.mul_sum]
    · rw [Finset.sum_image (fun x hx y hy hxy => by
        have hxa : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hya : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        simpa [hxa, hya] using congrArg (fun s => s.erase a) hxy)]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.prod_insert ha]; simp only [Finset.mem_insert_self, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun x hx => ?_
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        simp [hne]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hda : a ∉ d := fun h => ha (Finset.mem_powerset.mp hd h)
        rw [Finset.prod_insert ha]; simp only [hda, ↓reduceIte]
    · refine Finset.disjoint_left.mpr fun d hd1 hd2 => ?_
      rcases Finset.mem_image.mp hd2 with ⟨e, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hd1 (Finset.mem_insert_self _ _))

lemma sum_powerset_union {α : Type*} [DecidableEq α] {S₁ S₂ : Finset α}
    (hdisj : Disjoint S₁ S₂) (F : Finset α → ℝ) :
    ∑ d ∈ (S₁ ∪ S₂).powerset, F d =
      ∑ d₁ ∈ S₁.powerset, ∑ d₂ ∈ S₂.powerset, F (d₁ ∪ d₂) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun d => (d ∩ S₁, d ∩ S₂)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    have hsub := Finset.mem_powerset.mp hd
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · rintro ⟨d₁, d₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp h1) (Finset.mem_powerset.mp h2))
  · intro d hd
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hd)]
  · rintro ⟨d₁, d₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have s1 := Finset.mem_powerset.mp h1
    have s2 := Finset.mem_powerset.mp h2
    ext x
    · simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨by rintro ⟨(h | h), hs⟩; exact h; exact absurd hs (Finset.disjoint_left.mp hdisj.symm (s2 h)),
        fun h => ⟨Or.inl h, s1 h⟩⟩
    · simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨by rintro ⟨(h | h), hs⟩; exact absurd hs (Finset.disjoint_left.mp hdisj (s1 h)); exact h,
        fun h => ⟨Or.inr h, s2 h⟩⟩
  · intro d hd
    dsimp
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hd)]

lemma sum_bernWeight_eq_one (S : Finset ℕ) : ∑ d ∈ S.powerset, bernWeight S d = 1 := by
  unfold bernWeight
  rw [sum_powerset_prod S (fun p => (p : ℝ)⁻¹) (fun p => 1 - (p : ℝ)⁻¹)]
  exact Finset.prod_eq_one fun p _ => by ring

lemma sum_bernWeight_union {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂) (F : Finset ℕ → ℝ) :
    ∑ d ∈ (S₁ ∪ S₂).powerset, bernWeight (S₁ ∪ S₂) d * F d =
      ∑ d₁ ∈ S₁.powerset, bernWeight S₁ d₁ *
        ∑ d₂ ∈ S₂.powerset, bernWeight S₂ d₂ * F (d₁ ∪ d₂) := by
  rw [sum_powerset_union hdisj]
  refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
  rw [bernWeight_union hdisj]
  have h1 : bernWeight S₁ (d₁ ∪ d₂) = bernWeight S₁ d₁ :=
    Finset.prod_congr rfl fun p hp => by
      have hp2 : p ∉ d₂ := fun h => Finset.disjoint_left.mp hdisj hp (Finset.mem_powerset.mp hd₂ h)
      simp [hp2]
  have h2 : bernWeight S₂ (d₁ ∪ d₂) = bernWeight S₂ d₂ :=
    Finset.prod_congr rfl fun p hp => by
      have hp1 : p ∉ d₁ := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_powerset.mp hd₁ h) hp
      simp [hp1]
  rw [h1, h2]; ring

lemma bernWeight_eq_inv_prod_mul {S d : Finset ℕ} (hd : d ⊆ S) :
    bernWeight S d = ((d.prod id : ℕ) : ℝ)⁻¹ * ∏ p ∈ S \ d, (1 - (p : ℝ)⁻¹) := by
  rw [bernWeight, ← Finset.prod_sdiff hd, mul_comm]
  congr 1
  · rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p hp => by simp [hp]
  · exact Finset.prod_congr rfl fun p hp => by simp [(Finset.mem_sdiff.mp hp).2]

lemma bernWeight_ge_inv_prod_mul {S d : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p) (hd : d ⊆ S) :
    ((d.prod id : ℕ) : ℝ)⁻¹ * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) ≤ bernWeight S d := by
  rw [bernWeight_eq_inv_prod_mul hd, ← Finset.prod_sdiff hd, mul_comm (∏ p ∈ S \ d, _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_comm]
  refine mul_le_of_le_one_right (Finset.prod_nonneg fun p hp =>
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hS p (Finset.mem_sdiff.mp hp).1)))
    (Finset.prod_le_one₀ (fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hS p (hd hp))))
      (fun p _ => by linarith [inv_nonneg.mpr (Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ))]))

lemma bernWeight_ge_log_ratio {w x : ℝ} (hw : 2 ≤ w) (hwx : w ≤ x)
    {d : Finset ℕ} (hd : d ⊆ primesIoc w x) :
    Real.log w / (((d.prod id : ℕ) : ℝ) * (cMert * Real.log x)) ≤
      bernWeight (primesIoc w x) d := by
  have h1 := bernWeight_ge_inv_prod_mul (fun p hp => (prime_of_mem_primesIoc hp).one_le) hd
  have h2 := prod_one_sub_inv_primesIoc_ge hw hwx
  calc Real.log w / (((d.prod id : ℕ) : ℝ) * (cMert * Real.log x))
      = ((d.prod id : ℕ) : ℝ)⁻¹ * (Real.log w / (cMert * Real.log x)) := by ring
    _ ≤ ((d.prod id : ℕ) : ℝ)⁻¹ * ∏ p ∈ primesIoc w x, (1 - (p : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ bernWeight (primesIoc w x) d := h1

/-- Allowed coordinates `{none} ∪ {some r : r ∈ palette ρ p 1}` at prime `p`. -/
noncomputable def coordSet (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (p : ℕ) : Finset (Option ℕ) :=
  insert none ((palette ρ p 1).image some)

/-- Extend a dependent assignment on `S` by `none` outside `S`. -/
def patOf (S : Finset ℕ) (f : ∀ p ∈ S, Option ℕ) : ℕ → Option ℕ :=
  fun p => if h : p ∈ S then f p h else none

/-- All-blank pattern. -/
def emptyPat : ℕ → Option ℕ := fun _ => none

/-- Finite set of all valid patterns supported on `S` (blank outside `S`). -/
noncomputable def patSet (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (S : Finset ℕ) :
    Finset (ℕ → Option ℕ) :=
  (S.pi (coordSet ρ)).image (patOf S)

lemma mem_coordSet {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {p : ℕ} {c : Option ℕ} :
    c ∈ coordSet ρ p ↔ match c with | none => True | some r => r ∈ palette ρ p 1 := by
  cases c <;> simp [coordSet]

lemma mem_patSet {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {S : Finset ℕ} {σ : ℕ → Option ℕ} :
    σ ∈ patSet ρ S ↔ (∀ p ∈ S, σ p ∈ coordSet ρ p) ∧ (∀ p, p ∉ S → σ p = none) := by
  constructor
  · rintro h
    rcases Finset.mem_image.mp h with ⟨f, hf, rfl⟩
    refine ⟨fun p hp => by simpa [patOf, hp] using Finset.mem_pi.mp hf p hp,
      fun p hp => by simp [patOf, hp]⟩
  · rintro ⟨h1, h2⟩
    refine Finset.mem_image.mpr ⟨fun p _ => σ p, Finset.mem_pi.mpr h1, ?_⟩
    funext p; dsimp [patOf]; split_ifs with hp; rfl; exact (h2 p hp).symm

lemma emptyPat_mem_patSet (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (S : Finset ℕ) :
    emptyPat ∈ patSet ρ S :=
  mem_patSet.mpr ⟨fun _ _ => by simp [emptyPat, coordSet], fun _ _ => rfl⟩

lemma patSet_empty (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) : patSet ρ ∅ = {emptyPat} := by
  ext σ; rw [mem_patSet, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ => funext fun p => h p (by simp), fun h => h ▸ ⟨by simp, fun _ _ => rfl⟩⟩

/-- Restrict a pattern to `S` (setting coordinates outside `S` to `none`). -/
def restrictPat (S : Finset ℕ) (σ : ℕ → Option ℕ) : ℕ → Option ℕ :=
  fun p => if p ∈ S then σ p else none

/-- Fill blanks of `σ` using `η` (non-blank entries of `σ` win). -/
def fillPat (σ η : ℕ → Option ℕ) : ℕ → Option ℕ :=
  fun p => match σ p with | some r => some r | none => η p

/-- Pointwise blank-filling partial order on patterns. -/
def lePat (σ τ : ℕ → Option ℕ) : Prop :=
  ∀ p r, σ p = some r → τ p = some r

/-- Support of non-blank coordinates of `σ` inside `S`. -/
def suppPat (S : Finset ℕ) (σ : ℕ → Option ℕ) : Finset ℕ :=
  S.filter (fun p => (σ p).isSome)

lemma lePat_refl (σ : ℕ → Option ℕ) : lePat σ σ := fun _ _ h => h
lemma lePat_trans {σ τ υ} (h1 : lePat σ τ) (h2 : lePat τ υ) : lePat σ υ :=
  fun p r h => h2 p r (h1 p r h)
lemma lePat_fillPat_left (σ η : ℕ → Option ℕ) : lePat σ (fillPat σ η) := by
  intro p r h; simp [fillPat, h]
lemma fillPat_empty_right (σ : ℕ → Option ℕ) : fillPat σ emptyPat = σ := by
  funext p; dsimp [fillPat, emptyPat]; cases σ p <;> rfl
lemma fillPat_empty_left (η : ℕ → Option ℕ) : fillPat emptyPat η = η := by
  funext p; rfl
lemma fillPat_assoc (σ η ζ : ℕ → Option ℕ) :
    fillPat (fillPat σ η) ζ = fillPat σ (fillPat η ζ) := by
  funext p; dsimp [fillPat, emptyPat]; cases σ p <;> rfl

lemma fillPat_mem_patSet {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {S₁ S₂ : Finset ℕ}
    {σ₁ σ₂ : ℕ → Option ℕ} (h1 : σ₁ ∈ patSet ρ S₁) (h2 : σ₂ ∈ patSet ρ S₂) :
    fillPat σ₁ σ₂ ∈ patSet ρ (S₁ ∪ S₂) := by
  rw [mem_patSet] at h1 h2 ⊢
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · dsimp [fillPat]
    cases hs : σ₁ p with
    | none =>
      by_cases hp2 : p ∈ S₂
      · exact h2.1 p hp2
      · rw [h2.2 p hp2]; simp [coordSet]
    | some r =>
      by_cases hp1 : p ∈ S₁
      · simpa [hs] using h1.1 p hp1
      · rw [h1.2 p hp1] at hs; cases hs
  · simp only [Finset.mem_union, not_or] at hp
    simp [fillPat, h1.2 p hp.1, h2.2 p hp.2]

lemma restrictPat_mem_patSet {ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ} {S T : Finset ℕ}
    (hTS : T ⊆ S) {σ : ℕ → Option ℕ} (hσ : σ ∈ patSet ρ S) :
    restrictPat T σ ∈ patSet ρ T := by
  rw [mem_patSet] at hσ ⊢
  exact ⟨fun p hp => by simp [restrictPat, hp, hσ.1 p (hTS hp)],
    fun p hp => by simp [restrictPat, hp]⟩

lemma sum_patSet_union (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {S₁ S₂ : Finset ℕ}
    (hdisj : Disjoint S₁ S₂) (F : (ℕ → Option ℕ) → ℝ) :
    ∑ σ ∈ patSet ρ (S₁ ∪ S₂), F σ =
      ∑ σ₁ ∈ patSet ρ S₁, ∑ σ₂ ∈ patSet ρ S₂, F (fillPat σ₁ σ₂) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun σ => (restrictPat S₁ σ, restrictPat S₂ σ))
    (fun p => fillPat p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    exact Finset.mem_product.mpr
      ⟨restrictPat_mem_patSet Finset.subset_union_left hσ,
       restrictPat_mem_patSet Finset.subset_union_right hσ⟩
  · rintro ⟨σ₁, σ₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact fillPat_mem_patSet h1 h2
  · intro σ hσ
    rw [mem_patSet] at hσ
    funext p; dsimp [fillPat, restrictPat]
    by_cases h1 : p ∈ S₁
    · simp only [h1, ↓reduceIte]
      cases σ p <;> simp [Finset.disjoint_left.mp hdisj h1]
    · by_cases h2 : p ∈ S₂
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte]; exact (hσ.2 p (by simp [h1, h2])).symm
  · rintro ⟨σ₁, σ₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rw [mem_patSet] at h1 h2
    refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
    · dsimp [restrictPat, fillPat]
      by_cases hp1 : p ∈ S₁
      · simp only [hp1, ↓reduceIte]
        cases σ₁ p with
        | none => exact h2.2 p (Finset.disjoint_left.mp hdisj hp1)
        | some r => rfl
      · simp only [hp1, ↓reduceIte]; exact (h1.2 p hp1).symm
    · dsimp [restrictPat, fillPat]
      by_cases hp2 : p ∈ S₂
      · simp only [hp2, ↓reduceIte]
        have hn1 : σ₁ p = none := h1.2 p (Finset.disjoint_right.mp hdisj hp2)
        rw [hn1]
      · simp only [hp2, ↓reduceIte]; exact (h2.2 p hp2).symm
  · intro σ hσ
    dsimp; congr 1
    rw [mem_patSet] at hσ
    funext p; dsimp [fillPat, restrictPat]
    by_cases h1 : p ∈ S₁
    · simp only [h1, ↓reduceIte]
      cases σ p <;> simp [Finset.disjoint_left.mp hdisj h1]
    · by_cases h2 : p ∈ S₂
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte]; exact hσ.2 p (by simp [h1, h2])

lemma sum_patSet_singleton (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (p : ℕ) (F : (ℕ → Option ℕ) → ℝ) :
    ∑ σ ∈ patSet ρ {p}, F σ = ∑ c ∈ coordSet ρ p, F (Function.update emptyPat p c) := by
  refine Finset.sum_nbij' (fun σ => σ p) (fun c => Function.update emptyPat p c) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ; exact (mem_patSet.mp hσ).1 p (Finset.mem_singleton_self p)
  · intro c hc
    refine mem_patSet.mpr ⟨fun q hq => by rw [Finset.mem_singleton.mp hq]; simpa using hc,
      fun q hq => by simp [Function.update, show q ≠ p from Finset.notMem_singleton.mp hq, emptyPat]⟩
  · intro σ hσ
    funext q; by_cases hqp : q = p
    · subst hqp; simp
    · simp [Function.update, hqp, (mem_patSet.mp hσ).2 q (by simp [hqp]), emptyPat]
  · intro c _; simp
  · intro σ hσ; congr 1
    funext q; by_cases hqp : q = p
    · subst hqp; simp
    · simp [Function.update, hqp, (mem_patSet.mp hσ).2 q (by simp [hqp]), emptyPat]

lemma sum_patSet_insert (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {p : ℕ} {S : Finset ℕ} (hp : p ∉ S)
    (F : (ℕ → Option ℕ) → ℝ) :
    ∑ σ ∈ patSet ρ (insert p S), F σ =
      ∑ τ ∈ patSet ρ S, ∑ c ∈ coordSet ρ p, F (Function.update τ p c) := by
  rw [Finset.insert_eq, sum_patSet_union ρ (Finset.disjoint_singleton_left.mpr hp)]
  rw [sum_patSet_singleton, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => Finset.sum_congr rfl fun c _ => ?_
  congr 1; funext q
  by_cases hqp : q = p
  · subst hqp; dsimp [fillPat]; simp only [Function.update_self]
    cases c with
    | none => exact (mem_patSet.mp hτ).2 q hp
    | some r => rfl
  · dsimp [fillPat]; simp [Function.update, hqp, emptyPat]

lemma sum_patSet_prod (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (S : Finset ℕ) (φ : ℕ → Option ℕ → ℝ) :
    ∑ σ ∈ patSet ρ S, ∏ p ∈ S, φ p (σ p) = ∏ p ∈ S, ∑ c ∈ coordSet ρ p, φ p c := by
  induction S using Finset.induction_on with
  | empty => simp [patSet_empty]
  | insert p T hp ih =>
    rw [sum_patSet_insert ρ hp, Finset.prod_insert hp, ← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.prod_insert hp, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun q hq => ?_
    simp [Function.update, show q ≠ p from fun h => hp (h ▸ hq)]

/-- True single-prime marginal `ν_p`. -/
noncomputable def nuCoord (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (p : ℕ) (c : Option ℕ) : ℝ :=
  match c with
  | none => 1 - (paletteCard ρ p 1 : ℝ) / (p : ℝ)
  | some r => if r ∈ palette ρ p 1 then (p : ℝ)⁻¹ else 0

/-- True product law `ν_S` on patterns supported on `S`. -/
noncomputable def patWeight (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (S : Finset ℕ)
    (σ : ℕ → Option ℕ) : ℝ :=
  ∏ p ∈ S, nuCoord ρ p (σ p)

lemma nuCoord_nonneg (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {p : ℕ} (hp : 1 ≤ p) (c : Option ℕ) :
    0 ≤ nuCoord ρ p c := by
  cases c with
  | none =>
    simp only [nuCoord, sub_nonneg]
    rw [div_le_one (by exact_mod_cast hp)]
    simpa using (show (paletteCard ρ p 1 : ℝ) ≤ ((p ^ 1 : ℕ) : ℝ) by exact_mod_cast paletteCard_le ρ p 1)
  | some r =>
    dsimp [nuCoord]; split_ifs <;> positivity

lemma sum_nuCoord_eq_one (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {p : ℕ} (_hp : 1 ≤ p) :
    ∑ c ∈ coordSet ρ p, nuCoord ρ p c = 1 := by
  rw [coordSet, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  simp only [nuCoord]
  rw [Finset.sum_congr rfl (g := fun _ => (p : ℝ)⁻¹) (fun r hr => by simp [hr]), Finset.sum_const, nsmul_eq_mul,
    ← paletteCard, div_eq_mul_inv]
  ring

lemma patWeight_nonneg (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (σ : ℕ → Option ℕ) : 0 ≤ patWeight ρ S σ :=
  Finset.prod_nonneg fun p hp => nuCoord_nonneg ρ (hS p hp) (σ p)

lemma sum_patWeight_eq_one (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) : ∑ σ ∈ patSet ρ S, patWeight ρ S σ = 1 := by
  unfold patWeight
  rw [sum_patSet_prod ρ S (nuCoord ρ)]
  exact Finset.prod_eq_one fun p hp => sum_nuCoord_eq_one ρ (hS p hp)

lemma patWeight_union (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {S₁ S₂ : Finset ℕ}
    (hdisj : Disjoint S₁ S₂) (σ : ℕ → Option ℕ) :
    patWeight ρ (S₁ ∪ S₂) σ = patWeight ρ S₁ σ * patWeight ρ S₂ σ :=
  Finset.prod_union hdisj

lemma patWeight_fillPat (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {S₁ S₂ : Finset ℕ}
    (hdisj : Disjoint S₁ S₂) {σ₁ σ₂ : ℕ → Option ℕ}
    (h1 : σ₁ ∈ patSet ρ S₁) (h2 : σ₂ ∈ patSet ρ S₂) :
    patWeight ρ (S₁ ∪ S₂) (fillPat σ₁ σ₂) = patWeight ρ S₁ σ₁ * patWeight ρ S₂ σ₂ := by
  rw [patWeight_union ρ hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    congr 1; dsimp [fillPat]
    cases σ₁ p with
    | none => exact ((mem_patSet.mp h2).2 p (Finset.disjoint_left.mp hdisj hp))
    | some r => rfl
  · refine Finset.prod_congr rfl fun p hp => ?_
    congr 1; dsimp [fillPat]
    rw [(mem_patSet.mp h1).2 p (Finset.disjoint_right.mp hdisj hp)]

lemma sum_patWeight_union (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {S₁ S₂ : Finset ℕ}
    (hdisj : Disjoint S₁ S₂) (F : (ℕ → Option ℕ) → ℝ) :
    ∑ σ ∈ patSet ρ (S₁ ∪ S₂), patWeight ρ (S₁ ∪ S₂) σ * F σ =
      ∑ σ₁ ∈ patSet ρ S₁, patWeight ρ S₁ σ₁ *
        ∑ σ₂ ∈ patSet ρ S₂, patWeight ρ S₂ σ₂ * F (fillPat σ₁ σ₂) := by
  rw [sum_patSet_union ρ hdisj]
  refine Finset.sum_congr rfl fun σ₁ h1 => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ₂ h2 => ?_
  rw [patWeight_fillPat ρ hdisj h1 h2]; ring

/-- Descending deterministic emission of rule `ρ` on a prime support `d`. -/
noncomputable def emitHigh (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (d : Finset ℕ) : ℕ → Option ℕ :=
  fun p => if p ∈ d then
    some (emittedDigit ρ (toPPWord (primeWord (d.filter (fun r => p < r)))) p 1)
  else none

lemma emitHigh_mem_patSet (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {S d : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (hd : d ⊆ S) : emitHigh ρ d ∈ patSet ρ S := by
  refine mem_patSet.mpr ⟨fun p hp => ?_, fun p hp => by simp [emitHigh, show p ∉ d from fun h => hp (hd h)]⟩
  dsimp [emitHigh]
  split_ifs with hpd
  · rw [mem_coordSet]
    refine emittedDigit_mem_palette (hS p hp).one_le ?_ ?_
    · exact isDecPPWord_toPPWord (isDecPrimeWord_primeWord fun r hr =>
        hS r (hd (Finset.mem_filter.mp hr).1))
    · intro pe hpe
      rcases List.mem_map.mp hpe with ⟨r, hr, rfl⟩
      exact (Finset.mem_filter.mp (mem_primeWord.mp hr)).2
  · simp [coordSet]

lemma emitHigh_insert_lt (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {d : Finset ℕ} {p : ℕ}
    (hlt : ∀ q ∈ d, p < q) :
    emitHigh ρ (insert p d) =
      Function.update (emitHigh ρ d) p (some (emittedDigit ρ (toPPWord (primeWord d)) p 1)) := by
  funext q
  by_cases hqp : q = p
  · subst hqp
    simp only [emitHigh, Finset.mem_insert_self, ↓reduceIte, Function.update_self]
    congr 2
    have hf : (insert q d).filter (fun r => q < r) = d := by
      ext r; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨by rintro ⟨rfl | hr, hlt'⟩; exact absurd hlt' (lt_irrefl _); exact hr,
        fun hr => ⟨Or.inr hr, hlt r hr⟩⟩
    rw [hf]
  · simp only [emitHigh, Finset.mem_insert, hqp, false_or, Function.update_of_ne hqp]
    split_ifs with hqd
    · congr 2
      have hf : (insert p d).filter (fun r => q < r) = d.filter (fun r => q < r) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨by rintro ⟨rfl | hr, hlt'⟩; exact absurd (hlt q hqd) (by omega); exact ⟨hr, hlt'⟩,
          fun ⟨hr, hlt'⟩ => ⟨Or.inr hr, hlt'⟩⟩
      rw [hf]
    · rfl

/-- Section 2 high-law domination: `emitHigh` under `bernWeight` is dominated by `patWeight`
on every nonnegative monotone functional. -/
theorem high_coupling (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (f : (ℕ → Option ℕ) → ℝ)
    (hf_nn : ∀ σ, 0 ≤ f σ) (hf_mono : ∀ σ τ, lePat σ τ → f σ ≤ f τ) :
    ∑ d ∈ S.powerset, bernWeight S d * f (emitHigh ρ d) ≤
      ∑ σ ∈ patSet ρ S, patWeight ρ S σ * f σ := by
  induction hcard : S.card generalizing S f with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard]
    have he : emitHigh ρ ∅ = emptyPat := funext fun _ => by simp [emitHigh, emptyPat]
    simp [bernWeight, patSet_empty, patWeight, he]
  | succ m ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let p := S.min' hne
    have hpS : p ∈ S := Finset.min'_mem S hne
    let T := S.erase p
    have hpT : p ∉ T := Finset.notMem_erase p S
    have hST : insert p T = S := Finset.insert_erase hpS
    have hTcard : T.card = m := by rw [Finset.card_erase_of_mem hpS]; omega
    have hpr : Nat.Prime p := hS p hpS
    have hTpr : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (Finset.mem_of_mem_erase hq)
    have hplt : ∀ q ∈ T, p < q := fun q hq =>
      lt_of_le_of_ne (Finset.min'_le S q (Finset.mem_of_mem_erase hq)) (Finset.ne_of_mem_erase hq).symm
    let g : (ℕ → Option ℕ) → ℝ := fun τ => ∑ c ∈ coordSet ρ p, nuCoord ρ p c * f (Function.update τ p c)
    have hg_nn : ∀ τ, 0 ≤ g τ := fun τ =>
      Finset.sum_nonneg fun c _ => mul_nonneg (nuCoord_nonneg ρ hpr.one_le c) (hf_nn _)
    have hg_mono : ∀ σ τ, lePat σ τ → g σ ≤ g τ := fun σ τ hst =>
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hf_mono _ _ fun q r hqr => by
        by_cases hqp : q = p
        · subst hqp; simpa using hqr
        · simp only [Function.update_of_ne hqp] at hqr ⊢; exact hst q r hqr) (nuCoord_nonneg ρ hpr.one_le c)
    have hrhs : ∑ σ ∈ patSet ρ S, patWeight ρ S σ * f σ =
        ∑ τ ∈ patSet ρ T, patWeight ρ T τ * g τ := by
      rw [← hST, sum_patSet_insert ρ hpT]
      refine Finset.sum_congr rfl fun τ _ => ?_
      dsimp [g]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [patWeight, Finset.prod_insert hpT, Function.update_self]
      have hprod : ∏ q ∈ T, nuCoord ρ q (Function.update τ p c q) = patWeight ρ T τ :=
        Finset.prod_congr rfl fun q hq => by simp [Function.update_of_ne (show q ≠ p from fun h => hpT (h ▸ hq))]
      rw [hprod]; ring
    have hlhs : ∑ d ∈ S.powerset, bernWeight S d * f (emitHigh ρ d) ≤
        ∑ d ∈ T.powerset, bernWeight T d * g (emitHigh ρ d) := by
      rw [← hST, Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (fun x hx y hy hxy => by
          have hxp : p ∉ x := fun h => hpT (Finset.mem_powerset.mp hx h)
          have hyp : p ∉ y := fun h => hpT (Finset.mem_powerset.mp hy h)
          simpa [hxp, hyp] using congrArg (fun s => s.erase p) hxy), ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun d hd => ?_
        have hdT := Finset.mem_powerset.mp hd
        have hdp : p ∉ d := fun h => hpT (hdT h)
        have hb0 : bernWeight (insert p T) d = (1 - (p : ℝ)⁻¹) * bernWeight T d := by
          rw [bernWeight, Finset.prod_insert hpT]; simp only [hdp, ↓reduceIte]; rfl
        have hb1 : bernWeight (insert p T) (insert p d) = (p : ℝ)⁻¹ * bernWeight T d := by
          rw [bernWeight, Finset.prod_insert hpT]; simp only [Finset.mem_insert_self, ↓reduceIte]
          congr 1; exact Finset.prod_congr rfl fun q hq => by simp [show q ≠ p from fun h => hpT (h ▸ hq)]
        rw [hb0, hb1]
        have hnn : 0 ≤ bernWeight T d := bernWeight_nonneg (fun q hq => (hTpr q hq).one_le) d
        rw [show (1 - (p : ℝ)⁻¹) * bernWeight T d * f (emitHigh ρ d) +
            (p : ℝ)⁻¹ * bernWeight T d * f (emitHigh ρ (insert p d)) =
            bernWeight T d * ((1 - (p : ℝ)⁻¹) * f (emitHigh ρ d) +
              (p : ℝ)⁻¹ * f (emitHigh ρ (insert p d))) by ring]
        refine mul_le_mul_of_nonneg_left ?_ hnn
        let rstar := emittedDigit ρ (toPPWord (primeWord d)) p 1
        have hr_mem : some rstar ∈ coordSet ρ p := by
          rw [mem_coordSet]
          exact emittedDigit_mem_palette hpr.one_le (isDecPPWord_toPPWord (isDecPrimeWord_primeWord fun q hq => hTpr q (hdT hq)))
            fun pe hpe => by rcases List.mem_map.mp hpe with ⟨q, hq, rfl⟩; exact hplt q (hdT (mem_primeWord.mp hq))
        have hr_nu : nuCoord ρ p (some rstar) = (p : ℝ)⁻¹ := by
          simp [nuCoord, mem_coordSet.mp hr_mem]
        have hrest_sum : ∑ c ∈ (coordSet ρ p).erase (some rstar), nuCoord ρ p c = 1 - (p : ℝ)⁻¹ := by
          have := Finset.add_sum_erase (coordSet ρ p) (nuCoord ρ p) hr_mem
          rw [sum_nuCoord_eq_one ρ hpr.one_le, hr_nu] at this; linarith
        dsimp [g]
        rw [← Finset.add_sum_erase _ _ hr_mem, hr_nu, add_comm,
          emitHigh_insert_lt ρ (fun q hq => hplt q (hdT hq))]
        refine add_le_add_right ?_ _
        rw [← hrest_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
          (hf_mono _ _ fun q r hqr => by
            by_cases hqp : q = p
            · subst hqp; simp [emitHigh, hdp] at hqr
            · simpa [Function.update_of_ne hqp] using hqr)
          (nuCoord_nonneg ρ hpr.one_le c)
      · refine Finset.disjoint_left.mpr fun d hd1 hd2 => ?_
        rcases Finset.mem_image.mp hd2 with ⟨e, _, rfl⟩
        exact hpT (Finset.mem_powerset.mp hd1 (Finset.mem_insert_self _ _))
    rw [hrhs]
    exact hlhs.trans (ih hTpr g hg_nn hg_mono hTcard)

/-- Finite-product predictable supermartingale inequality (proved by induction on `s`). -/
theorem fin_supermartingale_le_one (s : ℕ) (Ω : Fin s → Type) [∀ r, Fintype (Ω r)]
    (pmf : ∀ r, Ω r → ℝ) (hpmf_nn : ∀ r x, 0 ≤ pmf r x)
    (hpmf_sum : ∀ r, ∑ x : Ω r, pmf r x = 1)
    (δ : Fin s → ℝ) (hδ_nn : ∀ r, 0 ≤ δ r)
    (dem : ∀ r : Fin s, (∀ j : Fin r.val, Ω ⟨j.val, by omega⟩) → Bool)
    (bad : ∀ r : Fin s, (∀ j : Fin r.val, Ω ⟨j.val, by omega⟩) → Ω r → Bool)
    (hbad : ∀ (r : Fin s) (hist : ∀ j : Fin r.val, Ω ⟨j.val, by omega⟩),
      dem r hist = true → ∑ x : Ω r, (if bad r hist x then pmf r x else 0) ≤ (1 + δ r)⁻¹) :
    ∑ ω : ∀ r, Ω r,
      (∏ r : Fin s, pmf r (ω r)) *
        (∏ r : Fin s,
          let hist : ∀ j : Fin r.val, Ω ⟨j.val, by omega⟩ := fun j => ω ⟨j.val, by omega⟩
          if dem r hist = true then (if bad r hist (ω r) = true then 1 + δ r else 0) else 1) ≤ 1 := by
  induction s with
  | zero => simp
  | succ m ih =>
    let Ω' : Fin m → Type := fun j => Ω j.castSucc
    let last := Fin.last m
    let e : (∀ r : Fin (m + 1), Ω r) ≃ (∀ j : Fin m, Ω' j) × Ω last :=
      { toFun := fun ω => (fun j => ω j.castSucc, ω last)
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun ω => by
          funext r; refine Fin.lastCases ?_ ?_ r <;> simp [last]
        right_inv := fun ⟨hist, x⟩ => by ext j <;> simp [last] }
    let F : (∀ r : Fin (m + 1), Ω r) → ℝ := fun ω =>
      (∏ r : Fin (m + 1), pmf r (ω r)) *
        (∏ r : Fin (m + 1),
          let hist : ∀ j : Fin r.val, Ω ⟨j.val, by omega⟩ := fun j => ω ⟨j.val, by omega⟩
          if dem r hist = true then (if bad r hist (ω r) = true then 1 + δ r else 0) else 1)
    change ∑ ω, F ω ≤ 1
    rw [Fintype.sum_equiv e F (fun p => F (e.symm p)) (fun ω => by simp [F])]
    dsimp only [F]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (hist : ∀ j : Fin m, Ω' j) (x : Ω last),
        (∏ r : Fin (m + 1), pmf r (e.symm (hist, x) r)) *
          (∏ r : Fin (m + 1),
            let h : ∀ j : Fin r.val, Ω ⟨j.val, by omega⟩ := fun j => e.symm (hist, x) ⟨j.val, by omega⟩
            if dem r h = true then (if bad r h (e.symm (hist, x) r) = true then 1 + δ r else 0) else 1) =
        ((∏ j : Fin m, pmf j.castSucc (hist j)) *
          (∏ j : Fin m,
            let h : ∀ i : Fin j.val, Ω' ⟨i.val, by omega⟩ := fun i => hist ⟨i.val, by omega⟩
            if dem j.castSucc h = true then (if bad j.castSucc h (hist j) = true then 1 + δ j.castSucc else 0) else 1)) *
        (pmf last x * (if dem last hist = true then (if bad last hist x = true then 1 + δ last else 0) else 1)) := by
      intro hist x
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have h1 : ∀ j : Fin m, e.symm (hist, x) j.castSucc = hist j := fun j => by simp [e]
      have h2 : e.symm (hist, x) (Fin.last m) = x := by simp [e, last]
      have h3 : (fun j : Fin last.val => e.symm (hist, x) ⟨j.val, by omega⟩) = hist := by
        funext j; exact h1 j
      simp only [h1, h2]
      have hp1 : ∏ j : Fin m,
          (if dem j.castSucc (fun i : Fin j.castSucc.val => e.symm (hist, x) ⟨i.val, by omega⟩) = true
           then if bad j.castSucc (fun i : Fin j.castSucc.val => e.symm (hist, x) ⟨i.val, by omega⟩) (hist j) = true
                then 1 + δ j.castSucc else 0 else 1) =
          ∏ j : Fin m,
          (if dem j.castSucc (fun i : Fin j.val => hist ⟨i.val, by omega⟩) = true
           then if bad j.castSucc (fun i : Fin j.val => hist ⟨i.val, by omega⟩) (hist j) = true
                then 1 + δ j.castSucc else 0 else 1) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have heq : (fun i : Fin j.castSucc.val => e.symm (hist, x) ⟨i.val, by omega⟩) =
            (fun i : Fin j.val => hist ⟨i.val, by omega⟩) := funext fun i => h1 ⟨i.val, by omega⟩
        rw [heq]
      rw [hp1, h3]; ring
    simp_rw [hsplit, ← Finset.mul_sum]
    have hinner : ∀ hist : ∀ j : Fin m, Ω' j,
        ∑ x : Ω last, pmf last x *
          (if dem last hist = true then (if bad last hist x = true then 1 + δ last else 0) else 1) ≤ 1 := by
      intro hist; cases hd : dem last hist
      · simp [hpmf_sum last]
      · simp only [↓reduceIte, mul_ite, mul_zero]
        rw [show (∑ x : Ω last, if bad last hist x = true then pmf last x * (1 + δ last) else 0) =
            (∑ x : Ω last, if bad last hist x = true then pmf last x else 0) * (1 + δ last) by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring]
        have hpos : 0 < 1 + δ last := by linarith [hδ_nn last]
        have := mul_le_mul_of_nonneg_right (hbad last hist hd) hpos.le
        rwa [inv_mul_cancel₀ hpos.ne'] at this
    calc _ ≤ ∑ hist : ∀ j : Fin m, Ω' j,
            (∏ j : Fin m, pmf j.castSucc (hist j)) *
              (∏ j : Fin m,
                let h : ∀ i : Fin j.val, Ω' ⟨i.val, by omega⟩ := fun i => hist ⟨i.val, by omega⟩
                if dem j.castSucc h = true then (if bad j.castSucc h (hist j) = true then 1 + δ j.castSucc else 0) else 1) := by
          refine Finset.sum_le_sum fun hist _ => mul_le_of_le_one_right
            (mul_nonneg (Finset.prod_nonneg fun j _ => hpmf_nn _ _)
              (Finset.prod_nonneg fun j _ => by split_ifs <;> linarith [hδ_nn j.castSucc]))
            (hinner hist)
      _ ≤ 1 := ih Ω' (fun j => pmf j.castSucc) (fun j => hpmf_nn j.castSucc)
          (fun j => hpmf_sum j.castSucc) (fun j => δ j.castSucc) (fun j => hδ_nn j.castSucc)
          (fun j => dem j.castSucc) (fun j => bad j.castSucc) (fun j => hbad j.castSucc)

/-- Observed pattern of an integer `n` on prime set `S` under rule `ρ`. -/
noncomputable def obsPat (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (S : Finset ℕ) (n : ℕ) : ℕ → Option ℕ :=
  fun p => if p ∈ S ∧ n % p ∈ palette ρ p 1 then some (n % p) else none

lemma obsPat_mem_patSet (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) (S : Finset ℕ) (n : ℕ) :
    obsPat ρ S n ∈ patSet ρ S := by
  refine mem_patSet.mpr ⟨fun p hp => ?_, fun p hp => by simp [obsPat, hp]⟩
  dsimp [obsPat]; split_ifs with h
  · exact mem_coordSet.mpr h.2
  · simp [coordSet]

lemma restrictPat_obsPat (ρ : List (ℕ × ℕ) → ℕ → ℕ → ℤ) {S T : Finset ℕ} (hTS : T ⊆ S) (n : ℕ) :
    restrictPat T (obsPat ρ S n) = obsPat ρ T n := by
  funext p; dsimp [restrictPat, obsPat]
  by_cases hpT : p ∈ T
  · simp [hpT, hTS hpT]
  · simp [hpT]

/-- High part `q_{> w} = {p ∈ q.primeFactors : w < p}`. -/
noncomputable def highPrimes (q : ℕ) (w : ℝ) : Finset ℕ :=
  q.primeFactors.filter (fun p => w < (p : ℝ))

/-- Low part of `q` up to `w`: `∏_{p ∈ q.primeFactors, p ≤ w} p^{v_p(q)}`. -/
noncomputable def lowPart (q : ℕ) (w : ℝ) : ℕ :=
  ∏ p ∈ q.primeFactors.filter (fun (p : ℕ) => (p : ℝ) ≤ w), p ^ q.factorization p

/-- Agreement of `(r₀, σ)` with the reduced system `(Q, a)` outside `U_Y`. -/
def testMatches (Q : Finset ℕ) (a : ℕ → ℤ) (Y : ℕ) (r₀ : ℕ) (σ : ℕ → Option ℕ) : Prop :=
  r₀ ∉ fullCong (Q.filter (fun q => q ≤ Y)) a ∧
  ∃ q ∈ Q, (r₀ : ℤ) ≡ a q [ZMOD (lowPart q (Y : ℝ) : ℤ)] ∧
    ∀ p ∈ q.primeFactors, Y < p → σ p = some ((a q % (p : ℤ)).toNat)

lemma testMatches_mono {Q : Finset ℕ} {a : ℕ → ℤ} {Y r₀ : ℕ} {σ τ : ℕ → Option ℕ}
    (hle : lePat σ τ) (h : testMatches Q a Y r₀ σ) : testMatches Q a Y r₀ τ :=
  ⟨h.1, h.2.imp fun _ ⟨hq, hlow, hhi⟩ => ⟨hq, hlow, fun p hp hpY => hle p _ (hhi p hp hpY)⟩⟩

end Erdos25Kdyj4
