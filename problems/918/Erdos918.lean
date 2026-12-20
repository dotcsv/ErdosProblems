/-
Erdős problem 918(ii). DotCSV project, developed with OpenAI Codex.
Complete proof with Lean 4.37.1 and Mathlib v4.37.1.
Run 'lake env lean --trust=0 -DwarningAsError=true Erdos918.lean'.
The statements and chromaticCardinal definition follow Formal Conjectures,
Copyright 2025 The Formal Conjectures Authors. Apache License 2.0.
https://github.com/google-deepmind/formal-conjectures/tree/eba4bb653e77d345ced35adab1a25d20ca460701
https://www.apache.org/licenses/LICENSE-2.0
Generated from the companion modules by lean/bundle.py.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Regular

-- Chromatic918.lean
/-
The definition of SimpleGraph.chromaticCardinal follows Formal Conjectures,
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean.
Copyright 2025 The Formal Conjectures Authors. Apache License 2.0.
This standalone file imports only Mathlib. The lemmas below are independent.
-/


@[expose] public section

open Cardinal Ordinal
open scoped Cardinal Ordinal

/-- The least cardinal of an available palette in the vertex universe. -/
noncomputable def SimpleGraph.chromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

universe u
namespace Erdos918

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

end Erdos918
end

-- Basics918.lean
/-!
# Regular levels, the row index and eventual domination
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

abbrev Level (n : ℕ) := (ω_ ((n : Ordinal.{u}) + 1)).ToType
abbrev Ht := Level.{u} 0
abbrev Ix := (ω_ (ω + 1) : Ordinal.{u}).ToType
abbrev Seq := (n : ℕ) → Level.{u} n
abbrev Point := Σ n : ℕ, Level.{u} n

def EventLT (f g : Seq.{u}) : Prop := ∃ N : ℕ, ∀ n ≥ N, f n < g n

def SmallDom : Prop := ∃ f : Ix.{u} → Seq.{u}, ∀ g, ∃ a, EventLT g (f a)

def Goal : Prop :=
  ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
    ∀ W : Set V, #W ≤ ℵ_ ω → (G.induce W).chromaticCardinal ≤ ℵ₀

theorem level_card (n : ℕ) : #(Level.{u} n) = ℵ_ ((n : Ordinal) + 1) := by simp [Level]
theorem ix_card : #Ix.{u} = ℵ_ (ω + 1) := by simp [Ix]
theorem ht_card : #Ht.{u} = ℵ₁ := by simp [Ht]

instance level_regular (n : ℕ) : IsRegularCardinalOrder (Level.{u} n) := by
  unfold Level
  rw [← ord_aleph]
  exact (isRegular_aleph_add_one _).isRegularCardinalOrder_toType

instance ix_regular : IsRegularCardinalOrder Ix.{u} := by
  unfold Ix
  rw [← ord_aleph]
  exact (isRegular_aleph_add_one _).isRegularCardinalOrder_toType

theorem level_cof (n : ℕ) : Order.cof (Level.{u} n) = ℵ_ ((n : Ordinal) + 1) :=
  Order.cof_eq_cardinalMk.trans (level_card n)
theorem ix_cof : Order.cof Ix.{u} = ℵ_ (ω + 1) := Order.cof_eq_cardinalMk.trans ix_card
theorem ht_cof : Order.cof Ht.{u} = ℵ₁ := Order.cof_eq_cardinalMk.trans ht_card

instance level_nonempty (n : ℕ) : Nonempty (Level.{u} n) :=
  mk_ne_zero_iff.mp ((level_card n).trans_ne (aleph_pos _).ne')
instance ix_nonempty : Nonempty Ix.{u} :=
  mk_ne_zero_iff.mp (ix_card.trans_ne (aleph_pos _).ne')

instance level_noMax (n : ℕ) : NoMaxOrder (Level.{u} n) := by
  rw [← noTopOrder_iff_noMaxOrder, ← Order.one_lt_cof_iff, level_cof]
  exact one_lt_aleph0.trans_le (aleph0_le_aleph _)

instance ix_noMax : NoMaxOrder Ix.{u} := by
  rw [← noTopOrder_iff_noMaxOrder, ← Order.one_lt_cof_iff, ix_cof]
  exact one_lt_aleph0.trans_le (aleph0_le_aleph _)

theorem level_init {n : ℕ} (a : Level.{u} n) : #(Iio a) ≤ ℵ_ (n : Ordinal) := by
  rw [← Order.lt_succ_iff, succ_aleph, ← level_card]
  exact mk_Iio_lt a (by simp [Level])

theorem ix_init (a : Ix.{u}) : #(Iio a) ≤ ℵ_ ω := by
  rw [← Order.lt_succ_iff, succ_aleph, ← ix_card]
  exact mk_Iio_lt a (by simp [Ix])

theorem ht_init (a : Ht.{u}) : (Iio a).Countable :=
  le_aleph0_iff_set_countable.mp (by simpa using level_init a)

theorem tag_exists : Nonempty (Ht.{u} ↪ (ℕ → Bool)) := by
  apply Cardinal.lift_mk_le'.mp
  simp only [ht_card, mk_arrow, Cardinal.lift_id, mk_nat, mk_bool, two_power_aleph0]
  simpa using (aleph_one_le_continuum.{u})

def tag : Ht.{u} ↪ (ℕ → Bool) := Classical.choice tag_exists

end Erdos918
end
end

-- Data918.lean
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
end
end

-- Graph918.lean
/-!
# A graph built out of finite initial segments of the levels

The top level of a test is an index of a bit on which the labels differ.
The rows must also agree in the entries indexed by all earlier positions.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

namespace Levels

theorem level_large (n : ℕ) : ℵ₀ < #(Level.{u} n) := by
  rw [level_card, aleph0_lt_aleph]
  exact (show 0 ≤ (n : Ordinal.{u}) by simp).trans_lt (lt_add_one _)

theorem level_next (n : ℕ) : #(Level.{u} n) < #(Level.{u} (n+1)) := by
  rw [level_card, level_card, aleph_lt_aleph, Nat.cast_add, Nat.cast_one]
  exact lt_add_one _

theorem bound {n : ℕ} {s : Set (Level.{u} n)} (hs : #s < #(Level n)) :
    ∃ b, ∀ x ∈ s, x < b := by
  apply not_isCofinal_iff.mp
  intro h
  exact hs.not_ge (Order.cof_eq_cardinalMk.symm.le.trans (Order.cof_le h))

theorem height_exists (a : Row.{u}) (n : ℕ) :
    ∃ x, IsLUB (range (a n)) x := by
  obtain ⟨b,hb⟩ := bound ((le_aleph0_iff_set_countable.mpr (countable_range (a n))).trans_lt
    (level_large n))
  obtain ⟨x,hx,hm⟩ := wellFounded_lt.has_min (upperBounds (range (a n)))
    ⟨b, fun y hy => (hb y hy).le⟩
  exact ⟨x, hx, fun y hy => le_of_not_gt (hm y hy)⟩

def height (a : Row.{u}) (n : ℕ) : Level.{u} n := (height_exists a n).choose

theorem entry_le (a : Row.{u}) (n i : ℕ) : a n i ≤ height a n :=
  (height_exists a n).choose_spec.1 (mem_range_self i)

theorem above {a : Row.{u}} {n : ℕ} {x : Level.{u} n} (h : x < height a n) :
    ∃ i, x < a n i := by
  obtain ⟨_, ⟨i,rfl⟩, hi, -⟩ := (height_exists a n).choose_spec.exists_between h
  exact ⟨i, hi⟩

theorem index_exists {n : ℕ} (y : Level.{u} (n+1)) : Nonempty (Iio y ↪ Level.{u} n) := by
  apply (Cardinal.le_def ..).mp
  simpa only [level_card, Nat.cast_add, Nat.cast_one] using level_init y

def code {n : ℕ} (y x : Level.{u} (n+1)) : Level.{u} n :=
  if h : x < y then Classical.choice (index_exists y) ⟨x, h⟩ else Classical.arbitrary _

theorem code_inj {n : ℕ} {x x' y : Level.{u} (n+1)} (hx : x < y) (hx' : x' < y)
    (h : code y x = code y x') : x = x' := by
  simp only [code, hx, hx', ↓reduceDIte] at h
  exact congrArg Subtype.val ((Classical.choice (index_exists y)).injective h)

def word (a : Row.{u}) (r : ℕ) : Point.{u} :=
  ⟨r.unpair.1, a r.unpair.1 r.unpair.2⟩

theorem word_mem (a : Row.{u}) (r : ℕ) : word a r ∈ entries a := ⟨r.unpair.2, rfl⟩

theorem word_eq {a b : Row.{u}} {n i : ℕ} (h : word a (Nat.pair n i) = word b (Nat.pair n i)) :
    a n i = b n i := by
  unfold word at h
  rw [Nat.unpair_pair] at h
  exact Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq

/-- A directed test, independent of the binary labels. -/
structure Test (l : ℕ) (a b : Row.{u}) : Prop where
  higher : ∀ n ≤ l, height a n < height b n
  cross : ∀ n < l, ∃ i j, a (n+1) i < b (n+1) j ∧
    height b n ≤ code (b (n+1) j) (a (n+1) i)

abbrev Vertex (A : Set Row.{u}) := A × Ht.{u}

variable {A : Set Row.{u}}

def Step (v w : Vertex A) : Prop :=
  ∃ l : ℕ, tag v.2 l ≠ tag w.2 l ∧ (∀ r < l, word v.1.val r = word w.1.val r) ∧
    Test l v.1.val w.1.val

theorem tag_ne {v w : Vertex A} (h : Step v w) : v.2 ≠ w.2 := by
  obtain ⟨l, hne, -⟩ := h
  exact fun e => hne (congrArg (fun p => tag p l) e)

def graph (A : Set Row.{u}) : SimpleGraph (Vertex A) where
  Adj v w := Step v w ∨ Step w v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (h.elim tag_ne tag_ne) rfl⟩

theorem graph_le (A : Set Row.{u}) : (graph A).chromaticCardinal ≤ ℵ₁ := by
  apply le_aleph1_iff.mpr
  have e : Nonempty (Ht.{u} ≃ (ω₁ : Ordinal.{u}).ToType) := by
    apply Cardinal.eq.mp
    rw [ht_card]
    simp
  obtain ⟨f⟩ := e
  refine ⟨.mk (fun v => f v.2) ?_⟩
  intro v w h
  exact fun he => h.elim (fun s => tag_ne s (f.injective he))
    (fun s => tag_ne s (f.injective he).symm)

end Levels

end Erdos918
end
end

-- Fibre918.lean
/-!
# Cofinal families contain pairs passing the finite tests

We remember only one point at each earlier level, together with its height.
This makes the number of conditions small regardless of the continuum.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

namespace Levels

def Cof (A : Set Row.{u}) (n : ℕ) : Prop :=
  ∀ d : Seq.{u}, ∃ a ∈ A, ∀ j ≤ n, d j < height a j

abbrev Pattern (n : ℕ) := (j : Fin (n+1)) → Level.{u} j × Level.{u} j

variable {n : ℕ} {A : Set Row.{u}}

theorem pattern_small (n : ℕ) : #(Pattern.{u} n) ≤ #(Level.{u} n) := by
  have h (j : Fin (n+1)) : Nonempty (Level.{u} j ↪ Level.{u} n) := by
    apply (Cardinal.le_def ..).mp
    rw [level_card, level_card, aleph_le_aleph]
    rw [← Nat.cast_succ, ← Nat.cast_succ]
    exact Nat.cast_le.mpr (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))
  let e j := Classical.choice (h j)
  let f (p : Pattern n) (j : Fin (n+1)) := (e j (p j).1, e j (p j).2)
  have hf : Injective f := by
    intro p q he
    funext j
    have hh := Prod.mk.inj (congrFun he j)
    exact Prod.ext ((e j).injective hh.1) ((e j).injective hh.2)
  refine (mk_le_of_injective hf).trans ?_
  rw [mk_arrow, mk_prod, Cardinal.lift_id, Cardinal.lift_uzero, lift_mk_fin,
      mul_eq_self (level_large n).le, power_natCast]
  exact power_nat_le (level_large n).le

def Fits (p : Pattern.{u} n) (a : Row.{u}) : Prop :=
  ∀ j : Fin (n+1), height a j = (p j).1 ∧ ∃ i, a j i = (p j).2

def fibre (A : Set Row.{u}) (p : Pattern.{u} n) : Set Row.{u} := {a | a ∈ A ∧ Fits p a}

def High (A : Set Row.{u}) (k : ℕ) : Prop :=
  ∀ x : Level k, ∃ a ∈ A, x < height a k

/-- Discard all bounded last fibres at once. -/
theorem thin (h : Cof A (n+1)) :
    ∃ B ⊆ A, Cof B n ∧ ∀ a ∈ B, ∀ p : Pattern n, Fits p a → High (fibre A p) (n+1) := by
  classical
  have hb (p : Pattern n) : ∃ b : Level (n+1), ¬High (fibre A p) (n+1) →
      ∀ a ∈ fibre A p, height a (n+1) ≤ b := by
    by_cases hp : High (fibre A p) (n+1)
    · exact ⟨Classical.arbitrary _, fun h' => (h' hp).elim⟩
    unfold High at hp
    push Not at hp
    obtain ⟨x,hx⟩ := hp
    exact ⟨x,fun _ => hx⟩
  choose b hb' using hb
  obtain ⟨z,hz⟩ := bound (mk_range_le.trans_lt ((pattern_small n).trans_lt (level_next n)))
    (s := range b)
  let B := {a | a ∈ A ∧ z < height a (n+1)}
  refine ⟨B, fun a ha => ha.1, ?_, ?_⟩
  · intro d
    obtain ⟨a,ha,hd⟩ := h (Function.update d (n+1) z)
    refine ⟨a, ⟨ha, ?_⟩, fun j hj => ?_⟩
    · simpa using hd (n+1) le_rfl
    · have hj' := Nat.lt_succ_of_le hj
      simpa only [Function.update_of_ne hj'.ne] using hd j hj'.le
  · intro a ha p hp
    by_contra hn
    exact (hb' p hn a ⟨ha.1,hp⟩).not_gt ((hz _ (mem_range_self p)).trans ha.2)

theorem retain {a b : Row.{u}} (h : Test n a b) :
    ∃ p q : Pattern n, Fits p a ∧ Fits q b ∧
      ∀ a' b', Fits p a' → Fits q b' → Test n a' b' ∧ height b' n = height b n := by
  have hw (k : ℕ) : ∃ i j : ℕ, k < n → a (k+1) i < b (k+1) j ∧
      height b k ≤ code (b (k+1) j) (a (k+1) i) := by
    by_cases hk : k < n
    · obtain ⟨i,j,hh⟩ := h.cross k hk
      exact ⟨i,j,fun _ => hh⟩
    · exact ⟨0,0,fun h' => (hk h').elim⟩
  choose i j hij using hw
  let p : Pattern n := fun k => (height a k, a k (i (k.val - 1)))
  let q : Pattern n := fun k => (height b k, b k (j (k.val - 1)))
  refine ⟨p, q, fun k => ⟨rfl, _, rfl⟩, fun k => ⟨rfl, _, rfl⟩, ?_⟩
  intro a' b' ha hb
  have ha' (k) (hk : k ≤ n) : height a' k = height a k := (ha ⟨k,Nat.lt_succ_of_le hk⟩).1
  have hb' (k) (hk : k ≤ n) : height b' k = height b k := (hb ⟨k,Nat.lt_succ_of_le hk⟩).1
  refine ⟨⟨?_, ?_⟩, hb' n le_rfl⟩
  · intro k hk
    rw [ha' k hk, hb' k hk]
    exact h.higher k hk
  · intro k hk
    obtain ⟨r, hr⟩ := (ha ⟨k+1,Nat.succ_lt_succ hk⟩).2
    obtain ⟨s, hs⟩ := (hb ⟨k+1,Nat.succ_lt_succ hk⟩).2
    change a' (k+1) r = a (k+1) (i k) at hr
    change b' (k+1) s = b (k+1) (j k) at hs
    refine ⟨r,s,?_⟩
    rw [hr, hs, hb' k hk.le]
    exact hij k hk

end Levels

end Erdos918
end
end

-- Cross918.lean
/-!
# Extending the tests by one more level

The two lower patterns have unbounded last fibres. In the first we need only
as many last entries as the size of the preceding level. One injection at a
higher entry of the second fibre cannot send all of them below a fixed cut.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

namespace Levels

theorem cross_last {n : ℕ} {A B : Set Row.{u}} (ha : High A (n+1)) (hb : High B (n+1))
    (cut : Level n) :
    ∃ a ∈ A, ∃ b ∈ B, height a (n+1) < height b (n+1) ∧
      ∃ i j, a (n+1) i < b (n+1) j ∧ cut ≤ code (b (n+1) j) (a (n+1) i) := by
  let U := {x : Level (n+1) | ∃ a ∈ A, ∃ i, a (n+1) i = x}
  have hu : IsCofinal U := by
    intro x
    obtain ⟨a, hA, hh⟩ := ha x
    obtain ⟨i, hi⟩ := above hh
    exact ⟨_, ⟨a,hA,i,rfl⟩,hi.le⟩
  have hl : #(Level n) ≤ #U :=
    (level_next n).le.trans (Order.cof_eq_cardinalMk.symm.le.trans (Order.cof_le hu))
  obtain ⟨D,hd,hsize⟩ := le_mk_iff_exists_subset.mp hl
  have pick (x : D) : ∃ a ∈ A, ∃ i, a (n+1) i = x.val := hd x.property
  choose a ha' i hi using pick
  let f (x : D) := height (a x) (n+1)
  have hs : #(range f) < #(Level (n+1)) :=
    mk_range_le.trans_lt (hsize.trans_lt (level_next n))
  obtain ⟨z,hz⟩ := bound hs
  obtain ⟨b, hB, hh⟩ := hb z
  obtain ⟨j,hj⟩ := above hh
  have hx (x : D) : x.val < b (n+1) j := by
    rw [← hi x]
    exact (entry_le _ _ _).trans_lt ((hz (f x) (mem_range_self x)).trans hj)
  have good : ∃ x : D, cut ≤ code (b (n+1) j) x.val := by
    by_contra! hbad
    let e (x : D) : Iio cut := ⟨_, hbad x⟩
    have he : Injective e := fun x y eq =>
      Subtype.ext (code_inj (hx x) (hx y) (congrArg Subtype.val eq))
    have hcut := mk_Iio_lt cut (by simp [Level])
    exact hcut.not_ge (hsize.symm.le.trans (mk_le_of_injective he))
  obtain ⟨x,hc⟩ := good
  refine ⟨a x, ha' x, b, hB, (hz _ (mem_range_self x)).trans hh, i x, j, ?_⟩
  rw [hi x]
  exact ⟨hx x,hc⟩

theorem find_pair {n : ℕ} {A : Set Row.{u}} (h : Cof A n) :
    ∃ a ∈ A, ∃ b ∈ A, Test n a b := by
  induction n generalizing A with
  | zero =>
    obtain ⟨a,ha,-⟩ := h (fun _ => Classical.arbitrary _)
    obtain ⟨b,hb,hh⟩ := h (height a)
    exact ⟨a,ha,b,hb,hh,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨B, -, hB, hh⟩ := thin h
    obtain ⟨a,ha,b,hb,ht⟩ := ih hB
    obtain ⟨p,q,hp,hq,hkeep⟩ := retain ht
    obtain ⟨a',⟨ha',hp'⟩,b',⟨hb',hq'⟩,hlt,hc⟩ :=
      cross_last (hh a ha p hp) (hh b hb q hq) (height b n)
    obtain ⟨ht', he⟩ := hkeep a' b' hp' hq'
    refine ⟨a',ha',b',hb',⟨?_,?_⟩⟩
    · intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl|hlt'
      · exact hlt
      · exact ht'.higher k (Nat.le_of_lt_succ hlt')
    · intro k hk
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|hlt'
      · rw [he]
        exact hc
      · exact ht'.cross k hlt'

end Levels

end Erdos918
end
end

-- Scale918.lean
/-!
# Diagonal bounds and increasing families in the product

At coordinate n we need only bound the first ℵₙ members of the family.
Regularity of ℵₙ₊₁ makes the bound strict. The recursion below allows
additional requirements, including the ones used in the large cofinality case.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

theorem exists_level_bound {n : ℕ} {s : Set (Level.{u} n)}
    (hs : #s < ℵ_ ((n : Ordinal) + 1)) : ∃ b, ∀ x ∈ s, x < b := by
  apply not_isCofinal_iff.mp
  rw [← level_cof] at hs
  exact fun h => hs.not_ge (Order.cof_le h)

/-- Every point lies in all sufficiently late sets of the cover.
The set at stage n has size at most ℵₙ. -/
theorem small_cover {A : Type u} (hA : #A ≤ ℵ_ ω) :
    ∃ S : ℕ → Set A, (∀ n, #(S n) ≤ ℵ_ (n : Ordinal)) ∧
      ∀ x, ∃ N : ℕ, ∀ n ≥ N, x ∈ S n := by
  have ha : #A ≤ #((ω_ ω : Ordinal.{u}).ToType) := by simpa using hA
  obtain ⟨e⟩ := (Cardinal.le_def ..).mp ha
  let S (n : ℕ) : Set A := {x | (e x).toOrd.val < ω_ (n : Ordinal)}
  refine ⟨S, ?_, ?_⟩
  · intro n
    let j : S n → (ω_ (n : Ordinal.{u})).ToType :=
      fun x => ToType.mk ⟨(e x.val).toOrd.val, x.property⟩
    have hj : Injective j := by
      intro x y h
      apply Subtype.ext
      apply e.injective
      apply ToType.mk.symm.injective
      have hxy := (ToType.mk (o := ω_ (n : Ordinal.{u}))).injective h
      have hval := congrArg Subtype.val hxy
      exact Subtype.ext hval
    simpa using mk_le_of_injective hj
  · intro x
    have hx : (e x).toOrd.val < ω_ ω := (e x).toOrd.property
    obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup'
      (hx.trans_eq (apply_omega0_of_isNormal isNormal_omega).symm)
    exact ⟨N, fun n hn => hN.trans_le (omega_le_omega.mpr (Nat.cast_le.mpr hn))⟩

theorem diagonal_bound {A : Type u} (hA : #A ≤ ℵ_ ω) (g : A → Seq.{u}) :
    ∃ b : Seq.{u}, ∀ x, EventLT (g x) b := by
  obtain ⟨S, hS, hcover⟩ := small_cover hA
  have hs (n : ℕ) : #((fun x => g x n) '' S n) < ℵ_ ((n : Ordinal) + 1) :=
    (mk_image_le.trans (hS n)).trans_lt (aleph_lt_aleph.mpr (lt_add_one _))
  choose b hb using fun n => exists_level_bound (hs n)
  refine ⟨b, fun x => ?_⟩
  obtain ⟨N, hN⟩ := hcover x
  exact ⟨N, fun n hn => hb n _ ⟨x, hN n hn, rfl⟩⟩

/-- Build an increasing family, satisfying a requirement at each stage
that can be met above any given pointwise lower bound. -/
theorem increasing_family
    (P : (a : Ix.{u}) → (Iio a → Seq.{u}) → Seq.{u} → Prop)
    (step : ∀ a g (b : Seq.{u}), ∃ z, b ≤ z ∧ P a g z) :
    ∃ f : Ix.{u} → Seq.{u}, (∀ a b, a < b → EventLT (f a) (f b)) ∧
      ∀ a, P a (fun x => f x.val) (f a) := by
  have aux (a : Ix.{u}) (g : Iio a → Seq.{u}) :
      ∃ z, (∀ x, EventLT (g x) z) ∧ P a g z := by
    obtain ⟨b, hb⟩ := diagonal_bound (ix_init a) g
    obtain ⟨z, hz, hp⟩ := step a g b
    refine ⟨z, fun x => ?_, hp⟩
    obtain ⟨N, hN⟩ := hb x
    exact ⟨N, fun n hn => (hN n hn).trans_le (hz n)⟩
  choose F hF using aux
  let G (a : Ix.{u}) (g : (x : Ix.{u}) → x < a → Seq.{u}) : Seq.{u} :=
    F a (fun x => g x.val x.property)
  let f := wellFounded_lt.fix (C := fun _ => Seq.{u}) G
  have hf (a : Ix.{u}) : f a = F a (fun x => f x.val) :=
    wellFounded_lt.fix_eq G a
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    rw [hf b]
    exact (hF b (fun x => f x.val)).1 ⟨a, hab⟩
  · intro a
    rw [hf a]
    exact (hF a (fun x => f x.val)).2

theorem has_scale (hd : SmallDom.{u}) :
    ∃ f : Ix.{u} → Seq.{u}, (∀ a b, a < b → EventLT (f a) (f b)) ∧
      ∀ g, ∃ a, EventLT g (f a) := by
  obtain ⟨d, hd⟩ := hd
  obtain ⟨f, hf, hfd⟩ := increasing_family (fun a _ z => d a ≤ z)
    (fun a _ b => ⟨b ⊔ d a, le_sup_left, le_sup_right⟩)
  refine ⟨f, hf, fun g => ?_⟩
  obtain ⟨a, N, hN⟩ := hd g
  exact ⟨a, N, fun n hn => (hN n hn).trans_le (hfd a n)⟩

end Erdos918
end
end

-- Local918.lean
/-!
# Local colourings for the graph of finite tests

At a fixed level the points lie below one ordinal. Order them by the injection
into the preceding level. A point whose earlier neighbours have large codes is
recorded by its position, so equal colours on an edge recover the point itself.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

namespace Levels

private theorem budget {n : ℕ} (b : Level.{u} (n+1)) :
    ∃ h : Level (n+1) → Level n, ∀ x y, x < y → y < b →
      code y x < h x ∨ code y x < h y := by
  let prev (x : Level (n+1)) := {y | y < b ∧ code b y < code b x}
  let d (x y : Level (n+1)) := if x < y then code y x else code x y
  have small (x : Level (n+1)) : #(d x '' prev x) < #(Level n) := by
    let e : prev x → Iio (code b x) := fun y => ⟨code b y.val, y.property.2⟩
    have he : Injective e := fun y z h =>
      Subtype.ext (code_inj y.property.1 z.property.1 (congrArg Subtype.val h))
    exact (mk_image_le.trans (mk_le_of_injective he)).trans_lt
      (mk_Iio_lt (code b x) (by simp [Level]))
  choose h hh using fun x => bound (small x)
  refine ⟨h, fun x y hxy hy => ?_⟩
  rcases lt_or_gt_of_ne (show code b x ≠ code b y from
    fun he => hxy.ne (code_inj (hxy.trans hy) hy he)) with hlt|hgt
  · right
    have ha := hh y (d y x) (mem_image_of_mem _ (show x ∈ prev y from ⟨hxy.trans hy,hlt⟩))
    simpa only [d, ite_eq_right hxy.not_gt] using ha
  · left
    have ha := hh x (d x y) (mem_image_of_mem _ (show y ∈ prev x from ⟨hy,hgt⟩))
    simpa only [d, ite_eq_left hxy] using ha

private def enc {α : Type*} [Countable α] : α → ℕ := (Countable.exists_injective_nat α).choose

private theorem enc_inj {α : Type*} [Countable α] : Injective (enc (α := α)) :=
  (Countable.exists_injective_nat α).choose_spec

private def bits (k : ℕ) (p : Ht.{u}) := enc (fun i : Fin k => tag p i)

private theorem bit_bound {p q : Ht.{u}} {k l : ℕ} (h : tag p l ≠ tag q l)
    (he : bits k p = bits k q) : k ≤ l := by
  by_contra! hl
  exact h (congrFun (enc_inj he) ⟨l,hl⟩)

variable (A : Set Row.{u})

theorem bounded (n : ℕ) (b : Level.{u} n) :
    ∃ c : Vertex A → ℕ, ∀ v w, height v.1.val n < b → height w.1.val n < b →
      Step v w → c v ≠ c w := by
  classical
  induction n with
  | zero =>
    have : Countable (Iio b) := (ht_init b).to_subtype
    let c (v : Vertex A) := if h : height v.1.val 0 < b then
      enc (⟨height v.1.val 0,h⟩ : Iio b) else 0
    refine ⟨c, fun v w hv hw s he => ?_⟩
    obtain ⟨l, -, -, t⟩ := s
    simp only [c, hv, hw, ↓reduceDIte] at he
    exact (t.higher 0 (Nat.zero_le _)).ne (congrArg Subtype.val (enc_inj he))
  | succ n ih =>
    obtain ⟨h,hh⟩ := budget b
    choose c hc using ih
    let bad (v : Vertex A) := ∃ i, height v.1.val n < h (v.1.val (n+1) i)
    let extra (v : Vertex A) : Option (ℕ × ℕ × ℕ) :=
      if hv : bad v then
        some (hv.choose, bits (Nat.pair (n+1) hv.choose + 1) v.2,
          c (h (v.1.val (n+1) hv.choose)) v)
      else none
    refine ⟨fun v => enc (bits (n+1) v.2, extra v), fun v w hv hw s he => ?_⟩
    have pair := Prod.mk.inj (enc_inj he)
    obtain ⟨l, hbit, hword, t⟩ := s
    have hl := bit_bound hbit pair.1
    have eq := pair.2
    by_cases hv' : bad v
    · by_cases hw' : bad w
      · simp only [extra, hv', hw', ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at eq
        obtain ⟨hi, hp, hc'⟩ := eq
        rw [← hi] at hp hc'
        have hr := bit_bound hbit hp
        have hx := word_eq (hword _ (show Nat.pair (n+1) hv'.choose < l from hr))
        have hd := hw'.choose_spec
        rw [← hi, ← hx] at hd
        rw [← hx] at hc'
        exact hc _ v w hv'.choose_spec hd ⟨l, hbit, hword, t⟩ hc'
      · simp [extra, hv', hw'] at eq
    · by_cases hw' : bad w
      · simp [extra, hv', hw'] at eq
      · obtain ⟨i,j,hij,he'⟩ := t.cross n hl
        have hwb := (entry_le w.1.val (n+1) j).trans_lt hw
        rcases hh _ _ hij hwb with hi|hj
        · exact hv' ⟨i, ((t.higher n (Nat.le_of_succ_le hl)).trans_le he').trans hi⟩
        · exact hw' ⟨j, he'.trans_lt hj⟩

/-- The singular size causes no loss of colours. We use the index of the
first small piece containing the vertex as part of its colour. -/
theorem local_le (W : Set (Vertex A)) (hW : #W ≤ ℵ_ ω) :
    ((graph A).induce W).chromaticCardinal ≤ ℵ₀ := by
  obtain ⟨S,hS,hall⟩ := small_cover hW
  have next (n : ℕ) : #(S n) < #(Level n) := by
    rw [level_card]
    exact (hS n).trans_lt (aleph_lt_aleph.mpr (lt_add_one _))
  have heights (n : ℕ) : ∃ b : Level n, ∀ v ∈ S n, height v.val.1.val n < b := by
    let e (v : W) := height v.val.1.val n
    obtain ⟨b,hb⟩ := bound ((mk_image_le (f := e)).trans_lt (next n))
    exact ⟨b, fun v hv => hb _ (mem_image_of_mem e hv)⟩
  choose b hb using heights
  choose c hc using fun n => bounded A n (b n)
  choose r hr using hall
  have mem (v : W) := hb _ v (hr v _ le_rfl)
  apply le_aleph0_iff.mpr
  refine ⟨.mk (fun v => Nat.pair (r v) (c (r v) v.val)) ?_⟩
  intro v w e he
  obtain ⟨hrw, hcw⟩ := Nat.pair_eq_pair.mp he
  have hw := mem w
  rw [← hrw] at hcw hw
  rcases SimpleGraph.induce_adj.mp e with ev|ew
  · exact hc _ _ _ (mem v) hw ev hcw
  · exact hc _ _ _ hw (mem v) ew hcw.symm

end Levels

end Erdos918
end
end

-- Tags918.lean
/-!
# Cardinal estimates and binary labels shared by the two graphs
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

theorem point_card_le : #Point.{u} ≤ ℵ_ ω := by
  rw [Point, mk_sigma]
  refine (sum_le_lift_mk_mul_iSup.{0,u} _).trans ?_
  rw [mk_nat, Cardinal.lift_aleph0]
  refine (mul_le_mul' (aleph0_le_aleph ω) ?_).trans_eq (mul_eq_self (aleph0_le_aleph ω))
  apply ciSup_le'
  intro n
  rw [level_card, aleph_le_aleph]
  simp

/-- Every countable coloring of a row has two labels of one color
whose bits, in the indicated order, are zero and one at some position. -/
theorem tag_pair (c : Ht.{u} → ℕ) :
    ∃ (p q : Ht.{u}) (l : ℕ), c p = c q ∧ tag p l = false ∧ tag q l = true := by
  have hc : ¬ Injective c := by
    intro h
    have hm := mk_le_aleph0_iff.mpr h.countable
    rw [ht_card] at hm
    exact aleph0_lt_aleph_one.not_ge hm
  obtain ⟨p, q, he, hne⟩ := not_injective_iff.mp hc
  have hbit : ¬ ∀ i, tag p i = tag q i :=
    fun h => hne (tag.injective (funext h))
  obtain ⟨l, hl⟩ := not_forall.mp hbit
  cases hp : tag p l <;> cases hq : tag q l
  · exact (hl (hp.trans hq.symm)).elim
  · exact ⟨p, q, l, he, hp, hq⟩
  · exact ⟨q, p, l, he.symm, hq, hp⟩
  · exact (hl (hp.trans hq.symm)).elim

end Erdos918
end
end

-- Global918.lean
/-!
# A countable colouring forces a monochromatic edge

For each row we only need a repeated colour, a distinguishing bit and an
initial segment of the row. Bounded finite patterns can all be defeated
at once by a single row from the closure lemma.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

namespace Levels

abbrev Key := ℕ × (Σ l : ℕ, Fin l → Point.{u})

def supported (s : Finset Point.{u}) : Set Key.{u} :=
  {k | ∀ i, k.2.2 i ∈ s}

theorem key_countable (s : Finset Point.{u}) : (supported s).Countable := by
  let pack : (ℕ × (Σ l : ℕ, Fin l → ↥s)) → Key.{u} :=
    fun k => (k.1, ⟨k.2.1, fun i => (k.2.2 i).val⟩)
  refine (countable_range pack).mono ?_
  rintro ⟨j,l,t⟩ h
  exact ⟨(j,⟨l,fun i => ⟨t i, h i⟩⟩),rfl⟩

def Runs (A : Set Row.{u}) (c : Row.{u} → Ht.{u} → ℕ) (k : Key.{u}) : Set Row.{u} :=
  {a | a ∈ A ∧ (∀ i : Fin k.2.1, word a i = k.2.2 i) ∧
    (∃ p, c a p = k.1 ∧ tag p k.2.1 = false) ∧
    (∃ q, c a q = k.1 ∧ tag q k.2.1 = true)}

variable {A : Set Row.{u}}

/-- The closure property gives one record cofinal in the entire finite box
whose dimension is specified by that very record. -/
theorem cofinal_key (hA : ∀ F, ∃ a ∈ A, Hits a F) (c : Row.{u} → Ht.{u} → ℕ) :
    ∃ k : Key.{u}, Cof (Runs A c k) k.2.1 := by
  classical
  by_contra! hn
  have hb (k : Key.{u}) : ∃ d : Seq.{u}, ¬ ∃ a ∈ Runs A c k,
      ∀ j ≤ k.2.1, d j < height a j := not_forall.mp (hn k)
  choose d hd using hb
  have hu (s : Finset Point.{u}) (n : ℕ) :
      ∃ v : Level n, ∀ k ∈ supported s, d k n < v := by
    let f (k : Key.{u}) := d k n
    obtain ⟨v,hv⟩ := bound ((le_aleph0_iff_set_countable.mpr
      ((key_countable s).image f)).trans_lt (level_large n))
    exact ⟨v,fun k hk => hv _ (mem_image_of_mem f hk)⟩
  choose F hF using hu
  obtain ⟨a,ha,hit⟩ := hA F
  obtain ⟨p,q,l,hc,hp,hq⟩ := tag_pair (c a)
  let t (i : Fin l) := word a i
  let k : Key := (c a p, ⟨l,t⟩)
  have hk : a ∈ Runs A c k := ⟨ha, fun _ => rfl, ⟨p, rfl, hp⟩, ⟨q,hc.symm,hq⟩⟩
  let s := Finset.univ.image t
  have hs : (s : Set Point) ⊆ entries a := by
    intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hx
    exact word_mem a i
  have hsk : k ∈ supported s := fun i => Finset.mem_image_of_mem t (Finset.mem_univ i)
  apply hd k
  refine ⟨a, hk, ?_⟩
  intro n _
  obtain ⟨i, hi⟩ := hit s hs n
  exact ((hF s n k hsk).trans hi).trans_le (entry_le a n i)

theorem no_coloring (hA : ∀ F, ∃ a ∈ A, Hits a F) :
    ¬ Nonempty ((graph A).Coloring ℕ) := by
  classical
  rintro ⟨g⟩
  let c (a : Row.{u}) (p : Ht.{u}) : ℕ := if h : a ∈ A then g (⟨a,h⟩,p) else 0
  obtain ⟨k,hk⟩ := cofinal_key hA c
  obtain ⟨a, ⟨ha,ha',⟨p,hp,hp'⟩,-⟩, b, ⟨hb,hb',-,⟨q,hq,hq'⟩⟩, test⟩ := find_pair hk
  have step : Step (A := A) (⟨a,ha⟩,p) (⟨b,hb⟩,q) := by
    refine ⟨k.2.1, ?_, fun r hr => (ha' ⟨r,hr⟩).trans (hb' ⟨r,hr⟩).symm, test⟩
    change tag p _ ≠ tag q _
    rw [hp', hq']
    decide
  have eq := hp.trans hq.symm
  simp only [c, ha, hb, ↓reduceDIte] at eq
  exact g.valid (show (graph A).Adj (⟨a,ha⟩,p) (⟨b,hb⟩,q) from Or.inl step) eq

theorem of_rich (h : Rich.{u}) : Goal.{u} := by
  obtain ⟨A,hA,hF⟩ := h
  have hn := no_coloring hF
  have he := eq_aleph1_iff.mpr ⟨le_aleph1_iff.mp (graph_le A), hn⟩
  refine ⟨Vertex A, graph A, ?_, he, local_le A⟩
  apply le_antisymm
  · simp only [Vertex, mk_prod, Cardinal.lift_id, ht_card]
    have h1 : (ℵ₁ : Cardinal.{u}) ≤ ℵ_ (ω+1) := by rw [aleph_le_aleph]; simp
    exact (mul_le_mul' hA h1).trans_eq (mul_eq_self (aleph0_le_aleph _))
  · by_contra! hm
    rw [← succ_aleph, Order.lt_succ_iff] at hm
    have h' := local_le A univ (by simpa using hm)
    obtain ⟨f⟩ := le_aleph0_iff.mp h'
    exact hn ⟨.mk (fun v => f ⟨v,mem_univ _⟩) (fun e => f.valid (SimpleGraph.induce_adj.mpr e))⟩

end Levels

end Erdos918
end
end

-- LargeFamily918.lean
/-!
# Separation of initial segments by finite prefixes

In the absence of a small dominating family, at each stage we can
avoid domination by all the bounds from the chosen cofinal sets.
Different cofinal sets may use different infinite sets of coordinates.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918.Large

/-- The cofinality of every proper initial segment is strictly below ℵω,
including when the initial segment itself has size ℵω. -/
private theorem cofinal_set (b : Ix.{u}) :
    ∃ C : Set Ix.{u}, #C < ℵ_ ω ∧ C ⊆ Iio b ∧ ∀ x < b, ∃ d ∈ C, x ≤ d := by
  have hcof : Order.cof (Iio b) < ℵ_ ω := by
    refine lt_of_le_of_ne ((Order.cof_le_cardinalMk _).trans (ix_init b)) ?_
    intro h
    have hreg := Order.cof_ord_cof (Iio b)
    rw [h] at hreg
    exact isSingular_aleph_omega0.cof_ord_ne hreg
  obtain ⟨D, hd, hD⟩ := Order.exists_cof_eq (Iio b)
  refine ⟨Subtype.val '' D, mk_image_le.trans_lt (hD.trans_lt hcof), ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.property
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hd ⟨x, hx⟩
    exact ⟨y.val, ⟨y, hy, rfl⟩, hxy⟩

private theorem eventually_small {c : Cardinal.{u}} (hc : c < ℵ_ ω) :
    ∃ N : ℕ, ∀ n ≥ N, c < ℵ_ ((n : Ordinal) + 1) := by
  rw [← iSup_natCast, isNormal_aleph.leftOrdContinuous.map_ciSup Ordinal.bddAbove_of_small] at hc
  obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup' hc
  refine ⟨N, fun n hn => hN.trans (aleph_lt_aleph.mpr ?_)⟩
  exact (Nat.cast_le.mpr hn).trans_lt (lt_add_one _)

/-- At stage a the earlier members indexed by C have a simultaneous strict
bound at every sufficiently large coordinate. -/
private theorem earlier_bound {C : Set Ix.{u}} (hC : #C < ℵ_ ω)
    (a : Ix.{u}) (g : Iio a → Seq.{u}) :
    ∃ (h : Seq.{u}) (N : ℕ), ∀ n ≥ N, ∀ x : Iio a, x.val ∈ C → g x n < h n := by
  obtain ⟨N, hN⟩ := eventually_small hC
  let S : Set (Iio a) := Subtype.val ⁻¹' C
  have hs : #S ≤ #C := mk_preimage_of_injective _ _ Subtype.val_injective
  have aux (n : ℕ) : ∃ y : Level.{u} n, N ≤ n → ∀ x : Iio a, x.val ∈ C → g x n < y := by
    by_cases hn : N ≤ n
    · have hc : #((fun x => g x n) '' S) < ℵ_ ((n : Ordinal) + 1) :=
        (mk_image_le.trans hs).trans_lt (hN n hn)
      obtain ⟨y, hy⟩ := exists_level_bound hc
      exact ⟨y, fun _ x hx => hy _ ⟨x, hx, rfl⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => (hn h).elim⟩
  choose h hh using aux
  exact ⟨h, N, hh⟩

/-- For each set C b, arbitrarily late coordinates strictly dominate all
earlier rows indexed by C b. Meeting the bound at equality suffices. -/
private theorem family (hd : ¬ SmallDom.{u}) (C : Ix.{u} → Set Ix.{u})
    (small : ∀ b, #(C b) < ℵ_ ω) :
    ∃ f : Ix.{u} → Seq.{u}, (∀ a b, a < b → EventLT (f a) (f b)) ∧
      ∀ a b (N : ℕ), ∃ n ≥ N, ∀ x < a, x ∈ C b → f x n < f a n := by
  let P (a : Ix.{u}) (g : Iio a → Seq.{u}) (z : Seq.{u}) : Prop :=
    ∀ b (N : ℕ), ∃ n ≥ N, ∀ x : Iio a, x.val ∈ C b → g x n < z n
  have step (a : Ix.{u}) (g : Iio a → Seq.{u}) (w : Seq.{u}) :
      ∃ z, w ≤ z ∧ P a g z := by
    choose h M hm using fun b => earlier_bound (small b) a g
    have hbad : ¬ ∀ z, ∃ b, EventLT z (h b) := fun hdom => hd ⟨h, hdom⟩
    unfold EventLT at hbad
    push Not at hbad
    obtain ⟨z, hz⟩ := hbad
    refine ⟨w ⊔ z, le_sup_left, fun b N => ?_⟩
    obtain ⟨n, hn, hzn⟩ := hz b (max N (M b))
    refine ⟨n, (le_max_left ..).trans hn, fun x hx => ?_⟩
    exact (hm b n ((le_max_right ..).trans hn) x hx).trans_le
      (hzn.trans ((show z ≤ w ⊔ z from le_sup_right) n))
  obtain ⟨f, hf, hP⟩ := increasing_family P step
  refine ⟨f, hf, fun a b N => ?_⟩
  obtain ⟨n, hn, hx⟩ := hP a b N
  exact ⟨n, hn, fun x hxa hxc => hx ⟨x, hxa⟩ hxc⟩

/-- Equal lengths on different rows below b give distinct prefixes. -/
def Separates (f : Ix.{u} → Seq.{u}) (b : Ix.{u}) (r : Ix.{u} → ℕ) : Prop :=
  ∀ x y, x < y → y < b → r x = r y → ∃ n < r x, f x n ≠ f y n

/-- Rows with a common next point in C inherit the separation already
constructed there. For different next points a single coordinate suffices.
Zero is reserved for the possible last row below b. -/
private theorem separate_step {f : Ix.{u} → Seq.{u}} (b : Ix.{u}) (C : Set Ix.{u})
    (hsub : C ⊆ Iio b) (hcof : ∀ x < b, ∃ d ∈ C, x ≤ d)
    (inc : ∀ a d, a < d → EventLT (f a) (f d))
    (frequent : ∀ a (N : ℕ), ∃ n ≥ N, ∀ x < a, x ∈ C → f x n < f a n)
    (ih : ∀ d < b, ∃ r, Separates f d r) :
    ∃ r, Separates f b r := by
  choose! r hr using ih
  have aux (x : Ix.{u}) : ∃ i : ℕ, (i = 0 ∧ ∀ d ∈ C, d ≤ x) ∨
      ∃ d ∈ C, x < d ∧ (∀ e ∈ C, x < e → d ≤ e) ∧
      ∃ n : ℕ, i = (Nat.pair (r d x) n).succ ∧ f x n < f d n ∧
        ∀ y < x, y ∈ C → f y n < f x n := by
    by_cases hx : (C ∩ Ioi x).Nonempty
    · obtain ⟨d, ⟨hd, hxd⟩, hmin⟩ := wellFounded_lt.has_min _ hx
      obtain ⟨N, hN⟩ := inc x d hxd
      obtain ⟨n, hn, hn'⟩ := frequent x N
      exact ⟨_, Or.inr ⟨d, hd, hxd, fun e he hxe => le_of_not_gt (hmin e ⟨he, hxe⟩),
        n, rfl, hN n hn, hn'⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, fun d hd => le_of_not_gt fun h => hx ⟨d, hd, h⟩⟩⟩
  choose k hk using aux
  refine ⟨k, fun x y hxy hy h => ?_⟩
  rcases hk x with ⟨-, hx⟩ | ⟨d, hd, hxd, hdmin, n, hkx, hfd, -⟩
  · obtain ⟨e, he, hye⟩ := hcof y hy
    exact (hxy.not_ge (hye.trans (hx e he))).elim
  rcases hk y with ⟨hy0, -⟩ | ⟨e, he, hye, hemin, m, hky, -, hfy⟩
  · exact (Nat.succ_ne_zero _ (hkx.symm.trans (h.trans hy0))).elim
  have hpair := Nat.pair_eq_pair.mp (Nat.succ.inj (hkx.symm.trans (h.trans hky)))
  obtain ⟨hrxy, rfl⟩ := hpair
  rw [hkx]
  by_cases hde : d = e
  · subst e
    obtain ⟨j, hj, hne⟩ := hr d (hsub hd) x y hxy hye hrxy
    exact ⟨j, hj.trans_le ((Nat.left_le_pair ..).trans (Nat.le_succ _)), hne⟩
  · have hdy : d ≤ y := by
      by_contra! hyd
      exact hde (le_antisymm (hdmin e he (hxy.trans hye)) (hemin d hd hyd))
    refine ⟨n, Nat.lt_succ_of_le (Nat.right_le_pair ..), ?_⟩
    rcases hdy.eq_or_lt with rfl | hdy
    · exact hfd.ne
    · exact (hfd.trans (hfy d hdy hd)).ne

theorem separating_family (hd : ¬ SmallDom.{u}) :
    ∃ f : Ix.{u} → Seq.{u}, ∀ b, ∃ r, Separates f b r := by
  choose C small hsub hcof using cofinal_set.{u}
  obtain ⟨f, inc, frequent⟩ := family hd C small
  refine ⟨f, fun b => wellFounded_lt.induction (C := fun a => ∃ r, Separates f a r) b ?_⟩
  intro a ih
  exact separate_step a (C a) (hsub a) (hcof a) inc (fun x => frequent x a) ih

end Erdos918.Large
end
end

-- Large918.lean
/-!
# The graph when no small family dominates the product

Different rows can be adjacent at a bit where the labels differ if
their sequences agree at all earlier coordinates.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918
namespace Large

abbrev Vertex := Ix.{u} × Ht.{u}

def graph (f : Ix.{u} → Seq.{u}) : SimpleGraph Vertex.{u} where
  Adj v w := v.1 ≠ w.1 ∧ ∃ l : ℕ, tag v.2 l ≠ tag w.2 l ∧
    ∀ n < l, f v.1 n = f w.1 n
  symm := ⟨by
    rintro v w ⟨hne, l, hbit, h⟩
    exact ⟨hne.symm, l, hbit.symm, fun n hn => (h n hn).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem vertex_card : #Vertex.{u} = ℵ_ (ω + 1) := by
  rw [Vertex, mk_prod, Cardinal.lift_id, Cardinal.lift_id, ix_card, ht_card]
  exact mul_eq_left (aleph0_le_aleph _) (aleph_le_aleph.mpr (by simp)) (aleph_pos _).ne'

private theorem tag_coloring (f : Ix.{u} → Seq.{u}) :
    Nonempty ((graph f).Coloring (ω₁ : Ordinal.{u}).ToType) := by
  have he : Nonempty (Ht.{u} ≃ (ω₁ : Ordinal.{u}).ToType) := by
    apply Cardinal.eq.mp
    rw [ht_card]
    simp
  obtain ⟨e⟩ := he
  refine ⟨.mk (fun v => e v.2) ?_⟩
  rintro v w ⟨-, l, hbit, -⟩ h
  exact hbit (congrArg (fun p => tag p l) (e.injective h))

/-- A color, a bit position and a finite prefix use at most ℵω records. -/
private theorem records_small : #(ℕ × ℕ × List Point.{u}) ≤ ℵ_ ω := by
  simp only [mk_prod, mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
  have hm := aleph0_le_aleph.{u} ω
  have hl : #(List Point.{u}) ≤ ℵ_ ω :=
    (mk_list_le_max _).trans (max_le hm point_card_le)
  exact (mul_le_mul' hm ((mul_le_mul' hm hl).trans_eq (mul_eq_self hm))).trans_eq
    (mul_eq_self hm)

private def initial (x : Seq.{u}) (l : ℕ) : List Point.{u} :=
  List.ofFn fun i : Fin l => ⟨i.val, x i.val⟩

private theorem initial_eq {x y : Seq.{u}} {l : ℕ} (h : initial x l = initial y l) :
    ∀ n < l, x n = y n := by
  intro n hn
  have hn' := congrFun (List.ofFn_inj.mp h) ⟨n, hn⟩
  exact eq_of_heq (Sigma.mk.inj_iff.mp hn').2

/-- Two rows with equal records yield a monochromatic edge by choosing
the zero bit from one row and the one bit from the other. -/
private theorem no_countable_coloring (f : Ix.{u} → Seq.{u}) :
    ¬ Nonempty ((graph f).Coloring ℕ) := by
  rintro ⟨c⟩
  choose p q l hpair using fun a : Ix.{u} => tag_pair (fun t => c (a, t))
  let record (a : Ix.{u}) := (c (a, p a), l a, initial (f a) (l a))
  have hbad : ¬ Injective record := by
    intro h
    have hm := (mk_le_of_injective h).trans records_small
    rw [ix_card, aleph_le_aleph] at hm
    exact (lt_add_one _).not_ge hm
  obtain ⟨a, b, hrec, hne⟩ := not_injective_iff.mp hbad
  obtain ⟨hc, hr⟩ := Prod.mk.inj hrec
  obtain ⟨hl, hinit⟩ := Prod.mk.inj hr
  rw [← hl] at hinit
  apply c.valid (v := (a, p a)) (w := (b, q b)) _ (hc.trans (hpair b).1)
  refine ⟨hne, l a, ?_, initial_eq hinit⟩
  change tag (p a) (l a) ≠ tag (q b) (l a)
  rw [(hpair a).2.1, hl, (hpair b).2.2]
  exact Bool.false_ne_true

private def bits (p : Ht.{u}) (l : ℕ) : List Bool :=
  List.ofFn fun i : Fin l => tag p i.val

/-- Rows in a small induced subgraph are bounded. Record the separating
length and exactly that many bits of the label as a countable color. -/
private theorem local_coloring {f : Ix.{u} → Seq.{u}}
    (sep : ∀ b, ∃ r, Separates f b r)
    (W : Set Vertex.{u}) (hW : #W ≤ ℵ_ ω) :
    ((graph f).induce W).chromaticCardinal ≤ ℵ₀ := by
  have hsmall : #(Prod.fst '' W) < Order.cof Ix.{u} := by
    rw [ix_cof]
    exact (mk_image_le.trans hW).trans_lt (aleph_lt_aleph.mpr (lt_add_one _))
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp (fun h => hsmall.not_ge (Order.cof_le h))
  have hbound (v : W) : v.val.1 < b := hb _ ⟨v.val, v.property, rfl⟩
  obtain ⟨r, hr⟩ := sep b
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (ℕ × List Bool)
  apply le_aleph0_iff.mpr
  refine ⟨.mk (fun v => e (r v.val.1, bits v.val.2 (r v.val.1))) ?_⟩
  intro v w hadj h
  obtain ⟨hne, l, hbit, hinit⟩ := SimpleGraph.induce_adj.mp hadj
  obtain ⟨hlen, hbits⟩ := Prod.mk.inj (he h)
  rw [← hlen] at hbits
  rcases lt_or_ge l (r v.val.1) with hl | hl
  · exact hbit (congrFun (List.ofFn_inj.mp hbits) ⟨l, hl⟩)
  rcases hne.lt_or_gt with hvw | hwv
  · obtain ⟨n, hn, hdiff⟩ := hr _ _ hvw (hbound w) hlen
    exact hdiff (hinit n (hn.trans_le hl))
  · obtain ⟨n, hn, hdiff⟩ := hr _ _ hwv (hbound v) hlen.symm
    exact hdiff (hinit n (hn.trans_le (hlen.symm.le.trans hl))).symm

end Large

/-- The large cofinality branch of Erdős 918(ii). -/
theorem large_case (hd : ¬ SmallDom.{u}) : Goal.{u} := by
  obtain ⟨f, hsep⟩ := Large.separating_family hd
  exact ⟨Large.Vertex, Large.graph f, Large.vertex_card,
    eq_aleph1_iff.mpr ⟨Large.tag_coloring f, Large.no_countable_coloring f⟩,
    Large.local_coloring hsep⟩

end Erdos918
end
end

-- GuessSpec918.lean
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
end
end

-- Guess918.lean
/-!
# Weak club guessing for the smaller cofinality case

We use two instances of the same observation. One normal map for each
realized supremum suffices to agree on a club with any given normal map.
At ω₃ an elimination argument then finds a fixed family of increasing
ω₁-sequences guessing every club by inclusion.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

section Agreement

variable {A B : Type u} [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A]
  [Nonempty A] [NoMaxOrder A] [LinearOrder B]

/-- For two normal maps with the same supremum, close the index under
choices of witnesses for both cofinality comparisons. -/
private theorem agreement_club (ha : Order.cof A ≠ ℵ₀)
    {f g : A → B} (hf : Order.IsNormal f) (hg : Order.IsNormal g)
    {b : B} (hfb : IsLUB (range f) b) (hgb : IsLUB (range g) b) :
    ∃ S, IsClub S ∧ EqOn f g S := by
  have step (i : A) : ∃ j, i < j ∧ f i ≤ g j ∧ g i ≤ f j := by
    obtain ⟨k, hik⟩ := exists_gt i
    obtain ⟨_, ⟨l, rfl⟩, hl, _⟩ :=
      hgb.exists_between ((hf.strictMono hik).trans_le (hfb.1 (mem_range_self k)))
    obtain ⟨_, ⟨m, rfl⟩, hm, _⟩ :=
      hfb.exists_between ((hg.strictMono hik).trans_le (hgb.1 (mem_range_self k)))
    refine ⟨max k (max l m), hik.trans_le (le_max_left ..), ?_, ?_⟩
    · exact hl.le.trans (hg.monotone ((le_max_left ..).trans (le_max_right ..)))
    · exact hm.le.trans (hf.monotone ((le_max_right ..).trans (le_max_right ..)))
  choose j hj using step
  obtain ⟨a⟩ := ‹Nonempty A›
  have hdiag := IsClub.diag (f := fun i => Ioi (j i)) ha (fun _ => isClub_Ioi _)
  refine ⟨_, hdiag.inter_Ioi a, ?_⟩
  intro x hx
  have hclose : ∀ i < x, j i < x := hx.1
  have hlim : Order.IsSuccLimit x := by
    refine ⟨not_isMin_iff.mpr ⟨a, hx.2⟩, fun i hi => ?_⟩
    exact (hclose i hi.lt).not_ge (hi.ge_of_gt (hj i).1)
  apply le_antisymm
  · exact (hf.le_iff_forall_le hlim).mpr fun i hi =>
      (hj i).2.1.trans (hg.strictMono (hclose i hi)).le
  · exact (hg.le_iff_forall_le hlim).mpr fun i hi =>
      (hj i).2.2.trans (hf.strictMono (hclose i hi)).le

/-- Choose representatives by supremum. The choices at unused indices
have no effect on the conclusion. -/
private theorem normal_representatives [WellFoundedLT B] (ha : Order.cof A ≠ ℵ₀)
    (hab : #A < Order.cof B) :
    ∃ F : B → A → B, ∀ d : A → B, Order.IsNormal d →
      ∃ b, Order.IsNormal (F b) ∧ ∃ S, IsClub S ∧ EqOn (F b) d S := by
  have pick (b : B) : ∃ f : A → B,
      (∃ g : A → B, Order.IsNormal g ∧ IsLUB (range g) b) →
        Order.IsNormal f ∧ IsLUB (range f) b := by
    by_cases h : ∃ g : A → B, Order.IsNormal g ∧ IsLUB (range g) b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨fun _ => b, fun p => (h p).elim⟩
  choose F hF using pick
  refine ⟨F, fun d hd => ?_⟩
  have hb : BddAbove (range d) :=
    .of_not_isCofinal fun h => (mk_range_le.trans_lt hab).not_ge (Order.cof_le h)
  obtain ⟨b, hmin⟩ := WellFoundedLT.exists_minimal inferInstance _ hb
  have hdb : IsLUB (range d) b := minimal_iff_isLeast.mp hmin
  obtain ⟨hf, hfb⟩ := hF b ⟨d, hd, hdb⟩
  exact ⟨b, hf, agreement_club ha hf hd hfb hdb⟩

end Agreement

section Elimination

variable {A B I : Type u} [LinearOrder A] [LinearOrder B] [WellFoundedLT B]
  [LinearOrder I] [WellFoundedLT I]

/-- A fixed cut E suffices. If every cut failed, at each stage choose a
club avoiding all still cofinal traces on the preceding intersection.
One trace survives the final intersection, losing a distinct point at
each stage. -/
private theorem club_cut (hai : #A < #I) (hib : #I < Order.cof B)
    (hb : Order.cof B ≠ ℵ₀) (F : B → A → B)
    (hit : ∀ D, IsClub D → ∃ b, StrictMono (F b) ∧ IsCofinal (F b ⁻¹' D)) :
    ∃ E : Set B, ∀ D : Set B, IsClub D → ∃ b, StrictMono (F b) ∧
      IsCofinal (F b ⁻¹' E) ∧ ∀ x, F b x ∈ E → F b x ∈ D := by
  by_contra! h
  choose D hD using h
  let G (i : I) (g : (j : I) → j < i → Set B) : Set B :=
    D {x | ∀ j (hj : j < i), x ∈ g j hj}
  let avoid := wellFounded_lt.fix (C := fun _ => Set B) G
  let E (i : I) : Set B := {x | ∀ j, j < i → x ∈ avoid j}
  have heq (i : I) : avoid i = D (E i) := wellFounded_lt.fix_eq G i
  have hall : IsClub (⋂ i, avoid i) := by
    apply IsClub.iInter hb (by simpa only [Cardinal.lift_id] using hib)
    intro i
    rw [heq]
    exact (hD _).1
  obtain ⟨b, hmono, hcof⟩ := hit _ hall
  have hcof' (i : I) : IsCofinal (F b ⁻¹' E i) :=
    hcof.mono fun x hx j _ => mem_iInter.mp (show F b x ∈ ⋂ k, avoid k from hx) j
  choose x hx using fun i => (hD (E i)).2 b hmono (hcof' i)
  have hne (i j : I) (hij : i < j) : x i ≠ x j := by
    have hbad : F b (x i) ∉ avoid i := by
      rw [heq]
      exact (hx i).2
    intro he
    rw [he] at hbad
    exact hbad ((hx j).1 i hij)
  apply hai.not_ge (mk_le_of_injective (f := x) ?_)
  intro i j hij
  exact le_antisymm (le_of_not_gt fun hji => hne j i hji hij.symm)
    (le_of_not_gt fun h => hne i j h hij)

/-- With an intermediate cardinal available for the elimination, produce
a family indexed by B that guesses every club of B by inclusion. -/
private theorem club_family [WellFoundedLT A] [IsRegularCardinalOrder A]
    [IsRegularCardinalOrder B] [NoMaxOrder A] [Nonempty A]
    (ha : Order.cof A ≠ ℵ₀) (hb : Order.cof B ≠ ℵ₀)
    (hai : #A < #I) (hib : #I < Order.cof B) :
    ∃ C : B → A → B, ∀ D, IsClub D → ∃ b, StrictMono (C b) ∧ range (C b) ⊆ D := by
  have hab := hai.trans hib
  have htype : typeLT A < typeLT B := by
    rw [← Order.ord_cof_eq_type_lt, ← Order.ord_cof_eq_type_lt, ord_lt_ord,
      Order.cof_eq_cardinalMk (α := A)]
    exact hab
  obtain ⟨e⟩ := Ordinal.type_lt_iff.mp htype
  obtain ⟨F, hF⟩ := normal_representatives ha hab
  have hit (D : Set B) (hD : IsClub D) :
      ∃ b, StrictMono (F b) ∧ IsCofinal (F b ⁻¹' D) := by
    obtain ⟨b, hmono, S, hS, heq⟩ := hF _ (hD.isNormal_enum.comp e.isNormal)
    refine ⟨b, hmono.strictMono, hS.isCofinal.mono ?_⟩
    intro x hx
    rw [mem_preimage, heq hx]
    exact (Order.enum D hD.isCofinal (e x)).property
  obtain ⟨E, hE⟩ := club_cut hai hib hb F hit
  have pick (b : B) : ∃ c : A → B, StrictMono (F b) → IsCofinal (F b ⁻¹' E) →
      StrictMono c ∧ ∀ x, ∃ y, c x = F b y ∧ F b y ∈ E := by
    by_cases h : IsCofinal (F b ⁻¹' E)
    · let p := Order.enum (F b ⁻¹' E) h
      refine ⟨fun x => F b (p x), fun hm _ => ⟨?_, fun x => ⟨p x, rfl, (p x).property⟩⟩⟩
      exact hm.comp ((subtypeVal_strictMono _).comp p.strictMono)
    · exact ⟨F b, fun _ h' => (h h').elim⟩
  choose C hC using pick
  refine ⟨C, fun D hD => ?_⟩
  obtain ⟨b, hm, hc, hs⟩ := hE D hD
  obtain ⟨hmono, hmem⟩ := hC b hm hc
  refine ⟨b, hmono, range_subset_iff.mpr fun x => ?_⟩
  obtain ⟨y, he, hy⟩ := hmem x
  rw [he]
  exact hs y hy

end Elimination

/-- The ω₃ club family chooses indices of agreement between two normal
maps into κ. The pair consisting of the supremum and the club-family
index can be encoded by a single element of κ. -/
theorem guessing : Guessing.{u} := by
  have hsucc (n : ℕ) : #(Level.{u} n) < #(Level.{u} (n + 1)) := by
    rw [level_card, level_card, aleph_lt_aleph, Nat.cast_succ]
    exact lt_add_one _
  have hA : Order.cof Ht.{u} ≠ ℵ₀ := by
    rw [ht_cof]
    exact aleph0_lt_aleph_one.ne'
  have hB : Order.cof (Level.{u} 2) ≠ ℵ₀ := by
    rw [level_cof]
    exact (aleph0_lt_aleph.mpr ((bot_le : (0 : Ordinal) ≤ ↑(2 : ℕ)).trans_lt
      (lt_add_one _))).ne'
  have hAB : #(Level.{u} 1) < Order.cof (Level.{u} 2) := by
    rw [Order.cof_eq_cardinalMk]
    exact hsucc 1
  obtain ⟨C, hC⟩ := club_family hA hB (hsucc 0) hAB
  have hBK : #(Level.{u} 2) < Order.cof Ix.{u} := by
    rw [level_card, ix_cof, aleph_lt_aleph, ← Nat.cast_succ]
    exact (Ordinal.natCast_lt_omega0 _).trans (lt_add_one _)
  obtain ⟨F, hF⟩ := normal_representatives hB hBK
  have hsize : #(Ix.{u} × Level.{u} 2) = #Ix.{u} := by
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    apply Cardinal.mul_eq_left
    · rw [ix_card]
      exact aleph0_le_aleph _
    · rw [Order.cof_eq_cardinalMk] at hBK
      exact hBK.le
    · exact mk_ne_zero_iff.mpr inferInstance
  obtain ⟨e⟩ := Cardinal.eq.mp hsize.symm
  refine ⟨fun i => F (e i).1 ∘ C (e i).2, fun d hd => ?_⟩
  obtain ⟨a, hmono, D, hD, heq⟩ := hF d hd
  obtain ⟨b, hstrict, hs⟩ := hC D hD
  obtain ⟨i, hi⟩ := e.surjective (a, b)
  refine ⟨i, ?_⟩
  simp only [hi]
  exact ⟨hmono.strictMono.comp hstrict, range_subset_iff.mpr fun x =>
    ⟨C b x, (heq (hs (mem_range_self x))).symm⟩⟩

end Erdos918
end
end

-- RowsBounds918.lean
/-!
# Bounds for the row construction

At coordinate n we allow all points of levels below n, as well as
the entries already chosen. This leaves us free to change any lower
coordinate after the estimate at n has been secured.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918.Rows

def below (n : ℕ) : Set Point.{u} := {x | x.1 < n}

/-- At every level from N onwards, the tests can use all earlier levels
freely and any finite selection of entries from the entire row. -/
def FitsAbove (F : Finset Point.{u} → Seq.{u}) (a : Row.{u}) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ s : Finset Point, (s : Set Point) ⊆ below n ∪ entries a →
    ∃ i, F s n < a n i

theorem closed_init {n : ℕ} (b : Level.{u} n) : #(Iic b) ≤ ℵ_ (n : Ordinal) := by
  rw [← Order.lt_succ_iff, succ_aleph, ← level_card]
  exact mk_Iic_lt b (by simp [Level]) (by rw [level_card]; exact aleph0_le_aleph _)

theorem union_small {A : Type u} {S T : Set A} {o : Ordinal.{u}}
    (hs : #S ≤ ℵ_ o) (ht : #T ≤ ℵ_ o) : #(S ∪ T : Set A) ≤ ℵ_ o :=
  (mk_union_le S T).trans (add_le_of_le (aleph0_le_aleph _) hs ht)

theorem prod_small {A B : Type u} {o : Ordinal.{u}} (ha : #A ≤ ℵ_ o) (hb : #B ≤ ℵ_ o) :
    #(A × B) ≤ ℵ_ o := by
  rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_mul' ha hb).trans_eq (mul_eq_self (aleph0_le_aleph _))

private theorem below_card (n : ℕ) : #(below.{u} n) ≤ ℵ_ (n : Ordinal) := by
  induction n with
  | zero =>
    have h : below.{u} 0 = ∅ := by ext x; simp [below]
    simp [h]
  | succ n ih =>
    have h : below.{u} (n + 1) ⊆ below n ∪ range (@Sigma.mk ℕ Level.{u} n) := by
      rintro ⟨m, x⟩ (hm : m < n + 1)
      rcases (Nat.le_of_lt_succ hm).eq_or_lt with rfl|hlt
      · exact Or.inr ⟨x, rfl⟩
      · exact Or.inl hlt
    refine (mk_le_mk_of_subset h).trans (union_small (ih.trans ?_) (mk_range_le.trans ?_))
    · exact aleph_le_aleph.mpr (Nat.cast_le.mpr (Nat.le_succ _))
    · rw [level_card, Nat.cast_succ]

/-- A single bound for all finite tests using a prescribed small set. -/
theorem test_bound (F : Finset Point.{u} → Seq.{u}) (n : ℕ)
    {T : Set Point.{u}} (hT : #T ≤ ℵ_ (n : Ordinal)) :
    ∃ b : Level n, ∀ s : Finset Point, (s : Set Point) ⊆ below n ∪ T → F s n < b := by
  classical
  let U := below n ∪ T
  have hU : #(Finset U) ≤ ℵ_ (n : Ordinal) := by
    rcases finite_or_infinite U with h|h
    · exact (mk_le_aleph0_iff.mpr inferInstance).trans (aleph0_le_aleph _)
    · rw [mk_finset_of_infinite]
      exact union_small (below_card n) hT
  let v (s : Finset U) := F (s.map (Embedding.subtype (· ∈ U))) n
  have hv : #(range v) < ℵ_ ((n : Ordinal) + 1) :=
    (mk_range_le.trans hU).trans_lt (aleph_lt_aleph.mpr (lt_add_one _))
  obtain ⟨b, hb⟩ := exists_level_bound hv
  refine ⟨b, fun s hs => hb _ ⟨s.subtype (· ∈ U), ?_⟩⟩
  unfold v
  rw [Finset.subtype_map_of_mem (p := (· ∈ U)) (s := s) (fun x hx => hs hx)]

/-- A sequence cofinal below t. This allows successor cuts as well. -/
def Covers {n : ℕ} (e : ℕ → Level.{u} n) (t : Level n) : Prop :=
  (∀ j, e j < t) ∧ ∀ x < t, ∃ j, x ≤ e j

/-- Take the least strict upper bound of a countable orbit. No monotonicity
of the orbit is required. -/
theorem cut {n : ℕ} (r : Level.{u} n → Level n) :
    ∃ (t : Level n) (e : ℕ → Level n), Covers e t ∧ ∀ j, r (e j) < t := by
  let e (j : ℕ) := r^[j] (Classical.arbitrary _)
  have h : #(range e) < ℵ_ ((n : Ordinal) + 1) :=
    (le_aleph0_iff_set_countable.mpr (countable_range e)).trans_lt
      (aleph0_lt_aleph.mpr (bot_le.trans_lt (lt_add_one _)))
  obtain ⟨b, hb⟩ := exists_level_bound h
  obtain ⟨t, ht, hmin⟩ := wellFounded_lt.has_min {x | ∀ j, e j < x}
    ⟨b, fun j => hb _ (mem_range_self j)⟩
  refine ⟨t, e, ⟨ht, fun x hx => ?_⟩, fun j => ?_⟩
  · by_contra! h'
    exact hmin x h' hx
  · simpa only [e, iterate_succ_apply'] using ht (j+1)

/-- Finitely many points are captured together before the cut. -/
theorem capture {n : ℕ} {e : ℕ → Level.{u} n} {t : Level n} (hc : Covers e t)
    (Y : Level n → Set Point.{u}) (hm : Monotone Y) (s : Finset Point)
    (hs : ∀ x ∈ s, ∃ b < t, x ∈ Y b) : ∃ j, (s : Set Point) ⊆ Y (e j) := by
  have hd : DirectedOn (fun i j => Y i ⊆ Y j) (Iio t) :=
    fun x hx y hy => ⟨max x y, max_lt (mem_Iio.mp hx) (mem_Iio.mp hy),
      hm (le_max_left ..), hm (le_max_right ..)⟩
  have hsub : (s : Set Point) ⊆ ⋃ b ∈ Iio t, Y b := by
    intro x hx
    obtain ⟨b, hb, hx⟩ := hs x hx
    exact mem_iUnion₂.mpr ⟨b, hb, hx⟩
  obtain ⟨x, hx, h⟩ := hd.exists_mem_subset_of_finset_subset_biUnion ⟨_, hc.1 0⟩ hsub
  obtain ⟨j, hj⟩ := hc.2 x hx
  exact ⟨j, h.trans (hm hj)⟩

end Erdos918.Rows
end
end

-- RowsNormal918.lean
/-!
# Normal recursion with bounds depending on the initial segment

At each index y take the least upper bound of the raises requested
at all x below y. A raise exceeds both the current value and the bound
computed from the sequence up to and including x. At limit indices each
raise has already been met at some intermediate index, giving continuity.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

/-- Strictly exceed every earlier bound while retaining continuity at limits. -/
theorem rows_normal (B : (x : Level.{u} 2) → (Iic x → Ix.{u}) → Ix.{u}) :
    ∃ d : Level.{u} 2 → Ix.{u}, Order.IsNormal d ∧
      ∀ x y, x < y → B x (fun i => d i.val) < d y := by
  have hsize : #(Level.{u} 2) < Order.cof Ix.{u} := by
    rw [level_card, ix_cof, aleph_lt_aleph, ← Nat.cast_succ]
    exact (Ordinal.natCast_lt_omega0 _).trans (lt_add_one _)
  choose next hnext using fun a : Ix.{u} => exists_gt a
  let step (x : Level.{u} 2) (g : Iic x → Ix.{u}) : Ix.{u} :=
    next (max (g ⟨x, mem_Iic.mpr le_rfl⟩) (B x g))
  let requests (y : Level.{u} 2) (g : (x : Level.{u} 2) → x < y → Ix.{u}) :
      Iio y → Ix.{u} :=
    fun x => step x.val (fun i => g i.val (i.property.trans_lt x.property))
  have pick (y : Level.{u} 2) (g : (x : Level.{u} 2) → x < y → Ix.{u}) :
      ∃ a, IsLUB (range (requests y g)) a := by
    have hsmall : #(range (requests y g)) < Order.cof Ix.{u} :=
      (mk_range_le.trans (mk_set_le _)).trans_lt hsize
    have hb : BddAbove (range (requests y g)) :=
      .of_not_isCofinal fun h => hsmall.not_ge (Order.cof_le h)
    obtain ⟨a, ha⟩ := WellFoundedLT.exists_minimal inferInstance _ hb
    exact ⟨a, minimal_iff_isLeast.mp ha⟩
  choose F hF using pick
  let d := wellFounded_lt.fix (C := fun _ => Ix.{u}) F
  let r (x : Level.{u} 2) := step x (fun i => d i.val)
  have hd (y : Level.{u} 2) : IsLUB (range fun x : Iio y => r x.val) (d y) := by
    have heq : d y = F y (fun x _ => d x) := wellFounded_lt.fix_eq F y
    rw [heq]
    exact hF y (fun x _ => d x)
  have hle (x y : Level.{u} 2) (hxy : x < y) : r x ≤ d y :=
    (hd y).1 ⟨⟨x, hxy⟩, rfl⟩
  refine ⟨d, Order.isNormal_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    exact ((le_max_left ..).trans_lt (hnext _)).trans_le (hle x y hxy)
  · intro y hy b hb
    apply (hd y).2
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hxz, hzy⟩ := hy.lt_iff_nonempty_Ioo.mp x.property
    exact (hle x.val z hxz).trans (hb z hzy)
  · intro x y hxy
    exact ((le_max_right ..).trans_lt (hnext _)).trans_le (hle x y hxy)

end Erdos918
end
end

-- RowsHigh918.lean
/-!
# A fixed family of rows for the high coordinates

A normal map tailored to the tests gives an increasing trace from
the guessing family. On this trace, each earlier segment is controlled
eventually by any later term. A common threshold on cofinally many
indices then yields a countable cut on which every finite test is met.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918.Rows

private def points {A : Type u} (g : A → Seq.{u}) : Set Point.{u} :=
  {p | ∃ i, g i p.1 = p.2}

private theorem points_small {A : Type u} (g : A → Seq.{u}) {o : Ordinal.{u}}
    (h : #A ≤ ℵ_ o) : #(points g) ≤ ℵ_ o := by
  let v (x : A × ℕ) : Point := ⟨x.2, g x.1 x.2⟩
  have hv : points g ⊆ range v := by
    rintro ⟨n, y⟩ ⟨i, hi⟩
    change g i n = y at hi
    exact ⟨(i, n), by rw [← hi]⟩
  refine (mk_le_mk_of_subset hv).trans (mk_range_le.trans ?_)
  rw [mk_prod, Cardinal.lift_uzero, mk_nat, Cardinal.lift_aleph0]
  exact (mul_le_mul' h (aleph0_le_aleph o)).trans_eq (mul_eq_self (aleph0_le_aleph _))

private def initial {A : Type u} [LE A] (g : A → Seq.{u}) (x : A) : Set Point.{u} :=
  {p | ∃ i ≤ x, g i p.1 = p.2}

private def Controls {A : Type u} [LT A] [LE A] (F : Finset Point.{u} → Seq.{u})
    (g : A → Seq.{u}) : Prop :=
  ∀ x y, x < y → ∃ N : ℕ, ∀ n ≥ N, ∀ s : Finset Point,
    (s : Set Point) ⊆ below n ∪ initial g x → F s n < g y n

variable (f : Ix.{u} → Seq.{u}) (F : Finset Point.{u} → Seq.{u})

/-- At each stage there are at most ℵ₂ earlier indices, even including
the current one. Bound all finite tests on these points at once. -/
private theorem request (cof : ∀ g, ∃ a, EventLT g (f a))
    (x : Level.{u} 2) (a : Iic x → Ix.{u}) :
    ∃ (b : Ix.{u}) (N : ℕ), ∀ n ≥ N, ∀ s : Finset Point,
      (s : Set Point) ⊆ below n ∪ points (f ∘ a) → F s n < f b n := by
  have aux (n : ℕ) : ∃ z : Level n, 2 ≤ n → ∀ s : Finset Point,
      (s : Set Point) ⊆ below n ∪ points (f ∘ a) → F s n < z := by
    by_cases hn : 2 ≤ n
    · have hc := (closed_init x).trans (aleph_le_aleph.mpr (Nat.cast_le.mpr hn))
      obtain ⟨z, hz⟩ := test_bound F n (points_small (f ∘ a) hc)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨Classical.arbitrary _, fun h => (hn h).elim⟩
  choose z hz using aux
  obtain ⟨b, N, hN⟩ := cof z
  exact ⟨b, max 2 N, fun n hn s hs =>
    (hz n ((le_max_left ..).trans hn) s hs).trans (hN n ((le_max_right ..).trans hn))⟩

/-- The normal map meets each request at all later stages, with
the starting coordinate allowed to depend on both stages. -/
private theorem normal_control (inc : ∀ a b, a < b → EventLT (f a) (f b))
    (cof : ∀ g, ∃ a, EventLT g (f a)) :
    ∃ d : Level.{u} 2 → Ix.{u}, Order.IsNormal d ∧ Controls F (f ∘ d) := by
  choose B N h using request f F cof
  obtain ⟨d, hd, hB⟩ := rows_normal B
  refine ⟨d, hd, fun x y hxy => ?_⟩
  let a : Iic x → Ix := fun i => d i.val
  obtain ⟨M, hM⟩ := inc _ _ (hB x y hxy)
  have hsub : initial (f ∘ d) x ⊆ points (f ∘ a) := by
    rintro p ⟨i, hi, hp⟩
    exact ⟨⟨i, hi⟩, hp⟩
  refine ⟨max (N x a) M, fun n hn s hs => ?_⟩
  exact (h x a n ((le_max_left ..).trans hn) s (hs.trans (union_subset_union_right _ hsub))).trans
    (hM n ((le_max_right ..).trans hn))

/-- Pass the control estimates to an increasing trace in the guessed range. -/
private theorem trace_control {d : Level.{u} 2 → Ix.{u}} {c : Ht.{u} → Ix.{u}}
    (hd : Order.IsNormal d) (h : Controls F (f ∘ d)) (hc : StrictMono c)
    (hsub : range c ⊆ range d) : Controls F (f ∘ c) := by
  choose r hr using fun i => show ∃ j, d j = c i from hsub (mem_range_self i)
  have hrm : StrictMono r := by
    intro x y hxy
    apply hd.strictMono.lt_iff_lt.mp
    rw [hr, hr]
    exact hc hxy
  intro x y hxy
  obtain ⟨N, hN⟩ := h _ _ (hrm hxy)
  have hinit : initial (f ∘ c) x ⊆ initial (f ∘ d) (r x) := by
    rintro p ⟨i, hi, hp⟩
    refine ⟨r i, hrm.monotone hi, ?_⟩
    rw [comp_apply, hr]
    exact hp
  refine ⟨N, fun n hn s hs => ?_⟩
  rw [comp_apply, ← hr y]
  exact hN n hn s (hs.trans (union_subset_union_right _ hinit))

/-- A common threshold on an unbounded set of indices. -/
private theorem one_threshold (N : Ht.{u} → ℕ) :
    ∃ M : ℕ, IsCofinal {x | N x = M} := by
  by_contra! h
  choose b hb using fun M => not_isCofinal_iff.mp (h M)
  have hsmall : #(range b) < Order.cof Ht.{u} := by
    rw [ht_cof]
    exact (le_aleph0_iff_set_countable.mpr (countable_range b)).trans_lt aleph0_lt_aleph_one
  obtain ⟨x, hx⟩ := not_isCofinal_iff.mp (fun hc => hsmall.not_ge (Order.cof_le hc))
  exact (hb (N x) x rfl).not_ge (hx _ (mem_range_self (N x))).le

private theorem enumeration (t : Ht.{u}) :
    ∃ e : ℕ → Ht, (Iio t).Nonempty → Iio t = range e := by
  by_cases ht : (Iio t).Nonempty
  · obtain ⟨e, he⟩ := (ht_init t).exists_eq_range ht
    exact ⟨e, fun _ => he⟩
  · exact ⟨fun _ => t, fun h => (ht h).elim⟩

private def row (g : Ht.{u} → Seq.{u}) (e : ℕ → Ht.{u}) : Row.{u} :=
  fun n k => g (e k) n

/-- At or above each index, choose one giving the common threshold,
then a later controlling term. Take the cut along the resulting orbit.
The row uses a fixed enumeration of *all* indices below this cut. -/
private theorem tail (g : Ht.{u} → Seq.{u}) (h : Controls F g)
    (e : Ht.{u} → ℕ → Ht.{u}) (he : ∀ t, (Iio t).Nonempty → Iio t = range (e t)) :
    ∃ (t : Ht.{u}) (M : ℕ), FitsAbove F (row g (e t)) M := by
  choose r hr using fun x : Ht.{u} => exists_gt x
  choose N hN using fun x => h x (r x) (hr x)
  obtain ⟨M, hM⟩ := one_threshold N
  choose q hq using fun x => hM x
  obtain ⟨t, v, hv, hlt⟩ := cut (fun x => r (q x))
  have ht := he t ⟨v 0, hv.1 0⟩
  refine ⟨t, M, fun n hn s hs => ?_⟩
  let Y (b : Ht) := below n ∪ initial g b
  have hm : Monotone Y := by
    intro b c hbc
    apply union_subset_union_right
    rintro p ⟨i, hi, hp⟩
    exact ⟨i, hi.trans hbc, hp⟩
  have hcap : ∀ p ∈ s, ∃ b < t, p ∈ Y b := by
    intro p hp
    rcases hs hp with hl | ⟨k, hk⟩
    · exact ⟨_, hv.1 0, Or.inl hl⟩
    · have hk' : e t k ∈ Iio t := ht.symm ▸ mem_range_self k
      exact ⟨e t k, hk', Or.inr ⟨_, le_rfl, hk⟩⟩
  obtain ⟨j, hj⟩ := capture hv Y hm s hcap
  have hqN : N (q (v j)) = M := (hq _).1
  have hj' := hj.trans (hm (hq (v j)).2)
  have htest := hN (q (v j)) n (hqN.trans_le hn) s hj'
  have hmem : r (q (v j)) ∈ Iio t := hlt j
  rw [ht] at hmem
  obtain ⟨k, hk⟩ := hmem
  exact ⟨k, by rw [row, hk]; exact htest⟩

/-- A family fixed before F is known. Its two parameters are the trace
index and a countable cut in the trace. -/
theorem high_rows (hg : Guessing.{u}) (hd : SmallDom.{u}) :
    ∃ A : Set Row.{u}, #A ≤ ℵ_ (ω + 1) ∧
      ∀ F : Finset Point.{u} → Seq.{u}, ∃ a ∈ A, ∃ N, FitsAbove F a N := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨f, inc, cof⟩ := has_scale hd
  choose e he using enumeration.{u}
  let R (p : Ix.{u} × Ht.{u}) := row (f ∘ C p.1) (e p.2)
  refine ⟨range R, mk_range_le.trans (prod_small ix_card.le ?_), fun F => ?_⟩
  · rw [ht_card, aleph_le_aleph]
    exact le_add_self
  · obtain ⟨d, hd, h⟩ := normal_control f F inc cof
    obtain ⟨i, hi, hsub⟩ := hC d hd
    obtain ⟨t, ht⟩ := tail F _ (trace_control f F hd h hi hsub) e he
    exact ⟨R (i, t), mem_range_self _, ht⟩

end Erdos918.Rows
end
end

-- Rows918.lean
/-!
# Completing the low coordinates in the small cofinality case

At each remaining level, take a cut with a countable cofinal sequence
that accommodates all tests involving the existing entries and earlier
levels. Fix one representative sequence per cut. Only finitely many
such choices per row are needed, in descending order of levels.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918
namespace Rows

private theorem entries_small (a : Row.{u}) : #(entries a) ≤ ℵ₀ := by
  let v (x : ℕ × ℕ) : Point := ⟨x.1, a x.1 x.2⟩
  refine le_aleph0_iff_set_countable.mpr ((countable_range v).mono ?_)
  rintro ⟨n, y⟩ ⟨i, hi⟩
  change a n i = y at hi
  exact ⟨(n, i), by rw [← hi]⟩

private theorem changed (a : Row.{u}) (n : ℕ) (c : ℕ → Level n) :
    entries (update a n c) ⊆ entries a ∪ Sigma.mk n '' range c := by
  rintro ⟨m, y⟩ ⟨i, hi⟩
  change update a n c m i = y at hi
  by_cases h : m = n
  · subst m
    rw [update_self] at hi
    exact Or.inr ⟨y, ⟨i, hi⟩, rfl⟩
  · rw [update_of_ne h] at hi
    exact Or.inl ⟨i, hi⟩

/-- The choice depends only on the cut, even when many countable
sequences represent the same cut. -/
private theorem representative {n : ℕ} (t : Level.{u} n) :
    ∃ c, (∃ e, Covers e t) → Covers c t := by
  by_cases h : ∃ e, Covers e t
  · exact ⟨h.choose, fun _ => h.choose_spec⟩
  · exact ⟨fun _ => t, fun h' => (h h').elim⟩

/-- Close one more level without disturbing the estimates above it.
At each step of the orbit we can handle all values up to the current
one, since a closed initial segment has size at most ℵₙ. -/
private theorem lower {n : ℕ} (L : Level.{u} n → ℕ → Level n)
    (hL : ∀ t, (∃ e, Covers e t) → Covers (L t) t)
    (F : Finset Point.{u} → Seq.{u}) (a : Row.{u}) (ha : FitsAbove F a (n + 1)) :
    ∃ t, FitsAbove F (update a n (L t)) n := by
  let U (b : Level n) := entries a ∪ Sigma.mk n '' Iic b
  have hU (b : Level n) : #(U b) ≤ ℵ_ (n : Ordinal) :=
    union_small ((entries_small a).trans (aleph0_le_aleph _)) (mk_image_le.trans (closed_init b))
  choose r hr using fun b => test_bound F n (hU b)
  obtain ⟨t, e, he, hstep⟩ := cut r
  have ht := hL t ⟨e, he⟩
  refine ⟨t, fun m hm s hs => ?_⟩
  rcases hm.eq_or_lt with rfl|hlt
  · let Y (b : Level n) := below n ∪ U b
    have hm : Monotone Y := fun _ _ h =>
      union_subset_union_right _ (union_subset_union_right _ (image_mono (Iic_subset_Iic.mpr h)))
    have hcap : ∀ p ∈ s, ∃ b < t, p ∈ Y b := by
      intro p hp
      rcases hs hp with hl | h
      · exact ⟨_, he.1 0, Or.inl hl⟩
      rcases changed a n (L t) h with ho | ⟨y, ⟨i, rfl⟩, rfl⟩
      · exact ⟨_, he.1 0, Or.inr (Or.inl ho)⟩
      · exact ⟨_, ht.1 i, Or.inr (Or.inr ⟨_, mem_Iic.mpr le_rfl, rfl⟩)⟩
    obtain ⟨j, hj⟩ := capture he Y hm s hcap
    obtain ⟨i, hi⟩ := ht.2 _ (hstep j)
    rw [update_self]
    exact ⟨i, (hr (e j) s hj).trans_le hi⟩
  · have hsub : (s : Set Point) ⊆ below m ∪ entries a := by
      intro p hp
      rcases hs hp with hl | h
      · exact Or.inl hl
      rcases changed a n (L t) h with ho | ⟨y, _, rfl⟩
      · exact Or.inr ho
      · exact Or.inl hlt
    rw [update_of_ne hlt.ne']
    exact ha m hlt s hsub

/-- For a given threshold, finitely many downward extensions preserve
the cardinal bound. Each family here is chosen independently of F. -/
private theorem complete (N : ℕ) (A : Set Row.{u}) (hA : #A ≤ ℵ_ (ω + 1)) :
    ∃ B : Set Row.{u}, #B ≤ ℵ_ (ω + 1) ∧ ∀ F : Finset Point.{u} → Seq.{u},
      (∃ a ∈ A, FitsAbove F a N) → ∃ b ∈ B, Hits b F := by
  induction N generalizing A with
  | zero =>
    refine ⟨A, hA, ?_⟩
    rintro F ⟨a, ha, h⟩
    exact ⟨a, ha, fun s hs n => h n (Nat.zero_le n) s (hs.trans subset_union_right)⟩
  | succ n ih =>
    choose L hL using fun t : Level.{u} n => representative t
    let R (p : A × Level n) : Row := update p.1.val n (L p.2)
    have hc : #(Level.{u} n) ≤ ℵ_ (ω + 1) := by
      rw [level_card, aleph_le_aleph, ← Nat.cast_succ]
      exact ((Ordinal.natCast_lt_omega0 _).trans (lt_add_one _)).le
    obtain ⟨B, hB, h⟩ := ih (range R) (mk_range_le.trans (prod_small hA hc))
    refine ⟨B, hB, ?_⟩
    rintro F ⟨a, ha, hfit⟩
    obtain ⟨t, ht⟩ := lower L hL F a hfit
    exact h F ⟨R (⟨a, ha⟩, t), mem_range_self _, ht⟩

end Rows

/-- A small dominating family and the weak guessing principle yield
a fixed family of at most ℵ_{ω+1} rows meeting all finite tests. -/
theorem rich_of_small (hg : Guessing.{u}) (hd : SmallDom.{u}) : Rich.{u} := by
  obtain ⟨A, hA, h⟩ := Rows.high_rows hg hd
  choose B hB hhit using fun N => Rows.complete N A hA
  refine ⟨⋃ N, B N, ?_, fun F => ?_⟩
  · have hsize := mk_iUnion_le_lift B
    simp only [Cardinal.lift_uzero, mk_nat, Cardinal.lift_aleph0] at hsize
    exact hsize.trans ((mul_le_mul' (aleph0_le_aleph _) (ciSup_le' hB)).trans_eq
      (mul_eq_self (aleph0_le_aleph _)))
  · obtain ⟨a, ha, N, hN⟩ := h F
    obtain ⟨b, hb, hhit⟩ := hhit N F ⟨a, ha, hN⟩
    exact ⟨b, mem_iUnion.mpr ⟨N, hb⟩, hhit⟩

end Erdos918
end
end

-- Variants918.lean
/-!
# The wording about subgraphs

Transferring the upper bound to arbitrary subgraphs. For comparison, the
literal equality in the 1969 printing fails even for induced subgraphs.
The equality variants were already known, see the accompanying NOTICE.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

theorem on_subgraphs {V : Type u} {G : SimpleGraph V}
    (h : ∀ W : Set V, #W ≤ ℵ_ ω → (G.induce W).chromaticCardinal ≤ ℵ₀)
    (H : G.Subgraph) (hH : #H.verts ≤ ℵ_ ω) : H.coe.chromaticCardinal ≤ ℵ₀ := by
  obtain ⟨c⟩ := le_aleph0_iff.mp (h H.verts hH)
  exact le_aleph0_iff.mpr ⟨.mk c (fun e => c.valid (SimpleGraph.induce_adj.mpr (H.adj_sub e)))⟩

/-- With the global colour bound fixed, there is a much larger independent
set than one would get by trying the pigeonhole principle at the singular size. -/
theorem independent {V : Type u} (G : SimpleGraph V)
    (hV : #V = ℵ_ (ω + 1)) (hG : G.chromaticCardinal = ℵ₁) :
    ∃ W : Set V, #W = ℵ_ ω ∧ (G.induce W).chromaticCardinal ≤ 1 := by
  obtain ⟨c⟩ := le_aleph1_iff.mp hG.le
  obtain ⟨e⟩ := Cardinal.eq.mp (ix_card.trans hV.symm)
  let S (i : (ω₁ : Ordinal.{u}).ToType) := {x : Ix | c (e x) = i}
  have hall : IsCofinal (⋃ i, S i) := fun x => ⟨x, mem_iUnion.mpr ⟨c (e x),rfl⟩,le_rfl⟩
  have hk : #((ω₁ : Ordinal.{u}).ToType) < Order.cof Ix.{u} := by
    rw [ix_cof]
    simp
    simpa using (Ordinal.natCast_lt_omega0.{u} 1).le
  obtain ⟨i,hi⟩ := isCofinal_of_isCofinal_iUnion hall hk
  have big : ℵ_ ω ≤ #(S i) := by
    refine le_trans ?_ (Order.cof_le hi)
    rw [ix_cof]
    simp
  obtain ⟨U,hU,hsize⟩ := le_mk_iff_exists_subset.mp big
  have eq (x : e '' U) : c x.val = i := by
    obtain ⟨y,hy,he⟩ := x.property
    rw [← he]
    exact hU hy
  refine ⟨e '' U, (mk_image_eq e.injective).trans hsize, ?_⟩
  let f : (G.induce (e '' U)).Coloring PUnit.{u+1} :=
    .mk (fun _ => PUnit.unit) (fun {x y} h =>
      (c.valid (SimpleGraph.induce_adj.mp h) ((eq x).trans (eq y).symm)).elim)
  exact csInf_le (OrderBot.bddBelow _) ⟨_, mk_punit, ⟨f⟩⟩

theorem erdos_918.variants.eq_aleph_0.parts.ii :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (W : Set V) (_ : #W = ℵ_ ω), (G.induce W).chromaticCardinal = ℵ₀ := by
  rintro ⟨V,G,hV,hG,h⟩
  obtain ⟨W,hW,hd⟩ := independent G hV hG
  exact one_lt_aleph0.not_ge ((h W hW).symm.le.trans hd)

theorem erdos_918.variants.eq_aleph_0_all_subgraphs.parts.ii :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (H : G.Subgraph) (_ : #H.verts = ℵ_ ω), H.coe.chromaticCardinal = ℵ₀ := by
  rintro ⟨V,G,hV,hG,h⟩
  apply erdos_918.variants.eq_aleph_0.parts.ii.{u}
  refine ⟨V,G,hV,hG,fun W hW => ?_⟩
  rw [SimpleGraph.induce_eq_coe_induce_top]
  exact h _ hW

end Erdos918
end
end

-- Solution.lean
/-!
# Countable chromatic incompactness at ℵ_{ω+1}

Theorem 'result' gives a single graph for every cardinality ≤ ℵ_ω.
The two final statements have exactly the types of the induced and
arbitrary subgraph formulations in Formal Conjectures, problem 918(ii).
There is no hypothesis on cardinal arithmetic.
-/

public section

open Cardinal Ordinal
open scoped Cardinal Ordinal
universe u
namespace Erdos918

theorem small_case (hd : SmallDom.{u}) : Goal.{u} :=
  Levels.of_rich (rich_of_small guessing hd)

theorem result :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ H : G.Subgraph, #H.verts ≤ ℵ_ ω → H.coe.chromaticCardinal ≤ ℵ₀ := by
  have h : Goal.{u} := by
    by_cases hd : SmallDom.{u}
    · exact small_case hd
    · exact large_case hd
  obtain ⟨V, G, hV, hG, hs⟩ := h
  exact ⟨V, G, hV, hG, on_subgraphs hs⟩

theorem erdos_918.parts.ii :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (W : Set V) (_ : #W = ℵ_ ω), (G.induce W).chromaticCardinal ≤ ℵ₀ := by
  obtain ⟨V, G, hV, hG, hs⟩ := result.{u}
  refine ⟨V, G, hV, hG, fun W hW => ?_⟩
  rw [SimpleGraph.induce_eq_coe_induce_top]
  exact hs _ hW.le

theorem erdos_918.variants.all_subgraphs.parts.ii :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
    ∀ (H : G.Subgraph) (_ : #H.verts = ℵ_ ω), H.coe.chromaticCardinal ≤ ℵ₀ := by
  obtain ⟨V, G, hV, hG, hs⟩ := result.{u}
  exact ⟨V, G, hV, hG, fun H hH => hs H hH.le⟩

end Erdos918
end

-- Audit918.lean
/-!
# Check the universe-polymorphic statement with the chromatic cardinal unfolded
and derive it again in terms of proper colour functions alone.
-/

public section

open Cardinal Ordinal
open scoped Cardinal Ordinal
universe u

example :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧
      sInf {κ : Cardinal | ∃ (C : Type u) (_ : #C = κ), Nonempty (G.Coloring C)} = ℵ₁ ∧
      ∀ (W : Set V) (_ : #W = ℵ_ ω),
        sInf {κ : Cardinal | ∃ (C : Type u) (_ : #C = κ), Nonempty ((G.induce W).Coloring C)}
        ≤ ℵ₀ := Erdos918.erdos_918.parts.ii

/-- Explicit version, including all subgraphs of every smaller size. -/
theorem Erdos918.direct :
    ∃ (V : Type u) (G : SimpleGraph V), Cardinal.mk V = Cardinal.aleph (Ordinal.omega0 + 1) ∧
      (∃ f : V → (ω₁ : Ordinal.{u}).ToType, ∀ x y, G.Adj x y → f x ≠ f y) ∧
      (∀ f : V → ℕ, ∃ x y, G.Adj x y ∧ f x = f y) ∧
      ∀ H : G.Subgraph, Cardinal.mk H.verts ≤ Cardinal.aleph Ordinal.omega0 →
        ∃ f : H.verts → ℕ, ∀ x y : H.verts, H.Adj x y → f x ≠ f y := by
  obtain ⟨V,G,hv,hg,hs⟩ := Erdos918.result.{u}
  obtain ⟨⟨f⟩,hn⟩ := Erdos918.eq_aleph1_iff.mp hg
  refine ⟨V,G,hv,⟨f,fun _ _ h => f.valid h⟩,?_,?_⟩
  · intro g
    by_contra! he
    exact hn ⟨.mk g fun {x y} e => he x y e⟩
  · intro H hH
    obtain ⟨c⟩ := Erdos918.le_aleph0_iff.mp (hs H hH)
    exact ⟨c, fun _ _ e => c.valid e⟩

#print axioms Erdos918.erdos_918.parts.ii
#print axioms Erdos918.erdos_918.variants.all_subgraphs.parts.ii
#print axioms Erdos918.result
#print axioms Erdos918.direct
#print axioms Erdos918.small_case
#print axioms Erdos918.large_case
#print axioms Erdos918.erdos_918.variants.eq_aleph_0.parts.ii
#print axioms Erdos918.erdos_918.variants.eq_aleph_0_all_subgraphs.parts.ii
end
