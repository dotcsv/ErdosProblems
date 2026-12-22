module

public import Data918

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
