module

public import Graph919

/-!
# Coloring a small vertex set
Below a fixed bound on the rows, assign each point a countable threshold.
A vertex either lies completely below its height or has a witness position.
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos919

theorem thresholds (a : Ix.{u}) :
    ∃ h : Ix.{u} → Ht.{u}, ∀ z y : Ix.{u}, z < y → y < a →
      idx y z < h y ∨ idx y z < h z := by
  let f : Ix.{u} → Ix.{u} → Ht.{u} := fun x y => max (idx x y) (idx y x)
  have h (x : Ix.{u}) := bound_ht ((pts_count (a, idx a x)).image (f x))
  choose t ht using h
  refine ⟨t, ?_⟩
  intro z y hzy hya
  have hza := hzy.trans hya
  have hd : idx a z ≠ idx a y := fun he => hzy.ne (idx_inj hza hya he)
  rcases lt_or_gt_of_ne hd with hlt | hlt
  · have hz : z ∈ pts (a, idx a y) := ⟨hza, hlt⟩
    exact Or.inl ((le_max_left _ _).trans_lt (ht y _ (mem_image_of_mem (f y) hz)))
  · have hy : y ∈ pts (a, idx a z) := ⟨hya, hlt⟩
    exact Or.inr ((le_max_right _ _).trans_lt (ht z _ (mem_image_of_mem (f z) hy)))

theorem label_exists (t : Ht.{u}) : ∃ j : Ht.{u} → ℕ, InjOn j (Iic t) := by
  classical
  obtain ⟨s, hs⟩ := exists_gt t
  have : Countable (Iic t) := countable_coe_iff.mpr
    ((ht_init s).mono (Iic_subset_Iio.mpr hs))
  obtain ⟨j, hj⟩ := Countable.exists_injective_nat (Iic t)
  refine ⟨fun c => if h : c ≤ t then j ⟨c,h⟩ else 0, ?_⟩
  intro c hc d hd he
  change c ≤ t at hc
  change d ≤ t at hd
  simp only [hc, hd, ↓reduceDIte] at he
  exact congrArg Subtype.val (hj he)

def lab (t : Ht.{u}) := (label_exists t).choose

/-- Positions carrying a one through position i, inclusive. -/
def bits (p : Ht.{u}) (i : ℕ) :=
  (Finset.range (i+1)).filter fun n => tag p n = true

theorem same_bits {p q : Ht.{u}} {i l : ℕ}
    (h : bits p i = bits q i) (hl : tag p l ≠ tag q l) : i < l := by
  by_contra! hi
  have hmem : l ∈ bits p i ↔ l ∈ bits q i := by rw [h]
  have hb := Nat.lt_succ_of_le hi
  simp only [bits, Finset.mem_filter, Finset.mem_range, hb, true_and] at hmem
  exact hl (Bool.eq_iff_iff.mpr hmem)

abbrev Ink := Option (ℕ × Finset ℕ × ℕ)

def Valid (h : Ix.{u} → Ht.{u}) (v : Vertex.{u}) : Ink → Prop
  | none => ∀ i, h (entry v.1 i) < v.1.2
  | some (i, b, n) =>
      v.1.2 ≤ h (entry v.1 i) ∧ b = bits v.2 i ∧
      n = lab (h (entry v.1 i)) v.1.2

theorem valid_exists (h : Ix.{u} → Ht.{u}) (v : Vertex.{u}) :
    ∃ k, Valid h v k := by
  by_cases e : ∀ i, h (entry v.1 i) < v.1.2
  · exact ⟨none, e⟩
  · push Not at e
    obtain ⟨i, hi⟩ := e
    exact ⟨some (i, bits v.2 i, lab (h (entry v.1 i)) v.1.2), hi, rfl, rfl⟩

theorem step_different {v w : Vertex.{u}} {a : Ix.{u}} {h : Ix.{u} → Ht.{u}}
    (ht : ∀ z y : Ix.{u}, z < y → y < a → idx y z < h y ∨ idx y z < h z)
    (hw : w.1.1 < a) (e : Step v w) (k : Ink) (hv' : Valid h v k)
    (hw' : Valid h w k) : False := by
  rcases k with _ | ⟨i,b,n⟩
  · apply e.outside
    obtain ⟨y, hy, above⟩ := e.above
    intro z hz
    have hzy := above z hz
    have hz' : h z < v.1.2 := by
      obtain ⟨j, rfl⟩ := (entries e.left ▸ hz : z ∈ range (entry v.1))
      exact hv' j
    have hy' : h y < w.1.2 := by
      obtain ⟨j, rfl⟩ := (entries e.right ▸ hy : y ∈ range (entry w.1))
      exact hw' j
    apply e.right.2 y hy z hzy
    exact (ht z y hzy (hy.1.trans hw)).elim (fun l => l.trans hy')
      (fun l => l.trans (hz'.trans e.higher))
  · obtain ⟨l, hl, initial⟩ := e.bit
    obtain ⟨hv, hbits, hn⟩ := hv'
    obtain ⟨hw, hbits', hn'⟩ := hw'
    have he := initial i (same_bits (hbits.symm.trans hbits') hl)
    rw [he] at hv hn
    have heq := (label_exists (h (entry w.1 i))).choose_spec
    exact e.higher.ne (heq hv hw (hn.symm.trans hn'))

theorem graph_small (W : Set Vertex.{u}) (hW : #W ≤ ℵ₁) :
    (graph.induce W).chromaticCardinal ≤ ℵ₀ := by
  obtain ⟨a, ha⟩ := bound_ix
    ((mk_image_le (f := fun v : Vertex.{u} => v.1.1)).trans hW)
  obtain ⟨h, ht⟩ := thresholds a
  choose paint hp using valid_exists h
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat Ink
  apply le_aleph0_iff.mpr
  refine ⟨.mk (fun v => f (paint v.val)) ?_⟩
  intro v w he eq
  have hvw := hf eq
  have below (v : W) := ha _ (mem_image_of_mem (fun v : Vertex.{u} => v.1.1) v.property)
  rcases SimpleGraph.induce_adj.mp he with e | e
  · exact step_different ht (below w) e _ (hp v.val) (hvw.symm ▸ hp w.val)
  · exact step_different ht (below v) e _ (hp w.val) (hvw ▸ hp v.val)

end Erdos919
