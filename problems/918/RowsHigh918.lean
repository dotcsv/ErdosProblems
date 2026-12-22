module

public import RowsBounds918
public import RowsNormal918
public import GuessSpec918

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
