module

public import Rows1218

/-!
# Free transversals

Formalization by OpenAI Codex. This is the sampling and greedy coloring
argument in the transversal proof of the pair lemma, following Svyable
and Ian Qvist. All cardinal parameters are arbitrary in one universe.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

variable {I X D : Type u} {nu : Cardinal.{u}}

theorem outside {A B : Set X} (h : #B < #A) : ∃ x ∈ A, x ∉ B := by
  by_contra! hn
  exact h.not_ge (mk_le_mk_of_subset hn)

theorem outside_univ {A : Set X} (h : #A < #X) : ∃ x, x ∉ A := by
  obtain ⟨x, _, hx⟩ := outside (h.trans_eq mk_univ.symm)
  exact ⟨x, hx⟩

/-- Samples from different stages do not overlap, and future samples
avoid all earlier forbidden neighborhoods. -/
theorem samples [LinearOrder D] [WellFoundedLT D] (hi : ℵ₀ ≤ nu)
    (hiD : ∀ d : D, #(Iio d) ≤ Order.succ nu) (hs : #I ≤ nu)
    (A : I → Set X) (hA : ∀ i, Order.succ nu < #(A i))
    (B : X → Set X) (hB : ∀ v, #(B v) ≤ nu) :
    ∃ g : D → I → X, (∀ d i, g d i ∈ A i) ∧
      ∀ d e, d < e → ∀ i j, g e j ≠ g d i ∧ g e j ∉ B (g d i) := by
  let avoid (x : X) := insert x (B x)
  have ha (x : X) : #(avoid x) ≤ nu :=
    mk_insert_le.trans ((add_le_add (hB x) le_rfl).trans_eq (add_one_eq hi))
  have step (e : D) (f : (d : D) → d < e → I → X) :
      ∃ h : I → X, (∀ i, h i ∈ A i) ∧
        ∀ d, ∀ hd : d < e, ∀ i j, h j ≠ f d hd i ∧ h j ∉ B (f d hd i) := by
    let U (d : Iio e) := ⋃ i, avoid (f d.val d.property i)
    have hU (d : Iio e) : #(U d) ≤ nu := many_bound hi hs (fun _ => ha _)
    have hu : #(⋃ d, U d) ≤ Order.succ nu :=
      many_bound (hi.trans (Order.le_succ _)) (hiD e) (fun d => (hU d).trans (Order.le_succ _))
    choose h hh using fun i => outside (hu.trans_lt (hA i))
    refine ⟨h, fun i => (hh i).1, fun d hd i j => ?_⟩
    have hn : h j ∉ avoid (f d hd i) := fun hx => (hh j).2
      (mem_iUnion.mpr ⟨⟨d, hd⟩, mem_iUnion.mpr ⟨i, hx⟩⟩)
    exact ⟨fun he => hn (Or.inl he), fun hb => hn (Or.inr hb)⟩
  let F (e : D) (f : (d : D) → d < e → I → X) := (step e f).choose
  let g : D → I → X := wellFounded_lt.fix (C := fun _ => I → X) F
  have he (d : D) : g d = F d (fun e _ => g e) := wellFounded_lt.fix_eq F d
  refine ⟨g, fun d i => ?_, fun d e hde i j => ?_⟩
  · rw [he d]
    exact (step d (fun e _ => g e)).choose_spec.1 i
  · rw [he e]
    exact (step e (fun d _ => g d)).choose_spec.2 d hde i j

/-- A graph whose earlier neighborhoods have size ≤ν has an
independent set of any prescribed size ≤ν, provided |D| > ν⁺. -/
theorem thin_stages [LinearOrder D] [WellFoundedLT D] (hi : ℵ₀ ≤ nu)
    (hd : Order.succ nu < #D) (hs : #I ≤ nu) (B : D → Set D)
    (hB : ∀ d, #(B d) ≤ nu) :
    ∃ f : I ↪ D, ∀ i j, f i < f j → f i ∉ B (f j) := by
  let Y := (Order.succ nu).out
  have hy : #Y = Order.succ nu := mk_out _
  have step (d : D) (g : (e : D) → e < d → Y) :
      ∃ y, ∀ e, ∀ he : e < d, e ∈ B d → y ≠ g e he := by
    let W := B d ∩ Iio d
    let f (e : W) := g e.val e.property.2
    have hw : #W ≤ nu := (mk_le_mk_of_subset inter_subset_left).trans (hB d)
    obtain ⟨y, h⟩ := outside_univ ((card_range_bound (f := f) hw).trans_lt
      ((Order.lt_succ nu).trans_eq hy.symm))
    exact ⟨y, fun e he hb hye => h ⟨⟨e, hb, he⟩, hye.symm⟩⟩
  let F (d : D) (g : (e : D) → e < d → Y) := (step d g).choose
  let c : D → Y := wellFounded_lt.fix (C := fun _ => Y) F
  have sep (d e : D) (h : e < d) (hb : e ∈ B d) : c d ≠ c e := by
    have eq : c d = F d (fun y _ => c y) := wellFounded_lt.fix_eq F d
    rw [eq]
    exact (step d (fun y _ => c y)).choose_spec e h hb
  let A (y : Y) := {d | c d = y}
  have large : ∃ y, #I ≤ #(A y) := by
    by_contra! hn
    have en : (⋃ y, A y) = Set.univ :=
      eq_univ_of_forall fun d => mem_iUnion.mpr ⟨c d, rfl⟩
    have small := many_bound (hi.trans (Order.le_succ _)) hy.le
      (s := A) (fun y => (hn y).le.trans (hs.trans (Order.le_succ _)))
    rw [en, mk_univ] at small
    exact hd.not_ge small
  obtain ⟨y, h⟩ := large
  obtain ⟨f⟩ := (Cardinal.le_def ..).mp h
  let g : I ↪ D := ⟨fun i => (f i).val, fun _ _ he => f.injective (Subtype.ext he)⟩
  exact ⟨g, fun i j hij hb => sep _ _ hij hb
    ((show c (g j) = y from (f j).property).trans (show c (g i) = y from (f i).property).symm)⟩

/-- A free choice of one point per set. -/
theorem transversal (hi : ℵ₀ ≤ nu) (hs : #I ≤ nu)
    (A : I → Set X) (hA : ∀ i, Order.succ nu < #(A i))
    (B : X → Set X) (hB : ∀ v, #(B v) ≤ nu) :
    ∃ h : I → X, (∀ i, h i ∈ A i) ∧ ∀ i j, i ≠ j → h i ∉ B (h j) := by
  let D := (Order.succ (Order.succ nu)).ord.ToType
  have hd : #D = Order.succ (Order.succ nu) := by simp [D]
  have hiD (d : D) : #(Iio d) ≤ Order.succ nu :=
    Order.lt_succ_iff.mp ((mk_Iio_lt d (by simp [D])).trans_eq hd)
  obtain ⟨g, hg, hfree⟩ := samples hi hiD hs A hA B hB
  let U (e : D) := ⋃ j, B (g e j)
  have small (e : D) : #(U e) ≤ nu := many_bound hi hs (fun _ => hB _)
  let Bad (e : D) := {d | ∃ i, g d i ∈ U e}
  have hbad (e : D) : #(Bad e) ≤ nu := by
    choose i hi' using fun d : Bad e => d.property
    let f (d : Bad e) : U e := ⟨g d.val (i d), hi' d⟩
    have hf : Injective f := by
      intro d t he
      have he' : g d.val (i d) = g t.val (i t) := congrArg Subtype.val he
      rcases lt_trichotomy d.val t.val with h|h|h
      · exact ((hfree _ _ h (i d) (i t)).1 he'.symm).elim
      · exact Subtype.ext h
      · exact ((hfree _ _ h (i t) (i d)).1 he').elim
    exact (mk_le_of_injective hf).trans (small e)
  obtain ⟨f, hf⟩ := thin_stages hi ((Order.lt_succ _).trans_eq hd.symm) hs Bad hbad
  refine ⟨fun i => g (f i) i, fun i => hg _ _, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne (f.injective.ne hij) with h|h
  · exact fun hb => hf i j h ⟨i, mem_iUnion.mpr ⟨j, hb⟩⟩
  · exact (hfree _ _ h j i).2

end Erdos1218
