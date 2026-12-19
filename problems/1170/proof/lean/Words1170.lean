import Interfaces1170

/-!
# Finite words below the second uncountable cardinal

At row `t` embed its predecessors into `K` in any order. For each `a < t`
choose the lowest numbered predecessor `d ≥ a`, read the word at `(d,a)`
and append the number of `d`. Reading on the diagonal gives the empty word.

We express comparison by countably many possible right endpoints of closed
intervals. The closed endpoint includes the case `a = d`. For a countable
tower of rows we take the least available endpoint above or equal to each
point, which permits simultaneous comparison without intersecting countably
many large sets.
-/

open Set Cardinal Ordinal
noncomputable section
namespace Erdos1170
namespace WordConstruction

/-! ## Closure of the small sets and countable pigeonhole -/

private theorem thinSmall {S : Set L} (h : Thin S) : Small S :=
  ⟨fun _ => S, fun _ => h, fun _ ha => mem_iUnion.mpr ⟨0, ha⟩⟩

private theorem countableSmall {S : Set L} (h : S.Countable) : Small S :=
  thinSmall fun _ _ => h.mono inter_subset_left

private theorem smallCover {ι : Type} [Countable ι] {S : Set L} (U : ι → Set L)
    (hU : ∀ i, Small (U i)) (hS : ∀ a ∈ S, ∃ i, a ∈ U i) : Small S := by
  classical
  unfold Small at hU
  choose D hD hsub using hU
  let F := fun p : ι × ℕ => D p.1 p.2
  obtain ⟨V, hV⟩ := ((countable_range F).insert ∅).exists_eq_range (by simp)
  refine ⟨V, fun n => ?_, fun a ha => ?_⟩
  · have hf : V n ∈ insert ∅ (range F) := hV.symm ▸ mem_range_self n
    rcases hf with he | ⟨p, hp⟩
    · rw [he]
      exact fun _ h => h.elim
    · rw [← hp]
      exact hD p.1 p.2
  · obtain ⟨i, hi⟩ := hS a ha
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hsub i hi)
    have hm : F (i, n) ∈ range V := hV ▸ mem_insert_of_mem ∅ (mem_range_self (i, n))
    obtain ⟨j, hj⟩ := hm
    exact mem_iUnion.mpr ⟨j, hj.symm ▸ hn⟩

private theorem smallUnion {S R : Set L} (hs : Small S) (hr : Small R) : Small (S ∪ R) := by
  apply smallCover (fun b : Bool => if b then S else R)
  · intro b
    cases b
    · exact hr
    · exact hs
  · rintro a (ha | ha)
    · exact ⟨true, ha⟩
    · exact ⟨false, ha⟩

private theorem pickLarge {ι : Type} [Countable ι] {S : Set L} (hS : ¬Small S)
    (P : L → ι → Prop) (hP : ∀ a ∈ S, ∃ i, P a i) :
    ∃ i, ¬Small {a ∈ S | P a i} := by
  by_contra! h
  apply hS
  apply smallCover (fun i => {a ∈ S | P a i}) h
  intro a ha
  obtain ⟨i, hi⟩ := hP a ha
  exact ⟨i, ha, hi⟩

private theorem largeNonempty {S : Set L} (hS : ¬Small S) : S.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h] at hS
  exact hS (countableSmall countable_empty)

/-! ## Numbering the predecessors and selecting a pivot -/

private theorem countableInitial (y : K) : (Iic y).Countable := by
  have h := (typein_lt_self y).trans_eq (ord_aleph (1 : Ordinal.{0})).symm
  rw [lt_ord, card_typein] at h
  rw [← Iio_union_right]
  exact (le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp h)).union (countable_singleton y)

private def key (t : L) : Iio t ↪ K := by
  have h := (typein_lt_self t).trans_eq (ord_aleph (2 : Ordinal.{0})).symm
  rw [lt_ord, card_typein] at h
  have he : aleph.{0} 2 = Order.succ ℵ₁ := by rw [succ_aleph, one_add_one_eq_two]
  rw [he, Order.lt_succ_iff] at h
  have hK : #K = ℵ₁ := by rw [K, mk_toType, card_omega]
  exact Classical.choice ((Cardinal.le_def _ _).mp (h.trans_eq hK.symm))

private theorem keyWF (t : L) : WellFounded (fun a b : Iio t => key t a < key t b) :=
  InvImage.wf (key t) (wellFounded_lt : WellFounded (fun a b : K => a < b))

private def pivot (t a : L) (ha : a < t) : Iio t :=
  (keyWF t).min {d : Iio t | a ≤ d.1} ⟨⟨a, ha⟩, show a ≤ a from le_rfl⟩

private theorem pivot_ge {t a : L} (ha : a < t) : a ≤ (pivot t a ha).1 :=
  (keyWF t).min_mem {d : Iio t | a ≤ d.1} ⟨⟨a, ha⟩, show a ≤ a from le_rfl⟩

private theorem pivot_min {t a : L} (ha : a < t) (d : Iio t) (hd : a ≤ d.1) :
    key t (pivot t a ha) ≤ key t d :=
  le_of_not_gt ((keyWF t).not_lt_min {d : Iio t | a ≤ d.1} (x := d) hd)

private theorem pivot_mono {t a r : L} (ha : a < t) (hr : r < t) (har : a ≤ r) :
    key t (pivot t a ha) ≤ key t (pivot t r hr) :=
  pivot_min ha _ (har.trans (pivot_ge hr))

private theorem pivot_stable {t a r : L} (ha : a < t) (hr : r < t) (har : a ≤ r)
    (hrd : r ≤ (pivot t a ha).1) : pivot t r hr = pivot t a ha :=
  (key t).injective (le_antisymm (pivot_min hr _ hrd) (pivot_mono ha hr har))

/-! ## Recursion and the low-letter bound -/

private def step (t : L) (prev : ∀ d : L, d < t → L → List K) (a : L) : List K :=
  if ha : a < t then
    let d := pivot t a ha
    prev d.1 d.2 a ++ [key t d]
  else []

private def word : L → L → List K :=
  wellFounded_lt.fix (C := fun _ : L => L → List K) step

private theorem word_eq {t a : L} (ha : a < t) :
    word t a = word (pivot t a ha).1 a ++ [key t (pivot t a ha)] := by
  have ht : word t = step t (fun d _ => word d) :=
    WellFounded.fix_eq (C := fun _ : L => L → List K) wellFounded_lt step t
  rw [ht]
  simp only [step, dif_pos ha]

private theorem final_mem {t a : L} (ha : a < t) :
    key t (pivot t a ha) ∈ word t a := by
  rw [word_eq ha]
  exact List.mem_append_right _ (List.mem_singleton_self _)

private theorem prev_mem {t a : L} (ha : a < t) {v : K}
    (hv : v ∈ word (pivot t a ha).1 a) : v ∈ word t a := by
  rw [word_eq ha]
  exact List.mem_append_left _ hv

private theorem low (t : L) (b : K) :
    {a : L | a < t ∧ ∀ v ∈ word t a, v ≤ b}.Countable := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    haveI := ((countableInitial b).preimage (key t).injective).to_subtype
    let U := fun d : (key t ⁻¹' Iic b) =>
      {a : L | a < d.1.1 ∧ ∀ v ∈ word d.1.1 a, v ≤ b} ∪ {d.1.1}
    have hu : ∀ d, (U d).Countable :=
      fun d => (ih d.1.1 d.1.2).union (countable_singleton _)
    apply Set.Countable.mono _ (countable_iUnion hu)
    rintro a ⟨hat, ha⟩
    refine mem_iUnion.mpr ⟨⟨pivot t a hat, ha _ (final_mem hat)⟩, ?_⟩
    rcases (pivot_ge hat).eq_or_lt with he | hlt
    · exact Or.inr he
    · exact Or.inl ⟨hlt, fun v hv => ha v (prev_mem hat hv)⟩


/-! ## A repeated letter above any prescribed bound -/

/-- If all high letters occur on only countably many points, the set is small.
Low pivots contribute countably many recursive pieces and their endpoints.
The high pivots together contribute one thin set, by monotonicity. -/
private theorem small_of_high (t : L) (b : K) (S : Set L)
    (hbelow : ∀ a ∈ S, a < t)
    (hh : ∀ v, b ≤ v → {a ∈ S | v ∈ word t a}.Countable) : Small S := by
  induction t using WellFoundedLT.induction generalizing S with
  | ind t ih =>
    let H := {a ∈ S | ∃ h : a < t, b ≤ key t (pivot t a h)}
    have hH : Thin H := by
      rintro a ⟨_, hat, _⟩
      let m := key t (pivot t a hat)
      haveI := (countableInitial m).to_subtype
      let U := fun v : Iic m => {r ∈ S | b ≤ v.1 ∧ v.1 ∈ word t r}
      have hc : ∀ v, (U v).Countable := by
        intro v
        by_cases hv : b ≤ v.1
        · apply Set.Countable.mono _ (hh v.1 hv)
          rintro r ⟨hr, _, hm⟩
          exact ⟨hr, hm⟩
        · exact countable_empty.mono (fun _ hr => (hv hr.2.1).elim)
      apply Set.Countable.mono _ (countable_iUnion hc)
      rintro r ⟨⟨hr, hrt, hb⟩, hra⟩
      exact mem_iUnion.mpr ⟨⟨_, pivot_mono hrt hat (mem_Iio.mp hra).le⟩, hr, hb, final_mem hrt⟩
    haveI := ((countableInitial b).preimage (key t).injective).to_subtype
    let D := fun d : (key t ⁻¹' Iic b) =>
      {a ∈ S | a < d.1.1 ∧ ∀ v ∈ word d.1.1 a, v ∈ word t a}
    have hd : ∀ d, Small (D d ∪ {d.1.1}) := by
      intro d
      apply smallUnion _ (countableSmall (countable_singleton _))
      apply ih d.1.1 d.1.2 (D d) (fun _ ha => ha.2.1)
      intro v hv
      apply Set.Countable.mono _ (hh v hv)
      rintro a ⟨ha, hv'⟩
      exact ⟨ha.1, ha.2.2 v hv'⟩
    let R := S \ H
    have hR : Small R := by
      apply smallCover (fun d => D d ∪ {d.1.1}) hd
      rintro a ⟨ha, hn⟩
      have hat := hbelow a ha
      have hv : key t (pivot t a hat) ≤ b :=
        le_of_not_gt fun h => hn ⟨ha, hat, h.le⟩
      refine ⟨⟨pivot t a hat, hv⟩, ?_⟩
      rcases (pivot_ge hat).eq_or_lt with he | hlt
      · exact Or.inr he
      · exact Or.inl ⟨ha, hlt, fun _ h => prev_mem hat h⟩
    have he : S = H ∪ R := by
      ext a
      constructor
      · intro ha
        by_cases hat : a ∈ H
        · exact Or.inl hat
        · exact Or.inr ⟨ha, hat⟩
      · rintro (h | h) <;> exact h.1
    rw [he]
    exact smallUnion (thinSmall hH) hR

private theorem large (t : L) (S : Set L) (hS : ¬Small S) (ht : ∀ a ∈ S, a < t)
    (b : K) : ∃ v, b ≤ v ∧ ¬{a ∈ S | v ∈ word t a}.Countable := by
  by_contra! h
  exact hS (small_of_high t b S ht h)


/-! ## Comparison on intervals -/

private def Agree (s t a r : L) : Prop :=
  ∃ u v : List K, ∀ z : L, a ≤ z → z ≤ r →
    ∃ p : List K, word s z = p ++ u ∧ word t z = p ++ v

private def Comparable (s t : L) : Prop :=
  ∃ E : Set L, E.Countable ∧ ∀ a : L, a ≤ s → a ≤ t →
    ∃ r ∈ E, a ≤ r ∧ r ≤ s ∧ r ≤ t ∧ Agree s t a r

private theorem comparable_symm {s t : L} (h : Comparable s t) : Comparable t s := by
  obtain ⟨E, hE, h⟩ := h
  refine ⟨E, hE, fun a hat has => ?_⟩
  obtain ⟨r, hr, har, hrs, hrt, u, v, hu⟩ := h a has hat
  refine ⟨r, hr, har, hrt, hrs, v, u, fun z haz hzr => ?_⟩
  obtain ⟨p, hp, hq⟩ := hu z haz hzr
  exact ⟨p, hq, hp⟩

private theorem comparable_self (s : L) : Comparable s s := by
  refine ⟨{s}, countable_singleton _, fun a has _ =>
    ⟨s, rfl, has, le_rfl, le_rfl, [], [], fun z _ _ => ?_⟩⟩
  exact ⟨word s z, (List.append_nil _).symm, (List.append_nil _).symm⟩

private theorem compare (t : L) (s : L) (hst : s ≤ t) : Comparable s t := by
  induction t using WellFoundedLT.induction generalizing s with
  | ind t ih =>
    rcases hst.eq_or_lt with rfl | hst
    · exact comparable_self _
    let D := key t ⁻¹' Iic (key t ⟨s, hst⟩)
    haveI : Countable D := ((countableInitial _).preimage (key t).injective).to_subtype
    have aux : ∀ d : D, Comparable s d.1.1 := by
      intro d
      rcases le_total s d.1.1 with h | h
      · exact ih d.1.1 d.1.2 s h
      · exact comparable_symm (ih s hst d.1.1 h)
    unfold Comparable at aux
    choose E hE h using aux
    refine ⟨⋃ d, E d, countable_iUnion hE, fun a has _ => ?_⟩
    have hat := has.trans_lt hst
    let d : D := ⟨pivot t a hat, pivot_min hat ⟨s, hst⟩ has⟩
    obtain ⟨r, hr, har, hrs, hrd, u, v, hu⟩ := h d a has (pivot_ge hat)
    refine ⟨r, mem_iUnion.mpr ⟨d, hr⟩, har, hrs, hrs.trans hst.le,
      u, v ++ [key t d.1], fun z haz hzr => ?_⟩
    obtain ⟨p, hps, hpd⟩ := hu z haz hzr
    have hzt := (hzr.trans hrs).trans_lt hst
    have hz : pivot t z hzt = d.1 := pivot_stable hat hzt haz (hzr.trans hrd)
    refine ⟨p, hps, ?_⟩
    rw [word_eq hzt, hz, hpd, List.append_assoc]

private theorem first_le {T : ℕ → ℕ → L} (ht : Tower T) (i j : ℕ) : T 0 0 ≤ T i j := by
  cases i with
  | zero => exact (ht.1 0).monotone (Nat.zero_le j)
  | succ i => exact (ht.2 0 (i+1) (Nat.succ_pos i) 0 j).le


/-! ## A simultaneous comparison on a nonsmall subset -/

private theorem simultaneous (T : ℕ → ℕ → L) (ht : ∀ i j, T 0 0 ≤ T i j) (S : Set L)
    (hS : ¬Small S) (hs : ∀ a ∈ S, a < T 0 0) :
    ∃ A : Set L, A ⊆ S ∧ ¬Small A ∧
      ∀ i j, ∃ u v : List K, ∀ a ∈ A, ∃ p,
        word (T 0 0) a = p ++ u ∧ word (T i j) a = p ++ v := by
  have hc : ∀ i j, Comparable (T 0 0) (T i j) :=
    fun i j => compare _ _ (ht i j)
  unfold Comparable at hc
  choose E hE h using hc
  let U := ⋃ i, ⋃ j, E i j
  have hu : U.Countable := countable_iUnion fun i => countable_iUnion (hE i)
  haveI := hu.to_subtype
  let P := fun a : L => fun r : U => a ≤ r.1 ∧ ∀ i j, Agree (T 0 0) (T i j) a r.1
  have cover : ∀ a ∈ S, ∃ r : U, P a r := by
    intro a ha
    have has := (hs a ha).le
    have hw : (U ∩ Ici a).Nonempty := by
      obtain ⟨r, hr, har, _⟩ := h 0 0 a has has
      exact ⟨r, mem_iUnion₂.mpr ⟨0, 0, hr⟩, har⟩
    let r := wellFounded_lt.min (U ∩ Ici a) hw
    have hr : r ∈ U ∩ Ici a := wellFounded_lt.min_mem _ hw
    refine ⟨⟨r, hr.1⟩, hr.2, fun i j => ?_⟩
    obtain ⟨q, hq, haq, _, _, u, v, hq'⟩ := h i j a has (has.trans (ht i j))
    have hqU : q ∈ U ∩ Ici a := ⟨mem_iUnion₂.mpr ⟨i, j, hq⟩, haq⟩
    have hrq : r ≤ q := wellFounded_lt.min_le hqU
    exact ⟨u, v, fun z haz hzr => hq' z haz (hzr.trans hrq)⟩
  obtain ⟨r, hr⟩ := pickLarge hS P cover
  let A := {a ∈ S | P a r}
  have ha : A.Nonempty := largeNonempty hr
  let a₀ := wellFounded_lt.min A ha
  have ha₀ : a₀ ∈ A := wellFounded_lt.min_mem _ ha
  refine ⟨A, fun _ h => h.1, hr, fun i j => ?_⟩
  obtain ⟨u, v, huv⟩ := ha₀.2.2 i j
  exact ⟨u, v, fun a ha => huv a (wellFounded_lt.min_le ha) ha.2.1⟩

/-- The shortest shared prefix determines one fixed suffix of the base word.
Every longer shared prefix extends it by an initial part of that suffix. -/
private theorem glue {x y p q u v w : List K} {l k : ℕ}
    (hx : x = p ++ u) (hy : y = p ++ v) (hx' : x = q ++ w)
    (hp : p.length = k) (hq : q.length = l) (hlk : l ≤ k) :
    y = x.take l ++ (w.take (k-l) ++ v) := by
  have ht : x.take k = p := by rw [hx, ← hp, List.take_left]
  have hd : x.drop l = w := by rw [hx', ← hq, List.drop_left]
  have hp' : p = x.take l ++ w.take (k-l) := by
    rw [← ht, ← hd, ← List.drop_take]
    have hk : (x.take k).take l = x.take l := by
      rw [List.take_take, min_eq_left hlk]
    conv_rhs => lhs; rw [← hk]
    exact (List.take_append_drop _ _).symm
  rw [hy, hp', List.append_assoc]


private theorem joint (T : ℕ → ℕ → L) (ht : ∀ i j, T 0 0 ≤ T i j) (S : Set L)
    (hS : ¬Small S) (hs : ∀ a ∈ S, a < T 0 0) :
    ∃ A : Set L, A ⊆ S ∧ ¬Small A ∧
      ∃ (P : L → List K) (R : ℕ → ℕ → List K) (l : ℕ),
        ∀ a ∈ A, (P a).length = l ∧ ∀ i j, word (T i j) a = P a ++ R i j := by
  obtain ⟨B, hBS, hB, h⟩ := simultaneous T ht S hS hs
  choose u v huv using h
  obtain ⟨n, hn⟩ := pickLarge hB (fun a n => (word (T 0 0) a).length = n)
    (fun _ _ => ⟨_, rfl⟩)
  let A := {a ∈ B | (word (T 0 0) a).length = n}
  let k := fun i j => n - (u i j).length
  have hp : ∀ a ∈ A, ∀ i j, ∃ p : List K,
      word (T 0 0) a = p ++ u i j ∧ word (T i j) a = p ++ v i j ∧ p.length = k i j := by
    intro a ha i j
    obtain ⟨p, hp, hq⟩ := huv i j a ha.1
    refine ⟨p, hp, hq, ?_⟩
    dsimp [k]
    rw [← ha.2, hp, List.length_append, Nat.add_sub_cancel]
  let C := {r : ℕ | ∃ i j, k i j = r}
  have hC : C.Nonempty := ⟨k 0 0, 0, 0, rfl⟩
  let l := wellFounded_lt.min C hC
  have hl : l ∈ C := wellFounded_lt.min_mem _ hC
  obtain ⟨i₀, j₀, h₀⟩ := hl
  refine ⟨A, fun a ha => hBS ha.1, hn, fun a => (word (T 0 0) a).take l,
    fun i j => (u i₀ j₀).take (k i j - l) ++ v i j, l, fun a ha => ?_⟩
  obtain ⟨q, hx', _, hq⟩ := hp a ha i₀ j₀
  have hql := hq.trans h₀
  constructor
  · rw [List.length_take, hx', List.length_append, hql, min_eq_left (Nat.le_add_right _ _)]
  · intro i j
    obtain ⟨p, hx, hy, hp⟩ := hp a ha i j
    have hk : k i j ∈ C := ⟨i, j, rfl⟩
    exact glue hx hy hx' hp hql (wellFounded_lt.min_le hk)

end WordConstruction

/-- The constructed word system, with the interface used in the colouring. -/
def canonicalWords : Words :=
  ⟨WordConstruction.word, WordConstruction.low, WordConstruction.large,
    fun T ht => WordConstruction.joint T (WordConstruction.first_le ht)⟩

/-- In ZFC the word system exists without any hypothesis on the continuum. -/
theorem words_exist : Nonempty Words := ⟨canonicalWords⟩

/-- Lemma 3 for any nonempty countable family of columns. The general
simultaneous comparison only needs a distinguished least column. -/
theorem joint_countable (H T : Set L) (hH : ¬ Small H) (ht : T.Countable)
    (hne : T.Nonempty) (sep : ∀ a ∈ H, ∀ t ∈ T, a < t) :
    ∃ A : Set L, A ⊆ H ∧ ¬ Small A ∧
      ∃ P R : L → List K, ∀ a ∈ A, ∀ t ∈ T, canonicalWords.x t a = P a ++ R t := by
  classical
  let b := wellFounded_lt.min T hne
  have hb : b ∈ T := wellFounded_lt.min_mem _ hne
  obtain ⟨e, he⟩ := ht.exists_eq_range hne
  let t : ℕ → ℕ → L := fun i _ => Nat.casesOn i b e
  have hmin : ∀ i j, t 0 0 ≤ t i j := by
    intro i j
    cases i with
    | zero => exact le_rfl
    | succ i =>
      have h : e i ∈ T := he.symm ▸ mem_range_self i
      exact wellFounded_lt.min_le h
  obtain ⟨A, sub, ns, P, R, _, h⟩ :=
    WordConstruction.joint t hmin H hH (fun a ha => sep a ha b hb)
  refine ⟨A, sub, ns, P, fun v => R (Function.invFun e v + 1) 0, ?_⟩
  intro a ha v hv
  have hv' : v ∈ Set.range e := he ▸ hv
  have hv'' : t (Function.invFun e v + 1) 0 = v := Function.invFun_eq hv'
  have eq := (h a ha).2 (Function.invFun e v + 1) 0
  rw [hv''] at eq
  exact eq

/-- Lemma 2(iii). The fibres of a monotone map are convex. The range
is countable, and the two terminal words are fixed on each fibre. -/
theorem terminal_partition (s t : L) (hst : s < t) :
    ∃ F : Iio s → L, Monotone F ∧ (Set.range F).Countable ∧
      ∀ r ∈ Set.range F, ∃ u v : List K, ∀ a : Iio s, F a = r →
        ∃ p, canonicalWords.x s a.val = p ++ u ∧ canonicalWords.x t a.val = p ++ v := by
  obtain ⟨E, hc, cmp⟩ := WordConstruction.compare t s hst.le
  have H (a : Iio s) : (E ∩ Ici a.val).Nonempty := by
    obtain ⟨q, hq, haq, _⟩ := cmp a.val a.property.le (a.property.trans hst).le
    exact ⟨q, hq, haq⟩
  let F : Iio s → L := fun a => wellFounded_lt.min _ (H a)
  have mem (a : Iio s) : F a ∈ E ∩ Ici a.val := wellFounded_lt.min_mem _ (H a)
  have mon : Monotone F := by
    intro a b hab
    have hle : a.val ≤ b.val := hab
    exact wellFounded_lt.min_le (show F b ∈ E ∩ Ici a.val from
      ⟨(mem b).1, hle.trans (mem b).2⟩)
  refine ⟨F, mon, hc.mono (Set.range_subset_iff.mpr (fun a => (mem a).1)), ?_⟩
  intro r hr
  let A := {a : Iio s | F a = r}
  have ne : A.Nonempty := hr
  let a := wellFounded_lt.min A ne
  have ha : F a = r := wellFounded_lt.min_mem A ne
  obtain ⟨q, hq, haq, _, _, u, v, agree⟩ := cmp a.val a.property.le (a.property.trans hst).le
  have hq' : F a ≤ q := wellFounded_lt.min_le (show q ∈ E ∩ Ici a.val from ⟨hq, haq⟩)
  refine ⟨u, v, fun z hz => ?_⟩
  have haz : a ≤ z := wellFounded_lt.min_le (show z ∈ A from hz)
  have hzr : z.val ≤ F z := (mem z).2
  exact agree z.val haz (hzr.trans ((hz.trans ha.symm).le.trans hq'))

end Erdos1170
