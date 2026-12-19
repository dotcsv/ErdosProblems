import Order1170
import Scheme1170
import Words1170

/-!
# Countably many colours on the square of omega two

This argument does not assume CH. A column is labelled by a function on
omega one, and later functions eventually dominate earlier functions.
At the maximum letter of a word, encode the finite graph restricted to
pairs of smaller ordinals. Two prescribed columns already suffice to
distinguish colours on any nonsmall set of rows below them.
-/

open Set Cardinal Ordinal
noncomputable section
namespace Erdos1170
namespace Square

/-! ## Eventual strict growth in ZFC -/

private def index (t : L) : Iio t ↪ K := by
  have h := (typein_lt_self t).trans_eq (ord_aleph (2 : Ordinal.{0})).symm
  have he : aleph.{0} 2 = Order.succ ℵ₁ := by rw [succ_aleph, one_add_one_eq_two]
  rw [lt_ord, card_typein, he, Order.lt_succ_iff] at h
  have hk : #K = ℵ₁ := by rw [K, mk_toType, card_omega]
  exact Classical.choice ((Cardinal.le_def _ _).mp (h.trans_eq hk.symm))

/-- At each coordinate only countably many earlier functions have to be beaten. -/
private theorem step (t : L) (prev : ∀ s : L, s < t → K → K) (y : K) :
    ∃ b : K, ∀ s : Iio t, index t s ≤ y → prev s.1 s.2 y < b := by
  haveI := ((Scheme.countable_initial y).preimage (index t).injective).to_subtype
  obtain ⟨b, hb⟩ := Scheme.upper_bound
    (fun z : (index t ⁻¹' Iic y) => prev z.1.1 z.1.2 y)
  exact ⟨b, fun s hs => hb ⟨s, hs⟩⟩

private theorem labels :
    ∃ f : L → K → K, ∀ s t : L, s < t → ∃ b : K, ∀ y ≥ b, f s y < f t y := by
  let F (t : L) (prev : ∀ s : L, s < t → K → K) (y : K) := (step t prev y).choose
  let f := wellFounded_lt.fix (C := fun _ : L => K → K) F
  refine ⟨f, fun s t hst => ⟨index t ⟨s, hst⟩, fun y hy => ?_⟩⟩
  have ht : f t = F t (fun s _ => f s) :=
    WellFounded.fix_eq (C := fun _ : L => K → K) wellFounded_lt F t
  rw [ht]
  exact (step t (fun s _ => f s) y).choose_spec ⟨s, hst⟩ hy

/-! ## A tower starting with any prescribed pair -/

private theorem bound (u : ℕ → L) : ∃ b : L, ∀ i, u i < b := by
  have h : ¬ IsCofinal (range u) := by
    intro hc
    have hle := (Order.cof_le hc).trans (mk_range_le.trans mk_le_aleph0)
    rw [cof_toType, ← one_add_one_eq_two, cof_omega_add_one] at hle
    exact (aleph0_lt_aleph_one.trans_le
      (Cardinal.aleph_le_aleph.mpr (le_self_add))).not_ge hle
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp h
  exact ⟨b, fun i => hb _ (mem_range_self i)⟩

private theorem tower_pair {s t : L} (hst : s < t) :
    ∃ T : ℕ → ℕ → L, Tower T ∧ T 0 0 = s ∧ T 0 1 = t := by
  letI : NoMaxOrder L := by
    unfold L
    rw [← Cardinal.ord_aleph]
    exact Cardinal.noMaxOrder (aleph0_le_aleph _)
  choose row hrow hzero using fun a : L => Nat.exists_strictMono' a
  let first : ℕ → L := fun n => Nat.casesOn n s (row t)
  have hf : StrictMono first := by
    apply strictMono_nat_of_lt_succ
    intro n
    cases n with
    | zero => exact hst.trans_eq (hzero t).symm
    | succ n => exact hrow t (Nat.lt_succ_self n)
  let T := Nat.rec (motive := fun _ => ℕ → L) first
    (fun _ u => row (bound u).choose)
  have hT (i : ℕ) : StrictMono (T i) := by
    cases i with
    | zero => exact hf
    | succ i => exact hrow _
  have adj (i p q : ℕ) : T i p < T (i + 1) q := by
    have hb := (bound (T i)).choose_spec p
    exact (hb.trans_eq (hzero _).symm).trans_le ((hT (i + 1)).monotone (Nat.zero_le q))
  refine ⟨T, ⟨hT, ?_⟩, rfl, hzero t⟩
  intro i j hij p q
  induction hij with
  | refl => exact adj i p q
  | @step j _ ih => exact ih.trans (adj j q q)

/-! ## Encoding finite graphs -/

private def encode (m : K) : Finset (Iio m × Iio m) ↪ ℕ := by
  haveI := ((Scheme.countable_initial m).mono Iio_subset_Iic_self).to_subtype
  let he := Countable.exists_injective_nat (Finset (Iio m × Iio m))
  exact ⟨he.choose, he.choose_spec⟩

private def graph (m : K) (g : K → K) (A : Finset K) : Finset (Iio m × Iio m) :=
  (A.subtype (fun v => v < m ∧ g v < m)).image
    (fun v => (⟨v.1, v.2.1⟩, ⟨g v.1, v.2.2⟩))

private theorem mem_graph {m : K} {g : K → K} {A : Finset K} {v w : Iio m} :
    (v, w) ∈ graph m g A ↔ v.1 ∈ A ∧ g v.1 = w.1 := by
  unfold graph
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
    have hv : u.1 = v.1 := congrArg Subtype.val (Prod.mk.inj he).1
    have hw : g u.1 = w.1 := congrArg Subtype.val (Prod.mk.inj he).2
    rw [← hv]
    exact ⟨Finset.mem_subtype.mp hu, hw⟩
  · rintro ⟨hv, hw⟩
    have hgm : g v.1 < m := hw.trans_lt w.2
    exact Finset.mem_image.mpr ⟨⟨v.1, v.2, hgm⟩, Finset.mem_subtype.mpr hv,
      Prod.ext rfl (Subtype.ext hw)⟩

private def paint (g : K → K) (A : Finset K) : ℕ :=
  if h : A.Nonempty then
    let m := A.max' h
    encode m (graph m g A)
  else 0

private theorem paint_eq {g : K → K} {A : Finset K} {m : K}
    (hm : m ∈ A) (hA : ∀ v ∈ A, v ≤ m) :
    paint g A = encode m (graph m g A) := by
  have hn : A.Nonempty := ⟨m, hm⟩
  have he := (Finset.max'_eq_iff A hn m).mpr ⟨hm, hA⟩
  unfold paint
  rw [dif_pos hn]
  exact congrArg (fun y => encode y (graph y g A)) he

/-- A shared maximum and one visible disagreement force different codes. -/
private theorem distinguish (g h : K → K) (A B : Finset K) (ξ : K)
    (hξ : ξ ∈ A) (hlt : g ξ < h ξ) (high : ¬∀ v ∈ A, v ≤ max ξ (h ξ))
    (overlap : ∀ v, ξ < v → (v ∈ A ↔ v ∈ B)) :
    paint g A ≠ paint h B := by
  have hn : A.Nonempty := ⟨ξ, hξ⟩
  let m := A.max' hn
  have hm : m ∈ A := A.max'_mem hn
  have hA : ∀ v ∈ A, v ≤ m := fun v hv => Finset.le_max' A v hv
  have hmax : max ξ (h ξ) < m :=
    lt_of_not_ge fun hle => high (fun v hv => (hA v hv).trans hle)
  have hξm : ξ < m := (le_max_left _ _).trans_lt hmax
  have hgm : g ξ < m := hlt.trans ((le_max_right _ _).trans_lt hmax)
  have hm' : m ∈ B := (overlap m hξm).mp hm
  have hB (v : K) (hv : v ∈ B) : v ≤ m := by
    rcases le_or_gt v ξ with hle | hgt
    · exact hle.trans hξm.le
    · exact hA v ((overlap v hgt).mpr hv)
  rw [paint_eq hm hA, paint_eq hm' hB]
  intro he
  have hw : (⟨ξ, hξm⟩, ⟨g ξ, hgm⟩) ∈ graph m g A :=
    mem_graph.mpr ⟨hξ, rfl⟩
  rw [(encode m).injective he] at hw
  exact hlt.ne (mem_graph.mp hw).2.symm

/-- For each pair of columns, the set of earlier rows on which they agree
belongs to the sigma ideal. The auxiliary tower need not lie in either side
of a proposed rectangle. -/
theorem two_columns (W : Words) :
    ∃ c : L → L → ℕ, ∀ s t : L, s < t → ∀ S : Set L, ¬Small S →
      (∀ a ∈ S, a < s) → ∃ a ∈ S, c a s ≠ c a t := by
  obtain ⟨f, grow⟩ := labels
  refine ⟨fun a t => paint (f t) (W.x t a).toFinset, ?_⟩
  intro s t hst S hS below
  obtain ⟨T, ht, hs, he⟩ := tower_pair hst
  obtain ⟨A, sub, ha, P, R, _, eq⟩ := W.joint T ht S hS (by rwa [hs])
  have pair (a : L) (h : a ∈ A) :
      W.x s a = P a ++ R 0 0 ∧ W.x t a = P a ++ R 0 1 := by
    rw [← hs, ← he]
    exact ⟨(eq a h).2 0 0, (eq a h).2 0 1⟩
  let D := (R 0 0).toFinset ∪ (R 0 1).toFinset
  obtain ⟨r, hr⟩ := Scheme.upper_bound (fun v : D => v.val)
  obtain ⟨b, hb⟩ := grow s t hst
  have low : ∀ a ∈ A, a < s := fun a h => below a (sub h)
  obtain ⟨ξ, hξ, big⟩ := W.large s A ha low (max r b)
  have ex : ∃ a ∈ A, ξ ∈ W.x s a ∧ ¬∀ v ∈ W.x s a, v ≤ max ξ (f t ξ) := by
    by_contra! bad
    apply big
    apply (W.low s (max ξ (f t ξ))).mono
    exact fun a h => ⟨low a h.1, fun v hv => bad a h.1 h.2 v hv⟩
  obtain ⟨a, ha', hmem, high⟩ := ex
  refine ⟨a, sub ha', distinguish _ _ _ _ ξ (List.mem_toFinset.mpr hmem)
    (hb ξ (le_of_max_le_right hξ)) ?_ ?_⟩
  · exact fun h => high (fun v hv => h v (List.mem_toFinset.mpr hv))
  · intro v hv
    have hn : v ∉ D := fun h =>
      (hv.not_ge ((hr ⟨v, h⟩).le.trans (le_of_max_le_left hξ)))
    simp only [D, Finset.mem_union, List.mem_toFinset, not_or] at hn
    simp only [(pair a ha').1, (pair a ha').2, List.mem_toFinset, List.mem_append,
      hn.1, hn.2, or_false]

/-! ## Recording the orientation -/

private def oriented (d : L → L → ℕ) (a b : L) : Option (ℕ ⊕ ℕ) :=
  if a < b then some (.inl (d a b))
  else if b < a then some (.inr (d b a))
  else none

private theorem left_iff {d : L → L → ℕ} {a b : L} {z : ℕ} :
    oriented d a b = some (.inl z) ↔ a < b ∧ d a b = z := by
  unfold oriented
  split_ifs <;> simp [*]

private theorem right_iff {d : L → L → ℕ} {a b : L} {z : ℕ} :
    oriented d a b = some (.inr z) ↔ b < a ∧ d b a = z := by
  by_cases h : a < b
  · simp [oriented, h, h.not_gt]
  · by_cases h' : b < a <;> simp [oriented, h, h']

private theorem diagonal {d : L → L → ℕ} {a b : L} (h : oriented d a b = none) : a = b := by
  rcases lt_trichotomy a b with hlt | he | hgt
  · simp [oriented, hlt] at h
  · exact he
  · simp [oriented, hgt, hgt.not_gt] at h

private theorem pair_of_large {X : Set L} (hx : ¬Small X) :
    ∃ s ∈ X, ∃ t ∈ X, s < t := by
  by_contra h
  have ht : Thin X := by
    intro t ht
    refine countable_empty.mono ?_
    exact fun s hs => (h ⟨s, hs.1, t, ht, hs.2⟩).elim
  exact hx ⟨fun _ => X, fun _ => ht, fun _ ha => mem_iUnion.mpr ⟨0, ha⟩⟩

/-- Either orientation of a monochromatic product would give two columns
agreeing on a nonsmall set of earlier rows. -/
theorem no_large_product (W : Words) :
    ∃ c : L → L → ℕ, ∀ X Y : Set L, ¬Small X → ¬Small Y →
      ∀ z : ℕ, ¬∀ a ∈ X, ∀ b ∈ Y, c a b = z := by
  obtain ⟨d, hd⟩ := two_columns W
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Option (ℕ ⊕ ℕ))
  refine ⟨fun a b => e (oriented d a b), ?_⟩
  intro X Y hx hy z all
  obtain ⟨x, hx₀, x', hx₁, hxx⟩ := pair_of_large hx
  obtain ⟨y, hy₀, y', hy₁, hyy⟩ := pair_of_large hy
  have h (a : L) (ha : a ∈ X) (b : L) (hb : b ∈ Y) :
      oriented d a b = oriented d x y :=
    he ((all a ha b hb).trans (all x hx₀ y hy₀).symm)
  cases w : oriented d x y with
  | none =>
    exact hxx.ne ((diagonal w).trans (diagonal ((h x' hx₁ y hy₀).trans w)).symm)
  | some v =>
    cases v with
    | inl k =>
      have hh (a : L) (ha : a ∈ X) (b : L) (hb : b ∈ Y) : a < b ∧ d a b = k :=
        left_iff.mp ((h a ha b hb).trans w)
      obtain ⟨a, ha, ne⟩ := hd y y' hyy X hx (fun a ha => (hh a ha y hy₀).1)
      exact ne ((hh a ha y hy₀).2.trans (hh a ha y' hy₁).2.symm)
    | inr k =>
      have hh (a : L) (ha : a ∈ X) (b : L) (hb : b ∈ Y) : b < a ∧ d b a = k :=
        right_iff.mp ((h a ha b hb).trans w)
      obtain ⟨b, hb, ne⟩ := hd x x' hxx Y hy (fun b hb => (hh x hx₀ b hb).1)
      exact ne ((hh x hx₀ b hb).2.trans (hh x' hx₁ b hb).2.symm)

private theorem nonsmall {X : Set L}
    (hx : typeLT X = Ordinal.omega 1 * Ordinal.omega 1) : ¬Small X := by
  let r := Prod.Lex (α := K) (β := K) (· < ·) (· < ·)
  have htype : Ordinal.type r = typeLT X := by
    unfold r K
    rw [Ordinal.type_prod_lex, Ordinal.type_toType, hx]
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp htype.le
  let H : K → K → L := fun i j => (e (i, j)).val
  have hrow : ∀ i, StrictMono (H i) := fun i _ _ h => e.map_rel_iff.mpr (.right i h)
  have hsep : ∀ i j, i < j → ∀ p q, H i p < H j q :=
    fun _ _ h p q => e.map_rel_iff.mpr (.left p q h)
  rintro ⟨U, hU, hcov⟩
  apply notSmall_blocks1170 H hrow hsep
  refine ⟨U, hU, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact hcov (e p).property

end Square

/-- The countable-colour negative polarized relation for two copies of
the ordinal square of omega one, derived from the word system alone. -/
theorem no_countable_square (W : Words) :
    ∃ c : L → L → ℕ, ∀ X Y : Set L,
      typeLT X = Ordinal.omega 1 * Ordinal.omega 1 →
      typeLT Y = Ordinal.omega 1 * Ordinal.omega 1 →
      ∀ z : ℕ, ¬∀ a ∈ X, ∀ b ∈ Y, c a b = z := by
  obtain ⟨c, hc⟩ := Square.no_large_product W
  exact ⟨c, fun X Y hx hy => hc X Y (Square.nonsmall hx) (Square.nonsmall hy)⟩

/-- The unconditional form, using the constructed word system. -/
theorem no_countable_square_zfc :
    ∃ c : L → L → ℕ, ∀ X Y : Set L,
      typeLT X = Ordinal.omega 1 * Ordinal.omega 1 →
      typeLT Y = Ordinal.omega 1 * Ordinal.omega 1 →
      ∀ z : ℕ, ¬∀ a ∈ X, ∀ b ∈ Y, c a b = z :=
  no_countable_square (Classical.choice words_exist)

end Erdos1170
