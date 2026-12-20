module

public import Base1168

/-!
# Countable powers from a small dominating family

At each of ω₁ stages we dominate the countable closure under the earlier
downward maps. A common cutoff N and a countable sequence of indices
from one small piece confine the starting points to a set of size at
most ℵ_{N+1}.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal

namespace Erdos1168
namespace Growth

private theorem ix_infinite : ℵ₀ ≤ #Ix := by
  rw [ix_card]
  exact aleph0_le_aleph _

private theorem nat_power (A : Type) : #(ℕ → A) = #A ^ ℵ₀ := by
  simp only [mk_arrow, Cardinal.lift_id, mk_nat]

private theorem union_bound {A I : Type} {κ : Cardinal} (hinf : ℵ₀ ≤ κ)
    (hi : #I ≤ κ) (s : I → Set A) (hs : ∀ i, #(s i) ≤ κ) : #(⋃ i, s i) ≤ κ :=
  (mk_iUnion_le s).trans ((mul_le_mul' hi (ciSup_le' hs)).trans_eq (mul_eq_self hinf))

private theorem cover_bound {A I : Type} (hi : #I ≤ #Ix)
    (s : I → Set A) (hs : ∀ i, #(s i) ≤ #Ix) (h : ∀ x, ∃ i, x ∈ s i) : #A ≤ #Ix := by
  have hu : (univ : Set A) ⊆ ⋃ i, s i := fun x _ => mem_iUnion.mpr (h x)
  rw [← mk_univ]
  exact (mk_le_mk_of_subset hu).trans (union_bound ix_infinite hi s hs)

private def seqs {A : Type} (s : Set A) : Set (ℕ → A) := {z | ∀ i, z i ∈ s}

private theorem seqs_le {A : Type} (s : Set A) : #(seqs s) ≤ #s ^ ℵ₀ := by
  let j (z : seqs s) : ℕ → s := fun i => ⟨z.val i, z.property i⟩
  rw [← nat_power]
  apply mk_le_of_injective (f := j)
  intro z w h
  exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

private theorem bounded_power {A : Type} [LinearOrder A] (ha : #A ≤ #Ix)
    (hc : ℵ₀ < Order.cof A) (hi : ∀ a : A, #(Iio a) ^ ℵ₀ ≤ #Ix) :
    #A ^ ℵ₀ ≤ #Ix := by
  rw [← nat_power]
  refine cover_bound ha (fun a => seqs (Iio a)) (fun a => (seqs_le _).trans (hi a)) ?_
  intro z
  have hz : #(range z) < Order.cof A := mk_range_le.trans_lt (mk_nat.trans_lt hc)
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp (fun h => hz.not_ge (Order.cof_le h))
  exact ⟨b, fun i => hb _ (mem_range_self i)⟩

private theorem finite_power (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) (n : ℕ) :
    (ℵ_ (n : Ordinal)) ^ ℵ₀ ≤ #Ix := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, aleph_zero, aleph0_power_aleph0, ix_card]
    exact hc.le.trans (aleph_le_aleph.mpr (lt_add_one _).le)
  | succ n ih =>
    rw [Nat.cast_succ, ← level_card]
    apply bounded_power
    · rw [level_card, ix_card, aleph_le_aleph, ← Nat.cast_succ]
      exact ((Ordinal.natCast_lt_omega0 _).trans (lt_add_one _)).le
    · rw [level_cof]
      exact aleph0_lt_aleph.mpr (bot_le.trans_lt (lt_add_one _))
    · exact fun a => (power_le_power_right (level_init a)).trans ih

private theorem ground_le_point : (ℵ_ ω : Cardinal.{0}) ≤ #Point := by
  apply Cardinal.ord_le_ord.mp
  rw [ord_aleph, ← apply_omega0_of_isNormal isNormal_omega]
  refine ciSup_le' (fun n => ?_)
  rw [← ord_aleph, Cardinal.ord_le_ord]
  have h : #(Level n) ≤ #Point := mk_le_of_injective (f := Sigma.mk n) sigma_mk_injective
  exact le_trans (aleph_le_aleph.mpr (lt_add_one _).le) ((level_card n).symm.trans_le h)

/-- A countable coloring of the stages has a strictly increasing
sequence of stages of one color. -/
private theorem monochromatic {I : Type} [Countable I] (c : Ht → I) :
    ∃ (k : I) (r : ℕ → Ht), StrictMono r ∧ ∀ j, c (r j) = k := by
  let s (k : I) : Set Ht := {i | c i = k}
  have hall : IsCofinal (⋃ k, s k) := fun i =>
    ⟨i, mem_iUnion.mpr ⟨c i, rfl⟩, le_rfl⟩
  have hsmall : #I < Order.cof Ht :=
    mk_le_aleph0.trans_lt (aleph0_lt_aleph_one.trans_eq ht_cof.symm)
  obtain ⟨k, hk⟩ := isCofinal_of_isCofinal_iUnion hall hsmall
  let := hk.nonempty.to_subtype
  let := hk.noMaxOrder
  obtain ⟨r, hr⟩ := Nat.exists_strictMono (s k)
  exact ⟨k, fun j => (r j).val, fun _ _ h => hr h, fun j => (r j).property⟩

/-- A list of index sequences. It permits repeated indices, so the
dominating family need not be thinned to a scale or reindexed. -/
private theorem index_list (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) :
    ∃ C : Set (ℕ → Ix), #C ≤ #Ix ∧
      ∀ (a : Ht → Ix) (N : Ht → ℕ), ∃ (r : ℕ → Ht) (k : ℕ),
        StrictMono r ∧ (a ∘ r) ∈ C ∧ ∀ j, N (r j) = k := by
  choose S hS hcover using fun b : Ix => small_cover (ix_init b)
  let T (b : Ix) (m : ℕ) : Set Ix := Subtype.val '' S b m
  refine ⟨⋃ b, ⋃ m, seqs (T b m), ?_, ?_⟩
  · apply union_bound ix_infinite le_rfl
    intro b
    apply union_bound ix_infinite (mk_nat.trans_le ix_infinite)
    intro m
    exact (seqs_le _).trans ((power_le_power_right (mk_image_le.trans (hS b m))).trans
      (finite_power hc m))
  · intro a N
    have hs : #(range a) < Order.cof Ix := by
      refine mk_range_le.trans_lt ?_
      rw [ht_card, ix_cof, aleph_lt_aleph]
      exact one_lt_omega0.trans (lt_add_one _)
    obtain ⟨b, hb⟩ := not_isCofinal_iff.mp (fun h => hs.not_ge (Order.cof_le h))
    have hmem (i : Ht) : ∃ m, a i ∈ T b m := by
      let x : Iio b := ⟨a i, hb _ (mem_range_self i)⟩
      obtain ⟨m, hm⟩ := hcover b x
      exact ⟨m, x, hm m le_rfl, rfl⟩
    choose m hm using hmem
    obtain ⟨⟨u, k⟩, r, hr, hcol⟩ := monochromatic (fun i => (m i, N i))
    refine ⟨r, k, hr, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨u, ?_⟩⟩,
      fun j => congrArg Prod.snd (hcol j)⟩
    intro j
    have h : m (r j) = u := congrArg Prod.fst (hcol j)
    rw [← h]
    exact hm (r j)

private def reduction {n : ℕ} (t : Level (n + 1)) : Iio t ↪ Level n :=
  Classical.choice ((Cardinal.le_def ..).mp (by
    exact (level_init t).trans_eq (by rw [level_card, Nat.cast_succ])))

private def lower {n : ℕ} (t x : Level (n + 1)) : Level n :=
  if h : x < t then reduction t ⟨x, h⟩ else Classical.arbitrary _

private theorem lower_inj {n : ℕ} (t : Level (n + 1)) : InjOn (lower t) (Iio t) := by
  intro x hx y hy h
  rw [lower, dite_eq_left (mem_Iio.mp hx), lower, dite_eq_left (mem_Iio.mp hy)] at h
  exact congrArg Subtype.val ((reduction t).injective h)

private def step (f : Seq) : Point → Point
  | ⟨0, x⟩ => ⟨0, x⟩
  | ⟨n + 1, x⟩ => ⟨n, lower (f (n + 1)) x⟩

/-- Points which descend successfully to level N or already lie below it.
The cutoff refers to levels, while the sequence advances at each descent. -/
private def valid (N : ℕ) : (n : ℕ) → (ℕ → Seq) → Set (Level n)
  | 0, _ => univ
  | n + 1, F =>
      if n < N then univ else
        {x | x < F 0 (n + 1) ∧ lower (F 0 (n + 1)) x ∈ valid N n (fun j => F (j + 1))}

private theorem valid_bound (N n : ℕ) (F : ℕ → Seq) : #(valid N n F) ≤ #(Level N) := by
  induction n generalizing F with
  | zero =>
    refine (mk_set_le _).trans ?_
    rw [level_card, level_card, aleph_le_aleph]
    exact add_le_add_left (Nat.cast_le.mpr (Nat.zero_le N)) _
  | succ n ih =>
    by_cases h : n < N
    · refine (mk_set_le _).trans ?_
      rw [level_card, level_card, aleph_le_aleph]
      exact add_le_add_left (Nat.cast_le.mpr (Nat.succ_le_of_lt h)) _
    rw [valid, ite_eq_right h]
    have hinj := (lower_inj (F 0 (n + 1))).mono
      (show {x | x < F 0 (n + 1) ∧ lower (F 0 (n + 1)) x ∈ valid N n (fun j => F (j + 1))}
        ⊆ Iio (F 0 (n + 1)) from fun _ hx => hx.1)
    rw [← mk_image_eq_of_injOn _ _ hinj]
    refine (mk_le_mk_of_subset ?_).trans (ih (fun j => F (j + 1)))
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2

private def pool (N : ℕ) (F : ℕ → Seq) : Set Point :=
  ⋃ n, Sigma.mk n '' valid N n F

private theorem pool_bound (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) (N : ℕ) (F : ℕ → Seq) :
    #(seqs (pool N F)) ≤ #Ix := by
  have h : ℵ₀ ≤ #(Level N) := (aleph0_le_aleph _).trans_eq (level_card N).symm
  have hp : #(pool N F) ≤ #(Level N) :=
    union_bound h (mk_nat.trans_le h) _ (fun n => mk_image_le.trans (valid_bound N n F))
  refine (seqs_le _).trans ((power_le_power_right hp).trans ?_)
  rw [level_card, ← Nat.cast_succ]
  exact finite_power hc (N + 1)

/-- Close the starting points under all finite strings of earlier maps.
Out-of-domain steps may be arbitrary; they only enlarge the closure. -/
private def orbit (z : ℕ → Point) {i : Ht} (g : Iio i → Seq) : Set Point :=
  range (fun p : ℕ × List (Iio i) => p.2.foldl (fun x j => step (g j) x) (z p.1))

private def past (z : ℕ → Point) (f : Ht → Seq) (i : Ht) : Set Point :=
  orbit z (fun j : Iio i => f j.val)

private theorem start_mem (z : ℕ → Point) (f : Ht → Seq) (i : Ht) (j : ℕ) :
    z j ∈ past z f i := ⟨(j, []), rfl⟩

private theorem step_mem {z : ℕ → Point} {f : Ht → Seq} {i k : Ht} {p : Point}
    (hik : i < k) (hp : p ∈ past z f i) : step (f i) p ∈ past z f k := by
  obtain ⟨⟨m, l⟩, rfl⟩ := hp
  let inc : Iio i → Iio k := inclusion (Iio_subset_Iio hik.le)
  refine ⟨(m, l.map inc ++ [⟨i, hik⟩]), ?_⟩
  simp only [List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
  rfl

private theorem stage (D : Ix → Seq) (hd : ∀ g, ∃ a, EventLT g (D a))
    (z : ℕ → Point) (i : Ht) (g : Iio i → Ix) :
    ∃ a : Ix, ∃ N : ℕ, ∀ n ≥ N, ∀ x : Level n,
      (⟨n, x⟩ : Point) ∈ orbit z (D ∘ g) → x < D a n := by
  let := (ht_init i).to_subtype
  have hs : (orbit z (D ∘ g)).Countable := countable_range _
  have hb (n : ℕ) : ∃ t : Level n, ∀ x : Level n,
      (⟨n, x⟩ : Point) ∈ orbit z (D ∘ g) → x < t := by
    have hc : ((@Sigma.mk ℕ Level n) ⁻¹' orbit z (D ∘ g)).Countable :=
      hs.preimage sigma_mk_injective
    exact exists_level_bound ((le_aleph0_iff_set_countable.mpr hc).trans_lt
      (aleph0_lt_aleph.mpr (bot_le.trans_lt (lt_add_one _))))
  choose b hbound using hb
  obtain ⟨a, N, ha⟩ := hd b
  exact ⟨a, N, fun n hn x hx => (hbound n x hx).trans (ha n hn)⟩

/-- At stage i the entire earlier history is countable. -/
private theorem stages (D : Ix → Seq) (hd : ∀ g, ∃ a, EventLT g (D a)) (z : ℕ → Point) :
    ∃ a : Ht → Ix, ∀ i, ∃ N : ℕ, ∀ n ≥ N, ∀ x : Level n,
      (⟨n, x⟩ : Point) ∈ past z (D ∘ a) i → x < D (a i) n := by
  choose J hJ using stage D hd z
  let G (i : Ht) (g : (j : Ht) → j < i → Ix) := J i (fun x => g x.val x.property)
  let a := wellFounded_lt.fix (C := fun _ => Ix) G
  have he (i : Ht) : a i = J i (fun j => a j.val) := wellFounded_lt.fix_eq G i
  refine ⟨a, fun i => ?_⟩
  rw [he i]
  exact hJ i (fun j => a j.val)

/-- Every descent uses a strictly later stage, so its new value is
among the points considered before the next stage. -/
private theorem descend (z : ℕ → Point) (f : Ht → Seq) (r : ℕ → Ht)
    (hr : StrictMono r) (N : ℕ)
    (h : ∀ j, ∀ n ≥ N, ∀ x : Level n, (⟨n, x⟩ : Point) ∈ past z f (r j) → x < f (r j) n)
    (n j : ℕ) (x : Level n) (hx : (⟨n, x⟩ : Point) ∈ past z f (r j)) :
    x ∈ valid N n (fun k => f (r (j + k))) := by
  induction n generalizing j with
  | zero => exact mem_univ _
  | succ n ih =>
    by_cases hn : n < N
    · rw [valid, ite_eq_left hn]
      exact mem_univ _
    rw [valid, ite_eq_right hn]
    have hl := h j _ ((not_lt.mp hn).trans (Nat.le_succ n)) x hx
    refine ⟨hl, ?_⟩
    have hm := step_mem (hr (Nat.lt_succ_self j)) hx
    have ht := ih (j + 1) (lower (f (r j) (n + 1)) x) hm
    simp only [Nat.succ_add] at ht
    exact ht

private theorem point_power (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) (hd : SmallDom) :
    #Point ^ ℵ₀ ≤ #Ix := by
  rw [← nat_power]
  obtain ⟨D, hD⟩ := hd
  obtain ⟨C, hC, hhit⟩ := index_list hc
  refine cover_bound hC (fun a => ⋃ N, seqs (pool N (D ∘ a.val))) ?_ ?_
  · intro a
    apply union_bound ix_infinite (mk_nat.trans_le ix_infinite)
    exact fun N => pool_bound hc N _
  intro z
  obtain ⟨a, ha⟩ := stages D hD z
  choose N hN using ha
  obtain ⟨r, k, hr, hc', hk⟩ := hhit a N
  refine ⟨⟨a ∘ r, hc'⟩, mem_iUnion.mpr ⟨k, ?_⟩⟩
  have h (j : ℕ) : ∀ n ≥ k, ∀ x : Level n,
      (⟨n, x⟩ : Point) ∈ past z (D ∘ a) (r j) → x < D (a (r j)) n := by
    rw [← hk j]
    exact hN (r j)
  intro j
  refine mem_iUnion.mpr ⟨(z j).1, (z j).2, ?_, rfl⟩
  simpa only [Nat.zero_add, Function.comp_def] using
    descend z (D ∘ a) r hr k h _ 0 (z j).2 (start_mem z (D ∘ a) (r 0) j)

end Growth

/-- A family of at most ℵ_{ω+1} countably infinite sets, one of which
is contained in any given uncountable subset of the index ordinal. -/
theorem countable_patterns (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) :
    ∃ C : Set (Set Ix), #C ≤ #Ix ∧ (∀ s ∈ C, #s = ℵ₀) ∧
      ∀ t : Set Ix, ℵ₀ < #t → ∃ s ∈ C, s ⊆ t := by
  obtain ⟨A, hA, hhit⟩ := Growth.index_list hc
  let B := {x ∈ A | Injective x}
  have hb : B ⊆ A := fun _ hx => hx.1
  refine ⟨Set.range '' B, mk_image_le.trans ((mk_le_mk_of_subset hb).trans hA), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (mk_range_eq x hx.2).trans mk_nat
  · intro t ht
    have hh : #Ht ≤ #t := ht_card.trans_le (aleph_one_le_iff.mpr ht)
    obtain ⟨e⟩ := (Cardinal.le_def ..).mp hh
    let a : Ht → Ix := fun i => (e i).val
    have ha : Injective a := Subtype.val_injective.comp e.injective
    obtain ⟨r, _, hr, hmem, _⟩ := hhit a (fun _ => 0)
    refine ⟨range (a ∘ r), ⟨a ∘ r, ⟨hmem, ha.comp hr.injective⟩, rfl⟩, ?_⟩
    exact range_subset_iff.mpr fun i => (e (r i)).property

/-- A dominating family of size at most ℵ_{ω+1} forces closure of
ℵ_{ω+1} under countable powers when the continuum is below ℵ_ω. -/
theorem power_of_smallDom (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) (hd : SmallDom) :
    #(ℕ → Ix) ≤ #Ix := by
  rw [Growth.nat_power]
  apply Growth.bounded_power le_rfl
  · rw [ix_cof]
    exact aleph0_lt_aleph.mpr (bot_le.trans_lt (lt_add_one _))
  · intro a
    exact (power_le_power_right ((ix_init a).trans Growth.ground_le_point)).trans
      (Growth.point_power hc hd)

/-- The corresponding equality at the singular cardinal. The lower
bound uses König's theorem with cofinality ω. -/
theorem ground_power_of_smallDom (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) (hd : SmallDom) :
    (ℵ_ ω : Cardinal.{0}) ^ ℵ₀ = ℵ_ (ω + 1) := by
  apply le_antisymm
  · have hh := power_of_smallDom hc hd
    rw [Growth.nat_power, ix_card] at hh
    exact (power_le_power_right (aleph_le_aleph.mpr (lt_add_one _).le)).trans hh
  · have hh := lt_power_cof_ord (aleph0_le_aleph.{0} ω)
    rw [ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0] at hh
    rw [← succ_aleph]
    exact Order.succ_le_of_lt hh

end Erdos1168
