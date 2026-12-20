/-
Erdős problem 1218, conditional theorem. DotCSV project.
Developed with OpenAI Codex. Lean 4.37.1 and Mathlib v4.37.1.
Run 'lake env lean --trust=0 -DwarningAsError=true Erdos1218.lean'.
The extra combinatorial hypothesis is essential to the scope of this proof.
Generated from the companion modules by lean/bundle.py.
-/
module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular

-- Walk1218.lean
/-!
# Minimal walks and their ranks

Formalization by OpenAI Codex. Based on the walk of Todorčević, in the
notation of Inamdar and Rinot, *Walks on uncountable ordinals and
non-structure theorems for higher Aronszajn lines*, Definition 4.11.
The level of a club initial segment is determined by its cardinality.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

theorem union_bound {X : Type u} {s t : Set X} {a : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hs : #s ≤ a) (ht : #t ≤ a) : #↥(s ∪ t) ≤ a :=
  (mk_union_le ..).trans ((add_le_add hs ht).trans_eq (add_eq_self ha))

theorem many_bound {X I : Type u} {s : I → Set X} {a : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hi : #I ≤ a) (hs : ∀ i, #(s i) ≤ a) : #(⋃ i, s i) ≤ a :=
  (mk_iUnion_le s).trans ((mul_le_mul' hi (ciSup_le' hs)).trans_eq (mul_eq_self ha))

theorem card_range_bound {X Y : Type u} {f : X → Y} {a : Cardinal.{u}}
    (hx : #X ≤ a) : #(range f) ≤ a := mk_range_le.trans hx

section WellOrder

variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

theorem order_bound {a : Cardinal.{u}} (h : ∀ v : V, #(Iio v) < a) :
    typeLT V ≤ a.ord := by
  by_contra! hn
  obtain ⟨v, hv⟩ := typein_surj LT.lt hn
  exact (lt_ord.mpr (show (typein LT.lt v).card < a by
    rw [card_typein]
    exact h v)).ne hv

theorem part_bound {s : Set V} {a : Cardinal.{u}} (h : ∀ v ∈ s, #↥(s ∩ Iio v) < a) :
    typeLT s ≤ a.ord := by
  apply order_bound
  intro v
  let f : Iio v → ↥(s ∩ Iio v.val) := fun y => ⟨y.1.1, y.1.2, y.2⟩
  have hf : Injective f := fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : ↥(s ∩ Iio v.val) => z.val) he))
  exact (mk_le_of_injective hf).trans_lt (h v.val v.property)

theorem prefix_bound {s : Set V} {a : Cardinal.{u}} (h : typeLT s ≤ a.ord)
    {x : V} (hy : ∃ y ∈ s, x ≤ y) : #↥(s ∩ Iio x) < a := by
  obtain ⟨y, hy, hxy⟩ := hy
  let t : s := ⟨y, hy⟩
  let f : ↥(s ∩ Iio x) → Iio t := fun z => ⟨⟨z.1, z.2.1⟩, lt_of_lt_of_le z.2.2 hxy⟩
  have hf : Injective f := fun _ _ he => Subtype.ext (congrArg (fun a => a.val.val) he)
  refine (mk_le_of_injective hf).trans_lt ?_
  have hlt := lt_ord.mp ((typein_lt_type LT.lt t).trans_le h)
  rw [card_typein] at hlt
  exact hlt

end WellOrder

/-- The rank scale, cofinal in λ. -/
structure Scale (K : Type u) [LinearOrder K] (lam : Cardinal.{u}) where
  m : K → Cardinal.{u}
  mono : Monotone m
  inf : ∀ i, ℵ₀ ≤ m i
  floor : ∀ i, #K ≤ m i
  small : ∀ i, m i < lam
  covers : ∀ a < lam, ∃ i, a ≤ m i

/-- Accumulation at a cut. At the bottom the strict lower interval is empty.
We will only apply the closure clause at nonempty cuts. -/
def Acc {V : Type u} [LinearOrder V] (D : Set V) (d : V) : Prop :=
  ∀ y < d, ∃ x ∈ D, y < x ∧ x < d

/-- A C-sequence on a well-order. The permitted ladders at successors
include the singletons used for minimal walks. -/
structure Ladder (V : Type u) [LinearOrder V] [WellFoundedLT V] (lam : Cardinal.{u}) where
  C : V → Set V
  down : ∀ t, C t ⊆ Iio t
  hits : ∀ t x, x < t → ∃ y ∈ C t, x ≤ y
  closed : ∀ t d, d < t → (∃ x, x < d) → Acc (C t) d → d ∈ C t
  otp : ∀ t, typeLT (C t) ≤ lam.ord

variable {K V : Type u} [LinearOrder K] [WellFoundedLT K] [OrderBot K]
  [LinearOrder V] [WellFoundedLT V] {lam : Cardinal.{u}}

namespace Scale

variable (S : Scale K lam)

omit [OrderBot K] in
theorem has_level {a : Cardinal.{u}} (ha : a < lam) :
    ∃ i, IsLeast {j | a ≤ S.m j} i := by
  obtain ⟨i, hi⟩ := WellFoundedLT.exists_minimal inferInstance {j | a ≤ S.m j} (S.covers a ha)
  exact ⟨i, minimal_iff_isLeast.mp hi⟩

/-- The least upper level. The fallback is never used on a walk. -/
def level (a : Cardinal.{u}) : K :=
  if h : a < lam then (S.has_level h).choose else ⊥

theorem level_le {a : Cardinal.{u}} {i : K} (ha : a ≤ S.m i) : S.level a ≤ i := by
  have h := ha.trans_lt (S.small i)
  rw [level, dite_eq_left h]
  exact (S.has_level h).choose_spec.2 ha

theorem le_level {a : Cardinal.{u}} (ha : a < lam) : a ≤ S.m (S.level a) := by
  rw [level, dite_eq_left ha]
  exact (S.has_level ha).choose_spec.1

theorem level_union {X : Type u} {A B : Set X} (h : #↥(A ∪ B) < lam) :
    S.level #↥(A ∪ B) = max (S.level #A) (S.level #B) := by
  have ha : #A ≤ #↥(A ∪ B) := mk_le_mk_of_subset subset_union_left
  have hb : #B ≤ #↥(A ∪ B) := mk_le_mk_of_subset subset_union_right
  apply le_antisymm
  · exact S.level_le (union_bound (S.inf _)
      ((S.le_level (ha.trans_lt h)).trans (S.mono (le_max_left ..)))
      ((S.le_level (hb.trans_lt h)).trans (S.mono (le_max_right ..))))
  · exact max_le (S.level_le (ha.trans (S.le_level h))) (S.level_le (hb.trans (S.le_level h)))

end Scale

namespace Ladder

variable (L : Ladder V lam)

theorem next_exists {x t : V} (h : x < t) :
    ∃ v, IsLeast (L.C t ∩ Ici x) v := by
  obtain ⟨v, hv⟩ := WellFoundedLT.exists_minimal inferInstance _ (show
    (L.C t ∩ Ici x).Nonempty from by
      obtain ⟨y, hy, hxy⟩ := L.hits t x h
      exact ⟨y, hy, hxy⟩)
  exact ⟨v, minimal_iff_isLeast.mp hv⟩

/-- Next point of the minimal walk from t towards x. -/
def hop {x t : V} (h : x < t) : V := (L.next_exists h).choose

theorem hop_spec {x t : V} (h : x < t) : IsLeast (L.C t ∩ Ici x) (L.hop h) :=
  (L.next_exists h).choose_spec

theorem hop_lt {x t : V} (h : x < t) : L.hop h < t := L.down t (L.hop_spec h).1.1

theorem le_hop {x t : V} (h : x < t) : x ≤ L.hop h := (L.hop_spec h).1.2

theorem initial_lt {x t : V} (h : x < t) : #↥(L.C t ∩ Iio x) < lam :=
  prefix_bound (L.otp t) (L.hits t x h)

theorem initial_hop {x t : V} (h : x < t) :
    L.C t ∩ Iio (L.hop h) = L.C t ∩ Iio x := by
  ext y
  refine ⟨fun hy => ⟨hy.1, ?_⟩, fun hy => ⟨hy.1, lt_of_lt_of_le hy.2 (L.le_hop h)⟩⟩
  exact lt_of_not_ge fun hxy => (not_le_of_gt hy.2) ((L.hop_spec h).2 ⟨hy.1, hxy⟩)

variable (S : Scale K lam)

/-- The maximum level on a minimal walk, including the starting vertex
and excluding the destination. -/
def q (x : V) : V → K :=
  wellFounded_lt.fix (C := fun _ => K) fun t rec =>
    if h : x < t then max (S.level #↥(L.C t ∩ Iio x)) (rec (L.hop h) (L.hop_lt h)) else ⊥

theorem q_step {x t : V} (h : x < t) :
    L.q S x t = max (S.level #↥(L.C t ∩ Iio x)) (L.q S x (L.hop h)) := by
  unfold q
  rw [WellFounded.fix_eq, dite_eq_left h]

theorem q_initial {x t : V} (h : x < t) :
    #↥(L.C t ∩ Iio x) ≤ S.m (L.q S x t) := by
  rw [L.q_step S h]
  exact (S.le_level (L.initial_lt h)).trans (S.mono (le_max_left ..))

/-- A step of low rank lies among the first mᵢ⁺ positions. -/
def steps (i : K) (z : V) : Set V :=
  {v | v ∈ L.C z ∧ #↥(L.C z ∩ Iio v) ≤ S.m i}

omit [WellFoundedLT K] [OrderBot K] in
theorem steps_small (i : K) (z : V) : #(L.steps S i z) ≤ Order.succ (S.m i) := by
  have h : typeLT (L.steps S i z) ≤ (Order.succ (S.m i)).ord := by
    apply part_bound
    intro v hv
    apply Order.lt_succ_iff.mpr
    exact (mk_le_mk_of_subset (show L.steps S i z ∩ Iio v ⊆ L.C z ∩ Iio v from
      fun _ hy => ⟨hy.1.1, hy.2⟩)).trans hv.2
  simpa only [card_type, card_ord] using card_le_card h

/-- The endpoint bound, proved by induction on the starting vertex
instead of explicitly encoding finite lists. -/
theorem column_small (i : K) (z : V) :
    #{x | x ≤ z ∧ L.q S x z ≤ i} ≤ Order.succ (S.m i) := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    let A (v : L.steps S i z) : Set V := {x | x ≤ v.val ∧ L.q S x v.val ≤ i}
    have ha : ℵ₀ ≤ Order.succ (S.m i) := (S.inf i).trans (Order.le_succ _)
    have small : #(⋃ v, A v) ≤ Order.succ (S.m i) :=
      many_bound ha (L.steps_small S i z) fun v => ih v.val (L.down z v.2.1)
    refine (mk_le_mk_of_subset ?_).trans (union_bound ha ?_ small (s := {z}))
    · rintro x ⟨hx, hq⟩
      rcases hx.eq_or_lt with rfl|h
      · exact Or.inl rfl
      · have hv : L.hop h ∈ L.steps S i z := by
          refine ⟨(L.hop_spec h).1.1, ?_⟩
          rw [L.initial_hop h]
          exact (L.q_initial S h).trans (S.mono hq)
        rw [L.q_step S h] at hq
        exact Or.inr (mem_iUnion.mpr ⟨⟨L.hop h, hv⟩, L.le_hop h, (max_le_iff.mp hq).2⟩)
    · rw [mk_singleton]
      exact one_lt_aleph0.le.trans ha

end Ladder
end Erdos1218
end
end

-- Trace1218.lean
/-!
# Stabilization at an internal cut

Formalization by OpenAI Codex. We stop the descending recursion at the
first club accumulating at the cut, or at the cut itself. Equivalence
of traces means agreement strictly above a bounded initial segment.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

variable {K V : Type u} [LinearOrder K] [WellFoundedLT K] [OrderBot K]
  [LinearOrder V] [WellFoundedLT V] {lam : Cardinal.{u}}

namespace Scale

def cap (S : Scale K lam) (a : K) : Cardinal.{u} := ⨆ i : Iio a, S.m i.val

omit [WellFoundedLT K] [OrderBot K] in
theorem le_cap (S : Scale K lam) {i a : K} (h : i < a) : S.m i ≤ S.cap a :=
  le_ciSup (f := fun t : Iio a => S.m t.val) Cardinal.bddAbove_of_small ⟨i, h⟩

end Scale

/-- A cut at the rows below a. -/
def Cut (r : K → V) (a : K) (d : V) : Prop :=
  (∃ y, y < d) ∧ (∀ i < a, r i < d) ∧ ∀ y < d, ∃ i < a, y < r i

/-- A representative on some tail below d. -/
def TailEq (A B : Set V) (d : V) : Prop :=
  ∃ b < d, ∀ y, b < y → y < d → (y ∈ A ↔ y ∈ B)

namespace Ladder

variable (L : Ladder V lam) (S : Scale K lam)

/-- The internal traces required by the diagonal condition. -/
def Represents (R : Set (Set V)) (d top : V) (tau : Cardinal.{u}) : Prop :=
  ∀ t, d < t → t < top → Acc (L.C t) d → #↥(L.C t ∩ Iio d) ≤ tau →
    ∃ D ∈ R, TailEq (L.C t) D d

def Few (mu tau : Cardinal.{u}) (d top : V) : Prop :=
  ∃ R : Set (Set V), #R ≤ mu ∧ L.Represents R d top tau

theorem fixed_step {d t : V} (hdt : d < t) (hn : ¬Acc (L.C t) d) :
    ∃ b < d, ∀ x, b < x → x < d →
      L.q S x t = max (S.level #↥(L.C t ∩ Iio d)) (L.q S x (L.hop hdt)) := by
  unfold Acc at hn
  push Not at hn
  obtain ⟨b, hb, hd⟩ := hn
  refine ⟨b, hb, fun x hbx hxd => ?_⟩
  have hxt := hxd.trans hdt
  have sub (y : V) (hy : y ∈ L.C t) (hxy : x ≤ y) : d ≤ y :=
    hd y hy (hbx.trans_le hxy)
  have parts : L.C t ∩ Iio x = L.C t ∩ Iio d := by
    ext y
    exact ⟨fun hy => ⟨hy.1, lt_trans hy.2 hxd⟩,
      fun hy => ⟨hy.1, lt_of_not_ge fun he => (sub y hy.1 he).not_gt hy.2⟩⟩
  have hops : L.hop hxt = L.hop hdt := by
    apply le_antisymm
    · exact (L.hop_spec hxt).2 ⟨(L.hop_spec hdt).1.1, hxd.le.trans (L.le_hop hdt)⟩
    · have hp := (L.hop_spec hxt).1
      exact (L.hop_spec hdt).2 ⟨hp.1, sub _ hp.1 hp.2⟩
  rw [L.q_step S hxt, hops, parts]

/-- Restricting the walk to a tail below d removes an initial segment
whose contribution to the maximum is constant. -/
theorem decompose {d z : V} (hd : ∃ y, y < d) (hdz : d ≤ z) :
    ∃ t ≤ z, (t = d ∨ d < t ∧ Acc (L.C t) d) ∧
      ∃ b < d, ∃ s : K, ∀ x, b < x → x < d → L.q S x z = max s (L.q S x t) := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    obtain ⟨y, hy⟩ := hd
    rcases hdz.eq_or_lt with he | h
    · exact ⟨z, le_rfl, Or.inl he.symm, y, hy, ⊥, fun _ _ _ => (max_eq_right bot_le).symm⟩
    by_cases ha : Acc (L.C z) d
    · exact ⟨z, le_rfl, Or.inr ⟨h, ha⟩, y, hy, ⊥, fun _ _ _ => (max_eq_right bot_le).symm⟩
    obtain ⟨b, hb, he⟩ := L.fixed_step S h ha
    obtain ⟨t, ht, hcase, c, hc, s, hs⟩ := ih _ (L.hop_lt h) (L.le_hop h)
    refine ⟨t, ht.trans (L.hop_lt h).le, hcase, max b c, max_lt hb hc,
      max (S.level #↥(L.C z ∩ Iio d)) s, ?_⟩
    intro x hbc hx
    rw [he x (max_lt_iff.mp hbc).1 hx, hs x (max_lt_iff.mp hbc).2 hx, max_assoc]

/-- How many bounds are needed at the last vertex of an accumulating walk? -/
theorem trace_bound {a : K} {d z t b : V} {r : K → V} (cut : Cut r a d)
    (hdt : d < t) (hb : b < d)
    (he : ∀ x, b < x → x < d → L.q S x t ≤ L.q S x z)
    (low : ∀ i < a, L.q S (r i) z < a) :
    #↥(L.C t ∩ Iio d) ≤ S.cap a := by
  let I : Set K := {i | i < a ∧ b < r i}
  let A (i : I) := L.C t ∩ Iio (r i.val)
  obtain ⟨j, hj, _⟩ := cut.2.2 b hb
  have hsize : #I ≤ S.cap a := (mk_set_le I).trans ((S.floor j).trans (S.le_cap hj))
  have hbound (i : I) : #(A i) ≤ S.cap a := by
    have hi := cut.2.1 _ i.property.1
    exact (L.q_initial S (hi.trans hdt)).trans ((S.mono (he _ i.property.2 hi)).trans
      (S.le_cap (low _ i.property.1)))
  apply (mk_le_mk_of_subset ?_).trans
    (many_bound ((S.inf j).trans (S.le_cap hj)) hsize hbound)
  intro y hy
  obtain ⟨i, hi, he'⟩ := cut.2.2 (max y b) (max_lt hy.2 hb)
  exact mem_iUnion.mpr ⟨⟨i, hi, (max_lt_iff.mp he').2⟩, hy.1, (max_lt_iff.mp he').1⟩

open Classical in
/-- A deterministic next step from a trace representative. -/
def first (D : Set V) (d x : V) : V :=
  if h : ∃ y, IsLeast (D ∩ Ico x d) y then h.choose else x

theorem from_trace {d t b x : V} {D : Set V} (hdt : d < t) (ha : Acc (L.C t) d)
    (hd : ∀ y, b < y → y < d → (y ∈ L.C t ↔ y ∈ D)) (hbx : b < x) (hxd : x < d) :
    L.q S x t = max (S.level #↥(L.C t ∩ Iic b))
      (max (S.level #↥(D ∩ Ioo b x)) (L.q S x (first D d x))) := by
  have hxt := hxd.trans hdt
  obtain ⟨v, hv, hxv, hvd⟩ := ha x hxd
  have hn := ((L.hop_spec hxt).2 ⟨hv, hxv.le⟩).trans_lt hvd
  have hs : IsLeast (D ∩ Ico x d) (L.hop hxt) := by
    refine ⟨⟨(hd _ (hbx.trans_le (L.le_hop hxt)) hn).mp (L.hop_spec hxt).1.1,
      L.le_hop hxt, hn⟩, ?_⟩
    intro y hy
    exact (L.hop_spec hxt).2 ⟨(hd y (hbx.trans_le hy.2.1) hy.2.2).mpr hy.1, hy.2.1⟩
  have hfirst : first D d x = L.hop hxt := by
    have hp : ∃ y, IsLeast (D ∩ Ico x d) y := ⟨_, hs⟩
    rw [first, dite_eq_left hp]
    exact hp.choose_spec.unique hs
  have hparts : L.C t ∩ Iio x = L.C t ∩ Iic b ∪ D ∩ Ioo b x := by
    ext y
    constructor
    · intro hy
      rcases le_or_gt y b with hyb | hby
      · exact Or.inl ⟨hy.1, hyb⟩
      · exact Or.inr ⟨(hd y hby (lt_trans hy.2 hxd)).mp hy.1, hby, hy.2⟩
    · rintro (hy|hy)
      · exact ⟨hy.1, lt_of_le_of_lt hy.2 hbx⟩
      · exact ⟨(hd _ hy.2.1 (hy.2.2.trans hxd)).mpr hy.1, hy.2.2⟩
  have hsmall := L.initial_lt hxt
  rw [hparts] at hsmall
  rw [L.q_step S hxt, hparts, S.level_union hsmall, hfirst, max_assoc]

/-- Fixed profile for the cut itself (none), or for the next step in
a member of the representative family (some D). -/
def profile {R : Set (Set V)} (d b : V) (D : Option R) (x : V) : K :=
  match D with
  | none => L.q S x d
  | some A => max (S.level #↥(A.val ∩ Ioo b x)) (L.q S x (first A.val d x))

/-- Code one column by a lower bound, a constant contribution and a
trace class. Both numerical indices are strictly below the cut index. -/
theorem encode {a : K} {d z top : V} {r : K → V} {R : Set (Set V)}
    (cut : Cut r a d) (hrep : L.Represents R d top (S.cap a))
    (hdz : d < z) (hzt : z < top) (low : ∀ i < a, L.q S (r i) z < a) :
    ∃ i : Iio a, ∃ s : Iio a, ∃ D : Option R, ∀ x, r i.val < x → x < d →
      L.q S x z = max s.val (L.profile S d (r i.val) D x) := by
  obtain ⟨t, ht, hcase, b, hb, s, he⟩ := L.decompose S cut.1 hdz.le
  rcases hcase with rfl | ⟨hdt, ha⟩
  · obtain ⟨i, hi, hbi⟩ := cut.2.2 b hb
    have hs : s < a := by
      have hl := low i hi
      rw [he _ hbi (cut.2.1 i hi)] at hl
      exact (max_lt_iff.mp hl).1
    exact ⟨⟨i, hi⟩, ⟨s, hs⟩, none, fun x hx hxd => he x (hbi.trans hx) hxd⟩
  have small := L.trace_bound S cut hdt hb
    (fun x hx hxd => by rw [he x hx hxd]; exact le_max_right ..) low
  obtain ⟨D, hD, c, hc, heq⟩ := hrep t hdt (ht.trans_lt hzt) ha small
  obtain ⟨i, hi, hi'⟩ := cut.2.2 (max b c) (max_lt hb hc)
  obtain ⟨hbi, hci⟩ := max_lt_iff.mp hi'
  let u := max s (S.level #↥(L.C t ∩ Iic (r i)))
  let A : Option R := some ⟨D, hD⟩
  have form (x : V) (hx : r i < x) (hxd : x < d) :
      L.q S x z = max u (L.profile S d (r i) A x) := by
    rw [he x (hbi.trans hx) hxd, L.from_trace S hdt ha
      (fun y hy => heq y (hci.trans hy)) hx hxd, ← max_assoc]
    rfl
  have hu : u < a := by
    obtain ⟨j, hj, hj'⟩ := cut.2.2 (r i) (cut.2.1 i hi)
    have hl := low j hj
    rw [form _ hj' (cut.2.1 j hj)] at hl
    exact (max_lt_iff.mp hl).1
  exact ⟨⟨i, hi⟩, ⟨u, hu⟩, A, form⟩

end Ladder

theorem pigeonhole {I P : Type u} [LinearOrder I] {R : P → I → Prop}
    (hP : #P < Order.cof I) (h : ∃ j, ∀ k ≥ j, ∃ p, R p k) :
    ∃ p, ∀ j, ∃ k ≥ j, R p k := by
  by_contra! hn
  choose b hb using hn
  obtain ⟨i, hi⟩ := not_isCofinal_iff.mp
    (show ¬IsCofinal (range b) from fun hc => (mk_range_le.trans_lt hP).not_ge (Order.cof_le hc))
  obtain ⟨j, hj⟩ := h
  obtain ⟨p, hp⟩ := hj (max i j) (le_max_right ..)
  exact hb p _ ((hi _ (mem_range_self p)).le.trans (le_max_left ..)) hp

theorem prod_bound {X Y : Type u} {a : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hx : #X ≤ a) (hy : #Y ≤ a) : #(X × Y) ≤ a := by
  rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_mul' hx hy).trans_eq (mul_eq_self ha)

/-- A column sequence converging to top from below. -/
def Approaches (J : K → V) (top : V) : Prop :=
  (∀ i, J i < top) ∧ ∀ y < top, ∃ j, ∀ k ≥ j, y < J k

namespace Ladder
variable (L : Ladder V lam) (S : Scale K lam)

/-- Stabilization of all the ranks on a common tail, including the
constant part of the maximum, along cofinally many columns. -/
theorem stabilize {a : K} {d top : V} {r J : K → V} {mu : Cardinal.{u}}
    (hinf : ℵ₀ ≤ mu) (hmu : mu < Order.cof K) (hsize : #(Iio a) ≤ mu)
    (cut : Cut r a d) (hdt : d < top) (hj : Approaches J top)
    (few : L.Few mu (S.cap a) d top)
    (low : ∀ i < a, ∀ k, r i < J k → L.q S (r i) (J k) < a) :
    ∃ i < a, ∃ Q : V → K, ∀ j, ∃ k ≥ j, d < J k ∧
      ∀ x, r i < x → x < d → L.q S x (J k) = Q x := by
  obtain ⟨R, hR, hrep⟩ := few
  let P := Iio a × Iio a × Option R
  have hopt : #(Option R) ≤ mu := by
    rw [mk_option]
    exact (add_le_add hR (one_lt_aleph0.le.trans hinf)).trans_eq (add_eq_self hinf)
  have hp : #P < Order.cof K := (prod_bound hinf hsize (prod_bound hinf hsize hopt)).trans_lt hmu
  let Q (p : P) (x : V) := max p.2.1.val (L.profile S d (r p.1.val) p.2.2 x)
  let E (p : P) (k : K) := d < J k ∧ ∀ x, r p.1.val < x → x < d → L.q S x (J k) = Q p x
  obtain ⟨j, hlarge⟩ := hj.2 d hdt
  have h : ∃ p : P, ∀ j, ∃ k ≥ j, E p k := by
    apply pigeonhole hp
    refine ⟨j, fun k hk => ?_⟩
    have hdk := hlarge k hk
    obtain ⟨i, s, D, hform⟩ := L.encode S cut hrep hdk (hj.1 k)
      (fun i hi => low i hi k ((cut.2.1 i hi).trans hdk))
    exact ⟨(i, s, D), hdk, hform⟩
  obtain ⟨p, hconst⟩ := h
  exact ⟨p.1.val, p.1.property, Q p, hconst⟩

end Ladder
end Erdos1218
end
end

-- Rows1218.lean
/-!
# The two tests and separated rows

Formalization by OpenAI Codex. The tests and the separated-row argument
are due to Svyable, *Separated-list transversal compactness*. We use
triangle-free relations as the positive colors of the pair construction
of Erdős, Hajnal and Rado. We select a single witnessing color at the end.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

theorem subset_card {X : Type u} {A : Set X} {c : Cardinal.{u}} (ha : c ≤ #A) :
    ∃ B ⊆ A, #B = c := by
  obtain ⟨f⟩ := (Cardinal.le_def ..).mp ((mk_out c).trans_le ha)
  let g : c.out → X := fun i => (f i).val
  have hg : Injective g := fun _ _ he => f.injective (Subtype.ext he)
  refine ⟨range g, ?_, (mk_range_eq _ hg).trans (mk_out _)⟩
  rintro _ ⟨i, rfl⟩
  exact (f i).property

theorem small_bound {X I : Type u} [LinearOrder X] {f : I → X} (h : #I < Order.cof X) :
    ∃ b, ∀ i, f i < b := by
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp
    (show ¬IsCofinal (range f) from fun hc => (mk_range_le.trans_lt h).not_ge (Order.cof_le hc))
  exact ⟨b, fun i => hb _ (mem_range_self i)⟩

/-- A family of positive pair colors with the hitting property (2). -/
structure Pair (K P : Type u) [LinearOrder K] (mu : Cardinal.{u}) where
  E : P → K → K → Prop
  symm : ∀ p x y, E p x y → E p y x
  tri : ∀ p x y z, E p x y → E p x z → E p y z → False
  hits : ∀ A : Set K, #A = mu → ∃ t, ∀ b > t, ∃ a ∈ A, ∃ p, E p a b

variable {K V P : Type u} [LinearOrder K] [LinearOrder V] {mu lam : Cardinal.{u}}

namespace Pair
variable (e : Pair K P mu)

/-- Simultaneous failure of both tests. -/
def Zero (q : V → V → K) (H : Set V) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → ∀ p,
    ¬e.E p (q x y) (q x z) ∧ ¬e.E p (q x z) (q y z)

variable [NoMaxOrder K]

theorem bounded (hmu : mu < Order.cof K) {A : Set K}
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ p, ¬e.E p a b) :
    ∃ t, ∀ a ∈ A, a < t := by
  apply not_isCofinal_iff.mp
  intro hc
  obtain ⟨B, hB, hb⟩ := subset_card (hmu.le.trans (Order.cof_le hc))
  obtain ⟨t, ht⟩ := e.hits B hb
  obtain ⟨s, hts⟩ := exists_gt t
  obtain ⟨b, hb', hsb⟩ := hc s
  have htb := hts.trans_le hsb
  obtain ⟨a, ha, p, he⟩ := ht b htb
  exact hA a (hB ha) b hb' p he

variable {e} {q : V → V → K} {H : Set V}

theorem Zero.row (hz : e.Zero q H) (hmu : mu < Order.cof K) {x : V} (hx : x ∈ H) :
    ∃ i, ∀ z ∈ H, x < z → q x z < i := by
  let A := q x '' (H ∩ Ioi x)
  have hA : ∀ a ∈ A, ∀ b ∈ A, ∀ p, ¬e.E p a b := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz', rfl⟩ p he
    rcases lt_trichotomy y z with h|rfl|h
    · exact (hz x hx y hy.1 z hz'.1 hy.2 h p).1 he
    · exact e.tri p _ _ _ he he he
    · exact (hz x hx z hz'.1 y hy.1 hz'.2 h p).1 (e.symm p _ _ he)
  obtain ⟨i, hi⟩ := e.bounded hmu hA
  exact ⟨i, fun z h hxz => hi _ ⟨z, ⟨h, hxz⟩, rfl⟩⟩

theorem Zero.col (hz : e.Zero q H) (hmu : mu < Order.cof K) {z : V} (hz' : z ∈ H) :
    ∃ i, ∀ x ∈ H, x < z → q x z < i := by
  let A := (fun x => q x z) '' (H ∩ Iio z)
  have hA : ∀ a ∈ A, ∀ b ∈ A, ∀ p, ¬e.E p a b := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ p he
    rcases lt_trichotomy x y with h|rfl|h
    · exact (hz x hx.1 y hy.1 z hz' h hy.2 p).2 he
    · exact e.tri p _ _ _ he he he
    · exact (hz y hy.1 x hx.1 z hz' h hx.2 p).2 (e.symm p _ _ he)
  obtain ⟨i, hi⟩ := e.bounded hmu hA
  exact ⟨i, fun x h hxz => hi _ ⟨x, ⟨h, hxz⟩, rfl⟩⟩

end Pair

/-- A uniform numerical bound for the low entries of each column. -/
def Sparse (q : V → V → K) (lam : Cardinal.{u}) : Prop :=
  ∀ i, ∃ c < lam, #K ≤ c ∧ ℵ₀ ≤ c ∧ ∀ z, #{x | x ≤ z ∧ q x z ≤ i} ≤ c

variable [NoMaxOrder K] [WellFoundedLT V] {e : Pair K P mu}
  {q : V → V → K} {H : Set V}

omit [WellFoundedLT V] in
theorem Pair.Zero.initial (hz : e.Zero q H) (hmu : mu < Order.cof K)
    (hs : Sparse q lam) {z : V} (hz' : z ∈ H) : #↥(H ∩ Iio z) < lam := by
  obtain ⟨i, hi⟩ := hz.col hmu hz'
  obtain ⟨c, hc, _, _, h⟩ := hs i
  exact (mk_le_mk_of_subset (show H ∩ Iio z ⊆ {x | x ≤ z ∧ q x z ≤ i} from
    fun x hx => ⟨le_of_lt hx.2, (hi x hx.1 hx.2).le⟩)).trans_lt ((h z).trans_lt hc)

theorem Pair.Zero.order (hz : e.Zero q H) (hmu : mu < Order.cof K)
    (hs : Sparse q lam) (hH : #H = lam) : typeLT H = lam.ord := by
  refine le_antisymm (part_bound (fun _ h => hz.initial hmu hs h)) (ord_le.mpr ?_)
  rw [card_type, hH]

theorem Pair.Zero.cofinality (hz : e.Zero q H) (hmu : mu < Order.cof K)
    (hs : Sparse q lam) (hH : #H = lam) (hcf : lam.ord.cof = #K) :
    Order.cof H = #K := by
  rw [← cof_type, hz.order hmu hs hH, hcf]

section Supremum

variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {A : Set X}

/-- H has a strict supremum top internal to the ambient order. -/
def Limit (A : Set X) (top : X) : Prop :=
  (∀ x ∈ A, x < top) ∧ ∀ y < top, ∃ x ∈ A, y < x

omit [WellFoundedLT X] in
theorem Limit.cof {top : X} (h : Limit A top) : Order.cof (Iio top) = Order.cof A := by
  let f : A → Iio top := fun a => ⟨a.val, h.1 _ a.property⟩
  have hf : StrictMono f := fun _ _ hab => hab
  refine (Order.cof_congr_of_strictMono hf ?_).symm
  intro y
  obtain ⟨x, hx, hyx⟩ := h.2 y.val y.property
  exact ⟨_, mem_range_self (f := f) ⟨x, hx⟩, hyx.le⟩

theorem exists_limit (hA : #A < Order.cof X) (hco : 1 < Order.cof A) :
    ∃ top, Limit A top := by
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp (fun hc => hA.not_ge (Order.cof_le hc))
  obtain ⟨top, ht⟩ := WellFoundedLT.exists_minimal inferInstance (upperBounds A)
    ⟨b, fun x hx => (hb x hx).le⟩
  have hl : IsLUB A top := minimal_iff_isLeast.mp ht
  refine ⟨top, fun x hx => ?_, fun y hy => ?_⟩
  · have : Nonempty A := ⟨⟨x, hx⟩⟩
    have : NoMaxOrder A := by
      rw [← noTopOrder_iff_noMaxOrder, ← Order.one_lt_cof_iff]
      exact hco
    obtain ⟨w, hw⟩ := exists_gt (⟨x, hx⟩ : A)
    exact lt_of_lt_of_le hw (hl.1 w.property)
  · obtain ⟨x, hx, hyx, _⟩ := hl.exists_between hy
    exact ⟨x, hx, hyx⟩

end Supremum

/-- The rank inequalities on separated cofinal rows and columns. -/
structure Rows (q : V → V → K) (H : Set V) (top : V) where
  J : K → V
  r : K → V
  cols : ∀ k, J k ∈ H
  rows : ∀ i, r i ∈ H
  clim : Approaches J top
  rlim : Approaches r top
  strict : StrictMono r
  high : ∀ i k, r i < J k → i < q (r i) (J k)
  sep : ∀ i j, i < j → ∀ k l, r i < J k → r j < J l → q (r i) (J k) < q (r j) (J l)

section Construct
variable [WellFoundedLT K] [IsRegularCardinalOrder K] {top : V}

omit [NoMaxOrder K] [WellFoundedLT V] in
theorem columns (hK : ℵ₀ ≤ #K) (hco : Order.cof H = #K) (hl : Limit H top) :
    ∃ J : K → V, (∀ i, J i ∈ H) ∧ Approaches J top := by
  obtain ⟨A, hc, ha⟩ := Order.exists_cof_eq H
  obtain ⟨f⟩ := Cardinal.eq.mp (ha.trans hco).symm
  have step (i : K) : ∃ b : H, ∀ j ≤ i, (f j).val < b := by
    obtain ⟨b, hb⟩ := small_bound (f := fun j : Iic i => (f j.val).val)
      ((mk_Iic_lt i ord_cardinalMk hK).trans_eq hco.symm)
    exact ⟨b, fun j hj => hb ⟨j, hj⟩⟩
  choose g hg using step
  refine ⟨fun i => (g i).val, fun i => (g i).property, fun i => hl.1 _ (g i).property,
    fun y hy => ?_⟩
  obtain ⟨z, hz, hyz⟩ := hl.2 y hy
  obtain ⟨w, hw, hzw⟩ := hc ⟨z, hz⟩
  obtain ⟨i, hi⟩ := f.surjective ⟨w, hw⟩
  refine ⟨i, fun k hk => ?_⟩
  have h := hg k i hk
  rw [hi] at h
  exact hyz.trans (lt_of_le_of_lt hzw h)

omit [WellFoundedLT K] [IsRegularCardinalOrder K] [WellFoundedLT V] in
theorem Pair.Zero.choose_row (hz : e.Zero q H) (hmu : mu < Order.cof K)
    (hs : Sparse q lam) (hH : #H = lam) (J : K → V)
    (y : H) (b : K) : ∃ x : H, y < x ∧ ∀ k, x.val < J k → b < q x.val (J k) := by
  let F (k : K) := {x | x ≤ J k ∧ q x (J k) ≤ b}
  obtain ⟨c, hc, hkc, hic, bound⟩ := hs b
  have small : #(⋃ k, F k) < lam := (many_bound hic hkc (fun k => bound (J k))).trans_lt hc
  have hli := (hic.trans hc.le)
  have init : #↥(insert y.val (H ∩ Iio y.val)) < lam :=
    mk_insert_le.trans_lt (add_one_lt_of_lt hli (hz.initial hmu hs y.property))
  by_contra! hn
  have sub : H ⊆ insert y.val (H ∩ Iio y.val) ∪ ⋃ k, F k := by
    intro x hx
    rcases lt_trichotomy x y.val with h|h|h
    · exact Or.inl (Or.inr ⟨hx, h⟩)
    · exact Or.inl (Or.inl h)
    · obtain ⟨k, hk, hk'⟩ := hn ⟨x, hx⟩ h
      exact Or.inr (mem_iUnion.mpr ⟨k, hk.le, hk'⟩)
  exact hH.not_lt ((mk_le_mk_of_subset sub).trans_lt
    ((mk_union_le ..).trans_lt (add_lt_of_lt hli init small)))

theorem Pair.Zero.separate (hz : e.Zero q H) (hmu : mu < Order.cof K)
    (hinf : ℵ₀ ≤ #K) (hs : Sparse q lam) (hH : #H = lam) (hcf : lam.ord.cof = #K)
    (hl : Limit H top) : Nonempty (Rows q H top) := by
  have hco := hz.cofinality hmu hs hH hcf
  obtain ⟨J, hJ, hlim⟩ := columns hinf hco hl
  choose U hU using fun x : H => hz.row hmu x.property
  have step (i : K) (f : (j : K) → j < i → H) :
      ∃ x : H, J i < x.val ∧ (∀ j, ∀ hj : j < i, f j hj < x) ∧
        ∀ k, x.val < J k → i < q x.val (J k) ∧
          ∀ j, ∀ hj : j < i, U (f j hj) < q x.val (J k) := by
    have hi := mk_Iio_lt i ord_cardinalMk
    obtain ⟨v, hv⟩ := small_bound (f := fun j : Iio i => f j.val j.property) (hi.trans_eq hco.symm)
    obtain ⟨b, hb⟩ := small_bound (f := fun j : Iio i => U (f j.val j.property))
      (hi.trans_eq Order.cof_eq_cardinalMk.symm)
    obtain ⟨x, hx, hr⟩ := hz.choose_row hmu hs hH J (max v ⟨J i, hJ i⟩) (max b i)
    obtain ⟨hvx, hjx⟩ := max_lt_iff.mp hx
    refine ⟨x, hjx, fun j hj => (hv ⟨j, hj⟩).trans hvx, fun k hk => ?_⟩
    obtain ⟨hbk, hik⟩ := max_lt_iff.mp (hr k hk)
    exact ⟨hik, fun j hj => (hb ⟨j, hj⟩).trans hbk⟩
  let F (i : K) (f : (j : K) → j < i → H) := (step i f).choose
  let r : K → H := wellFounded_lt.fix (C := fun _ => H) F
  have hr (i : K) : J i < (r i).val ∧ (∀ j < i, r j < r i) ∧
      ∀ k, (r i).val < J k → i < q (r i).val (J k) ∧ ∀ j < i, U (r j) < q (r i).val (J k) := by
    have he : r i = F i (fun j _ => r j) := wellFounded_lt.fix_eq F i
    rw [he]
    exact (step i (fun j _ => r j)).choose_spec
  refine ⟨⟨J, fun i => (r i).val, hJ, fun i => (r i).property, hlim,
    ⟨fun i => hl.1 _ (r i).property, ?_⟩, fun i j h => (hr j).2.1 i h,
    fun i k hk => ((hr i).2.2 k hk).1, ?_⟩⟩
  · intro y hy
    obtain ⟨j, hj⟩ := hlim.2 y hy
    exact ⟨j, fun k hk => (hj k hk).trans (hr k).1⟩
  · intro i j hij k l hk hl'
    exact (hU (r i) _ (hJ k) hk).trans (((hr j).2.2 l hl').2 i hij)

end Construct

omit [NoMaxOrder K] [WellFoundedLT V] in
/-- A common cofinal vector on μ separated rows would give a pair
color hit in a later column. -/
theorem Rows.exclude {top d : V} {a : K} (D : Rows q H top)
    (hz : e.Zero q H) (cut : Cut D.r a d) (size : ∀ i < a, mu ≤ #(Ioo i a))
    (h : ∃ i < a, ∃ Q : V → K, ∀ j, ∃ k ≥ j, d < D.J k ∧
        ∀ x, D.r i < x → x < d → q x (D.J k) = Q x) : False := by
  obtain ⟨i, hi, Q, hQ⟩ := h
  obtain ⟨k, _, hdk, hk⟩ := hQ i
  have mono : StrictMonoOn (Q ∘ D.r) (Ioo i a) := by
    intro x hx y hy hxy
    have hxd := cut.2.1 x hx.2
    have hyd := cut.2.1 y hy.2
    simp only [comp_apply]
    rw [← hk _ (D.strict hx.1) hxd, ← hk _ (D.strict hy.1) hyd]
    exact D.sep x y hxy k k (hxd.trans hdk) (hyd.trans hdk)
  obtain ⟨A, hA, ha⟩ := subset_card ((size i hi).trans_eq
    (mk_image_eq_of_injOn _ _ mono.injOn).symm)
  obtain ⟨b, hb⟩ := e.hits A ha
  let j := max b a
  obtain ⟨l, hl⟩ := D.clim.2 _ (D.rlim.1 j)
  obtain ⟨n, hn, _, hh⟩ := hQ l
  have hjn := hl n hn
  obtain ⟨v, hv, p, he⟩ := hb _ ((le_max_left b a).trans_lt (D.high j n hjn))
  obtain ⟨m, hm, rfl⟩ := hA hv
  have hmj := hm.2.trans_le (le_max_right b a)
  rw [comp_apply, ← hh _ (D.strict hm.1) (cut.2.1 m hm.2)] at he
  exact (hz _ (D.rows m) _ (D.rows j) _ (D.cols n) (D.strict hmj) hjn p).2 he

end Erdos1218
end
end

-- Diagonal1218.lean
/-!
# From the diagonal bound on traces to a positive test

Formalization by OpenAI Codex. To make every final segment of the cut
have size at least μ, we close the index under a choice of upper bounds
for μ points beyond each earlier index.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

variable {K V P : Type u} [LinearOrder K] [LinearOrder V] [WellFoundedLT V]
  {mu lam : Cardinal.{u}}

/-- The part of condition (T) for one supremum and one ladder system. -/
def Works (L : Ladder V lam) (S : Scale K lam) (mu : Cardinal.{u}) (top : V) : Prop :=
  ∃ u : K → V, Order.IsNormal u ∧ Approaches u top ∧
    IsStationary {a | Order.IsSuccLimit a ∧ L.Few mu (S.cap a) (u a) top}

/-- Condition (T) on the interval strictly above base. -/
def Diagonal (L : P → Ladder V lam) (S : Scale K lam) (mu : Cardinal.{u}) (base : V) : Prop :=
  ∀ top > base, Order.cof (Iio top) = #K → ∃ p, Works (L p) S mu top

variable [WellFoundedLT K] [IsRegularCardinalOrder K] [NoMaxOrder K] [OrderBot K]

omit [OrderBot K] [WellFoundedLT K] [IsRegularCardinalOrder K] in
theorem long_interval (hmu : mu < Order.cof K) (i : K) : ∃ j, mu ≤ #(Ioo i j) := by
  obtain ⟨A, hA, ha⟩ := subset_card (hmu.le.trans (Order.cof_le (isClub_Ioi i).isCofinal))
  obtain ⟨j, hj⟩ := not_isCofinal_iff.mp
    (show ¬IsCofinal A from fun hc => (ha.trans_lt hmu).not_ge (Order.cof_le hc))
  exact ⟨j, ha.symm.trans_le (mk_le_mk_of_subset (fun x hx => ⟨hA hx, hj x hx⟩))⟩

omit [WellFoundedLT V] [OrderBot K] in
theorem aligned_cut {r u : K → V} {top : V} (hmu : mu < Order.cof K)
    (hinf : ℵ₀ ≤ mu) (hr : Approaches r top) (hu : Approaches u top)
    (hn : Order.IsNormal u) (b : K → K) {W : Set K}
    (hs : IsStationary W) (hlim : ∀ a ∈ W, Order.IsSuccLimit a) :
    ∃ a ∈ W, Cut r a (u a) ∧ (∀ i < a, b i < a) ∧ ∀ i < a, mu ≤ #(Ioo i a) := by
  have step (i : K) : ∃ j, b i ≤ j ∧ r i < u j ∧ u i < r j ∧ mu ≤ #(Ioo i j) := by
    obtain ⟨v, hv⟩ := hu.2 _ (hr.1 i)
    obtain ⟨w, hw⟩ := hr.2 _ (hu.1 i)
    obtain ⟨z, hz⟩ := long_interval hmu i
    let j := max (max (b i) v) (max w z)
    have h₁ : b i ≤ j := (le_max_left ..).trans (le_max_left ..)
    have h₂ : v ≤ j := (le_max_right ..).trans (le_max_left ..)
    have h₃ : w ≤ j := (le_max_left ..).trans (le_max_right ..)
    have h₄ : z ≤ j := (le_max_right ..).trans (le_max_right ..)
    exact ⟨j, h₁, hv j h₂, hw j h₃,
      hz.trans (mk_le_mk_of_subset (fun _ hx => ⟨hx.1, hx.2.trans_le h₄⟩))⟩
  choose j hj using step
  have hd := IsClub.diag (f := fun i => Ioi (j i)) (hinf.trans_lt hmu).ne'
    (fun i => isClub_Ioi (j i))
  obtain ⟨a, ha, hdiag⟩ := hs hd
  have hja : ∀ i < a, j i < a := hdiag
  have hal := hlim a ha
  obtain ⟨v, hv⟩ := not_isMin_iff.mp hal.not_isMin
  refine ⟨a, ha, ⟨⟨u v, hn.strictMono hv⟩, ?_, ?_⟩,
    fun i hi => (hj i).1.trans_lt (hja i hi), ?_⟩
  · exact fun i hi => (hj i).2.1.trans (hn.strictMono (hja i hi))
  · intro y hy
    have hnle := (hn.le_iff_forall_le hal (b := y)).not.mp hy.not_ge
    push Not at hnle
    obtain ⟨i, hi, hi'⟩ := hnle
    exact ⟨j i, hja i hi, hi'.trans (hj i).2.2.1⟩
  · intro i hi
    exact (hj i).2.2.2.trans (mk_le_mk_of_subset
      (fun _ hx => ⟨hx.1, hx.2.trans (hja i hi)⟩))

omit [NoMaxOrder K] [IsRegularCardinalOrder K] in
theorem Ladder.sparse (L : Ladder V lam) (S : Scale K lam)
    (hl : lam.IsSingular) : Sparse (L.q S) lam := by
  intro i
  exact ⟨Order.succ (S.m i), hl.isSuccLimit.succ_lt (S.small i),
    (S.floor i).trans (Order.le_succ _), (S.inf i).trans (Order.le_succ _), L.column_small S i⟩

/-- At any good supremum, all separated rows lead to a repeated
vector and hence a positive test. -/
theorem Works.contradiction {L : Ladder V lam} {S : Scale K lam} {e : Pair K P mu}
    {H : Set V} {top : V} (hw : Works L S mu top) (D : Rows (L.q S) H top)
    (hinf : ℵ₀ ≤ mu) (hK : #K = Order.succ mu) (hz : e.Zero (L.q S) H) : False := by
  have hmu : mu < Order.cof K := (Order.lt_succ mu).trans_eq
    (hK.symm.trans Order.cof_eq_cardinalMk.symm)
  choose b hb using fun i => hz.row hmu (D.rows i)
  obtain ⟨u, hn, hu, hs⟩ := hw
  obtain ⟨a, ha, cut, bound, size⟩ := aligned_cut hmu hinf D.rlim hu hn b hs (fun _ h => h.1)
  have hsize : #(Iio a) ≤ mu := Order.lt_succ_iff.mp ((mk_Iio_lt a ord_cardinalMk).trans_eq hK)
  apply D.exclude hz cut size
  exact L.stabilize S hinf hmu hsize cut (hu.1 a) D.clim ha.2
    (fun i hi k hk => (hb i _ (D.cols k) hk).trans (bound i hi))

/-- Main combinatorial implication of the walk argument. -/
theorem Diagonal.hits [Nonempty P] {L : P → Ladder V lam} {S : Scale K lam}
    {base : V} (hT : Diagonal L S mu base) (e : Pair K P mu)
    (hinf : ℵ₀ ≤ mu) (hK : #K = Order.succ mu) (hl : lam.IsSingular)
    (hcf : lam.ord.cof = #K) (hV : lam < Order.cof V) (H : Set V)
    (hbase : H ⊆ Ioi base) (hH : #H = lam) :
    ¬∀ p, e.Zero ((L p).q S) H := by
  intro hz
  have hmu : mu < Order.cof K := (Order.lt_succ mu).trans_eq
    (hK.symm.trans Order.cof_eq_cardinalMk.symm)
  have hk : ℵ₀ ≤ #K := (hinf.trans hmu.le).trans_eq Order.cof_eq_cardinalMk
  obtain ⟨p⟩ := ‹Nonempty P›
  have hco := (hz p).cofinality hmu ((L p).sparse S hl) hH hcf
  obtain ⟨top, htop⟩ := exists_limit (hH.trans_lt hV) ((one_lt_aleph0.trans_le hk).trans_eq hco.symm)
  obtain ⟨x, hx⟩ := mk_ne_zero_iff.mp (hH.trans_ne hl.pos.ne')
  obtain ⟨j, hj⟩ := hT top ((show base < x from hbase hx).trans (htop.1 _ hx))
    (htop.cof.trans hco)
  obtain ⟨D⟩ := (hz j).separate hmu hk ((L j).sparse S hl) hH hcf htop
  exact hj.contradiction D hinf hK (hz j)

end Erdos1218
end
end

-- Transversal1218.lean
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
end
end

-- Pairs1218.lean
/-!
# The pair lemma at arbitrary singular μ

Formalization by OpenAI Codex. We follow the transversal variant of the
Erdős–Hajnal–Rado pair construction (Theorem 10) used by Svyable and
Ian Qvist. The cofinality of μ is allowed to be countable.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

variable {P K : Type u} {mu : Cardinal.{u}}

theorem position_small {X : Type u} [LinearOrder X] [WellFoundedLT X]
    (c : Cardinal.{u}) : #{x : X | #(Iio x) < c} ≤ c := by
  let A := {x : X | #(Iio x) < c}
  have h : typeLT A ≤ c.ord :=
    part_bound (fun x hx => (mk_le_mk_of_subset inter_subset_right).trans_lt hx)
  simpa only [card_type, card_ord] using card_le_card h

/-- A cofinal family of infinite capacities, with one capacity per color. -/
theorem capacities (hm : mu.IsSingular) (hp : #P = mu.ord.cof) :
    ∃ nu : P → Cardinal.{u}, (∀ p, ℵ₀ ≤ nu p) ∧ (∀ p, nu p < mu) ∧
      ∀ a < mu, ∃ p, a < nu p := by
  let M := mu.ord.ToType
  obtain ⟨A, hA, ha⟩ := Order.exists_cof_eq M
  obtain ⟨e⟩ := Cardinal.eq.mp (hp.trans ((ha.trans (cof_toType _)).symm))
  let f (p : P) : M := (e p).val
  have hm' : ℵ₀ < mu := lt_of_le_of_ne hm.aleph0_le (fun h => not_isSingular_aleph0 (h ▸ hm))
  refine ⟨fun p => max ℵ₀ #(Iio (f p)), fun p => le_max_left ..,
    fun p => max_lt hm' ?_, fun a ha' => ?_⟩
  · simpa only [M, mk_toType, card_ord] using mk_Iio_lt (f p) (by simp [M])
  · have hs : (Order.succ a).ord < typeLT M := by
      rw [type_toType, ord_lt_ord]
      exact hm.isSuccLimit.succ_lt ha'
    obtain ⟨x, hx⟩ := typein_surj LT.lt hs
    obtain ⟨y, hy, hxy⟩ := hA x
    obtain ⟨p, he⟩ := e.surjective ⟨y, hy⟩
    have he' : f p = y := congrArg Subtype.val he
    have hc : #(Iio x) = Order.succ a := by
      have heq := congrArg Ordinal.card hx
      rw [card_typein, card_ord] at heq
      exact heq
    refine ⟨p, lt_of_lt_of_le ?_ (le_max_right ..)⟩
    rw [he']
    exact ((Order.lt_succ a).trans_eq hc.symm).trans_le
      (mk_le_mk_of_subset (fun _ h => lt_of_lt_of_le h hxy))

theorem enumerate (hm : ℵ₀ ≤ mu) (he : 2 ^ mu = #K) :
    ∃ A : K → Set K, ∀ B : Set K, #B = mu → ∃ i, A i = B := by
  have heq : #(mu.out → K) = #K := by
    rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_out, ← he, ← power_mul, mul_eq_self hm]
  obtain ⟨e⟩ := Cardinal.eq.mp heq
  refine ⟨fun i => range (e.symm i), fun B hb => ?_⟩
  obtain ⟨f⟩ := Cardinal.eq.mp ((mk_out mu).trans hb.symm)
  let g (i : mu.out) : K := (f i).val
  refine ⟨e g, ?_⟩
  change range (e.symm (e g)) = B
  rw [e.symm_apply_apply]
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (f i).property
  · intro hx
    obtain ⟨i, hi⟩ := f.surjective ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩

variable [LinearOrder K]

section Allocation
variable [WellFoundedLT K] [IsRegularCardinalOrder K]

/-- The demands already included in b can be assigned to the available
capacities, allowing repeated assignments. -/
theorem allocate (hk : #K = Order.succ mu) {nu : P → Cardinal.{u}}
    (hnu : ∀ a < mu, ∃ p, a < nu p) (A : K → Set K) :
    ∃ I : K → P → Set K, (∀ b p, #(I b p) ≤ nu p) ∧
      (∀ b p x, x ∈ I b p → #(A x) = mu) ∧
      ∀ b x, x < b → #(A x) = mu → A x ⊆ Iio b → ∃ p, x ∈ I b p := by
  let M := mu.ord.ToType
  have emb (b : K) : Nonempty (Iio b ↪ M) := by
    apply (Cardinal.le_def ..).mp
    simpa only [M, mk_toType, card_ord] using
      Order.lt_succ_iff.mp ((mk_Iio_lt b ord_cardinalMk).trans_eq hk)
  let f (b : K) := Classical.choice (emb b)
  let I (b : K) (p : P) := {x | ∃ h : x < b, #(Iio (f b ⟨x, h⟩)) < nu p ∧
    #(A x) = mu ∧ A x ⊆ Iio b}
  refine ⟨I, ?_, ?_, ?_⟩
  · intro b p
    let T := {x : M | #(Iio x) < nu p}
    let g (x : I b p) : T :=
      ⟨f b ⟨x.val, x.property.choose⟩, x.property.choose_spec.1⟩
    have hg : Injective g := by
      intro x y he
      have h : f b ⟨x.val, x.property.choose⟩ = f b ⟨y.val, y.property.choose⟩ :=
        congrArg Subtype.val he
      exact Subtype.ext (congrArg (fun a : Iio b => a.val) ((f b).injective h))
    exact (mk_le_of_injective hg).trans (position_small _)
  · exact fun _ _ _ hx => hx.choose_spec.2.1
  · intro b x hx hs ha
    have h : #(Iio (f b ⟨x, hx⟩)) < mu := by
      simpa only [M, mk_toType, card_ord] using mk_Iio_lt (f b ⟨x, hx⟩) (by simp [M])
    obtain ⟨p, hp⟩ := hnu _ h
    exact ⟨p, hx, hp, hs, ha⟩

end Allocation

/-- Bounded transversals constructed simultaneously by recursion. -/
theorem build_choices (hm : mu.IsSingular) {nu : P → Cardinal.{u}}
    (hi : ∀ p, ℵ₀ ≤ nu p) (hs : ∀ p, nu p < mu)
    (A : K → Set K) (I : K → P → Set K)
    (hI : ∀ b p, #(I b p) ≤ nu p) (hA : ∀ b p x, x ∈ I b p → #(A x) = mu)
    [WellFoundedLT K] :
    ∃ R : K → P → Set K,
      (∀ b p x, x ∈ I b p → ∃ a ∈ A x, a ∈ R b p) ∧
      (∀ b p x y, x < y → y < b → x ∈ R b p → y ∈ R b p → x ∉ R y p) := by
  let W := (p : P) → {U : Set K // #U ≤ nu p}
  have step (b : K) (f : (a : K) → a < b → W) :
      ∃ r : W, (∀ p x, x ∈ I b p → ∃ a ∈ A x, a ∈ (r p).val) ∧
        (∀ p x y, x < y → ∀ h : y < b, x ∈ (r p).val → y ∈ (r p).val → x ∉ (f y h p).val) := by
    let B (p : P) (y : K) := if h : y < b then (f y h p).val else ∅
    have hb (p : P) (y : K) : #(B p y) ≤ nu p := by
      unfold B
      split
      · rename_i h
        exact (f y h p).property
      · simp
    have ha (p : P) (i : I b p) : Order.succ (nu p) < #(A i.val) :=
      (hm.isSuccLimit.succ_lt (hs p)).trans_eq (hA b p i.val i.property).symm
    choose g hg using fun p => transversal (hi p) (hI b p) (fun i => A i.val) (ha p) (B p) (hb p)
    refine ⟨fun p => ⟨range (g p), mk_range_le.trans (hI b p)⟩, ?_, ?_⟩
    · intro p x hx
      exact ⟨g p ⟨x, hx⟩, (hg p).1 ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩
    · rintro p x y hxy hy ⟨i, rfl⟩ ⟨j, rfl⟩
      have hn := (hg p).2 i j (fun h => hxy.ne (congrArg (g p) h))
      unfold B at hn
      rw [dite_eq_left hy] at hn
      exact hn
  let F (b : K) (f : (a : K) → a < b → W) := (step b f).choose
  let r : K → W := wellFounded_lt.fix (C := fun _ => W) F
  have eq (b : K) : r b = F b (fun a _ => r a) := wellFounded_lt.fix_eq F b
  refine ⟨fun b p => (r b p).val, fun b p x hx => ?_, fun b p x y hxy hy => ?_⟩
  · dsimp only
    rw [eq b]
    exact (step b (fun a _ => r a)).choose_spec.1 p x hx
  · dsimp only
    rw [eq b]
    exact (step b (fun a _ => r a)).choose_spec.2 p x y hxy hy


/-- Lemma 2 in relational form. Several colors may witness a pair.
Every individual color is symmetric, loopless and triangle-free. -/
theorem pair_exists [WellFoundedLT K] [IsRegularCardinalOrder K] (hm : mu.IsSingular)
    (hp : #P = mu.ord.cof) (hk : #K = Order.succ mu) (he : 2 ^ mu = #K) :
    Nonempty (Pair K P mu) := by
  obtain ⟨A, hA⟩ := enumerate hm.aleph0_le he
  obtain ⟨nu, hi, hs, hc⟩ := capacities hm hp
  obtain ⟨I, hI, hsize, assign⟩ := allocate hk hc A
  obtain ⟨R, hits, avoid⟩ := build_choices hm hi hs A I hI hsize
  let E (p : P) (x y : K) := (x < y ∧ x ∈ R y p) ∨ (y < x ∧ y ∈ R x p)
  have symm (p : P) (x y : K) (h : E p x y) : E p y x := Or.symm h
  have no (p : P) (x y z : K) (hxy : E p x y) (hx : x < z ∧ x ∈ R z p)
      (hy : y < z ∧ y ∈ R z p) : False := by
    rcases hxy with h|h
    · exact avoid z p x y h.1 hy.1 hx.2 hy.2 h.2
    · exact avoid z p y x h.1 hx.1 hy.2 hx.2 h.2
  refine ⟨⟨E, symm, ?_, ?_⟩⟩
  · intro p x y z hxy hxz hyz
    rcases hxz with h|h <;> rcases hyz with k|k
    · exact no p x y z hxy h k
    · rcases hxy with a|a
      · exact no p x z y (Or.inl h) a k
      · exact (h.1.trans k.1).not_gt a.1
    · rcases hxy with a|a
      · exact (k.1.trans h.1).not_gt a.1
      · exact no p y z x (Or.inl k) a h
    · rcases hxy with a|a
      · exact no p x z y (Or.inr h) a k
      · exact no p y z x (Or.inr k) a h
  · intro B hb
    obtain ⟨x, rfl⟩ := hA B hb
    have hsmall : #(A x) < Order.cof K := by
      rw [Order.cof_eq_cardinalMk, hk, hb]
      exact Order.lt_succ _
    obtain ⟨t, ht⟩ := not_isCofinal_iff.mp
      (show ¬IsCofinal (A x) from fun h => hsmall.not_ge (Order.cof_le h))
    refine ⟨max x t, fun b h => ?_⟩
    obtain ⟨hxb, htb⟩ := max_lt_iff.mp h
    have sub : A x ⊆ Iio b := fun a ha => (ht a ha).trans htb
    obtain ⟨p, hp'⟩ := assign b x hxb hb sub
    obtain ⟨a, ha, ha'⟩ := hits b p x hp'
    exact ⟨a, ha, p, Or.inl ⟨sub ha, ha'⟩⟩

end Erdos1218
end
end

-- Triples1218.lean
/-!
# Coloring unordered triples

Formalization by OpenAI Codex. We use the two tests of Svyable, tagging
the test, the ladder system, and the positive pair color. An injection
into the ordinal palette sends the distinguished empty tag to zero.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

abbrev Points (lam : Cardinal.{u}) := (Order.succ lam).ord.ToType

/-- A coloring on all subsets, with constraints only on unordered triples.
The color of ordinal index zero has target λ. Each other color has target 4. -/
def Negative (lam theta : Cardinal.{u}) : Prop :=
  ∃ c : Set (Points lam) → theta.ord.ToType,
    ∀ (H : Set (Points lam)) (p : theta.ord.ToType),
      (if typein LT.lt p = 0 then lam else 4) ≤ #H →
        ∃ A ⊆ H, #A = 3 ∧ c A ≠ p

variable {V K P T : Type u} [LinearOrder V] [LinearOrder K] {mu lam theta : Cardinal.{u}}

def White (c : V → V → V → Option T) (H : Set V) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → c x y z = none

def NoFour (c : V → V → V → Option T) : Prop :=
  ∀ x y z w, x < y → y < z → z < w → ∀ t,
    c x y z = some t → c x y w = some t → c x z w = some t → c y z w = some t → False

abbrev Tag (P : Type u) := (P × P) ⊕ (P × P)

/-- Choose one of the successful tests. -/
theorem tests (e : Pair K P mu) (q : P → V → V → K) :
    ∃ c : V → V → V → Option (Tag P), NoFour c ∧
      ∀ H, White c H → ∀ p, e.Zero (q p) H := by
  classical
  let R (x y z : V) : Tag P → Prop
    | .inl (p, a) => e.E a (q p x y) (q p x z)
    | .inr (p, a) => e.E a (q p x z) (q p y z)
  let c (x y z : V) := if h : ∃ t, R x y z t then some h.choose else none
  have ok {x y z : V} {t : Tag P} (h : c x y z = some t) : R x y z t := by
    unfold c at h
    split at h
    · rename_i h0
      rw [← Option.some.inj h]
      exact h0.choose_spec
    · contradiction
  refine ⟨c, ?_, ?_⟩
  · intro x y z w _ _ _ t h₁ h₂ h₃ h₄
    rcases t with ⟨p, a⟩|⟨p, a⟩
    · exact e.tri a (q p x y) (q p x z) (q p x w) (ok h₁) (ok h₂) (ok h₃)
    · exact e.tri a (q p x w) (q p y w) (q p z w) (ok h₂) (ok h₃) (ok h₄)
  · intro H h p x hx y hy z hz hxy hyz a
    have hn : ∀ t, ¬R x y z t := by
      intro t ht
      have hw := h x hx y hy z hz hxy hyz
      unfold c at hw
      rw [dite_eq_left (show ∃ s, R x y z s from ⟨t, ht⟩)] at hw
      contradiction
    exact ⟨hn (.inl (p,a)), hn (.inr (p,a))⟩

theorem sorted_unique {x y z a b d : V} (hxy : x < y) (hyz : y < z)
    (hab : a < b) (hbd : b < d) (he : ({x,y,z} : Set V) = {a,b,d}) :
    x = a ∧ y = b ∧ z = d := by
  have h₁ : x = a ∨ x = b ∨ x = d := by simpa [he] using (show x ∈ ({x,y,z} : Set V) by simp)
  have h₂ : z = a ∨ z = b ∨ z = d := by simpa [he] using (show z ∈ ({x,y,z} : Set V) by simp)
  have h₃ : a = x ∨ a = y ∨ a = z := by simpa [← he] using (show a ∈ ({a,b,d} : Set V) by simp)
  have h₄ : d = x ∨ d = y ∨ d = z := by simpa [← he] using (show d ∈ ({a,b,d} : Set V) by simp)
  have h₅ : y = a ∨ y = b ∨ y = d := by simpa [he] using (show y ∈ ({x,y,z} : Set V) by simp)
  grind

theorem unordered (c : V → V → V → Option T) :
    ∃ f : Set V → Option T, ∀ x y z, x < y → y < z → f {x,y,z} = c x y z := by
  classical
  let R (A : Set V) (t : Option T) := ∃ x y z, x < y ∧ y < z ∧ A = {x,y,z} ∧ t = c x y z
  let f (A : Set V) := if h : ∃ t, R A t then h.choose else none
  refine ⟨f, fun x y z hxy hyz => ?_⟩
  have h : ∃ t, R {x,y,z} t := ⟨c x y z, x, y, z, hxy, hyz, rfl, rfl⟩
  unfold f
  rw [dite_eq_left h]
  obtain ⟨a, b, d, hab, hbd, he, ht⟩ := h.choose_spec
  obtain ⟨rfl, rfl, rfl⟩ := sorted_unique hxy hyz hab hbd he
  exact ht

theorem triple_card {x y z : V} (hxy : x < y) (hyz : y < z) : #↥({x,y,z} : Set V) = 3 := by
  rw [mk_insert (by simp [hxy.ne, (hxy.trans hyz).ne]),
    mk_insert (by simp [hyz.ne]), mk_singleton]
  norm_cast

theorem peel [WellFoundedLT V] {A : Set V} {n : Cardinal.{u}} (h : n + 1 ≤ #A) :
    ∃ x ∈ A, ∃ B ⊆ A, n ≤ #B ∧ ∀ y ∈ B, x < y := by
  have hp : 0 < #A := zero_lt_one.trans_le ((self_le_add_left ..).trans h)
  obtain ⟨⟨x, hx⟩⟩ := mk_ne_zero_iff.mp hp.ne'
  obtain ⟨m, hm⟩ := WellFoundedLT.exists_minimal inferInstance A ⟨x, hx⟩
  have hmin := minimal_iff_isLeast.mp hm
  refine ⟨m, hm.1, A \ {m}, sdiff_subset, ?_, fun y hy =>
    lt_of_le_of_ne (hmin.2 hy.1) (fun he => hy.2 (show y = m from he.symm))⟩
  by_contra! hn
  have hl := (mk_insert_le (s := A \ {m}) (a := m)).trans_lt
    ((Cardinal.add_lt_add_iff_of_right_lt_aleph0 one_lt_aleph0).mpr hn)
  rw [insert_sdiff_self_of_mem hm.1] at hl
  exact hl.not_ge h

theorem four [WellFoundedLT V] {H : Set V} (h : 4 ≤ #H) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, ∃ w ∈ H, x < y ∧ y < z ∧ z < w := by
  obtain ⟨x, hx, A, hA, ha, hxa⟩ := peel (n := 3) (A := H) (by exact_mod_cast h)
  obtain ⟨y, hy, B, hB, hb, hyb⟩ := peel (n := 2) (A := A) (by exact_mod_cast ha)
  obtain ⟨z, hz, C, hC, hc, hzc⟩ := peel (n := 1) (A := B) (by exact_mod_cast hb)
  obtain ⟨⟨w, hw⟩⟩ := mk_ne_zero_iff.mp (zero_lt_one.trans_le hc).ne'
  exact ⟨x, hx, y, hA hy, z, hA (hB hz), w, hA (hB (hC hw)), hxa _ hy, hyb _ hz, hzc _ hw⟩

theorem palette (ht : ℵ₀ ≤ theta) (hp : #P = theta) :
    ∃ f : Option (Tag P) ↪ theta.ord.ToType, typein LT.lt (f none) = 0 := by
  classical
  have hsize : #(Option (Tag P)) = #theta.ord.ToType := by
    simp only [Tag, mk_option, mk_sum, mk_prod, Cardinal.lift_id, hp, mul_eq_self ht,
      add_eq_self ht, add_one_eq ht, mk_toType, card_ord]
  obtain ⟨e⟩ := Cardinal.eq.mp hsize
  have hpos : (0 : Ordinal) < typeLT theta.ord.ToType := by
    rw [type_toType, ord_pos]
    exact zero_lt_one.trans (one_lt_aleph0.trans_le ht)
  obtain ⟨p, hp'⟩ := typein_surj LT.lt hpos
  let g := e.trans (Equiv.swap (e none) p)
  refine ⟨g.toEmbedding, ?_⟩
  change typein LT.lt (Equiv.swap (e none) p (e none)) = 0
  rw [Equiv.swap_apply_left, hp']

theorem negative_of_ordered (ht : ℵ₀ ≤ theta) (hp : #P = theta)
    (c : Points lam → Points lam → Points lam → Option (Tag P))
    (h4 : NoFour c) (h0 : ∀ H : Set (Points lam), #H = lam → ¬White c H) : Negative lam theta := by
  obtain ⟨f, hf⟩ := palette ht hp
  obtain ⟨g, hg⟩ := unordered c
  refine ⟨fun A => f (g A), fun H p h => ?_⟩
  by_contra! hn
  have eq (x y z : Points lam) (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H)
      (hxy : x < y) (hyz : y < z) : f (c x y z) = p := by
    rw [← hg x y z hxy hyz]
    exact hn {x,y,z} (by
      rintro v (rfl|h)
      · exact hx
      rcases h with rfl|h
      · exact hy
      exact (show v = z from h).symm ▸ hz) (triple_card hxy hyz)
  split at h
  · rename_i he
    have heq : p = f none := (typein LT.lt).toRelEmbedding.injective (he.trans hf.symm)
    obtain ⟨B, hB, hb⟩ := subset_card h
    apply h0 B hb
    intro x hx y hy z hz hxy hyz
    exact f.injective ((eq _ _ _ (hB hx) (hB hy) (hB hz) hxy hyz).trans heq)
  · rename_i he
    obtain ⟨x, hx, y, hy, z, hz, w, hw, hxy, hyz, hzw⟩ := four h
    have h1 := eq _ _ _ hx hy hz hxy hyz
    cases ht' : c x y z with
    | none =>
      rw [ht'] at h1
      exact he (h1 ▸ hf)
    | some t =>
      rw [ht'] at h1
      exact h4 _ _ _ _ hxy hyz hzw t ht'
        (f.injective ((eq _ _ _ hx hy hw hxy (hyz.trans hzw)).trans h1.symm))
        (f.injective ((eq _ _ _ hx hz hw (hxy.trans hyz) hzw).trans h1.symm))
        (f.injective ((eq _ _ _ hy hz hw hyz hzw).trans h1.symm))

/-- Transport the tests to the full vertex order. -/
theorem Diagonal.negative [WellFoundedLT K] [IsRegularCardinalOrder K] [NoMaxOrder K]
    [OrderBot K] [IsRegularCardinalOrder (Points lam)] [NoMaxOrder (Points lam)]
    [Nonempty P] {L : P → Ladder (Points lam) lam} {S : Scale K lam} {base : Points lam}
    (hT : Diagonal L S mu base) (e : Pair K P mu) (ht : ℵ₀ ≤ theta) (hp : #P = theta)
    (hinf : ℵ₀ ≤ mu) (hk : #K = Order.succ mu) (hl : lam.IsSingular)
    (hcf : lam.ord.cof = #K) : Negative lam theta := by
  let f (x : Points lam) := (Order.enum (Ioi base) (isClub_Ioi base).isCofinal x).val
  have hf : StrictMono f := fun _ _ h => (Order.enum _ _).strictMono h
  let q (p : P) (x y : Points lam) := (L p).q S (f x) (f y)
  obtain ⟨c, hc, hw⟩ := tests e q
  apply negative_of_ordered ht hp c hc
  intro H hH h0
  have hV : lam < Order.cof (Points lam) := by
    rw [Order.cof_eq_cardinalMk]
    simpa only [Points, mk_toType, card_ord] using Order.lt_succ lam
  have hbase : f '' H ⊆ Ioi base := by
    rintro _ ⟨x, _, rfl⟩
    exact (Order.enum (Ioi base) (isClub_Ioi base).isCofinal x).property
  apply hT.hits e hinf hk hl hcf hV (f '' H) hbase ((mk_image_eq hf.injective).trans hH)
  rintro p _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hyz
  exact hw H h0 p x hx y hy z hz (hf.lt_iff_lt.mp hxy) (hf.lt_iff_lt.mp hyz)

/-- The diagonal hypothesis (T) formulated on initial ordinals. -/
def TraceCondition (mu lam : Cardinal.{u}) : Prop :=
  ∃ base : Points lam, typein LT.lt base = lam.ord ∧
    ∃ (S : Scale (Points mu) lam) (L : mu.ord.cof.out → Ladder (Points lam) lam),
      Diagonal L S mu base

theorem points_card (a : Cardinal.{u}) : #(Points a) = Order.succ a := by
  simp [Points]

theorem points_regular {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) :
    IsRegularCardinalOrder (Points a) := (isRegular_succ ha).isRegularCardinalOrder_toType

theorem points_nonempty (a : Cardinal.{u}) : Nonempty (Points a) :=
  mk_ne_zero_iff.mp ((points_card a).trans_ne (lt_of_le_of_lt (bot_le : 0 ≤ a) (Order.lt_succ _)).ne')

theorem points_no_max {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) : NoMaxOrder (Points a) := by
  have := points_nonempty a
  have := points_regular ha
  rw [← noTopOrder_iff_noMaxOrder, ← Order.one_lt_cof_iff, Order.cof_eq_cardinalMk, points_card]
  exact one_lt_aleph0.trans_le (ha.trans (Order.le_succ _))

/-- Theorem 5. All dependencies, including the pair construction and
the reduction to unordered triples, are proved in Lean. -/
theorem negative_of_traces (hm : mu.IsSingular) (hl : lam.IsSingular)
    (hcf : lam.ord.cof = Order.succ mu) (he : 2 ^ mu = Order.succ mu)
    (hT : TraceCondition mu lam) : Negative lam mu.ord.cof := by
  have := points_regular hm.aleph0_le
  have := points_regular hl.aleph0_le
  have := points_no_max hm.aleph0_le
  have := points_no_max hl.aleph0_le
  have := points_nonempty mu
  let := WellFoundedLT.toOrderBot (Points mu)
  have ht := (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
  have hp : #mu.ord.cof.out = mu.ord.cof := mk_out _
  have : Nonempty mu.ord.cof.out :=
    mk_ne_zero_iff.mp (hp.trans_ne (zero_lt_one.trans (one_lt_aleph0.trans_le ht)).ne')
  obtain ⟨base, _, S, L, hd⟩ := hT
  obtain ⟨e⟩ := pair_exists hm hp (points_card mu) (he.trans (points_card mu).symm)
  exact hd.negative e ht hp hm.aleph0_le (points_card mu) hl (hcf.trans (points_card mu).symm)

end Erdos1218
end
end

-- Convention1218.lean
/-!
# Equivalence with the finite-subset convention

This file identifies the abstract coloring theorem with the negation of
the partition arrow on Finsets. It works in an arbitrary universe.
The comparison in checks/Compare1218.lean tests it against the predicate
and targets of Formal Conjectures. Formalization by OpenAI Codex.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

def Arrow (lam theta : Cardinal.{u}) : Prop :=
  ∀ (X : Type u), #X = Order.succ lam →
    ∀ c : {s : Finset X // s.card = 3} → theta.ord.ToType,
      ∃ (p : theta.ord.ToType) (H : Set X),
        #H = (if typein LT.lt p = 0 then lam else 4) ∧
        ∀ (s : Finset X) (hs : s.card = 3), (↑s : Set X) ⊆ H → c ⟨s, hs⟩ = p

variable {lam theta : Cardinal.{u}}

theorem Negative.not_arrow (h : Negative lam theta) : ¬Arrow lam theta := by
  obtain ⟨c, hc⟩ := h
  intro h'
  obtain ⟨p, H, hH, hm⟩ := h' (Points lam) (points_card lam) (fun s ↦ c ↑s.val)
  obtain ⟨A, ha, hcard, hne⟩ := hc H p hH.ge
  obtain ⟨s, rfl, hs⟩ := (mk_set_eq_nat_iff_finset (n := 3)).mp (by simpa using hcard)
  exact hne (hm s hs ha)

theorem negative_iff (ht : 0 < theta) : Negative lam theta ↔ ¬Arrow lam theta := by
  classical
  refine ⟨Negative.not_arrow, fun hn ↦ ?_⟩
  by_contra h
  apply hn
  intro X hx c
  obtain ⟨f⟩ := Cardinal.eq.mp ((points_card lam).trans hx.symm)
  have hne : Nonempty theta.ord.ToType :=
    mk_ne_zero_iff.mp (by simpa using ht.ne')
  let d (A : Set (Points lam)) :=
    if hA : ∃ s : Finset X, (s : Set X) = f '' A ∧ s.card = 3 then
      c ⟨hA.choose, hA.choose_spec.2⟩
    else Classical.choice hne
  by_contra no
  apply h
  refine ⟨d, ?_⟩
  intro H p hH
  obtain ⟨B, hb, hB⟩ := subset_card hH
  by_contra all
  apply no
  refine ⟨p, f '' B, (mk_image_eq f.injective).trans hB, ?_⟩
  intro s hs ha
  let A := f.symm '' (s : Set X)
  have hu : f '' A = (s : Set X) := by simp [A, Set.image_image]
  have hsub : A ⊆ H := by
    apply Subset.trans _ hb
    rintro _ ⟨x, hx', rfl⟩
    obtain ⟨y, hy, rfl⟩ := ha hx'
    simpa using hy
  have hcard : #A = 3 := by
    rw [← mk_image_eq f.injective, hu]
    exact (mk_set_eq_nat_iff_finset (n := 3)).mpr ⟨s, rfl, hs⟩ |>.trans (by simp)
  have hc : d A = p := by
    by_contra hd
    exact all ⟨A, hsub, hcard, hd⟩
  have he : ∃ t : Finset X, (t : Set X) = f '' A ∧ t.card = 3 := ⟨s, hu.symm, hs⟩
  have heq : he.choose = s := Finset.coe_injective (he.choose_spec.1.trans hu)
  rw [show d A = c ⟨s,hs⟩ by
    unfold d
    rw [dite_eq_left he]
    exact congrArg c (Subtype.ext heq)] at hc
  exact hc

end Erdos1218
end
end

-- Club1218.lean
/-!
# Normal cofinal maps and the diagonal condition

Formalization by OpenAI Codex. The same cofinal enumeration supplies
the cardinals for the scale and the maps to the relevant suprema.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

variable {K V X : Type u} [LinearOrder K] [WellFoundedLT K] [IsRegularCardinalOrder K]
  [NoMaxOrder K] [LinearOrder V] [WellFoundedLT V] [LinearOrder X] [WellFoundedLT X]
  {mu lam : Cardinal.{u}}

/-- Build a continuous cofinal map by taking the least upper bound of
all earlier requests, each strictly above a prescribed cofinal value
and the previous value of the map. -/
theorem normal_cofinal (hk : ℵ₀ ≤ #K) (hco : Order.cof X = #K) :
    ∃ g : K → X, Order.IsNormal g ∧ IsCofinal (range g) := by
  have : NoMaxOrder X := by
    rw [← noTopOrder_iff_noMaxOrder, ← Order.cof_ne_one_iff, hco]
    exact (one_lt_aleph0.trans_le hk).ne'
  obtain ⟨A, hc, ha⟩ := Order.exists_cof_eq X
  obtain ⟨e⟩ := Cardinal.eq.mp (ha.trans hco).symm
  choose next hn using fun x : X => exists_gt x
  let raise (i : K) (x : X) := next (max x (e i).val)
  have step (i : K) (f : (j : K) → j < i → X) :
      ∃ y, IsLUB (range fun j : Iio i => raise j.val (f j.val j.property)) y := by
    let U := range fun j : Iio i => raise j.val (f j.val j.property)
    have hs : #U < Order.cof X :=
      mk_range_le.trans_lt ((mk_Iio_lt i ord_cardinalMk).trans_eq hco.symm)
    have hb : BddAbove U := .of_not_isCofinal fun h => hs.not_ge (Order.cof_le h)
    obtain ⟨y, hy⟩ := WellFoundedLT.exists_minimal inferInstance _ hb
    exact ⟨y, minimal_iff_isLeast.mp hy⟩
  let F (i : K) (f : (j : K) → j < i → X) := (step i f).choose
  let g : K → X := wellFounded_lt.fix (C := fun _ => X) F
  have he (i : K) : IsLUB (range fun j : Iio i => raise j.val (g j.val)) (g i) := by
    have h : g i = F i (fun j _ => g j) := wellFounded_lt.fix_eq F i
    rw [h]
    exact (step i (fun j _ => g j)).choose_spec
  have le (j i : K) (h : j < i) : raise j (g j) ≤ g i := (he i).1 ⟨⟨j, h⟩, rfl⟩
  refine ⟨g, Order.isNormal_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    exact ((le_max_left ..).trans_lt (hn _)).trans_le (le i j hij)
  · intro i hi y hy
    apply (he i).2
    rintro _ ⟨j, rfl⟩
    obtain ⟨k, hjk, hki⟩ := hi.lt_iff_nonempty_Ioo.mp j.property
    exact (le j.val k hjk).trans (hy k hki)
  · intro y
    obtain ⟨z, hz, hyz⟩ := hc y
    obtain ⟨j, hj⟩ := e.surjective ⟨z, hz⟩
    obtain ⟨i, hji⟩ := exists_gt j
    have hz' : z = (e j).val := (congrArg Subtype.val hj).symm
    refine ⟨g i, mem_range_self i, hyz.trans ?_⟩
    rw [hz']
    exact (le_max_right ..).trans ((hn _).le.trans (le j i hji))

theorem continuous_below {top : V} (hk : ℵ₀ ≤ #K) (hco : Order.cof (Iio top) = #K) :
    ∃ g : K → V, Order.IsNormal g ∧ Approaches g top := by
  obtain ⟨u, hu, hc⟩ := normal_cofinal hk hco
  let g (i : K) := (u i).val
  have hg : StrictMono g := fun _ _ h => hu.strictMono h
  refine ⟨g, Order.isNormal_iff.mpr ⟨hg, ?_⟩, fun i => (u i).property, ?_⟩
  · intro i hi y hy
    rcases lt_or_ge y top with h|h
    · exact (hu.le_iff_forall_le hi (b := ⟨y, h⟩)).mpr hy
    · exact (show g i < top from (u i).property).le.trans h
  · intro y hy
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hc ⟨y, hy⟩
    obtain ⟨i, hji⟩ := exists_gt j
    exact ⟨i, fun k hk' => lt_of_le_of_lt (show y ≤ g j from hj) (hg (hji.trans_le hk'))⟩

theorem scale_exists (hk : ℵ₀ ≤ #K) (hl : lam.IsSingular)
    (hcf : lam.ord.cof = #K) : Nonempty (Scale K lam) := by
  let X := lam.ord.ToType
  obtain ⟨u, hu, hc⟩ := normal_cofinal hk ((cof_toType lam.ord).trans hcf)
  let m (i : K) := max #K #(Iio (u i))
  refine ⟨⟨m, ?_, fun i => hk.trans (le_max_left ..), fun i => le_max_left .., ?_, ?_⟩⟩
  · intro i j hij
    exact max_le_max le_rfl (mk_le_mk_of_subset (fun _ hx => lt_of_lt_of_le hx (hu.monotone hij)))
  · intro i
    refine max_lt (hcf.symm.trans_lt hl.cof_ord_lt) ?_
    simpa only [mk_toType, card_ord] using mk_Iio_lt (u i) (by simp)
  · intro a ha
    have hs : a.ord < typeLT X := by
      rw [type_toType, ord_lt_ord]
      exact ha
    obtain ⟨x, hx⟩ := typein_surj LT.lt hs
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hc x
    have he : #(Iio x) = a := by
      have heq := congrArg Ordinal.card hx
      rw [card_typein, card_ord] at heq
      exact heq
    exact ⟨i, he.symm.trans_le ((mk_le_mk_of_subset (fun _ h => lt_of_lt_of_le h hi)).trans
      (le_max_right ..))⟩

omit [IsRegularCardinalOrder K] [WellFoundedLT K] [NoMaxOrder K] in
theorem Scale.cap_lt (S : Scale K lam) (a : K) : S.cap a < lam :=
  (ciSup_le' (fun i : Iio a => S.mono (le_of_lt i.property))).trans_lt (S.small a)

/-- A uniform local bound on the traces implies the diagonal bound. -/
theorem works_of_few {base top : V} (hk : ℵ₀ < #K) (hco : Order.cof (Iio top) = #K)
    (hbt : base < top) (S : Scale K lam) (L : Ladder V lam)
    (few : ∀ d > base, ∀ tau < lam, L.Few mu tau d top) : Works L S mu top := by
  have : Nonempty K := mk_ne_zero_iff.mp
    (zero_lt_one.trans (one_lt_aleph0.trans hk)).ne'
  obtain ⟨u, hn, hu⟩ := continuous_below hk.le hco
  obtain ⟨j, hj⟩ := hu.2 base hbt
  choose f hf using fun i : K => exists_gt i
  have hk' : Order.cof K ≠ ℵ₀ := (hk.trans_eq Order.cof_eq_cardinalMk.symm).ne'
  have hd := IsClub.diag (f := fun i => Ioi (f i)) hk' (fun i => isClub_Ioi (f i))
  refine ⟨u, hn, hu, ((hd.inter_Ioi j).isStationary hk').mono ?_⟩
  intro a ha
  have hl : Order.IsSuccLimit a := by
    refine ⟨not_isMin_iff.mpr ⟨j, ha.2⟩, fun i hi => ?_⟩
    exact (show f i < a from ha.1 i hi.lt).not_ge (hi.ge_of_gt (hf i))
  exact ⟨hl, few (u a) (hj a (le_of_lt ha.2)) _ (S.cap_lt a)⟩

theorem exists_base (lam : Cardinal.{u}) :
    ∃ b : Points lam, typein LT.lt b = lam.ord := by
  have h : lam.ord < typeLT (Points lam) := by
    rw [type_toType, ord_lt_ord]
    exact Order.lt_succ _
  exact typein_surj LT.lt h

theorem traces_of_few (hm : mu.IsSingular) (hl : lam.IsSingular)
    (hcf : lam.ord.cof = Order.succ mu) {base : Points lam}
    (hb : typein LT.lt base = lam.ord) (L : Ladder (Points lam) lam)
    (few : ∀ d > base, ∀ top, ∀ tau < lam, L.Few mu tau d top) :
    TraceCondition mu lam := by
  have := points_regular hm.aleph0_le
  have := points_no_max hm.aleph0_le
  have hk : ℵ₀ < #(Points mu) :=
    (hm.aleph0_le.trans_lt (Order.lt_succ mu)).trans_eq (points_card mu).symm
  obtain ⟨S⟩ := scale_exists hk.le hl (hcf.trans (points_card mu).symm)
  have ht := (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
  have hp : Nonempty mu.ord.cof.out :=
    mk_ne_zero_iff.mp ((mk_out _).trans_ne (zero_lt_one.trans (one_lt_aleph0.trans_le ht)).ne')
  refine ⟨base, hb, S, fun _ => L, fun top hbt hco => ⟨Classical.choice hp, ?_⟩⟩
  exact works_of_few hk hco hbt S L (fun d hd => few d hd top)

end Erdos1218
end
end

-- Square1218.lean
/-!
# Two square hypotheses

Formalization by OpenAI Codex. We use Schimmerling's square with width
bound and the indexed square of Cummings, Foreman and Magidor as in
Lambie-Hanson, *Aronszajn trees, square principles, and stationary
reflection*, Definitions 1.3 and 2.1.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

variable {V K : Type u} [LinearOrder V] [WellFoundedLT V]
  [LinearOrder K] {mu lam : Cardinal.{u}}

/-- A club in the initial segment below t. At zero and successors
this convention admits the empty set and the predecessor singleton,
respectively. -/
structure ClubAt (t : V) (D : Set V) : Prop where
  down : D ⊆ Iio t
  hits : ∀ x < t, ∃ y ∈ D, x ≤ y
  closed : ∀ d < t, (∃ x, x < d) → Acc D d → d ∈ D

/-- Schimmerling's coherent families of clubs of width at most μ. -/
def SquareWidth (lam mu : Cardinal.{u}) : Prop :=
  ∃ F : Points lam → Set (Set (Points lam)),
    (∀ t, (F t).Nonempty) ∧ (∀ t, #(F t) ≤ mu) ∧
    (∀ t, ∀ D ∈ F t, ClubAt t D ∧ typeLT D ≤ lam.ord) ∧
    (∀ t, ∀ D ∈ F t, ∀ d < t, (∃ x, x < d) → Acc D d → D ∩ Iio d ∈ F d)

/-- Lemma 4, ordinary width. The representative for a trace can
be the trace itself. -/
theorem SquareWidth.traces (hs : SquareWidth lam mu) (hm : mu.IsSingular)
    (hl : lam.IsSingular) (hcf : lam.ord.cof = Order.succ mu) : TraceCondition mu lam := by
  obtain ⟨F, hF, hsize, hclub, hc⟩ := hs
  choose C hC using hF
  let L : Ladder (Points lam) lam := {
    C := C
    down := fun t => (hclub t _ (hC t)).1.down
    hits := fun t => (hclub t _ (hC t)).1.hits
    closed := fun t => (hclub t _ (hC t)).1.closed
    otp := fun t => (hclub t _ (hC t)).2
  }
  obtain ⟨base, hb⟩ := exists_base lam
  refine traces_of_few hm hl hcf hb L (fun d hd top tau _ =>
    ⟨F d, hsize d, fun t ht _ ha _ => ?_⟩)
  exact ⟨C t ∩ Iio d, hc t _ (hC t) d ht ⟨base, hd⟩ ha, base, hd,
    fun y _ hy => ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩⟩

/-- The indexed clubs, with their first available indices. The separate
type bounds will be varied below. Values before the first available
index play no role. -/
structure Indexed (V K : Type u) [LinearOrder V] [LinearOrder K] where
  start : V → K
  C : V → K → Set V
  club : ∀ t i, start t ≤ i → ClubAt t (C t i)
  mono : ∀ t i j, start t ≤ i → i < j → C t i ⊆ C t j
  coherent : ∀ t i, start t ≤ i → ∀ d < t, (∃ x, x < d) → Acc (C t i) d →
    start d ≤ i ∧ C t i ∩ Iio d = C d i
  cover : ∀ d t, d < t → Order.IsSuccLimit d → Order.IsSuccLimit t →
    ∃ i, start d ≤ i ∧ start t ≤ i ∧ Acc (C t i) d

/-- The common weaker type bound used in the proof, with μ⁺ indices. -/
def BoundedIndexed (lam mu : Cardinal.{u}) : Prop :=
  ∃ D : Indexed (Points lam) (Points mu),
    ∀ t i, D.start t ≤ i → typeLT (D.C t i) ≤ lam.ord

/-- Cummings–Foreman–Magidor indexed square, for cf λ = μ⁺. -/
def IndexedSquare (lam mu : Cardinal.{u}) : Prop :=
  ∃ (D : Indexed (Points lam) (Points mu)) (r : Points mu → Cardinal.{u}),
    StrictMono r ∧ (∀ i, (r i).IsRegular) ∧ (∀ i, r i < lam) ∧
    (∀ c < lam, ∃ i, c ≤ r i) ∧
    ∀ t i, D.start t ≤ i → typeLT (D.C t i) < (r i).ord

theorem IndexedSquare.bounded (h : IndexedSquare lam mu) : BoundedIndexed lam mu := by
  obtain ⟨D, r, _, _, hr, _, ht⟩ := h
  exact ⟨D, fun t i hi => ((ht t i hi).trans (ord_lt_ord.mpr (hr i))).le⟩

omit [WellFoundedLT V] in
theorem limit_of_acc {d : V} {A : Set V} (hd : ∃ x, x < d) (ha : Acc A d) :
    Order.IsSuccLimit d := by
  refine ⟨not_isMin_iff.mpr hd, fun y hy => ?_⟩
  obtain ⟨x, _, hyx, hxd⟩ := ha y hy.lt
  exact hxd.not_ge (hy.ge_of_gt hyx)

theorem limit_of_typein {d : V} (hd : Order.IsSuccLimit (typein LT.lt d)) :
    Order.IsSuccLimit d := by
  have hc : 1 < Order.cof (Iio d) := by
    rw [Order.cof_Iio]
    exact Ordinal.one_lt_cof_iff.mpr hd
  have : NoMaxOrder (Iio d) := by
    rw [← noTopOrder_iff_noMaxOrder, ← Order.cof_ne_one_iff]
    exact hc.ne'
  obtain ⟨x⟩ := Order.cof_ne_zero_iff.mp (zero_lt_one.trans hc).ne'
  apply limit_of_acc (A := Iio d) ⟨x.val, x.property⟩
  intro y hy
  obtain ⟨z, hz⟩ := exists_gt (⟨y, hy⟩ : Iio d)
  exact ⟨z.val, z.property, hz, z.property⟩

/-- Below the initial ordinal of every uncountable λ there are already
λ nonzero limits, as witnessed by α ↦ ω · (α + 1). -/
theorem many_limits (hl : ℵ₀ < lam) {base : V} (hb : typein LT.lt base = lam.ord) :
    lam ≤ #{x | x < base ∧ Order.IsSuccLimit x} := by
  let X := lam.ord.ToType
  let a (x : X) := ω * Order.succ (typein LT.lt x)
  have hlt (x : X) : a x < lam.ord := by
    have hω : (ω : Ordinal) < lam.ord := lt_ord.mpr (card_omega0.trans_lt hl)
    have hx : typein LT.lt x < lam.ord := (typein_lt_type LT.lt x).trans_eq (type_toType _)
    unfold a
    rw [lt_ord, card_mul]
    exact mul_lt_of_lt hl.le (lt_ord.mp hω) (lt_ord.mp ((isSuccLimit_ord hl.le).succ_lt hx))
  have hex (x : X) : ∃ y : V, typein LT.lt y = a x :=
    typein_surj LT.lt ((hlt x).trans (hb.symm.trans_lt (typein_lt_type LT.lt base)))
  choose f hf using hex
  have hstrict : StrictMono f := by
    intro x y h
    apply (typein_lt_typein LT.lt).mp
    rw [hf x, hf y]
    exact (isNormal_mul_right omega0_pos).strictMono
      (Order.succ_lt_succ_iff.mpr ((typein_lt_typein LT.lt).mpr h))
  have hsub : range f ⊆ {x | x < base ∧ Order.IsSuccLimit x} := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(typein_lt_typein LT.lt).mp ((hf x).trans_lt ((hlt x).trans_eq hb.symm)),
      limit_of_typein ?_⟩
    rw [hf x]
    exact isSuccLimit_mul_left isSuccLimit_omega0 (lt_of_le_of_lt bot_le (Order.lt_succ _))
  have hsize := mk_le_mk_of_subset hsub
  rw [mk_range_eq _ hstrict.injective, mk_toType, card_ord] at hsize
  exact hsize


namespace Indexed
variable (D : Indexed V K)

def smallIndices (d : V) (tau : Cardinal.{u}) : Set K :=
  {i | D.start d ≤ i ∧ #(D.C d i) ≤ tau}

theorem smallIndices_bound [WellFoundedLT K] [IsRegularCardinalOrder K]
    (hk : #K = Order.succ mu) (hk' : ℵ₀ ≤ #K) (hkl : #K < lam)
    {base d : V} (hb : typein LT.lt base = lam.ord) (hd : base < d)
    (hlim : Order.IsSuccLimit d) {tau : Cardinal.{u}} (ht : tau < lam) :
    #(D.smallIndices d tau) ≤ mu := by
  let I := D.smallIndices d tau
  have hnc : ¬IsCofinal I := by
    intro hc
    let U := ⋃ i : I, D.C d i.val
    have small : #U < lam := by
      have hu : #U ≤ max #K tau :=
        many_bound (hk'.trans (le_max_left ..)) ((mk_set_le I).trans (le_max_left ..))
          (fun i => i.property.2.trans (le_max_right ..))
      exact hu.trans_lt (max_lt hkl ht)
    have sub : {x | x < base ∧ Order.IsSuccLimit x} ⊆ U := by
      rintro x ⟨hx, hxl⟩
      obtain ⟨i, _, hi, ha⟩ := D.cover x d (hx.trans hd) hxl hlim
      obtain ⟨j, hj, hij⟩ := hc i
      have hmem := (D.club d i hi).closed x (hx.trans hd) (not_isMin_iff.mp hxl.not_isMin) ha
      refine mem_iUnion.mpr ⟨⟨j, hj⟩, ?_⟩
      rcases hij.eq_or_lt with he | he
      · exact he ▸ hmem
      · exact D.mono d i j hi he hmem
    exact small.not_ge ((many_limits (hk'.trans_lt hkl) hb).trans (mk_le_mk_of_subset sub))
  obtain ⟨j, hj⟩ := not_isCofinal_iff.mp hnc
  have sub : I ⊆ Iio j := fun i hi => hj i hi
  exact (mk_le_mk_of_subset sub).trans
    (Order.lt_succ_iff.mp ((mk_Iio_lt j ord_cardinalMk).trans_eq hk))

/-- Use the first available club at each vertex. -/
def ladder (ho : ∀ t i, D.start t ≤ i → typeLT (D.C t i) ≤ lam.ord) : Ladder V lam where
  C t := D.C t (D.start t)
  down t := (D.club t _ le_rfl).down
  hits t := (D.club t _ le_rfl).hits
  closed t := (D.club t _ le_rfl).closed
  otp t := ho t _ le_rfl

theorem few [WellFoundedLT K] [IsRegularCardinalOrder K]
    (ho : ∀ t i, D.start t ≤ i → typeLT (D.C t i) ≤ lam.ord)
    (hk : #K = Order.succ mu) (hk' : ℵ₀ ≤ #K) (hkl : #K < lam)
    {base d : V} (hb : typein LT.lt base = lam.ord) (hd : base < d)
    (top : V) {tau : Cardinal.{u}} (ht : tau < lam) :
    (D.ladder ho).Few mu tau d top := by
  by_cases hlim : Order.IsSuccLimit d
  · let I := D.smallIndices d tau
    let R := D.C d '' I
    have hr : #R ≤ mu := mk_image_le.trans (D.smallIndices_bound hk hk' hkl hb hd hlim ht)
    refine ⟨R, hr, fun t hdt _ ha hs => ?_⟩
    obtain ⟨hi, he⟩ := D.coherent t (D.start t) le_rfl d hdt ⟨base, hd⟩ ha
    have hsize : #(D.C d (D.start t)) ≤ tau := by
      rw [← he]
      exact hs
    refine ⟨D.C d (D.start t), ⟨D.start t, ⟨hi, hsize⟩, rfl⟩, base, hd, fun x _ hx => ?_⟩
    rw [← he]
    exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  · exact ⟨∅, by simp, fun _ _ _ ha _ => (hlim (limit_of_acc ⟨base, hd⟩ ha)).elim⟩

end Indexed

/-- Lemma 4 with only the type bound ≤ λ on the indexed system. -/
theorem BoundedIndexed.traces (hs : BoundedIndexed lam mu) (hm : mu.IsSingular)
    (hl : lam.IsSingular) (hcf : lam.ord.cof = Order.succ mu) : TraceCondition mu lam := by
  obtain ⟨D, ho⟩ := hs
  obtain ⟨base, hb⟩ := exists_base lam
  have := points_regular hm.aleph0_le
  have hk := points_card mu
  have hk' : ℵ₀ ≤ #(Points mu) := (hm.aleph0_le.trans (Order.le_succ _)).trans_eq hk.symm
  have hkl : #(Points mu) < lam := (hk.trans hcf.symm).trans_lt hl.cof_ord_lt
  refine traces_of_few hm hl hcf hb (D.ladder ho) (fun d hd top tau ht => ?_)
  exact D.few ho hk hk' hkl hb hd top ht

theorem IndexedSquare.traces (hs : IndexedSquare lam mu) (hm : mu.IsSingular)
    (hl : lam.IsSingular) (hcf : lam.ord.cof = Order.succ mu) : TraceCondition mu lam :=
  hs.bounded.traces hm hl hcf

/-- Theorem 1. The local power equality and either square assumption
suffice, without any strong-limit assumption on λ. -/
theorem negative_of_square (hm : mu.IsSingular) (hl : lam.IsSingular)
    (hcf : lam.ord.cof = Order.succ mu) (he : 2 ^ mu = Order.succ mu)
    (hs : SquareWidth lam mu ∨ IndexedSquare lam mu) : Negative lam mu.ord.cof := by
  apply negative_of_traces hm hl hcf he
  exact hs.elim (fun h => h.traces hm hl hcf) (fun h => h.traces hm hl hcf)

end Erdos1218
end
end

-- Bloom1218.lean
/-!
# The parameters of Erdős problem 1218

Formalization by OpenAI Codex. These are the first target and the
palette in the question of Erdős, Hajnal and Rado. GCH is used only at
ℵ_ω. Both results are conditional on additional combinatorial hypotheses.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace Erdos1218

theorem bloom_cof_mu : (ℵ_ ω : Cardinal.{0}).ord.cof = ℵ₀ := by
  rw [ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0]

theorem bloom_mu_singular : (ℵ_ ω : Cardinal.{0}).IsSingular := by
  refine ⟨aleph0_le_aleph _, ?_⟩
  rw [bloom_cof_mu]
  exact ne_of_lt (by simp)

theorem bloom_cof_lam :
    (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}).ord.cof = Order.succ (ℵ_ ω) := by
  rw [ord_aleph, cof_omega (isSuccLimit_omega _), cof_omega_add_one, succ_aleph]

theorem bloom_lam_singular : (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}).IsSingular := by
  refine ⟨aleph0_le_aleph _, ?_⟩
  rw [bloom_cof_lam, succ_aleph]
  apply ne_of_lt
  rw [aleph_lt_aleph, lt_omega_iff_card_lt]
  simp

/-- The diagonal hypothesis gives the desired negative relation at
the first singular parameters of the problem. -/
theorem bloom_of_traces (hg : ∀ a : Ordinal.{0}, 2 ^ ℵ_ a = ℵ_ (Order.succ a))
    (ht : TraceCondition (ℵ_ ω : Cardinal.{0}) (ℵ_ (ω_ (ω + 1)))) :
    Negative (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) ℵ₀ := by
  have he : (2 : Cardinal.{0}) ^ ℵ_ ω = Order.succ (ℵ_ ω) := by
    rw [hg, succ_aleph, Order.succ_eq_add_one]
  rw [← bloom_cof_mu]
  exact negative_of_traces bloom_mu_singular bloom_lam_singular bloom_cof_lam he ht

/-- Conditional answer to problem 1218 under GCH and either square
hypothesis. The zero target is λ, strictly below the vertex cardinal. -/
theorem bloom_of_square (hg : ∀ a : Ordinal.{0}, 2 ^ ℵ_ a = ℵ_ (Order.succ a))
    (hs : SquareWidth (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) (ℵ_ ω) ∨
      IndexedSquare (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) (ℵ_ ω)) :
    Negative (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) ℵ₀ := by
  apply bloom_of_traces hg
  rcases hs with h|h
  · exact h.traces bloom_mu_singular bloom_lam_singular bloom_cof_lam
  · exact h.traces bloom_mu_singular bloom_lam_singular bloom_cof_lam

end Erdos1218
end
end

-- Audit1218.lean
/-!
# Conditional versions of the finite-subset statement of Erdős problem 1218

See ../checks/Compare1218.lean for the comparison with Formal Conjectures.
-/

@[expose] public section

open Cardinal Ordinal
open scoped Cardinal Ordinal
namespace Erdos1218

theorem finset_of_square
    (additional : SquareWidth (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) (ℵ_ ω) ∨
      IndexedSquare (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) (ℵ_ ω))
    (gch : ∀ a : Ordinal.{0}, 2 ^ ℵ_ a = ℵ_ (Order.succ a)) :
    ¬ Arrow (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) ℵ₀ :=
  (bloom_of_square gch additional).not_arrow

theorem finset_of_traces
    (additional : TraceCondition (ℵ_ ω : Cardinal.{0}) (ℵ_ (ω_ (ω + 1))))
    (gch : ∀ a : Ordinal.{0}, 2 ^ ℵ_ a = ℵ_ (Order.succ a)) :
    ¬ Arrow (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}) ℵ₀ :=
  (bloom_of_traces gch additional).not_arrow

end Erdos1218

#print axioms Erdos1218.negative_of_square
#print axioms Erdos1218.negative_of_traces
#print axioms Erdos1218.negative_iff
#print axioms Erdos1218.SquareWidth.traces
#print axioms Erdos1218.IndexedSquare.traces
#print axioms Erdos1218.BoundedIndexed.traces
#print axioms Erdos1218.bloom_of_square
#print axioms Erdos1218.bloom_of_traces
#print axioms Erdos1218.finset_of_square
#print axioms Erdos1218.finset_of_traces
end
