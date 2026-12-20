module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Cofinality.Club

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
