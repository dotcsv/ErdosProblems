module

public import Walk1218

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
