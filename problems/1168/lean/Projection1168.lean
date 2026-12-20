module

public import Base1168
public import Mathlib.Order.OrderIsoNat

/-!
# Projection of a nonregular uniform ultrafilter

We use two instances of the same descent, indexed by the initial ordinal
of ℵω. The first compresses sparse sections to the preceding level.
The second lowers points within their levels until almost every point is
closed under a prescribed sequence of functions.

At any stage we take a point of least rank among the initial point and
the previous outputs. Preimages of small sets stay small by induction
and regularity, since they lie in a union indexed by the earlier stages.
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal

namespace Erdos1168
namespace Projection

abbrev size (n : ℕ) : Cardinal.{0} := ℵ_ ((n : Ordinal) + 1)

theorem size_lt (n : ℕ) : size n < ℵ_ ω :=
  aleph_lt_aleph.mpr (by simpa using natCast_lt_omega0 (n + 1))

theorem eventual_bound {b : Cardinal.{0}} (hb : b < ℵ_ ω) :
    ∃ N : ℕ, ∀ n ≥ N, b < ℵ_ (n : Ordinal) := by
  obtain ⟨o, ho, hN⟩ := (isNormal_aleph.lt_iff_exists_lt isSuccLimit_omega0).mp hb
  obtain ⟨N, rfl⟩ := lt_omega0.mp ho
  exact ⟨N, fun n hn => hN.trans_le (aleph_le_aleph.mpr (Nat.cast_le.mpr hn))⟩

theorem prev_lt (n : ℕ) : ℵ_ (n : Ordinal) < size n :=
  aleph_lt_aleph.mpr (lt_add_one _)

variable {Z : ℕ → Type} {R : Type*} [LinearOrder R] [WellFoundedLT R]

/-- Test smallness globally in the first descent and on each level in the second. -/
def Preserves (v : (n : ℕ) → Z n → Point) (n : ℕ) (f : Point → Point) : Prop :=
  ∀ Y : Set Point, #(v n ⁻¹' Y) < size n → #(v n ⁻¹' (f ⁻¹' Y)) < size n

theorem finite_drops (S : Set Ground) (r : Ground → R)
    (h : ∀ i ∈ S, ∀ j ∈ S, i < j → r j < r i) : S.Finite := by
  have : WellFoundedGT S := (InvImage.wf (fun i : S => r i) wellFounded_lt).mono
    (fun i j hij => h j j.property i i.property hij)
  exact finite_coe_iff.mp (Finite.of_wellFoundedLT_of_wellFoundedGT S)

/-- Form the input at stage i from outputs at all stages strictly below i. -/
theorem least_input (rank : Point → R) (i : Ground) (g : Iio i → Point → Point) :
    ∃ f : Point → Point,
      (∀ x, f x = x ∨ ∃ j : Iio i, f x = g j x) ∧
      ∀ x (j : Iio i), rank (f x) ≤ rank (g j x) := by
  have wf := InvImage.wf rank wellFounded_lt
  have aux (x : Point) : ∃ y : Point, (y = x ∨ ∃ j : Iio i, y = g j x) ∧
      ∀ j, rank y ≤ rank (g j x) := by
    obtain ⟨y, hy, hmin⟩ := wf.has_min {y | y = x ∨ ∃ j : Iio i, y = g j x}
      ⟨x, Or.inl rfl⟩
    exact ⟨y, hy, fun j => not_lt.mp (hmin _ (Or.inr ⟨j, rfl⟩))⟩
  choose f hf using aux
  exact ⟨f, fun x => (hf x).1, fun x => (hf x).2⟩

theorem iterate (rank : Point → R) (e : (Point → Point) → Point → Point) :
    ∃ f : Ground → Point → Point,
      (∀ i x, f i x = x ∨ ∃ j < i, f i x = e (f j) (f j x)) ∧
      ∀ i j, j < i → ∀ x, rank (f i x) ≤ rank (e (f j) (f j x)) := by
  choose L hL using least_input rank
  let G (i : Ground) (g : (j : Ground) → j < i → Point → Point) :=
    L i (fun j => let a := g j.val j.property; e a ∘ a)
  let f := wellFounded_lt.fix (C := fun _ => Point → Point) G
  let outputs (i : Ground) (j : Iio i) := e (f j.val) ∘ f j.val
  have hf (i : Ground) : f i = L i (outputs i) := wellFounded_lt.fix_eq G i
  refine ⟨f, ?_, ?_⟩
  · intro i x
    rw [hf i]
    rcases (hL i (outputs i)).1 x with h | ⟨j, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨j.val, j.property, h⟩
  · intro i j hji x
    rw [hf i]
    exact (hL i (outputs i)).2 x ⟨j, hji⟩

/-- The regularity argument applies directly to preimages, without enumerating
finite histories or requiring injectivity of the individual lowering maps. -/
theorem preserves_iterate (v : (n : ℕ) → Z n → Point)
    (e : (Point → Point) → Point → Point) (he : ∀ f n, Preserves v n (e f))
    (f : Ground → Point → Point)
    (hf : ∀ i x, f i x = x ∨ ∃ j < i, f i x = e (f j) (f j x))
    (i : Ground) (n : ℕ) (hi : #(Iio i) < size n) : Preserves v n (f i) := by
  revert hi
  refine wellFounded_lt.induction (C := fun i : Ground =>
    #(Iio i) < size n → Preserves v n (f i)) i ?_
  · intro i ih hi Y hY
    let T (j : Iio i) := v n ⁻¹' (f j.val ⁻¹' (e (f j.val) ⁻¹' Y))
    have ht (j : Iio i) : #(T j) < size n := by
      have hj := (mk_le_mk_of_subset (Iio_subset_Iio j.property.le)).trans_lt hi
      exact ih j.val j.property hj _ (he (f j.val) n Y hY)
    have hu : #(⋃ j, T j) < size n :=
      (card_iUnion_lt_iff_forall_of_isRegular (isRegular_aleph_add_one _) hi).mpr ht
    have sub : v n ⁻¹' (f i ⁻¹' Y) ⊆ (v n ⁻¹' Y) ∪ ⋃ j, T j := by
      intro x hx
      change f i (v n x) ∈ Y at hx
      rcases hf i (v n x) with h | ⟨j, hj, h⟩
      · exact Or.inl (show v n x ∈ Y from h ▸ hx)
      · rw [h] at hx
        exact Or.inr (mem_iUnion.mpr ⟨⟨j,hj⟩, hx⟩)
    exact ((mk_le_mk_of_subset sub).trans (mk_union_le _ _)).trans_lt
      (add_lt_of_lt (aleph0_le_aleph _) hY hu)

/-- Some projection admits no further strict drop on a large set by a map
preserving the small sets on every level. -/
theorem terminal {U : Ultrafilter Ground} (hir : ¬ IsRegularizing U)
    (s : Ground → Point) (v : (n : ℕ) → Z n → Point) (rank : Point → R) :
    ∃ f : Point → Point, (∃ N : ℕ, ∀ n ≥ N, Preserves v n f) ∧
      ∀ e : Point → Point, (∀ n, Preserves v n e) →
        {x | rank (e (f (s x))) < rank (f (s x))} ∉ U := by
  classical
  by_contra hn
  have step (a : Point → Point) :
      ∃ e : Point → Point, (∀ n, Preserves v n e) ∧
        ((∃ N : ℕ, ∀ n ≥ N, Preserves v n a) →
          {x | rank (e (a (s x))) < rank (a (s x))} ∈ U) := by
    by_cases ha : ∃ N : ℕ, ∀ n ≥ N, Preserves v n a
    · by_contra h
      exact hn ⟨a, ha, fun e he hmem => h ⟨e, he, fun _ => hmem⟩⟩
    · exact ⟨id, fun _ _ hy => hy, fun h => (ha h).elim⟩
  choose e he using step
  obtain ⟨f, hf, hle⟩ := iterate rank e
  let r (x : Ground) := {i | rank (e (f i) (f i (s x))) < rank (f i (s x))}
  apply hir
  refine ⟨r, fun x => ?_, fun i => ?_⟩
  · exact finite_drops _ (fun i => rank (f i (s x))) fun i hi j _ hij =>
      (hle j i hij (s x)).trans_lt hi
  · apply (he (f i)).2
    have hi : #(Iio i) < ℵ_ ω := (mk_Iio_lt i (by simp [Ground])).trans_eq ground_card
    obtain ⟨N,hN⟩ := eventual_bound hi
    exact ⟨N, fun n hn => preserves_iterate v e (fun a => (he a).1) f hf i n
      ((hN n hn).trans (prev_lt n))⟩

def whole (_ : ℕ) : Point → Point := id

def ray (n : ℕ) : Level n → Point := Sigma.mk n

def slice (S : Set Point) (n : ℕ) := ray n ⁻¹' S

def Strong (U : Ultrafilter Ground) (p : Ground → Point) : Prop :=
  ∀ A ∈ U, ∀ N : ℕ, ∃ n ≥ N, size n ≤ #(slice (p '' A) n)

theorem seed : Nonempty (Ground ↪ Point) := by
  apply (Cardinal.le_def ..).mp
  rw [ground_card]
  by_contra! h
  obtain ⟨N, hN⟩ := eventual_bound h
  have hpoint : #(Level N) ≤ #Point := mk_le_of_injective
    (show Injective (ray N) from sigma_mk_injective)
  rw [level_card] at hpoint
  exact (hN N le_rfl).not_ge ((prev_lt N).le.trans hpoint)

theorem prefix_small (N : ℕ) : #({p : Point | p.fst ≤ N} : Set Point) < ℵ_ ω := by
  let T (n : Iic N) := range (ray n.val)
  have hi : #(Iic N) < size (N + 1) := by
    refine (mk_set_le _).trans_lt ?_
    rw [mk_nat]
    exact (aleph0_le_aleph _).trans_lt (prev_lt _)
  have ht (n : Iic N) : #(T n) < size (N + 1) := by
    refine mk_range_le.trans_lt ?_
    rw [level_card]
    apply aleph_lt_aleph.mpr
    rw [← Nat.cast_add_one, ← Nat.cast_add_one]
    exact Nat.cast_lt.mpr (Nat.succ_lt_succ (Nat.lt_succ_of_le n.property))
  have hu : #(⋃ n, T n) < size (N + 1) :=
    (card_iUnion_lt_iff_forall_of_isRegular (isRegular_aleph_add_one _) hi).mpr ht
  have sub : {p : Point | p.fst ≤ N} ⊆ ⋃ n, T n := by
    rintro ⟨n,y⟩ hn
    exact mem_iUnion.mpr ⟨⟨n,hn⟩, y, rfl⟩
  exact (mk_le_mk_of_subset sub).trans_lt (hu.trans (size_lt _))

/-- A sparse set avoiding level zero embeds into the preceding levels. -/
theorem compression (S : Set Point) (hz : ∀ x : Level 0, ray 0 x ∉ S)
    (hs : ∀ n, #(slice S n) < size n) :
    ∃ e : Point → Point, (∀ n, Preserves whole n e) ∧
      ∀ x ∈ S, (e x).fst < x.fst := by
  classical
  have hj (n : ℕ) : Nonempty (slice S (n+1) ↪ Level n) := by
    apply (Cardinal.le_def ..).mp
    rw [level_card, ← Order.lt_succ_iff, succ_aleph]
    simpa [size] using hs (n+1)
  let j n := Classical.choice (hj n)
  let a : S → Point
    | ⟨⟨0, x⟩, hx⟩ => False.elim (hz x hx)
    | ⟨⟨n+1, x⟩, hx⟩ => ⟨n, j n ⟨x,hx⟩⟩
  have ha : Injective a := by
    rintro ⟨⟨_|n,x⟩,hx⟩ ⟨⟨_|m,y⟩,hy⟩ h
    · exact (hz _ hx).elim
    · exact (hz _ hx).elim
    · exact (hz _ hy).elim
    · have hnm : n = m := congrArg Sigma.fst h
      subst m
      have hxy : j n ⟨x,hx⟩ = j n ⟨y,hy⟩ := sigma_mk_injective h
      have hval : x = y := congrArg Subtype.val ((j n).injective hxy)
      subst y
      rfl
  let e (x : Point) := if h : x ∈ S then a ⟨x,h⟩ else x
  refine ⟨e, ?_, ?_⟩
  · intro n Y hY
    change #Y < size n at hY
    change #(e ⁻¹' Y) < size n
    have sub : e ⁻¹' Y ⊆ (Subtype.val '' (a ⁻¹' Y)) ∪ Y := by
      intro x hx
      change e x ∈ Y at hx
      by_cases h : x ∈ S
      · rw [show e x = a ⟨x,h⟩ from dite_eq_left h] at hx
        exact Or.inl ⟨⟨x,h⟩, hx, rfl⟩
      · rw [show e x = x from dite_eq_right h] at hx
        exact Or.inr hx
    exact ((mk_le_mk_of_subset sub).trans (mk_union_le _ _)).trans_lt
      (add_lt_of_lt (aleph0_le_aleph _)
        ((mk_image_le.trans (mk_preimage_of_injective a Y ha)).trans_lt hY) hY)
  · intro x hx
    rw [show e x = a ⟨x,hx⟩ from dite_eq_left hx]
    rcases x with ⟨_|n,y⟩
    · exact (hz _ hx).elim
    · exact Nat.lt_succ_self n

/-- First descent, by level. The compressed ultrafilter remains represented
on the original ground set, so any regularization lifts directly. -/
theorem first {U : Ultrafilter Ground} (hu : IsUniform U) (hir : ¬ IsRegularizing U) :
    ∃ p : Ground → Point, Strong U p := by
  obtain ⟨s⟩ := seed
  obtain ⟨f, ⟨K,hK⟩, hterm⟩ := terminal hir s whole Sigma.fst
  let p := f ∘ s
  have small (Y : Set Point) (hY : #Y < ℵ_ ω) : p ⁻¹' Y ∉ U := by
    intro h
    obtain ⟨M,hM⟩ := eventual_bound hY
    let n := max K M
    have hy : #Y < size n := (hM n (le_max_right _ _)).trans (prev_lt n)
    have hs : #(f ⁻¹' Y) < size n := hK n (le_max_left _ _) Y hy
    have hb : #(p ⁻¹' Y) < ℵ_ ω :=
      (mk_preimage_of_injective s (f ⁻¹' Y) s.injective).trans_lt (hs.trans (size_lt n))
    exact hb.ne (hu _ h)
  refine ⟨p, ?_⟩
  intro A hA N
  by_contra hn
  let T := {x : Point | x.fst ≤ N}
  let S := p '' A \ T
  have hz (x : Level 0) (hx : ray 0 x ∈ S) : False := hx.2 (Nat.zero_le N)
  have hs (n : ℕ) : #(slice S n) < size n := by
    by_cases h : n ≤ N
    · have hempty : slice S n = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun _ hy => hy.2 h)
      simp [hempty, size, aleph_pos]
    · have sub : slice S n ⊆ slice (p '' A) n := fun _ hy => hy.1
      exact (mk_le_mk_of_subset sub).trans_lt
        (lt_of_not_ge fun hle => hn ⟨n, (not_le.mp h).le, hle⟩)
  obtain ⟨e,he,hd⟩ := compression S hz hs
  apply hterm e he
  have htail := Ultrafilter.compl_mem_iff_notMem.mpr (small T (prefix_small N))
  exact Filter.mem_of_superset (Filter.inter_mem hA htail) fun x hx =>
    hd (p x) ⟨⟨x,hx.1,rfl⟩, hx.2⟩

/-- The least t with y ≤ max(t,F(t)). If y fails closure this lowers y
strictly. For each t its fiber is bounded above by max(t,F(t)). -/
def lower {n : ℕ} (F : Level n → Level n) (y : Level n) : Level n :=
  wellFounded_lt.min {t | y ≤ max t (F t)} ⟨y, le_max_left y (F y)⟩

theorem lower_bound {n : ℕ} (F : Level n → Level n) (y : Level n) :
    y ≤ max (lower F y) (F (lower F y)) :=
  wellFounded_lt.min_mem {t | y ≤ max t (F t)} ⟨y, le_max_left y (F y)⟩

def lowerEach (F : Envelope) (y : Point) : Point := ⟨y.fst, lower (F y.fst) y.snd⟩

def closedPoints (F : Envelope) : Set Point :=
  {y | ∀ t < y.snd, F y.fst t < y.snd}

def altitude (y : Point) : Ordinal.{0} := y.snd.toOrd.val

theorem lower_strict (F : Envelope) (y : Point) (hy : y ∉ closedPoints F) :
    altitude (lowerEach F y) < altitude y := by
  change ¬ ∀ t < y.snd, F y.fst t < y.snd at hy
  push Not at hy
  obtain ⟨t,ht,hft⟩ := hy
  have h : lower (F y.fst) y.snd ≤ t :=
    WellFoundedLT.min_le (show t ∈ {s | y.snd ≤ max s (F y.fst s)}
      from hft.trans (le_max_right _ _))
  exact h.trans_lt ht

theorem lower_preserves (F : Envelope) (n : ℕ) : Preserves ray n (lowerEach F) := by
  intro Y hY
  let b (t : Level n) := max t (F n t)
  have hs : #(b '' (ray n ⁻¹' Y)) < size n := mk_image_le.trans_lt hY
  obtain ⟨a,ha⟩ := exists_level_bound hs
  have sub : ray n ⁻¹' (lowerEach F ⁻¹' Y) ⊆ Iio a := by
    intro y hy
    exact (lower_bound (F n) y).trans_lt (ha _ ⟨lower (F n) y, hy, rfl⟩)
  exact ((mk_le_mk_of_subset sub).trans (level_init a)).trans_lt (prev_lt n)

/-- Second descent, now by ordinal within each level. The resulting projection
contains the union of the closure sets for every sequence of functions. -/
theorem second {U : Ultrafilter Ground} (hir : ¬ IsRegularizing U)
    {s : Ground → Point} (hs : Strong U s) :
    ∃ p : Ground → Point, Strong U p ∧ ∀ F : Envelope, p ⁻¹' closedPoints F ∈ U := by
  obtain ⟨f, ⟨K,hK⟩, hterm⟩ := terminal hir s ray altitude
  let p := f ∘ s
  refine ⟨p, ?_, ?_⟩
  · intro A hA N
    obtain ⟨n,hn,hnA⟩ := hs A hA (max K N)
    refine ⟨n, (le_max_right _ _).trans hn, le_of_not_gt fun h => ?_⟩
    have hu := hK n ((le_max_left _ _).trans hn) (p '' A) h
    have sub : slice (s '' A) n ⊆ ray n ⁻¹' (f ⁻¹' (p '' A)) := by
      rintro y ⟨x,hx,hxy⟩
      exact ⟨x, hx, congrArg f hxy⟩
    exact hnA.not_gt ((mk_le_mk_of_subset sub).trans_lt hu)
  · intro F
    by_contra hn
    apply hterm (lowerEach F) (lower_preserves F)
    exact Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hn)
      fun x hx => lower_strict F (p x) hx

/-- On a full section, put enough points above each t to survive deletion
of fewer than ℵₙ exceptional points. Their supremum is bounded on this level. -/
theorem local_envelope {n : ℕ} (S : Set (Level n)) :
    ∃ H : Level n → Level n, size n ≤ #S →
      ∀ T : Set (Level n), #T < ℵ_ (n : Ordinal) →
        ∀ t, ∃ y ∈ S, y ∉ T ∧ t < y ∧ y < H t := by
  by_cases hS : size n ≤ #S
  · have witnesses (t : Level n) :
        ∃ b : Level n, ∀ T : Set (Level n), #T < ℵ_ (n : Ordinal) →
          ∃ y ∈ S, y ∉ T ∧ t < y ∧ y < b := by
      obtain ⟨u,hu⟩ := exists_gt t
      have hi : #(Iio u) < #S := ((level_init u).trans_lt (prev_lt n)).trans_le hS
      have hinf : S.Infinite := aleph0_le_mk_set.mp ((aleph0_le_aleph _).trans hS)
      have hl : ℵ_ (n : Ordinal) ≤ #(S \ Iio u : Set (Level n)) := by
        rw [mk_sdiff_eq_left hinf hi]
        exact (prev_lt n).le.trans hS
      obtain ⟨D,hD,hcard⟩ := le_mk_iff_exists_subset.mp hl
      obtain ⟨b,hb⟩ := exists_level_bound (hcard.trans_lt (prev_lt n))
      refine ⟨b, fun T ht => ?_⟩
      obtain ⟨y,hy,hyt⟩ := sdiff_nonempty_of_mk_lt_mk (ht.trans_eq hcard.symm)
      exact ⟨y, (hD hy).1, hyt, hu.trans_le (not_lt.mp (hD hy).2), hb _ hy⟩
    choose H hH using witnesses
    exact ⟨H, fun _ T ht t => hH t T ht⟩
  · exact ⟨id, fun h => (hS h).elim⟩

theorem capture {U : Ultrafilter Ground} (hb : SmallBase U)
    {p : Ground → Point} (hp : Strong U p)
    (hc : ∀ F : Envelope, p ⁻¹' closedPoints F ∈ U) :
    ∃ H : Ix → Envelope, Covers H := by
  obtain ⟨B,hB,hbase⟩ := hb
  choose H hH using fun (a : Ix) (n : ℕ) => local_envelope (slice (p '' B a) n)
  refine ⟨H, ?_⟩
  intro F
  obtain ⟨a,ha⟩ := hbase _ (hc F)
  let E := B a \ (p ⁻¹' closedPoints F)
  obtain ⟨M,hM⟩ := eventual_bound ha
  refine ⟨a, fun N => ?_⟩
  obtain ⟨n,hn,hfull⟩ := hp _ (hB a) (max M N)
  have he : #(slice (p '' E) n) < ℵ_ (n : Ordinal) :=
    ((mk_preimage_of_injective (ray n) _ sigma_mk_injective).trans mk_image_le).trans_lt
      (hM n ((le_max_left _ _).trans hn))
  refine ⟨n, (le_max_right _ _).trans hn, fun t => ?_⟩
  obtain ⟨y,⟨x,hx,hxy⟩,hy,hty,hyH⟩ := hH a n hfull _ he t
  have hclose : ray n y ∈ closedPoints F := by
    by_contra hyc
    exact hy ⟨x, ⟨hx, fun hx' => hyc (hxy ▸ (show p x ∈ closedPoints F from hx'))⟩, hxy⟩
  exact ((hclose t hty).trans hyH).le

end Projection

/-- A small base modulo sets of size less than ℵω gives simultaneous
domination on infinitely many levels in the nonregular case. -/
theorem covers_of_irregular {U : Ultrafilter Ground} (hu : IsUniform U) (hb : SmallBase U)
    (hir : ¬ IsRegularizing U) : ∃ H : Ix → Envelope, Covers H := by
  obtain ⟨s,hs⟩ := Projection.first hu hir
  obtain ⟨p,hp,hc⟩ := Projection.second hir hs
  exact Projection.capture hb hp hc

end Erdos1168
