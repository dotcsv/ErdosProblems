/-
Exact and almost character of uniform ultrafilters.
DotCSV project. Developed with OpenAI Codex. Lean 4.37.1 and Mathlib v4.37.1.
Run 'lake env lean --trust=0 -DwarningAsError=true FilterCharacter.lean'.
Generated from the companion modules by lean/bundle.py.
-/
module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.OrderIsoNat
public import Mathlib.SetTheory.Cardinal.Regular

-- CharBase.lean
/-!
# Exact and almost bases of an ultrafilter
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace FilterCharacter

universe u
variable {α : Type u}

/-- All members have the cardinality of the underlying set. -/
def Uniform (D : Ultrafilter α) : Prop := ∀ A ∈ D, #A = #α

/-- Almost containment allows fewer points than the cardinality of the
domain, even when those points are unbounded. -/
def Almost (D : Ultrafilter α) (B : Set (Set α)) : Prop :=
  (∀ b ∈ B, b ∈ D) ∧ ∀ A ∈ D, ∃ b ∈ B, #(b \ A : Set α) < #α

def Exact (D : Ultrafilter α) (B : Set (Set α)) : Prop :=
  (∀ b ∈ B, b ∈ D) ∧ ∀ A ∈ D, ∃ b ∈ B, b ⊆ A

def character (D : Ultrafilter α) : Cardinal.{u} :=
  sInf {κ | ∃ B, Exact D B ∧ #B = κ}

def almostCharacter (D : Ultrafilter α) : Cardinal.{u} :=
  sInf {κ | ∃ B, Almost D B ∧ #B = κ}

abbrev Init (κ : Cardinal.{u}) := κ.ord.ToType

theorem init_card (κ : Cardinal.{u}) : #(Init κ) = κ := mk_ord_toType _

theorem init_small {κ : Cardinal.{u}} (i : Init κ) : #(Iio i) < κ := by
  have h := mk_Iio_lt i (by simp [Init])
  exact h.trans_eq (init_card _)

def indexCard {κ : Cardinal.{u}} (i : Init κ) : Cardinal.{u} := i.toOrd.val.card

theorem indexCard_lt {κ : Cardinal.{u}} (i : Init κ) : indexCard i < κ :=
  lt_ord.mp i.toOrd.property

theorem has_index {κ ν : Cardinal.{u}} (h : ν < κ) :
    ∃ i : Init κ, indexCard i = ν := by
  refine ⟨ToType.mk ⟨ν.ord, ord_lt_ord.mpr h⟩, ?_⟩
  simp [indexCard]

def enumerate (X : Type u) : X ≃ Init (#X) :=
  Classical.choice (Cardinal.eq.mp (init_card _).symm)

theorem mem_inter {D : Ultrafilter α} {A B : Set α} (hA : A ∈ D) (hB : B ∈ D) :
    A ∩ B ∈ D :=
  Ultrafilter.mem_coe.mp (Filter.inter_mem (Ultrafilter.mem_coe.mpr hA)
    (Ultrafilter.mem_coe.mpr hB))

theorem mem_up {D : Ultrafilter α} {A B : Set α} (hA : A ∈ D) (h : A ⊆ B) : B ∈ D :=
  Ultrafilter.mem_coe.mp (Filter.mem_of_superset (Ultrafilter.mem_coe.mpr hA) h)

theorem erase_small {D : Ultrafilter α} (hd : Uniform D) {A : Set α} (ha : A ∈ D)
    {Z : Set α} (hz : #Z < #α) : A \ Z ∈ D :=
  mem_inter ha (Ultrafilter.compl_mem_iff_notMem.mpr fun h => hz.ne (hd _ h))

theorem union_lt {I : Type u} {κ ν : Cardinal.{u}} (hi : #I < κ)
    (hk : ℵ₀ ≤ κ) (hl : ν < κ) (s : I → Set α) (hs : ∀ i, #(s i) ≤ ν) :
    #(⋃ i, s i) < κ :=
  (mk_iUnion_le s).trans_lt (mul_lt_of_lt hk hi ((ciSup_le' hs).trans_lt hl))

end FilterCharacter
end
end

-- CharPartition.lean
/-!
# Small partitions and finite records of refinement
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace FilterCharacter

universe u
variable {α I Q T : Type u} {D : Ultrafilter α}

/-- A point-finite family of full length. -/
def Regularizing (D : Ultrafilter α) : Prop :=
  ∃ R : Init (#α) → Set α, (∀ i, R i ∈ D) ∧ ∀ x, {i | x ∈ R i}.Finite

def cell (p : α → Q) (x : α) : Set α := {y | p y = p x}

/-- A color outside a partial domain is represented by none. -/
def Stable (D : Ultrafilter α) (I : Type u) (p : α → Q) : Prop :=
  ∀ g : α → Option I, {x | g x ≠ none} ∈ D →
    ∃ x, g x ≠ none ∧ #(cell p x) ≤ #(cell p x ∩ cell g x : Set α)

theorem histories_small (hk : ℵ₀ < #α) (hi : #I < #α) (ht : #T < #α)
    (p : α → T → Option I) (h : ∀ x, {t | p x t ≠ none}.Finite) :
    #(range p) < #α := by
  classical
  have hfin (f : range p) : {t | f.val t ≠ none}.Finite := by
    obtain ⟨f, x, rfl⟩ := f
    exact h x
  let enc (f : range p) : Finset (T × Option I) :=
    ((hfin f).image (fun t => (t, f.val t))).toFinset
  have hp (f g : range p) (he : enc f = enc g) (t : T) (hx : f.val t ≠ none) :
      g.val t = f.val t := by
    have hmem : (t, f.val t) ∈ enc f := by
      unfold enc
      rw [Set.Finite.mem_toFinset]
      exact ⟨t, hx, rfl⟩
    rw [he] at hmem
    unfold enc at hmem
    rw [Set.Finite.mem_toFinset] at hmem
    obtain ⟨s, _, hes⟩ := hmem
    obtain ⟨rfl, eq⟩ := Prod.mk.inj hes
    exact eq
  have hinj : Injective enc := by
    intro f g he
    apply Subtype.ext
    funext t
    by_cases hf : f.val t = none
    · by_cases hg : g.val t = none
      · exact hf.trans hg.symm
      · exact hp g f he.symm t hg
    · exact (hp f g he t hf).symm
  apply (mk_le_of_injective hinj).trans_lt
  apply (mk_le_of_surjective List.toFinset_surjective).trans_lt
  apply (mk_list_le_max _).trans_lt
  refine max_lt hk ?_
  rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_option]
  exact mul_lt_of_lt hk.le ht (add_one_lt_of_lt hk.le hi)

/-- The coloring property follows by iterating failed instances.
Every nondefault color strictly shrinks the cell containing the point. -/
theorem stable_partition (hk : ℵ₀ < #α) (hi : #I < #α) (hn : ¬ Regularizing D) :
    ∃ (Q : Type u) (p : α → Q), #(range p) < #α ∧ Stable D I p := by
  classical
  by_contra ha
  let K := Init (#α)
  have step (i : K) (p : α → Iio i → Option I) :
      ∃ g : α → Option I,
        (∀ x, g x ≠ none → #(cell p x ∩ cell g x : Set α) < #(cell p x)) ∧
        (#(range p) < #α → {x | g x ≠ none} ∈ D) := by
    by_cases h : #(range p) < #α
    · have hnst : ¬ Stable D I p := fun h' => ha ⟨_, p, h, h'⟩
      unfold Stable at hnst
      push Not at hnst
      obtain ⟨g, hg, he⟩ := hnst
      exact ⟨g, he, fun _ => hg⟩
    · exact ⟨fun _ => none, fun _ e => (e rfl).elim, fun hc => (h hc).elim⟩
  choose act hact using step
  let next (i : K) (g : (j : K) → j < i → α → Option I) :=
    act i (fun x j => g j.val j.property x)
  let f := wellFounded_lt.fix (C := fun _ => α → Option I) next
  let p (i : K) (x : α) (j : Iio i) := f j.val x
  have hf (i : K) : f i = act i (p i) := wellFounded_lt.fix_eq next i
  have hdrop (x : α) (i j : K) (hi' : f i x ≠ none) (hij : i < j) :
      #(cell (p j) x) < #(cell (p i) x) := by
    have hd : #(cell (p i) x ∩ cell (f i) x : Set α) < #(cell (p i) x) := by
      rw [hf i] at hi' ⊢
      exact (hact i _).1 x hi'
    refine (mk_le_mk_of_subset ?_).trans_lt hd
    intro y hy
    change p j y = p j x at hy
    exact ⟨funext fun t => congrFun hy ⟨t.val, t.property.trans hij⟩, congrFun hy ⟨i, hij⟩⟩
  have hfin (x : α) : {i : K | f i x ≠ none}.Finite := by
    let S := {i : K | f i x ≠ none}
    have : WellFoundedGT S := (InvImage.wf (fun i : S => #(cell (p i.val) x))
      wellFounded_lt).mono (fun i j h => hdrop x j.val i.val j.property h)
    exact finite_coe_iff.mp (Finite.of_wellFoundedLT_of_wellFoundedGT S)
  apply hn
  refine ⟨fun i => {x | f i x ≠ none}, ?_, hfin⟩
  intro i
  change {x | f i x ≠ none} ∈ D
  rw [hf i]
  apply (hact i _).2
  exact histories_small hk hi (init_small i) (p i)
    (fun x => (hfin x).preimage Subtype.val_injective.injOn)

end FilterCharacter
end
end

-- CharTrim.lean
/-!
# Avoiding small sets by removing initial segments in the cells
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace FilterCharacter

universe u
variable {α I Q : Type u} {D : Ultrafilter α}

def below (p : α → Q) (r : α → Ordinal.{u}) (x : α) : Set α :=
  {y | p y = p x ∧ r y < r x}

def Ranked (p : α → Q) (r : α → Ordinal.{u}) : Prop :=
  (∀ q, InjOn r {x | p x = q}) ∧ ∀ x, #(below p r x) < #(cell p x)

theorem rank_set (C : Set α) :
    ∃ r : α → Ordinal.{u}, InjOn r C ∧ ∀ x ∈ C, #({y ∈ C | r y < r x} : Set α) < #C := by
  classical
  let e (x : C) := enumerate C x
  let r (x : α) : Ordinal.{u} := if hx : x ∈ C then (e ⟨x,hx⟩).toOrd.val else 0
  have he (x : C) : r x = (e x).toOrd.val := dite_eq_left x.property
  refine ⟨r, ?_, ?_⟩
  · intro x hx y hy h
    have hxy : (e ⟨x,hx⟩).toOrd.val = (e ⟨y,hy⟩).toOrd.val := by
      rw [← he, ← he]
      exact h
    have hmem := ToType.mk.symm.injective (Subtype.ext hxy)
    exact congrArg Subtype.val ((enumerate C).injective hmem)
  · intro x hx
    let T : Set α := {y ∈ C | r y < r x}
    let J (y : T) : Iio (e ⟨x,hx⟩) := ⟨e ⟨y.val,y.property.1⟩, by
      apply ToType.mk.symm.lt_iff_lt.mp
      change (e ⟨y.val, y.property.1⟩).toOrd.val < (e ⟨x,hx⟩).toOrd.val
      rw [← he, ← he]
      exact y.property.2⟩
    have hj : Injective J := by
      intro a b ht
      exact Subtype.ext (congrArg (fun z : C => z.val) ((enumerate C).injective
        (congrArg Subtype.val ht)))
    exact (mk_le_of_injective hj).trans_lt (init_small _)

theorem ranks_exist (p : α → Q) : ∃ r, Ranked p r := by
  choose f hf using fun q => rank_set {x | p x = q}
  refine ⟨fun x => f (p x) x, ?_, ?_⟩
  · intro q x hx y hy heq
    change p x = q at hx
    change p y = q at hy
    dsimp only at heq
    rw [hx, hy] at heq
    exact (hf q).1 hx hy heq
  · intro x
    have h := (hf (p x)).2 x rfl
    apply lt_of_le_of_lt _ h
    apply mk_le_mk_of_subset
    rintro y ⟨hy, hr⟩
    change f (p y) y < f (p x) x at hr
    rw [hy] at hr
    exact ⟨hy, hr⟩

theorem few_predecessors {r : α → Ordinal.{u}} {A : Set α} {σ : Cardinal.{u}}
    (hr : InjOn r A)
    (h : ∀ x ∈ A, #({y ∈ A | r y < r x} : Set α) < σ) : #A ≤ σ := by
  let f (x : A) := r x
  have hi : Injective f := fun _ _ he => Subtype.ext (hr (Subtype.property _) (Subtype.property _) he)
  let R (x y : A) := f x < f y
  have : IsWellOrder A R := Injective.isWellOrder (· < ·) hi
  have hb (x : A) : typein R x < σ.ord := by
    rw [lt_ord, card_typein]
    let j (y : {y : A // R y x}) : {y ∈ A | r y < r x} :=
      ⟨y.val.val, y.val.property, y.property⟩
    have hj : Injective j := fun _ _ hh =>
      Subtype.ext (Subtype.ext (congrArg (fun z : {y ∈ A | r y < r x} => z.val) hh))
    exact (mk_le_of_injective hj).trans_lt (h x x.property)
  let k (x : A) : Init σ := ToType.mk ⟨typein R x, hb x⟩
  have hk : Injective k := by
    intro x y hxy
    exact typein_injective R (congrArg Subtype.val (ToType.mk.injective hxy))
  exact (mk_le_of_injective hk).trans_eq (init_card _)

def trim (p : α → Q) (r : α → Ordinal.{u}) (B : Set α) (σ : Cardinal.{u}) : Set α :=
  { x ∈ B | σ ≤ #(B ∩ below p r x : Set α) }

theorem trim_mem (hd : Uniform D) (hk : ℵ₀ ≤ #α) {p : α → Q} {r : α → Ordinal.{u}}
    (hp : #(range p) < #α) (hr : Ranked p r) {σ : Cardinal.{u}} (hs : σ < #α)
    {B : Set α} (hB : B ∈ D) : trim p r B σ ∈ D := by
  let T (q : range p) : Set α :=
    {x | p x = q.val ∧ x ∈ B ∧ #(B ∩ below p r x : Set α) < σ}
  have hT (q : range p) : #(T q) ≤ σ := by
    apply few_predecessors ((hr.1 q.val).mono (show T q ⊆ _ from fun _ h => h.1))
    intro x hx
    refine (mk_le_mk_of_subset ?_).trans_lt hx.2.2
    rintro y ⟨hy, hlt⟩
    exact ⟨hy.2.1, hy.1.trans hx.1.symm, hlt⟩
  apply mem_up (erase_small hd hB (union_lt hp hk hs T hT))
  intro x hx
  exact ⟨hx.1, le_of_not_gt fun h =>
    hx.2 (mem_iUnion.mpr ⟨⟨p x, x, rfl⟩, rfl, hx.1, h⟩)⟩


/-- The set of points lying below one of the exceptions in the same cell
must be null. A color records which exception witnesses membership. -/
theorem small_shadow {p : α → Q} {r : α → Ordinal.{u}} (hs : Stable D I p)
    (hr : Ranked p r) {E : Set α} (he : #E ≤ #I) :
    (⋃ e : E, below p r e.val) ∉ D := by
  classical
  obtain ⟨ι⟩ := (Cardinal.le_def ..).mp he
  let T := ⋃ e : E, below p r e.val
  have hex (x : α) (hx : x ∈ T) : ∃ e : E, x ∈ below p r e.val :=
    mem_iUnion.mp hx
  choose w hw using hex
  let g (x : α) : Option I := if hx : x ∈ T then some (ι (w x hx)) else none
  have hdom (x : α) : g x ≠ none ↔ x ∈ T := by
    by_cases h : x ∈ T <;> simp [g, h]
  intro h
  have hm : {x | g x ≠ none} ∈ D := mem_up h (fun x hx => (hdom x).2 hx)
  obtain ⟨x, hx, hsize⟩ := hs g hm
  have ht := (hdom x).1 hx
  let e := w x ht
  have sub : cell p x ∩ cell g x ⊆ below p r e.val := by
    rintro y ⟨_, hy⟩
    change g y = g x at hy
    have hyt := (hdom y).1 (hy ▸ hx)
    have heq : w y hyt = e := by
      apply ι.injective
      apply Option.some.inj
      unfold g at hy
      rw [dite_eq_left hyt, dite_eq_left ht] at hy
      exact hy
    have hw' := hw y hyt
    rw [heq] at hw'
    exact hw'
  have hcell : cell p x = cell p e.val := by
    have he' : p x = p e.val := (hw x ht).1
    simp only [cell, he']
  exact (hr.2 e.val).not_ge (hcell ▸ hsize.trans (mk_le_mk_of_subset sub))

/-- One partition for a fixed cardinal bound gives a uniform catalogue
of members of D that avoid all sets of that size or smaller. -/
theorem avoidance_at (hd : Uniform D) (hk : (#α).IsSingular)
    (hn : ¬ Regularizing D) {B : Set (Set α)} (hb : Almost D B)
    {τ : Cardinal.{u}} (ht : τ < #α) :
    ∃ H : B → Init (#α) → Set α, (∀ b j, H b j ∈ D) ∧
      ∀ E : Set α, #E ≤ τ → ∃ b j, Disjoint E (H b j) := by
  have hk' : ℵ₀ < #α := (aleph0_lt_aleph.mpr omega0_pos).trans_le hk.aleph_omega0_le
  obtain ⟨Q, p, hp, hs⟩ := stable_partition (D := D) (I := Init τ) hk'
    ((init_card _).trans_lt ht) hn
  obtain ⟨r, hr⟩ := ranks_exist p
  refine ⟨fun b j => trim p r b.val (indexCard j),
    fun b j => trim_mem hd hk'.le hp hr (indexCard_lt j) (hb.1 _ b.property), ?_⟩
  intro E he
  let Z := ⋃ e : E, below p r e.val
  have hz : Z ∉ D := small_shadow hs hr (he.trans_eq (init_card _).symm)
  obtain ⟨b, hB, hm⟩ := hb.2 _ (Ultrafilter.compl_mem_iff_notMem.mpr hz)
  have hm' : #(b ∩ Z : Set α) < #α := by simpa only [sdiff_eq, compl_compl] using hm
  obtain ⟨j, hj⟩ := has_index (hk.isSuccLimit.succ_lt hm')
  refine ⟨⟨b, hB⟩, j, Set.disjoint_left.mpr ?_⟩
  intro e he' hmem
  have hge : indexCard j ≤ #(b ∩ below p r e : Set α) := hmem.2
  have hsub : b ∩ below p r e ⊆ b ∩ Z :=
    fun _ hx => ⟨hx.1, mem_iUnion.mpr ⟨⟨e, he'⟩, hx.2⟩⟩
  rw [hj] at hge
  exact (Order.lt_succ _).not_ge (hge.trans (mk_le_mk_of_subset hsub))

end FilterCharacter
end
end

-- CharLower.lean
/-!
# Splitting a small family of large sets

We use the repetition argument of Garti and Shelah,
*The ultrafilter number for singular cardinals* (arXiv:1201.1713), Claim 1.2.
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace FilterCharacter

universe u
variable {α : Type u}

/-- Choose distinct representatives by enumerating the indices in their
initial order. Every proper initial segment is too small to use up a set. -/
private theorem representatives {I : Type u} (F : I → Set α) (hF : ∀ i, #I ≤ #(F i)) :
    ∃ f : I ↪ α, ∀ i, f i ∈ F i := by
  classical
  let K := Init (#I)
  let e := enumerate I
  have step (i : K) (g : Iio i → α) : ∃ x ∈ F (e.symm i), x ∉ range g := by
    apply Set.not_subset.mp
    intro hs
    exact (init_small i).not_ge ((hF _).trans ((mk_le_mk_of_subset hs).trans mk_range_le))
  choose pick hpick using step
  let next (i : K) (g : (j : K) → j < i → α) :=
    pick i (fun j => g j.val j.property)
  let f := wellFounded_lt.fix (C := fun _ => α) next
  have hf (i : K) : f i ∈ F (e.symm i) ∧ f i ∉ range (fun j : Iio i => f j.val) := by
    have eq : f i = pick i (fun j => f j.val) := wellFounded_lt.fix_eq next i
    have hi := hpick i (fun j => f j.val)
    rw [← eq] at hi
    exact hi
  have hinj : Injective f := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hji
    · exact ((hf j).2 ⟨⟨i, hij⟩, he⟩).elim
    · exact hij
    · exact ((hf i).2 ⟨⟨j, hji⟩, he.symm⟩).elim
  refine ⟨⟨f ∘ e, hinj.comp e.injective⟩, fun i => ?_⟩
  simpa using (hf (e i)).1

/-- Every almost base of a uniform ultrafilter on an infinite set has
strictly larger cardinality than the underlying set. -/
theorem lower_bound {D : Ultrafilter α} (h : ℵ₀ ≤ #α) (hd : Uniform D)
    {B : Set (Set α)} (hb : Almost D B) : #α < #B := by
  classical
  by_contra! hB
  let I := B × α
  have hi : #I ≤ #α := by
    unfold I
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul_left hB _).trans_eq (mul_eq_self h)
  have hii : #(I ⊕ I) ≤ #α := by
    rw [mk_sum, Cardinal.lift_id]
    exact (add_le_add hi hi).trans_eq (add_eq_self h)
  let p : I ⊕ I → I := Sum.elim id id
  obtain ⟨f, hf⟩ := representatives (fun i => (p i).1.val)
    (fun i => hii.trans_eq (hd _ (hb.1 _ (p i).1.property)).symm)
  -- The two copies give disjoint sets of representatives. One of them
  -- lies outside the half chosen by the ultrafilter.
  let L := range (fun i : I => f (.inl i))
  obtain ⟨A, hA, g, hg⟩ : ∃ A ∈ D, ∃ g : I ↪ α, ∀ i, g i ∈ i.1.val \ A := by
    rcases D.mem_or_compl_mem L with hl | hr
    · refine ⟨L, hl, Embedding.inr.trans f, fun i => ⟨hf (.inr i), ?_⟩⟩
      rintro ⟨j, he⟩
      cases f.injective he
    · exact ⟨Lᶜ, hr, Embedding.inl.trans f, fun i =>
        ⟨hf (.inl i), fun hn => hn ⟨i, rfl⟩⟩⟩
  obtain ⟨b, hmem, hsmall⟩ := hb.2 A hA
  let k : α → (b \ A : Set α) := fun a => ⟨g (⟨b, hmem⟩, a), hg (⟨b, hmem⟩, a)⟩
  apply hsmall.not_ge
  exact mk_le_of_injective (f := k) fun _ _ he =>
    congrArg Prod.snd (g.injective (congrArg Subtype.val he))

end FilterCharacter
end
end

-- CharTheorem.lean
/-!
# Equality of character and character modulo sets of smaller cardinality
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace FilterCharacter

universe u
variable {α : Type u} {D : Ultrafilter α}

def Avoids (D : Ultrafilter α) (H : Set (Set α)) : Prop :=
  (∀ h ∈ H, h ∈ D) ∧ ∀ E : Set α, #E < #α → ∃ h ∈ H, Disjoint E h

theorem regular_cardinal (hd : Uniform D) (hk : (#α).IsRegular) :
    ∃ H, Avoids D H ∧ #H ≤ #α := by
  have : IsRegularCardinalOrder (Init (#α)) := hk.isRegularCardinalOrder_toType
  let e := enumerate α
  let H (i : Init (#α)) := (e ⁻¹' Iio i)ᶜ
  refine ⟨range H, ⟨?_, ?_⟩, mk_range_le.trans_eq (init_card _)⟩
  · rintro _ ⟨i, rfl⟩
    apply Ultrafilter.compl_mem_iff_notMem.mpr
    exact fun h => ((mk_preimage_of_injective e _ e.injective).trans_lt (init_small i)).ne
      (hd _ h)
  · intro E he
    have hsmall : #((e '' E) : Set (Init (#α))) < Order.cof (Init (#α)) := by
      rw [Order.cof_eq_cardinalMk, init_card]
      exact mk_image_le.trans_lt he
    obtain ⟨i, hi⟩ := not_isCofinal_iff.mp (fun h => hsmall.not_ge (Order.cof_le h))
    exact ⟨H i, ⟨i,rfl⟩, Set.disjoint_left.mpr fun x hx hn => hn (hi _ ⟨x,hx,rfl⟩)⟩

theorem regular_filter (hk : ℵ₀ < #α) (hr : Regularizing D) :
    ∃ H, Avoids D H ∧ #H ≤ #α := by
  obtain ⟨R, hR, hfin⟩ := hr
  refine ⟨range R, ⟨?_, ?_⟩, mk_range_le.trans_eq (init_card _)⟩
  · rintro _ ⟨i, rfl⟩
    exact hR i
  · intro E he
    let T (x : E) := {i | x.val ∈ R i}
    have hs := union_lt he hk.le hk T (fun x => (hfin x.val).mk_lt_aleph0.le)
    have hex : ∃ i, i ∉ ⋃ x, T x := by
      by_contra! h
      have hsub : Set.univ ⊆ ⋃ x, T x := fun i _ => h i
      have hlt := (mk_le_mk_of_subset hsub).trans_lt hs
      rw [mk_univ, init_card] at hlt
      exact (lt_irrefl _ hlt)
    obtain ⟨i, hi⟩ := hex
    exact ⟨R i, ⟨i,rfl⟩, Set.disjoint_left.mpr fun x hx hm =>
      hi (mem_iUnion.mpr ⟨⟨x,hx⟩, hm⟩)⟩

theorem avoidance (hk : ℵ₀ ≤ #α) (hd : Uniform D)
    {B : Set (Set α)} (hb : Almost D B) : ∃ H, Avoids D H ∧ #H ≤ #B := by
  have hl := (lower_bound hk hd hb).le
  rcases isRegular_or_isSingular hk with hreg|hsing
  · obtain ⟨H, hH, hle⟩ := regular_cardinal hd hreg
    exact ⟨H, hH, hle.trans hl⟩
  by_cases hr : Regularizing D
  · have hu := (aleph0_lt_aleph.mpr omega0_pos).trans_le hsing.aleph_omega0_le
    obtain ⟨H, hH, hle⟩ := regular_filter hu hr
    exact ⟨H, hH, hle.trans hl⟩
  let K := Init (#α)
  choose H hH using fun i : K => avoidance_at hd hsing hr hb (indexCard_lt i)
  let F (q : K × B × K) := H q.1 q.2.1 q.2.2
  refine ⟨range F, ⟨?_, ?_⟩, mk_range_le.trans ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact (hH _).1 _ _
  · intro E he
    obtain ⟨i, hi⟩ := has_index he
    obtain ⟨b, j, hdj⟩ := (hH i).2 E hi.ge
    exact ⟨_, ⟨(i,b,j), rfl⟩, hdj⟩
  · have inf := hk.trans hl
    simp only [K, mk_prod, Cardinal.lift_id, init_card]
    exact (mul_le_mul' hl ((mul_le_mul' le_rfl hl).trans_eq
      (mul_eq_self inf))).trans_eq (mul_eq_self inf)

/-- Replacement of an almost base by an exact one of at most the same size.
We do not require the new family to be a subfamily of the old one. -/
theorem exact_of_almost (hk : ℵ₀ ≤ #α) (hd : Uniform D)
    {B : Set (Set α)} (hb : Almost D B) : ∃ C, Exact D C ∧ #C ≤ #B := by
  obtain ⟨H, hH, hle⟩ := avoidance hk hd hb
  let F (p : B × H) := p.1.val ∩ p.2.val
  refine ⟨range F, ⟨?_, ?_⟩, mk_range_le.trans ?_⟩
  · rintro _ ⟨⟨b,h⟩, rfl⟩
    exact mem_inter (hb.1 _ b.property) (hH.1 _ h.property)
  · intro A ha
    obtain ⟨b, hB, hsmall⟩ := hb.2 A ha
    obtain ⟨h, hh, hdj⟩ := hH.2 _ hsmall
    refine ⟨_, ⟨(⟨b,hB⟩, ⟨h,hh⟩), rfl⟩, ?_⟩
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp hdj ⟨hx.1, hn⟩ hx.2
  · rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' le_rfl hle).trans_eq (mul_eq_self (hk.trans (lower_bound hk hd hb).le))

theorem exact_nonempty (D : Ultrafilter α) :
    {κ | ∃ B, Exact D B ∧ #B = κ}.Nonempty :=
  ⟨_, {A | A ∈ D}, ⟨fun _ h => h, fun A h => ⟨A, h, Set.Subset.rfl⟩⟩, rfl⟩

theorem Exact.almost (hk : ℵ₀ ≤ #α) {B : Set (Set α)} (hb : Exact D B) :
    Almost D B := by
  refine ⟨hb.1, fun A ha => ?_⟩
  obtain ⟨b, hB, hsub⟩ := hb.2 A ha
  refine ⟨b, hB, ?_⟩
  rw [sdiff_eq_empty.mpr hsub]
  simpa using (aleph0_pos.trans_le hk)

/-- For an arbitrary infinite cardinal, including singular cardinals, and
every uniform ultrafilter, exact and almost character coincide. -/
theorem character_eq_almostCharacter (hk : ℵ₀ ≤ #α) (hd : Uniform D) :
    character D = almostCharacter D := by
  obtain ⟨B, hb, he⟩ := csInf_mem (exact_nonempty D)
  have hn : {κ | ∃ C, Almost D C ∧ #C = κ}.Nonempty := ⟨_, B, hb.almost hk, rfl⟩
  obtain ⟨C, hc, hc'⟩ := csInf_mem hn
  apply le_antisymm
  · obtain ⟨F, hf, hF⟩ := exact_of_almost hk hd hc
    exact (csInf_le' (s := {κ | ∃ G, Exact D G ∧ #G = κ})
      (show #F ∈ _ from ⟨F,hf,rfl⟩)).trans (hF.trans_eq hc')
  · exact (csInf_le' (s := {κ | ∃ G, Almost D G ∧ #G = κ})
      (show #B ∈ _ from ⟨B,hb.almost hk,rfl⟩)).trans_eq he

end FilterCharacter
end
end

-- CharIdeals.lean
/-!
# Relative cofinality of maximal ideals
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace FilterCharacter

universe u
variable {α : Type u}

namespace Ideals

/-- Proper set ideal containing finite sets and deciding each subset. -/
structure Maximal (J : Set (Set α)) : Prop where
  down : ∀ {A B : Set α}, A ⊆ B → B ∈ J → A ∈ J
  union : ∀ {A B : Set α}, A ∈ J → B ∈ J → A ∪ B ∈ J
  fin : ∀ {A : Set α}, A.Finite → A ∈ J
  proper : Set.univ ∉ J
  dichotomy : ∀ A : Set α, A ∈ J ∨ Aᶜ ∈ J

def non (J : Set (Set α)) : Cardinal.{u} :=
  sInf {ν | ∃ A : Set α, A ∉ J ∧ #A = ν}

def Cofinal (J F : Set (Set α)) : Prop :=
  F ⊆ J ∧ ∀ A ∈ J, ∃ B ∈ F, A ⊆ B

def Relative (J F : Set (Set α)) (κ : Cardinal.{u}) : Prop :=
  F ⊆ J ∧ ∀ A ∈ J, ∃ B ∈ F, #(A \ B : Set α) < κ

def cofinality (J : Set (Set α)) : Cardinal.{u} :=
  sInf {ν | ∃ F, Cofinal J F ∧ #F = ν}

def relativeCofinality (J : Set (Set α)) (κ : Cardinal.{u}) : Cardinal.{u} :=
  sInf {ν | ∃ F, Relative J F κ ∧ #F = ν}

variable {J : Set (Set α)}

theorem dual (h : Maximal J) : ∃ D : Ultrafilter α, ∀ A : Set α, A ∈ D ↔ A ∉ J := by
  let f : Filter α := {
    sets := {A | Aᶜ ∈ J}
    univ_sets := by simpa using (h.fin Set.finite_empty)
    sets_of_superset := fun hs ht => h.down (compl_subset_compl.mpr ht) hs
    inter_sets := fun {A B} hs ht => by
      change (A ∩ B)ᶜ ∈ J
      rw [compl_inter]
      exact h.union hs ht }
  have : f.NeBot := by
    apply Filter.neBot_iff.mpr
    intro hf
    have he : (∅ : Set α) ∈ f := by rw [hf]; exact Filter.mem_bot
    change (∅ : Set α)ᶜ ∈ J at he
    exact h.proper (by simpa using he)
  let D := Ultrafilter.of f
  have up (A : Set α) (ha : Aᶜ ∈ J) : A ∈ D :=
    Ultrafilter.mem_coe.mp (Ultrafilter.of_le f (show A ∈ f from ha))
  refine ⟨D, fun A => ⟨fun ha hA => ?_, fun hn => up A ((h.dichotomy A).resolve_left hn)⟩⟩
  exact (Ultrafilter.compl_mem_iff_notMem.mp (up Aᶜ (by simpa using hA))) ha

theorem minimal (h : Maximal J) : ∃ A ∉ J, #A = non J := by
  have hh : {ν | ∃ A : Set α, A ∉ J ∧ #A = ν}.Nonempty :=
    ⟨_, Set.univ, h.proper, rfl⟩
  exact csInf_mem hh

theorem non_le {A : Set α} (ha : A ∉ J) : non J ≤ #A :=
  csInf_le' (s := {ν | ∃ A : Set α, A ∉ J ∧ #A = ν}) ⟨A, ha, rfl⟩

theorem cof_attained (J : Set (Set α)) : ∃ F, Cofinal J F ∧ #F = cofinality J := by
  have hh : {ν | ∃ F, Cofinal J F ∧ #F = ν}.Nonempty :=
    ⟨_, J, ⟨Set.Subset.rfl, fun A ha => ⟨A, ha, Set.Subset.rfl⟩⟩, rfl⟩
  exact csInf_mem hh

theorem Cofinal.relative {κ : Cardinal.{u}} (hk : 0 < κ)
    {F : Set (Set α)} (hF : Cofinal J F) : Relative J F κ := by
  refine ⟨hF.1, fun A ha => ?_⟩
  obtain ⟨B, hb, hsub⟩ := hF.2 A ha
  exact ⟨B, hb, by rw [sdiff_eq_empty.mpr hsub]; simpa using hk⟩

theorem rel_attained (J : Set (Set α)) {κ : Cardinal.{u}} (hk : 0 < κ) :
    ∃ F, Relative J F κ ∧ #F = relativeCofinality J κ := by
  obtain ⟨F, hF, _⟩ := cof_attained J
  exact csInf_mem (show {ν | ∃ F, Relative J F κ ∧ #F = ν}.Nonempty from
    ⟨_, F, hF.relative hk, rfl⟩)

theorem rel_le {κ : Cardinal.{u}} {F : Set (Set α)} (h : Relative J F κ) :
    relativeCofinality J κ ≤ #F :=
  csInf_le' (s := {ν | ∃ F, Relative J F κ ∧ #F = ν}) ⟨F, h, rfl⟩

/-- Restrict the dual to a positive set of least cardinality. -/
theorem support {D : Ultrafilter α} {A : Set α}
    (hD : ∀ B : Set α, B ∈ D ↔ B ∉ J) (ha : A ∉ J) (he : #A = non J) :
    ∃ U : Ultrafilter A, Uniform U ∧ ∀ T : Set A, T ∈ U ↔ Subtype.val '' T ∈ D := by
  let ι : A → α := Subtype.val
  have haD := (hD A).mpr ha
  let := (Ultrafilter.nonempty_of_mem haD).to_subtype
  let f := invFun ι
  have hf : LeftInverse f ι := leftInverse_invFun Subtype.val_injective
  let U := D.map f
  have mem (T : Set A) : T ∈ U ↔ ι '' T ∈ D := by
    rw [show U = D.map f from rfl, Ultrafilter.mem_map]
    constructor
    · intro h
      apply mem_up (mem_inter haD h)
      rintro x ⟨hx, ht⟩
      refine ⟨⟨x,hx⟩, ?_, rfl⟩
      have heq : f x = ⟨x,hx⟩ := hf ⟨x,hx⟩
      exact heq ▸ (show f x ∈ T from ht)
    · intro h
      apply mem_up h
      rintro _ ⟨x,hx,rfl⟩
      exact show f (ι x) ∈ T by rw [hf x]; exact hx
  refine ⟨U, ?_, mem⟩
  intro T ht
  apply le_antisymm (mk_set_le _)
  exact he.trans_le ((non_le ((hD _).mp ((mem T).mp ht))).trans mk_image_le)


theorem compl_dual {D : Ultrafilter α} (hD : ∀ B : Set α, B ∈ D ↔ B ∉ J)
    (A : Set α) : Aᶜ ∈ D ↔ A ∈ J := by
  rw [Ultrafilter.compl_mem_iff_notMem, hD, not_not]

theorem change_base (h : Maximal J) {κ : Cardinal.{u}} (hu : κ ≤ non J)
    {F : Set (Set α)} (hF : Relative J F κ) :
    ∃ G, Cofinal J G ∧ #G ≤ #F := by
  obtain ⟨D, hD⟩ := dual h
  obtain ⟨A, ha, he⟩ := minimal h
  obtain ⟨U, hU, hmem⟩ := support hD ha he
  have hinf : ℵ₀ ≤ #A := le_of_not_gt fun ht => ha (h.fin (mk_set_lt_aleph0_iff.mp ht))
  let ι : A → α := Subtype.val
  let b (s : F) := {x : A | ι x ∉ s.val}
  have hb : Almost U (range b) := by
    constructor
    · rintro _ ⟨s, rfl⟩
      apply (hmem _).mpr
      apply mem_up (mem_inter ((hD A).mpr ha) ((compl_dual hD _).mpr (hF.1 s.property)))
      rintro x ⟨hx, hh⟩
      exact ⟨⟨x,hx⟩, hh, rfl⟩
    intro T ht
    have hc : (ι '' T)ᶜ ∈ J := by
      rw [← compl_dual hD, compl_compl]
      exact (hmem _).mp ht
    obtain ⟨s, hs, hsmall⟩ := hF.2 _ hc
    refine ⟨b ⟨s,hs⟩, ⟨_,rfl⟩, ?_⟩
    have hinj : Injective ι := Subtype.val_injective
    rw [← mk_image_eq_of_injOn ι _ hinj.injOn]
    refine (mk_le_mk_of_subset ?_).trans_lt (hsmall.trans_le (hu.trans_eq he.symm))
    rintro _ ⟨x, ⟨hx, hxt⟩, rfl⟩
    refine ⟨?_, hx⟩
    rintro ⟨y, hy, heq⟩
    exact hxt (hinj heq ▸ hy)
  obtain ⟨C, hc, hle⟩ := exact_of_almost hinf hU hb
  let endset (s : C) : Set α := (ι '' s.val)ᶜ
  refine ⟨range endset, ⟨?_, ?_⟩, mk_range_le.trans (hle.trans mk_range_le)⟩
  · rintro _ ⟨s, rfl⟩
    unfold endset
    rw [← compl_dual hD, compl_compl]
    exact (hmem _).mp (hc.1 _ s.property)
  · intro S hS
    let T := ι ⁻¹' Sᶜ
    have ht : T ∈ U := by
      apply (hmem _).mpr
      apply mem_up (mem_inter ((hD A).mpr ha) ((compl_dual hD _).mpr hS))
      rintro x ⟨hx, hh⟩
      exact ⟨⟨x,hx⟩, hh, rfl⟩
    obtain ⟨s, hs, hsub⟩ := hc.2 T ht
    refine ⟨_, ⟨⟨s,hs⟩,rfl⟩, ?_⟩
    intro x hx
    rintro ⟨y,hy,rfl⟩
    exact hsub hy hx

/-- The small-error case, without any assumption on cardinal powers. -/
theorem relative_eq (h : Maximal J) {κ : Cardinal.{u}} (hk : 0 < κ)
    (hu : κ ≤ non J) : relativeCofinality J κ = cofinality J := by
  obtain ⟨F, hF, hF'⟩ := cof_attained J
  obtain ⟨G, hG, hG'⟩ := rel_attained J hk
  obtain ⟨H, hH, hle⟩ := change_base h hu hG
  exact le_antisymm ((rel_le (hF.relative hk)).trans_eq hF')
    ((csInf_le' (s := {ν | ∃ F, Cofinal J F ∧ #F = ν})
      (show #H ∈ _ from ⟨H,hH,rfl⟩)).trans (hle.trans_eq hG'))

theorem relative_one (h : Maximal J) {κ : Cardinal.{u}} (hu : non J < κ) :
    relativeCofinality J κ = 1 := by
  obtain ⟨A, ha, he⟩ := minimal h
  have ha' := (h.dichotomy A).resolve_left ha
  have hF : Relative J {Aᶜ} κ := by
    refine ⟨singleton_subset_iff.mpr ha', fun B _ => ⟨_, rfl, ?_⟩⟩
    rw [sdiff_compl]
    exact (mk_le_mk_of_subset inter_subset_right).trans_lt (he.trans_lt hu)
  obtain ⟨G, hG, hG'⟩ := rel_attained J ((zero_le : 0 ≤ non J).trans_lt hu)
  obtain ⟨g, hg, _⟩ := hG.2 ∅ (h.fin Set.finite_empty)
  exact le_antisymm ((rel_le hF).trans_eq (mk_singleton _))
    ((Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr (show Nonempty G from ⟨⟨g,hg⟩⟩))).trans_eq hG')

/-- Relative cofinality modulo sets of size less than κ on a maximal ideal
containing all finite sets. -/
theorem dichotomy (h : Maximal J) {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) :
    relativeCofinality J κ = if κ ≤ non J then cofinality J else 1 := by
  split
  · exact relative_eq h (aleph0_pos.trans_le hk) (by assumption)
  · exact relative_one h (lt_of_not_ge (by assumption))

end Ideals
end FilterCharacter
end
end

-- CharAudit.lean
/-!
# Check the quantified base replacement statement with definitions unfolded
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace FilterCharacter

universe u

theorem raw_replacement {X : Type u} (D : Ultrafilter X)
    (infinite : ℵ₀ ≤ #X) (hu : ∀ A ∈ D, #A = #X)
    (B : Set (Set X)) (members : ∀ b ∈ B, b ∈ D)
    (almost : ∀ A ∈ D, ∃ b ∈ B, #(b \ A : Set X) < #X) :
    ∃ C : Set (Set X), (∀ c ∈ C, c ∈ D) ∧
      (∀ A ∈ D, ∃ c ∈ C, c ⊆ A) ∧ #C ≤ #B := by
  obtain ⟨C, hc, hle⟩ := exact_of_almost infinite (D := D) hu (B := B) ⟨members, almost⟩
  exact ⟨C,hc.1,hc.2,hle⟩

theorem raw_equality {X : Type u} (D : Ultrafilter X)
    (infinite : ℵ₀ ≤ #X) (hu : ∀ A ∈ D, #A = #X) :
    sInf {κ | ∃ B : Set (Set X), ((∀ b ∈ B, b ∈ D) ∧
      ∀ A ∈ D, ∃ b ∈ B, b ⊆ A) ∧ #B = κ} =
    sInf {κ | ∃ B : Set (Set X), ((∀ b ∈ B, b ∈ D) ∧
      ∀ A ∈ D, ∃ b ∈ B, #(b \ A : Set X) < #X) ∧ #B = κ} :=
  character_eq_almostCharacter (D := D) infinite hu

#print axioms lower_bound
#print axioms stable_partition
#print axioms exact_of_almost
#print axioms character_eq_almostCharacter
#print axioms raw_replacement
#print axioms raw_equality
#print axioms Ideals.dichotomy

end FilterCharacter
end
end
