module

public import CharPartition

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
