module

public import CharTheorem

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
