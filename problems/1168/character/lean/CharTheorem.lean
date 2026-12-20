module

public import CharTrim
public import CharLower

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
