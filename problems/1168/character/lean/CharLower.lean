module

public import CharBase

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
