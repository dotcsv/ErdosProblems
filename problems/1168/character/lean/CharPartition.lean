module

public import CharBase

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
