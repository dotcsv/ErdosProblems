module

public import GuessSpec918

/-!
# Weak club guessing for the smaller cofinality case

We use two instances of the same observation. One normal map for each
realized supremum suffices to agree on a club with any given normal map.
At ω₃ an elimination argument then finds a fixed family of increasing
ω₁-sequences guessing every club by inclusion.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

section Agreement

variable {A B : Type u} [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A]
  [Nonempty A] [NoMaxOrder A] [LinearOrder B]

/-- For two normal maps with the same supremum, close the index under
choices of witnesses for both cofinality comparisons. -/
private theorem agreement_club (ha : Order.cof A ≠ ℵ₀)
    {f g : A → B} (hf : Order.IsNormal f) (hg : Order.IsNormal g)
    {b : B} (hfb : IsLUB (range f) b) (hgb : IsLUB (range g) b) :
    ∃ S, IsClub S ∧ EqOn f g S := by
  have step (i : A) : ∃ j, i < j ∧ f i ≤ g j ∧ g i ≤ f j := by
    obtain ⟨k, hik⟩ := exists_gt i
    obtain ⟨_, ⟨l, rfl⟩, hl, _⟩ :=
      hgb.exists_between ((hf.strictMono hik).trans_le (hfb.1 (mem_range_self k)))
    obtain ⟨_, ⟨m, rfl⟩, hm, _⟩ :=
      hfb.exists_between ((hg.strictMono hik).trans_le (hgb.1 (mem_range_self k)))
    refine ⟨max k (max l m), hik.trans_le (le_max_left ..), ?_, ?_⟩
    · exact hl.le.trans (hg.monotone ((le_max_left ..).trans (le_max_right ..)))
    · exact hm.le.trans (hf.monotone ((le_max_right ..).trans (le_max_right ..)))
  choose j hj using step
  obtain ⟨a⟩ := ‹Nonempty A›
  have hdiag := IsClub.diag (f := fun i => Ioi (j i)) ha (fun _ => isClub_Ioi _)
  refine ⟨_, hdiag.inter_Ioi a, ?_⟩
  intro x hx
  have hclose : ∀ i < x, j i < x := hx.1
  have hlim : Order.IsSuccLimit x := by
    refine ⟨not_isMin_iff.mpr ⟨a, hx.2⟩, fun i hi => ?_⟩
    exact (hclose i hi.lt).not_ge (hi.ge_of_gt (hj i).1)
  apply le_antisymm
  · exact (hf.le_iff_forall_le hlim).mpr fun i hi =>
      (hj i).2.1.trans (hg.strictMono (hclose i hi)).le
  · exact (hg.le_iff_forall_le hlim).mpr fun i hi =>
      (hj i).2.2.trans (hf.strictMono (hclose i hi)).le

/-- Choose representatives by supremum. The choices at unused indices
have no effect on the conclusion. -/
private theorem normal_representatives [WellFoundedLT B] (ha : Order.cof A ≠ ℵ₀)
    (hab : #A < Order.cof B) :
    ∃ F : B → A → B, ∀ d : A → B, Order.IsNormal d →
      ∃ b, Order.IsNormal (F b) ∧ ∃ S, IsClub S ∧ EqOn (F b) d S := by
  have pick (b : B) : ∃ f : A → B,
      (∃ g : A → B, Order.IsNormal g ∧ IsLUB (range g) b) →
        Order.IsNormal f ∧ IsLUB (range f) b := by
    by_cases h : ∃ g : A → B, Order.IsNormal g ∧ IsLUB (range g) b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨fun _ => b, fun p => (h p).elim⟩
  choose F hF using pick
  refine ⟨F, fun d hd => ?_⟩
  have hb : BddAbove (range d) :=
    .of_not_isCofinal fun h => (mk_range_le.trans_lt hab).not_ge (Order.cof_le h)
  obtain ⟨b, hmin⟩ := WellFoundedLT.exists_minimal inferInstance _ hb
  have hdb : IsLUB (range d) b := minimal_iff_isLeast.mp hmin
  obtain ⟨hf, hfb⟩ := hF b ⟨d, hd, hdb⟩
  exact ⟨b, hf, agreement_club ha hf hd hfb hdb⟩

end Agreement

section Elimination

variable {A B I : Type u} [LinearOrder A] [LinearOrder B] [WellFoundedLT B]
  [LinearOrder I] [WellFoundedLT I]

/-- A fixed cut E suffices. If every cut failed, at each stage choose a
club avoiding all still cofinal traces on the preceding intersection.
One trace survives the final intersection, losing a distinct point at
each stage. -/
private theorem club_cut (hai : #A < #I) (hib : #I < Order.cof B)
    (hb : Order.cof B ≠ ℵ₀) (F : B → A → B)
    (hit : ∀ D, IsClub D → ∃ b, StrictMono (F b) ∧ IsCofinal (F b ⁻¹' D)) :
    ∃ E : Set B, ∀ D : Set B, IsClub D → ∃ b, StrictMono (F b) ∧
      IsCofinal (F b ⁻¹' E) ∧ ∀ x, F b x ∈ E → F b x ∈ D := by
  by_contra! h
  choose D hD using h
  let G (i : I) (g : (j : I) → j < i → Set B) : Set B :=
    D {x | ∀ j (hj : j < i), x ∈ g j hj}
  let avoid := wellFounded_lt.fix (C := fun _ => Set B) G
  let E (i : I) : Set B := {x | ∀ j, j < i → x ∈ avoid j}
  have heq (i : I) : avoid i = D (E i) := wellFounded_lt.fix_eq G i
  have hall : IsClub (⋂ i, avoid i) := by
    apply IsClub.iInter hb (by simpa only [Cardinal.lift_id] using hib)
    intro i
    rw [heq]
    exact (hD _).1
  obtain ⟨b, hmono, hcof⟩ := hit _ hall
  have hcof' (i : I) : IsCofinal (F b ⁻¹' E i) :=
    hcof.mono fun x hx j _ => mem_iInter.mp (show F b x ∈ ⋂ k, avoid k from hx) j
  choose x hx using fun i => (hD (E i)).2 b hmono (hcof' i)
  have hne (i j : I) (hij : i < j) : x i ≠ x j := by
    have hbad : F b (x i) ∉ avoid i := by
      rw [heq]
      exact (hx i).2
    intro he
    rw [he] at hbad
    exact hbad ((hx j).1 i hij)
  apply hai.not_ge (mk_le_of_injective (f := x) ?_)
  intro i j hij
  exact le_antisymm (le_of_not_gt fun hji => hne j i hji hij.symm)
    (le_of_not_gt fun h => hne i j h hij)

/-- With an intermediate cardinal available for the elimination, produce
a family indexed by B that guesses every club of B by inclusion. -/
private theorem club_family [WellFoundedLT A] [IsRegularCardinalOrder A]
    [IsRegularCardinalOrder B] [NoMaxOrder A] [Nonempty A]
    (ha : Order.cof A ≠ ℵ₀) (hb : Order.cof B ≠ ℵ₀)
    (hai : #A < #I) (hib : #I < Order.cof B) :
    ∃ C : B → A → B, ∀ D, IsClub D → ∃ b, StrictMono (C b) ∧ range (C b) ⊆ D := by
  have hab := hai.trans hib
  have htype : typeLT A < typeLT B := by
    rw [← Order.ord_cof_eq_type_lt, ← Order.ord_cof_eq_type_lt, ord_lt_ord,
      Order.cof_eq_cardinalMk (α := A)]
    exact hab
  obtain ⟨e⟩ := Ordinal.type_lt_iff.mp htype
  obtain ⟨F, hF⟩ := normal_representatives ha hab
  have hit (D : Set B) (hD : IsClub D) :
      ∃ b, StrictMono (F b) ∧ IsCofinal (F b ⁻¹' D) := by
    obtain ⟨b, hmono, S, hS, heq⟩ := hF _ (hD.isNormal_enum.comp e.isNormal)
    refine ⟨b, hmono.strictMono, hS.isCofinal.mono ?_⟩
    intro x hx
    rw [mem_preimage, heq hx]
    exact (Order.enum D hD.isCofinal (e x)).property
  obtain ⟨E, hE⟩ := club_cut hai hib hb F hit
  have pick (b : B) : ∃ c : A → B, StrictMono (F b) → IsCofinal (F b ⁻¹' E) →
      StrictMono c ∧ ∀ x, ∃ y, c x = F b y ∧ F b y ∈ E := by
    by_cases h : IsCofinal (F b ⁻¹' E)
    · let p := Order.enum (F b ⁻¹' E) h
      refine ⟨fun x => F b (p x), fun hm _ => ⟨?_, fun x => ⟨p x, rfl, (p x).property⟩⟩⟩
      exact hm.comp ((subtypeVal_strictMono _).comp p.strictMono)
    · exact ⟨F b, fun _ h' => (h h').elim⟩
  choose C hC using pick
  refine ⟨C, fun D hD => ?_⟩
  obtain ⟨b, hm, hc, hs⟩ := hE D hD
  obtain ⟨hmono, hmem⟩ := hC b hm hc
  refine ⟨b, hmono, range_subset_iff.mpr fun x => ?_⟩
  obtain ⟨y, he, hy⟩ := hmem x
  rw [he]
  exact hs y hy

end Elimination

/-- The ω₃ club family chooses indices of agreement between two normal
maps into κ. The pair consisting of the supremum and the club-family
index can be encoded by a single element of κ. -/
theorem guessing : Guessing.{u} := by
  have hsucc (n : ℕ) : #(Level.{u} n) < #(Level.{u} (n + 1)) := by
    rw [level_card, level_card, aleph_lt_aleph, Nat.cast_succ]
    exact lt_add_one _
  have hA : Order.cof Ht.{u} ≠ ℵ₀ := by
    rw [ht_cof]
    exact aleph0_lt_aleph_one.ne'
  have hB : Order.cof (Level.{u} 2) ≠ ℵ₀ := by
    rw [level_cof]
    exact (aleph0_lt_aleph.mpr ((bot_le : (0 : Ordinal) ≤ ↑(2 : ℕ)).trans_lt
      (lt_add_one _))).ne'
  have hAB : #(Level.{u} 1) < Order.cof (Level.{u} 2) := by
    rw [Order.cof_eq_cardinalMk]
    exact hsucc 1
  obtain ⟨C, hC⟩ := club_family hA hB (hsucc 0) hAB
  have hBK : #(Level.{u} 2) < Order.cof Ix.{u} := by
    rw [level_card, ix_cof, aleph_lt_aleph, ← Nat.cast_succ]
    exact (Ordinal.natCast_lt_omega0 _).trans (lt_add_one _)
  obtain ⟨F, hF⟩ := normal_representatives hB hBK
  have hsize : #(Ix.{u} × Level.{u} 2) = #Ix.{u} := by
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    apply Cardinal.mul_eq_left
    · rw [ix_card]
      exact aleph0_le_aleph _
    · rw [Order.cof_eq_cardinalMk] at hBK
      exact hBK.le
    · exact mk_ne_zero_iff.mpr inferInstance
  obtain ⟨e⟩ := Cardinal.eq.mp hsize.symm
  refine ⟨fun i => F (e i).1 ∘ C (e i).2, fun d hd => ?_⟩
  obtain ⟨a, hmono, D, hD, heq⟩ := hF d hd
  obtain ⟨b, hstrict, hs⟩ := hC D hD
  obtain ⟨i, hi⟩ := e.surjective (a, b)
  refine ⟨i, ?_⟩
  simp only [hi]
  exact ⟨hmono.strictMono.comp hstrict, range_subset_iff.mpr fun x =>
    ⟨C b x, (heq (hs (mem_range_self x))).symm⟩⟩

end Erdos918
