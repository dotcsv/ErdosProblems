module

public import Chromatic919

/-!
# The ordinal-square transfer for Erdős 919

Take a graph of chromatic number ℵ₁ on ℵ₂ vertices whose restrictions to at most ℵ₁
vertices are countably colorable. Replace each vertex by a row of length ω₂. In a
subset of type less than ω₂², at most ℵ₁ rows can still have cardinality ℵ₂. Among
the other rows we close each index under earlier indices and under the endpoints allowed
by second coordinates. These closures have size at most ℵ₁ and agree along edges.
-/

@[expose] public section

open Cardinal Ordinal Set
open scoped Cardinal Ordinal

universe u

namespace Erdos919
namespace Transfer

noncomputable section

abbrev K := (ω_ 2 : Ordinal.{u}).ToType
abbrev T := (ω_ 2 ^ 2 : Ordinal.{u}).ToType

theorem cardK : #K.{u} = ℵ_ 2 := by
  rw [K, mk_toType, card_omega]

theorem succ_aleph_one : Order.succ (ℵ₁ : Cardinal.{u}) = ℵ_ 2 := by
  rw [succ_aleph, one_add_one_eq_two]

theorem small_initial (a : K.{u}) : #(Iic a) ≤ ℵ₁ := by
  have ha := mk_Iic_lt a (by rw [cardK, ord_aleph, type_toType])
    (by rw [cardK]; exact aleph0_le_aleph 2)
  rwa [cardK, ← succ_aleph_one, Order.lt_succ_iff] at ha

theorem small_union {A B : Set K.{u}} (hA : #A ≤ ℵ₁) (hB : #B ≤ ℵ₁) :
    #(A ∪ B : Set K) ≤ ℵ₁ :=
  (mk_union_le A B).trans ((add_le_add hA hB).trans_eq (add_eq_self (aleph0_le_aleph 1)))

theorem small_biUnion {A : Set K.{u}} (hA : #A ≤ ℵ₁)
    {f : K.{u} → Set K.{u}} (hf : ∀ a, #(f a) ≤ ℵ₁) :
    #(⋃ a ∈ A, f a) ≤ ℵ₁ := by
  refine (mk_biUnion_le f A).trans ?_
  exact (mul_le_mul' hA (ciSup_le' fun a : A => hf a)).trans_eq (mul_eq_self (aleph0_le_aleph 1))

theorem small_natUnion {f : ℕ → Set K.{u}} (hf : ∀ n, #(f n) ≤ ℵ₁) :
    #(⋃ n, f n) ≤ ℵ₁ := by
  have h := mk_iUnion_le_lift f
  simp only [Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0] at h
  exact h.trans ((mul_le_mul' (aleph0_le_aleph 1) (ciSup_le' hf)).trans_eq
    (mul_eq_self (aleph0_le_aleph 1)))

theorem typeKK : typeLT (K.{u} ×ₗ K.{u}) = ω_ 2 ^ 2 := by
  rw [type_lt_prod_lex, type_toType, pow_two]

def grid : (K.{u} ×ₗ K.{u}) ≃o T.{u} :=
  OrderIso.ofRelIsoLT (type_eq.mp (typeKK.trans (type_toType _).symm)).some

theorem copy {S : Set K.{u}} (hS : ℵ₁ < #S) : ∃ f : K.{u} → S, StrictMono f := by
  have ht : typeLT K.{u} ≤ typeLT S := by
    rw [type_toType]
    apply (ord_aleph 2).symm.trans_le
    rw [ord_le, card_type, ← succ_aleph_one]
    exact Order.succ_le_iff.mpr hS
  obtain ⟨e⟩ := type_le_iff'.mp ht
  exact ⟨e, fun _ _ h => e.map_rel_iff.mpr h⟩

def coords : T.{u} ≃ (K.{u} × K.{u}) :=
  grid.symm.toEquiv.trans ofLex

def point (a s : K.{u}) : T.{u} := coords.symm (a, s)

theorem coords_point (a s : K.{u}) : coords (point a s) = (a, s) :=
  coords.apply_symm_apply (a, s)

def row (X : Set T.{u}) (a : K.{u}) : Set K.{u} := {s | point a s ∈ X}

theorem mem_row (X : Set T.{u}) (x : X) : (coords x).2 ∈ row X (coords x).1 := by
  change coords.symm (coords x) ∈ X
  rw [Equiv.symm_apply_apply]
  exact x.property

def large (X : Set T.{u}) : Set K.{u} := {a | ℵ₁ < #(row X a)}

/-- If the large rows themselves were numerous, picking increasing copies of ω₂
first among them and then within each of them would realize the whole square. -/
theorem small_large (X : Set T.{u}) (hX : typeLT X < ω_ 2 ^ 2) : #(large X) ≤ ℵ₁ := by
  by_contra! h
  obtain ⟨r, hr⟩ := copy h
  choose c hc using fun a : K.{u} => copy (S := row X (r a)) (r a).property
  let cell (a s : K.{u}) : X := ⟨point (r a) (c a s), (c a s).property⟩
  have hcell {a b s t : K.{u}} (h : a < b ∨ a = b ∧ s < t) :
      cell a s < cell b t := by
    change grid (toLex ((r a).val, (c a s).val)) < grid (toLex ((r b).val, (c b t).val))
    apply grid.lt_iff_lt.mpr
    apply Prod.Lex.lt_iff.mpr
    rcases h with hab | ⟨rfl, hst⟩
    · exact Or.inl (hr hab)
    · exact Or.inr ⟨rfl, hc a hst⟩
  let f (p : K.{u} ×ₗ K.{u}) : X := cell (ofLex p).1 (ofLex p).2
  have hf : StrictMono f := fun _ _ h => hcell (Prod.Lex.lt_iff.mp h)
  apply hX.not_ge
  apply typeKK.symm.trans_le
  exact type_le_iff'.mpr ⟨⟨⟨f, hf.injective⟩, fun {_ _} => hf.lt_iff_lt⟩⟩

/-! Closing under the allowed row indices. -/

def stage (F : K.{u} → Set K.{u}) (a : K.{u}) : ℕ → Set K.{u}
  | 0 => {a}
  | n + 1 => ⋃ b ∈ stage F a n, F b

def reach (F : K.{u} → Set K.{u}) (a : K.{u}) : Set K.{u} := ⋃ n, stage F a n

variable {F : K.{u} → Set K.{u}} {a b c : K.{u}}

theorem small_reach (hF : ∀ a, #(F a) ≤ ℵ₁) (a : K.{u}) : #(reach F a) ≤ ℵ₁ := by
  apply small_natUnion
  intro n
  induction n with
  | zero =>
    rw [stage, mk_singleton]
    exact one_le_aleph0.trans (aleph0_le_aleph 1)
  | succ n ih => exact small_biUnion ih hF

theorem self_mem_reach (F : K.{u} → Set K.{u}) (a : K.{u}) : a ∈ reach F a :=
  mem_iUnion_of_mem 0 (show a ∈ stage F a 0 from mem_singleton a)

theorem reach_step (hb : b ∈ reach F a) (hc : c ∈ F b) : c ∈ reach F a := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp hb
  exact mem_iUnion_of_mem (n + 1) (show c ∈ stage F a (n + 1) from mem_biUnion hn hc)

theorem reach_subset (hb : b ∈ F a) : reach F b ⊆ reach F a := by
  apply iUnion_subset
  intro n
  induction n with
  | zero =>
    exact singleton_subset_iff.mpr (reach_step (self_mem_reach F a) hb)
  | succ n ih =>
    intro c hc
    obtain ⟨d, hd, hdc⟩ := mem_iUnion₂.mp hc
    exact reach_step (ih hd) hdc

def lightRow (X : Set T.{u}) (a : K.{u}) : Set K.{u} :=
  {s | a ∉ large X ∧ s ∈ row X a}

/-- For a light row, every second coordinate of a point in the row contributes
an initial segment. Large rows contribute only the initial segment ending at the row
index itself, since they will use a separate palette. -/
def nextRows (X : Set T.{u}) (a : K.{u}) : Set K.{u} :=
  Iic a ∪ ⋃ s ∈ lightRow X a, Iic s

theorem small_nextRows (X : Set T.{u}) (a : K.{u}) : #(nextRows X a) ≤ ℵ₁ := by
  apply small_union (small_initial a)
  apply small_biUnion _ small_initial
  by_cases h : a ∈ large X
  · have hz : lightRow X a = ∅ := by ext; simp [lightRow, h]
    simp [hz]
  · exact (mk_le_mk_of_subset (show lightRow X a ⊆ row X a from fun _ hs => hs.2)).trans
      (not_lt.mp h)

theorem reach_eq (X : Set T.{u}) {s : K.{u}} (ha : a ∉ large X)
    (hs : s ∈ row X a) (hab : a < b) (hbs : b ≤ s) :
    reach (nextRows X) a = reach (nextRows X) b := by
  apply Subset.antisymm
  · exact reach_subset (Or.inl hab.le)
  · exact reach_subset (Or.inr (mem_biUnion (show s ∈ lightRow X a from ⟨ha, hs⟩) hbs))

/-! The transferred graph and its chromatic number. -/

variable {V : Type u} (G : SimpleGraph V) (e : K.{u} ≃ V)

/-- Between rows `a < b` we keep a base edge exactly at pairs whose point in row `a`
has second coordinate at least `b`. -/
def graph : SimpleGraph T.{u} where
  Adj x y :=
    G.Adj (e (coords x).1) (e (coords y).1) ∧
      (((coords x).1 < (coords y).1 ∧ (coords y).1 ≤ (coords x).2) ∨
       ((coords y).1 < (coords x).1 ∧ (coords x).1 ≤ (coords y).2))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- A countable partition of a row has a cofinal part. -/
theorem frequent (f : K.{u} → ℕ) :
    ∃ n, ∀ b : K.{u}, ∃ s, b ≤ s ∧ f s = n := by
  by_contra! h
  choose b hb using h
  have hcov : (univ : Set K.{u}) ⊆ ⋃ n, Iic (b n) := by
    intro s _
    apply mem_iUnion_of_mem (f s)
    exact (lt_of_not_ge (fun h => hb (f s) s h rfl)).le
  have hle := (mk_le_mk_of_subset hcov).trans (small_natUnion fun n => small_initial (b n))
  rw [mk_univ, cardK, ← succ_aleph_one] at hle
  exact (Order.lt_succ ℵ₁).not_ge hle

theorem chromatic (hG : G.chromaticCardinal = ℵ₁) :
    (graph G e).chromaticCardinal = ℵ₁ := by
  obtain ⟨⟨C⟩, hC⟩ := eq_aleph1_iff.mp hG
  apply eq_aleph1_iff.mpr
  constructor
  · exact ⟨SimpleGraph.Coloring.mk (fun x => C (e (coords x).1)) (fun h => C.valid h.1)⟩
  · rintro ⟨D⟩
    choose n hn using fun a : K.{u} => frequent (fun s => D (point a s))
    apply hC
    refine ⟨SimpleGraph.Coloring.mk (fun v => n (e.symm v)) ?_⟩
    intro v w hvw
    obtain ⟨s, hs, hvs⟩ := hn (e.symm v) (e.symm w)
    obtain ⟨t, ht, hwt⟩ := hn (e.symm w) (e.symm v)
    have hadj : (graph G e).Adj (point (e.symm v) s) (point (e.symm w) t) := by
      simp only [graph, coords_point, Equiv.apply_symm_apply]
      refine ⟨hvw, ?_⟩
      rcases lt_or_gt_of_ne (e.symm.injective.ne hvw.ne) with h | h
      · exact Or.inl ⟨h, hs⟩
      · exact Or.inr ⟨h, ht⟩
    exact fun h => D.valid hadj (hvs.trans (h.trans hwt.symm))

/-! Countable colorings on short subsets of the square. -/

variable (hsmall : ∀ (W : Set V), #W ≤ ℵ₁ → (G.induce W).chromaticCardinal ≤ ℵ₀)

include hsmall in
theorem localColors (A : Set K.{u}) :
    ∃ f : K.{u} → ℕ, #A ≤ ℵ₁ →
      ∀ a ∈ A, ∀ b ∈ A, G.Adj (e a) (e b) → f a ≠ f b := by
  classical
  by_cases hA : #A ≤ ℵ₁
  · obtain ⟨C⟩ := le_aleph0_iff.mp (hsmall (e '' A) (mk_image_le.trans hA))
    refine ⟨fun a => if ha : a ∈ A then C ⟨e a, mem_image_of_mem e ha⟩ else 0, ?_⟩
    intro _ a ha b hb hab
    simp only [dite_eq_left ha, dite_eq_left hb]
    exact C.valid (SimpleGraph.induce_adj.mpr hab)
  · exact ⟨fun _ => 0, fun h => (hA h).elim⟩

include hsmall in
theorem short (X : Set T.{u}) (hX : typeLT X < ω_ 2 ^ 2) :
    ((graph G e).induce X).chromaticCardinal ≤ ℵ₀ := by
  classical
  choose C hC using localColors G e hsmall
  let R := reach (nextRows X)
  -- The first component separates large rows from all light rows.
  let color (a : K.{u}) :=
    if a ∈ large X then Nat.pair 0 (C (large X) a) else Nat.pair 1 (C (R a) a)
  apply le_aleph0_iff.mpr
  refine ⟨SimpleGraph.Coloring.mk (fun x : X => color (coords x).1) ?_⟩
  intro x y hxy
  let a := (coords x).1
  let b := (coords y).1
  have h : (graph G e).Adj x y := SimpleGraph.induce_adj.mp hxy
  change color a ≠ color b
  by_cases ha : a ∈ large X <;> by_cases hb : b ∈ large X
  · have hne := hC (large X) (small_large X hX) a ha b hb h.1
    simp [color, ha, hb, Nat.pair_eq_pair, hne]
  · simp [color, ha, hb, Nat.pair_eq_pair]
  · simp [color, ha, hb, Nat.pair_eq_pair]
  · have heq : R a = R b := by
      rcases h.2 with ⟨hab, hbs⟩ | ⟨hba, hat⟩
      · exact reach_eq X ha (mem_row X x) hab hbs
      · exact (reach_eq X hb (mem_row X y) hba hat).symm
    have har : a ∈ R b := heq ▸ self_mem_reach (nextRows X) a
    have hne := hC (R b) (small_reach (small_nextRows X) b) a har b
      (self_mem_reach (nextRows X) b) h.1
    simp [color, ha, hb, heq, Nat.pair_eq_pair, hne]

end

end Transfer

/-- Transfer from an incompact graph on ℵ₂ vertices to the lexicographic square. -/
theorem transfer {V : Type u} (G : SimpleGraph V) (hV : #V = ℵ_ 2)
    (hG : G.chromaticCardinal = ℵ₁)
    (hsmall : ∀ (W : Set V), #W ≤ ℵ₁ → (G.induce W).chromaticCardinal ≤ ℵ₀) :
    ∃ H : SimpleGraph (ω_ 2 ^ 2 : Ordinal.{u}).ToType, H.chromaticCardinal = ℵ₁ ∧
      ∀ X : Set (ω_ 2 ^ 2 : Ordinal.{u}).ToType, typeLT X < ω_ 2 ^ 2 →
        (H.induce X).chromaticCardinal ≤ ℵ₀ := by
  obtain ⟨e⟩ := Cardinal.eq.mp (Transfer.cardK.trans hV.symm)
  exact ⟨Transfer.graph G e, Transfer.chromatic G e hG, Transfer.short G e hsmall⟩

end Erdos919
