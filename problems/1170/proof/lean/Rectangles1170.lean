import Erdos1170

/-!
# Exact forms of the CH assertions

The first theorem is a separate direct translation of the row-splitting
statement. The second one checks the comparison with the square assertion
in Section 7, including sets with coincident cuts.
-/

open Set Ordinal
noncomputable section
namespace Erdos1170

/-- The second assertion of Theorem 1 with both order types specified. -/
theorem articleCH (ch : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ c : (omega.{0} 2).ToType → (omega.{0} 2).ToType → Fin 2,
      (∀ a b, c a b = c b a) ∧
      ∀ H T : Set (omega.{0} 2).ToType,
        typeLT H = omega 1 * omega 1 → typeLT T = omega0 * omega0 →
        (∀ a ∈ H, ∀ t ∈ T, a < t) →
        ∃ a ∈ H, ∃ s ∈ T, ∃ t ∈ T, c a s ≠ c a t := by
  obtain ⟨D⟩ := scheme_exists ch
  obtain ⟨W⟩ := words_exist
  let c : L → L → Fin 2 := fun a b => Colour.colour D W (min a b) (max a b)
  refine ⟨c, fun a b => ?_, ?_⟩
  · simp only [c, min_comm a b, max_comm a b]
  intro H T hH hT sep
  let r := Prod.Lex (α := K) (β := K) (· < ·) (· < ·)
  let s := Prod.Lex (α := ℕ) (β := ℕ) (· < ·) (· < ·)
  have hr : Ordinal.type r = typeLT H := by
    unfold r K
    rw [Ordinal.type_prod_lex, Ordinal.type_toType, hH]
  have hs : Ordinal.type s = typeLT T := by
    unfold s
    rw [Ordinal.type_prod_lex, Ordinal.type_nat_lt, hT]
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp hr.le
  obtain ⟨f⟩ := Ordinal.type_le_iff'.mp hs.le
  let h : K → K → L := fun i j => (e (i,j)).val
  let t : ℕ → ℕ → L := fun i j => (f (i,j)).val
  have inH : ∀ a ∈ (Set.range fun p : K × K => h p.1 p.2), a ∈ H := by
    rintro _ ⟨p,rfl⟩
    exact (e p).property
  have nt := notSmall_blocks1170 h (fun i _ _ hx => e.map_rel_iff.mpr (.right i hx))
      (fun _ _ hx p q => e.map_rel_iff.mpr (.left p q hx))
  have ht : Tower t := ⟨fun i _ _ hx => f.map_rel_iff.mpr (.right i hx),
      fun _ _ hx p q => f.map_rel_iff.mpr (.left p q hx)⟩
  obtain ⟨a,ha,n,i,j,hij⟩ := Colour.row_split D W t ht _ nt
    (fun a ha => sep a (inH a ha) _ (f (0,0)).property)
  have hm := inH a ha
  have hi : t n i ∈ T := (f (n,i)).property
  have hj : t n j ∈ T := (f (n,j)).property
  refine ⟨a,hm,_,hi,_,hj,?_⟩
  have h1 := (sep a hm _ hi).le
  have h2 := (sep a hm _ hj).le
  simp only [c, min_eq_left h1, min_eq_left h2, max_eq_right h1, max_eq_right h2]
  exact hij

/-- Under CH even a symmetric binary colouring can preclude all
monochromatic products whose two sides have the target order type. -/
theorem no_binary_square_ch (ch : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ c : L → L → Fin 2, (∀ a b, c a b = c b a) ∧
      ∀ X Y : Set L, target1170 ≤ typeLT X → target1170 ≤ typeLT Y →
        ∀ z : Fin 2, ¬∀ a ∈ X, ∀ b ∈ Y, c a b = z := by
  obtain ⟨d, hd⟩ := rectangle_obstruction ch
  let c : L → L → Fin 2 := fun a b => d (min a b) (max a b)
  have symm (a b : L) : c a b = c b a := by
    simp only [c, min_comm a b, max_comm a b]
  have bad {X Y : Set L} (B : Blocks1170 X) (C : Blocks1170 Y)
      (cut : B.T 0 0 ≤ C.T 0 0) (z : Fin 2) (mono : ∀ a ∈ X, ∀ b ∈ Y, c a b = z) : False := by
    refine hd C.T C.tower _ (notSmall_blocks1170 B.H B.row B.sep) ?_ z ?_
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      exact (B.between i j 0 0).trans_le cut
    · rintro _ ⟨⟨i, j⟩, rfl⟩ n m
      have le : B.H i j ≤ C.T n m := by
        have q := (B.between i j 0 0).le.trans cut
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact q.trans ((C.tower.1 0).monotone (Nat.zero_le m))
        · exact q.trans (C.tower.2 0 n hn 0 m).le
      have hmono := mono _ (B.head_mem i j) _ (C.tail_mem n m)
      simp only [c, min_eq_left le, max_eq_right le] at hmono
      exact hmono
  refine ⟨c, symm, ?_⟩
  intro X Y hx hy z mono
  obtain ⟨B⟩ := blocks1170 hx
  obtain ⟨C⟩ := blocks1170 hy
  rcases le_total (B.T 0 0) (C.T 0 0) with h | h
  · exact bad B C h z mono
  · exact bad C B h z (fun b hb a ha => (symm b a).trans (mono a ha b hb))

end Erdos1170
