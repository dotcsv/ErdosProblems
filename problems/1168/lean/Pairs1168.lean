module

public import Base1168

/-!
# Reducing the negative arrow to a countable family of triangle-free relations
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace Erdos1168

/-- The union need not be disjoint. The color selects one witness per unordered pair. -/
theorem negative_of_pieces
    (E : ℕ → Ix → Ix → Prop)
    (sym : ∀ n x y, E n x y → E n y x)
    (tri : ∀ n x y z, E n x y → E n x z → E n y z → False)
    (hit : ∀ A : Set Ix, #A = ℵ_ (ω + 1) → ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∃ n, E n x y) :
    Negative := by
  classical
  unfold Negative CardinalCountableColorRamsey
  rw [ord_aleph]
  let R (n : ℕ) : Sym2 Ix → Prop :=
    Sym2.lift ⟨E n, fun x y => propext ⟨sym n x y, sym n y x⟩⟩
  let col (p : Sym2 Ix) := if h : ∃ n, R n p then Nat.find h + 1 else 0
  have pos {n : ℕ} {x y : Ix} (h : col s(x, y) = n + 1) : E n x y := by
    change R n s(x, y)
    unfold col at h
    split at h
    · rename_i hex
      rw [← Nat.succ.inj h]
      exact Nat.find_spec hex
    · exact (Nat.succ_ne_zero n h.symm).elim
  intro ram
  rcases ram col with ⟨A, hz, hA⟩ | ⟨n, x, y, z, _, _, _, h, k, l⟩
  · obtain ⟨x, hx, y, hy, hne, i, he⟩ := hit A hA
    have hex : ∃ j, R j s(x, y) := ⟨i, he⟩
    have hh := hz x hx y hy hne
    rw [show col s(x, y) = Nat.find hex + 1 from dite_eq_left hex] at hh
    exact Nat.succ_ne_zero _ hh
  · exact tri n x y z (pos h) (pos k) (pos l)

/-- If there are enough reals, separate any two vertex labels by a bit. -/
theorem negative_of_large_continuum (hc : (ℵ_ (ω + 1) : Cardinal.{0}) ≤ 𝔠) : Negative := by
  have hi : #Ix ≤ #(ℕ → Bool) := by
    simpa only [ix_card, mk_arrow, Cardinal.lift_id, mk_nat, mk_bool, two_power_aleph0] using hc
  obtain ⟨f⟩ := (Cardinal.le_def ..).mp hi
  apply negative_of_pieces (fun n x y => f x n ≠ f y n)
  · exact fun _ _ _ h => Ne.symm h
  · intro n x y z h k l
    generalize f x n = a at *
    generalize f y n = b at *
    generalize f z n = c at *
    cases a <;> cases b <;> cases c <;> contradiction
  · intro A hA
    obtain ⟨x, hx, y, hy, hxy⟩ : A.Nontrivial := by
      by_contra hn
      have h := not_nontrivial_iff.mp hn
      have hle : #A ≤ 1 := h.cardinalMk_le_one
      exact (one_lt_aleph0.trans_le (aleph0_le_aleph _)).not_ge (hA ▸ hle)
    refine ⟨x, hx, y, hy, hxy, ?_⟩
    exact not_forall.mp fun he => hxy (f.injective (funext he))

theorem negative_or_small : Negative ∨ 𝔠 < (ℵ_ ω : Cardinal.{0}) := by
  rcases lt_or_ge 𝔠 (ℵ_ ω : Cardinal.{0}) with h|h
  · exact Or.inr h
  have hne : ℵ_ ω ≠ 𝔠 := by
    intro he
    have hco : (ℵ_ ω : Cardinal.{0}).ord.cof = ℵ₀ := by simp
    rw [he] at hco
    have hlt : ℵ₀ < (𝔠 : Cardinal.{0}).ord.cof :=
      lt_cof_ord_power le_rfl (by simp : (1 : Cardinal.{0}) < 2)
    exact hlt.ne hco.symm
  left
  apply negative_of_large_continuum
  rw [← succ_aleph, Order.succ_le_iff]
  exact lt_of_le_of_ne h hne

end Erdos1168
