module

public import Floors1168

/-!
# Exact refinement by large fibers of projections
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace Erdos1168

variable {U : Ultrafilter Ground}

theorem finite_level_small (n : ℕ) : ℵ_ (n : Ordinal.{0}) < ℵ_ ω :=
  aleph_lt_aleph.mpr (natCast_lt_omega0 n)

theorem small_exception {c : Cardinal.{0}} (hc : c < ℵ_ ω) :
    ∃ m : ℕ, c < ℵ_ (m : Ordinal) := by
  rw [← ord_lt_ord, ord_aleph, ← apply_omega0_of_isNormal isNormal_omega] at hc
  obtain ⟨m, hm⟩ := exists_lt_of_lt_ciSup' hc
  exact ⟨m, ord_lt_ord.mp (hm.trans_eq (ord_aleph _).symm)⟩

theorem union_bound {I A : Type} {c : Cardinal.{0}} (hc : ℵ₀ ≤ c)
    (hi : #I ≤ c) (s : I → Set A) (hs : ∀ i, #(s i) ≤ c) :
    #(⋃ i, s i) ≤ c :=
  (mk_iUnion_le s).trans ((mul_le_mul' hi (ciSup_le' hs)).trans_eq (mul_eq_self hc))

theorem ix_times_nat : #(Ix × ℕ) ≤ #Ix := by
  rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_nat, ix_card]
  exact (mul_eq_left (aleph0_le_aleph _) (aleph0_le_aleph _) aleph0_ne_zero).le

theorem point_rows (hr : IsRegularizing U) :
    ∃ r : Ground → Set Point, (∀ x, (r x).Finite) ∧ ∀ i, {x | i ∈ r x} ∈ U := by
  have small : #Point ≤ #Ground := by
    rw [ground_card, Point, mk_sigma]
    refine (sum_le_mk_mul_iSup _).trans ((mul_le_mul' ?_ (ciSup_le' ?_)).trans_eq
      (mul_eq_self (aleph0_le_aleph _)))
    · rw [mk_nat]
      exact aleph0_le_aleph _
    · intro n
      rw [level_card, ← Nat.cast_succ]
      exact (finite_level_small _).le
  obtain ⟨e⟩ := (Cardinal.le_def ..).mp small
  obtain ⟨r, hr, hmem⟩ := hr
  exact ⟨fun x => e ⁻¹' r x, fun x => (hr x).preimage e.injective.injOn, fun i => hmem (e i)⟩

theorem regular_grows (hr : IsRegularizing U) (n : ℕ) :
    ∃ g : Ground → Level n, ∀ t, {x | t < g x} ∈ U := by
  obtain ⟨r, hr, hmem⟩ := point_rows hr
  have hbd (x : Ground) : BddAbove (Sigma.mk n ⁻¹' r x) :=
    ((hr x).preimage sigma_mk_injective.injOn).bddAbove
  choose g hg using hbd
  refine ⟨g, fun t => ?_⟩
  obtain ⟨v, hv⟩ := exists_gt t
  apply Ultrafilter.mem_coe.mp
  exact Filter.mem_of_superset (Ultrafilter.mem_coe.mpr (hmem ⟨n, v⟩))
    (fun x hx => hv.trans_le (hg x (show v ∈ Sigma.mk n ⁻¹' r x from hx)))

/-- The projection has an exact refining family, even though errors
of size less than aleph-omega were allowed in the original base. -/
theorem refines_of_regular (hu : IsUniform U) (hb : SmallBase U) (hr : IsRegularizing U)
    (n : ℕ) : ∃ Y : Ix → Set (Level n), Refines Y := by
  obtain ⟨g, hg⟩ := regular_grows hr n
  obtain ⟨B, hB, hb⟩ := hb
  obtain ⟨e, he⟩ := index_list ix_times_nat
  let fiber (a : Ix) (t : Level n) := {x ∈ B a | g x = t}
  let Y (z : Ix × ℕ) : Set (Level n) :=
    {t | ℵ_ (z.2 : Ordinal) ≤ #(fiber z.1 t)}
  have refineSide (A : Set (Level n)) (hA : g ⁻¹' A ∈ U) : ∃ a, Y (e a) ⊆ A := by
    obtain ⟨i, hi⟩ := hb _ hA
    obtain ⟨m, hm⟩ := small_exception hi
    obtain ⟨a, ha⟩ := he (i, m)
    refine ⟨a, ?_⟩
    rw [ha]
    intro t ht
    by_contra hn
    have hsub : fiber i t ⊆ B i \ (g ⁻¹' A) := by
      rintro x ⟨hx, heq⟩
      exact ⟨hx, fun h => hn (heq ▸ (show g x ∈ A from h))⟩
    exact hm.not_ge (le_trans ht (mk_le_mk_of_subset hsub))
  refine ⟨fun a => Y (e a), ?_, fun A => ?_⟩
  · intro a t
    let z := e a
    let T : Set Ground := B z.1 ∩ {x | t < g x}
    let c := (ℵ_ (↑(max (n+1) z.2) : Ordinal.{0}))
    let R (u : Level n) : Set Ground := {x ∈ T | g x = u}
    have hc : c < ℵ_ ω := finite_level_small _
    have hT : #T = ℵ_ ω := hu _ (Ultrafilter.mem_coe.mp
      (Filter.inter_mem (Ultrafilter.mem_coe.mpr (hB z.1)) (Ultrafilter.mem_coe.mpr (hg t))))
    by_contra! h
    have hsmall (u : Level n) : #(R u) ≤ c := by
      by_cases htu : t < u
      · have hthin : #(fiber z.1 u) < ℵ_ (z.2 : Ordinal) :=
          lt_of_not_ge fun hbig => h u hbig |>.not_gt htu
        exact (mk_le_mk_of_subset (show R u ⊆ fiber z.1 u from
          fun _ hx => ⟨hx.1.1, hx.2⟩)).trans (hthin.le.trans
            (aleph_le_aleph.mpr (Nat.cast_le.mpr (le_max_right _ _))))
      · have heq : R u = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          rintro x ⟨⟨_, htx⟩, hu'⟩
          exact htu (hu' ▸ (show t < g x from htx))
        simp [heq]
    have hn : #(Level n) ≤ c := by
      rw [level_card, ← Nat.cast_succ]
      exact aleph_le_aleph.mpr (Nat.cast_le.mpr (le_max_left _ _))
    have hsub : T ⊆ ⋃ u, R u := fun x hx => mem_iUnion.mpr ⟨g x, hx, rfl⟩
    exact hc.not_ge (hT ▸ (mk_le_mk_of_subset hsub).trans
      (union_bound (aleph0_le_aleph _) hn R hsmall))
  · rcases U.mem_or_compl_mem (g ⁻¹' A) with hp|hp
    · exact Or.inl (refineSide A hp)
    · exact Or.inr (refineSide Aᶜ hp)

theorem covers_of_power (hu : IsUniform U) (hb : SmallBase U) (hr : IsRegularizing U)
    (hp : #(ℕ → Ix) ≤ #Ix) : ∃ H : Ix → Envelope, Covers H := by
  have aux (n : ℕ) : ∃ H : Ix → Level n → Level n, ∀ f : Level n → Level n,
      ∃ a, ∀ t, f t ≤ H a t := by
    obtain ⟨Y, hY⟩ := refines_of_regular hu hb hr n
    exact functions_of_refines hY hp
  choose H hH using aux
  obtain ⟨e, he⟩ := index_list hp
  refine ⟨fun a n => H n (e a n), fun F => ?_⟩
  choose p hp' using fun n => hH n (F n)
  obtain ⟨a, ha⟩ := he p
  exact ⟨a, fun N => ⟨N, le_rfl, by dsimp only; rw [ha]; exact hp' N⟩⟩
end Erdos1168
