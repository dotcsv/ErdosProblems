module

public import Heavy1168

/-!
# Simultaneous bounds and the regularizing-family argument
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace Erdos1168

/-- From failure of eventual domination extract, for an arbitrary list
of κ functions, a common bound along one infinite set of levels. -/
theorem common_levels (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) (hd : ¬ SmallDom)
    (h : Ix → Seq) :
    ∃ (v : ℕ → ℕ) (z : Seq), StrictMono v ∧
      ∀ a, ∃ N : ℕ, ∀ i ≥ N, h a (v i) < z (v i) := by
  obtain ⟨f, hf, hdom⟩ := increasing_family (fun a _ b => h a ≤ b)
    (fun a _ b => ⟨b ⊔ h a, le_sup_left, le_sup_right⟩)
  have hn : ¬ ∀ g, ∃ a, EventLT g (f a) := fun H => hd ⟨f, H⟩
  obtain ⟨z, hz⟩ := not_forall.mp hn
  let J (a : Ix) : Set ℕ := {n | f a n ≤ z n}
  let S (I : Set ℕ) : Set Ix := {a | J a = I}
  have hall : IsCofinal (⋃ I, S I) := fun a =>
    ⟨a, mem_iUnion.mpr ⟨J a, rfl⟩, le_rfl⟩
  have hsmall : #(Set ℕ) < Order.cof Ix := by
    rw [mk_set_nat, ix_cof]
    exact hc.trans (aleph_lt_aleph.mpr (lt_add_one _))
  obtain ⟨I, hi⟩ := isCofinal_of_isCofinal_iUnion hall hsmall
  have hI : IsCofinal I := by
    obtain ⟨a, ha⟩ := hi.nonempty
    rw [← show J a = I from ha]
    intro n
    by_contra! hn'
    exact hz ⟨a, n, fun m hm => lt_of_not_ge fun h => (hn' m h).not_ge hm⟩
  let := hI.nonempty.to_subtype
  let := hI.noMaxOrder
  obtain ⟨r, hr⟩ := Nat.exists_strictMono I
  let v (i : ℕ) := (r i).val
  have hv : StrictMono v := fun _ _ h => hr h
  refine ⟨v, z, hv, fun a => ?_⟩
  obtain ⟨a', ha'⟩ := exists_gt a
  obtain ⟨b, hb, hb'⟩ := hi a'
  obtain ⟨N, hN⟩ := hf a b (ha'.trans_le hb')
  refine ⟨N, fun i hi' => ?_⟩
  have hmem : v i ∈ J b := by
    rw [show J b = I from hb]
    exact (r i).property
  exact ((hdom a _).trans_lt (hN _ (hi'.trans (hv.id_le i)))).trans_le hmem

namespace Split

/-- At level n forbid all hits of points sampled at lower levels.
We only need this bound once the sample size is below the level. -/
theorem bounds (r : Ground → Set Point) (hr : ∀ x, (r x).Finite)
    (m : ℕ) (E : Point → Set Ground) (he : ∀ p, #(E p) = ℵ_ (m : Ordinal)) :
    ∃ h : Seq, ∀ n ≥ m, ∀ i < n, ∀ t : Level i, ∀ x ∈ E ⟨i,t⟩,
      ∀ u : Level n, ⟨n,u⟩ ∈ r x → u < h n := by
  suffices ∀ n : ℕ, ∃ b : Level n, n ≥ m → ∀ i < n, ∀ t : Level i, ∀ x ∈ E ⟨i,t⟩,
      ∀ u : Level n, ⟨n,u⟩ ∈ r x → u < b by
    choose h hh using this
    exact ⟨h, hh⟩
  intro n
  by_cases hnm : m ≤ n
  case neg => exact ⟨Classical.arbitrary _, fun h => False.elim (hnm h)⟩
  let A (x : Ground) := Sigma.mk n ⁻¹' r x
  let T (i : Fin n) (t : Level i.val) :=
    ⋃ x : E ⟨i.val, t⟩, A x.val
  let W (i : Fin n) := ⋃ t, T i t
  have hlo : ℵ₀ ≤ ℵ_ (n : Ordinal.{0}) := aleph0_le_aleph _
  have hA (x : Ground) : #(A x) ≤ ℵ_ (n : Ordinal) :=
    ((hr x).preimage sigma_mk_injective.injOn).mk_lt_aleph0.le.trans hlo
  have hT (i : Fin n) (t : Level i.val) : #(T i t) ≤ ℵ_ (n : Ordinal) := by
    refine union_bound hlo ?_ (fun x : E ⟨i.val, t⟩ => A x.val) (fun x => hA x.val)
    rw [he]
    exact aleph_le_aleph.mpr (Nat.cast_le.mpr hnm)
  have hW (i : Fin n) : #(W i) ≤ ℵ_ (n : Ordinal) := by
    refine union_bound hlo ?_ _ (hT i)
    rw [level_card, ← Nat.cast_succ]
    exact aleph_le_aleph.mpr (Nat.cast_le.mpr i.isLt)
  have hsize := union_bound hlo (mk_le_aleph0.trans hlo) W hW
  obtain ⟨b, hb⟩ := exists_level_bound (hsize.trans_lt (aleph_lt_aleph.mpr (lt_add_one _)))
  refine ⟨b, fun _ i hi t x hx u hu => hb u ?_⟩
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, mem_iUnion.mpr
    ⟨t, mem_iUnion.mpr ⟨⟨x, hx⟩, hu⟩⟩⟩

/-- A set and its complement both meet each member of the base in
arbitrarily large samples. -/
theorem partition (r : Ground → Set Point) (p : ℕ → Point)
    (B : Ix → Set Ground) (E : Ix → ℕ → Point → Set Ground)
    (hs : ∀ a m i, E a m i ⊆ B a ∩ {x | i ∈ r x})
    (he : ∀ a m i, #(E a m i) = ℵ_ (m : Ordinal))
    (h : ∀ a m, ∃ N : ℕ, ∀ i ≥ N, ∀ j > i, ∀ x ∈ E a m (p i), p j ∉ r x) :
    ∃ A : Set Ground, ∀ a (m : ℕ), ℵ_ (m : Ordinal) ≤ #(B a \ A : Set Ground) ∧
      ℵ_ (m : Ordinal) ≤ #(B a \ Aᶜ : Set Ground) := by
  let last (i : ℕ) (x : Ground) := p i ∈ r x ∧ ∀ j > i, p j ∉ r x
  have unique (i j : ℕ) (x : Ground) (hi : last i x) (hj : last j x) : i = j := by
    exact le_antisymm (le_of_not_gt fun hlt => hj.2 i hlt hi.1)
      (le_of_not_gt fun hlt => hi.2 j hlt hj.1)
  let A := {x | ∃ i : ℕ, last (2*i) x}
  refine ⟨A, fun a m => ?_⟩
  obtain ⟨N, hN⟩ := h a m
  have hl (i : ℕ) (hi : N ≤ i) (x : Ground) (hx : x ∈ E a m (p i)) :
      x ∈ B a ∧ last i x :=
    ⟨(hs _ _ _ hx).1, (hs _ _ _ hx).2, fun j hj => hN i hi j hj x hx⟩
  constructor
  · rw [← he a m (p (2*N+1))]
    apply mk_le_mk_of_subset
    intro x hx
    have hl' := hl (2*N+1) (by omega) x hx
    refine ⟨hl'.1, ?_⟩
    rintro ⟨j, hj⟩
    have := unique _ _ _ hl'.2 hj
    omega
  · rw [← he a m (p (2*N))]
    apply mk_le_mk_of_subset
    intro x hx
    have hl' := hl (2*N) (by omega) x hx
    exact ⟨hl'.1, fun hn => hn ⟨N, hl'.2⟩⟩

end Split


/-- Wu's regularizing-family argument, with the common set of levels
chosen after the family of bounds. -/
theorem dom_of_regular {U : Ultrafilter Ground} (hu : IsUniform U) (hb : SmallBase U)
    (hr : IsRegularizing U) (hc : 𝔠 < (ℵ_ ω : Cardinal.{0})) : SmallDom := by
  by_contra hd
  obtain ⟨B, hB, hbase⟩ := hb
  obtain ⟨r, hr, hmem⟩ := point_rows hr
  have aux (a : Ix) (m : ℕ) (p : Point) :
      ∃ E ⊆ B a ∩ {x | p ∈ r x}, #E = ℵ_ (m : Ordinal) := by
    apply le_mk_iff_exists_subset.mp
    have mem := Ultrafilter.mem_coe.mp
      (Filter.inter_mem (Ultrafilter.mem_coe.mpr (hB a)) (Ultrafilter.mem_coe.mpr (hmem p)))
    rw [hu _ mem]
    exact (finite_level_small m).le
  choose E hs he using aux
  choose h hh using fun a m => Split.bounds r hr m (E a m) (he a m)
  obtain ⟨e, he'⟩ := index_list ix_times_nat
  obtain ⟨v, z, hv, hz⟩ := common_levels hc hd (fun b => h (e b).1 (e b).2)
  let p (i : ℕ) : Point := ⟨v i, z (v i)⟩
  have later (a : Ix) (m : ℕ) : ∃ N : ℕ, ∀ i ≥ N, ∀ j > i,
      ∀ x ∈ E a m (p i), p j ∉ r x := by
    obtain ⟨b, hb'⟩ := he' (a, m)
    obtain ⟨N, hN⟩ := hz b
    rw [hb'] at hN
    refine ⟨max N m, fun i hi j hj x hx hp => ?_⟩
    have h1 := hi.trans hj.le
    have h2 : m ≤ v j := (le_of_max_le_right h1).trans (hv.id_le j)
    exact (hN j (le_of_max_le_left h1)).not_ge
      (hh a m (v j) h2 (v i) (hv hj) (z (v i)) x hx (z (v j)) hp).le
  obtain ⟨A, hA⟩ := Split.partition r p B E hs he later
  rcases U.mem_or_compl_mem A with h|h
  · obtain ⟨a, ha⟩ := hbase _ h
    obtain ⟨m, hm⟩ := small_exception ha
    exact hm.not_ge (hA a m).1
  · obtain ⟨a, ha⟩ := hbase _ h
    obtain ⟨m, hm⟩ := small_exception ha
    exact hm.not_ge (hA a m).2

end Erdos1168
