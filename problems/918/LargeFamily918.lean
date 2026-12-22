module

public import Scale918

/-!
# Separation of initial segments by finite prefixes

In the absence of a small dominating family, at each stage we can
avoid domination by all the bounds from the chosen cofinal sets.
Different cofinal sets may use different infinite sets of coordinates.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918.Large

/-- The cofinality of every proper initial segment is strictly below ℵω,
including when the initial segment itself has size ℵω. -/
private theorem cofinal_set (b : Ix.{u}) :
    ∃ C : Set Ix.{u}, #C < ℵ_ ω ∧ C ⊆ Iio b ∧ ∀ x < b, ∃ d ∈ C, x ≤ d := by
  have hcof : Order.cof (Iio b) < ℵ_ ω := by
    refine lt_of_le_of_ne ((Order.cof_le_cardinalMk _).trans (ix_init b)) ?_
    intro h
    have hreg := Order.cof_ord_cof (Iio b)
    rw [h] at hreg
    exact isSingular_aleph_omega0.cof_ord_ne hreg
  obtain ⟨D, hd, hD⟩ := Order.exists_cof_eq (Iio b)
  refine ⟨Subtype.val '' D, mk_image_le.trans_lt (hD.trans_lt hcof), ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.property
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hd ⟨x, hx⟩
    exact ⟨y.val, ⟨y, hy, rfl⟩, hxy⟩

private theorem eventually_small {c : Cardinal.{u}} (hc : c < ℵ_ ω) :
    ∃ N : ℕ, ∀ n ≥ N, c < ℵ_ ((n : Ordinal) + 1) := by
  rw [← iSup_natCast, isNormal_aleph.leftOrdContinuous.map_ciSup Ordinal.bddAbove_of_small] at hc
  obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup' hc
  refine ⟨N, fun n hn => hN.trans (aleph_lt_aleph.mpr ?_)⟩
  exact (Nat.cast_le.mpr hn).trans_lt (lt_add_one _)

/-- At stage a the earlier members indexed by C have a simultaneous strict
bound at every sufficiently large coordinate. -/
private theorem earlier_bound {C : Set Ix.{u}} (hC : #C < ℵ_ ω)
    (a : Ix.{u}) (g : Iio a → Seq.{u}) :
    ∃ (h : Seq.{u}) (N : ℕ), ∀ n ≥ N, ∀ x : Iio a, x.val ∈ C → g x n < h n := by
  obtain ⟨N, hN⟩ := eventually_small hC
  let S : Set (Iio a) := Subtype.val ⁻¹' C
  have hs : #S ≤ #C := mk_preimage_of_injective _ _ Subtype.val_injective
  have aux (n : ℕ) : ∃ y : Level.{u} n, N ≤ n → ∀ x : Iio a, x.val ∈ C → g x n < y := by
    by_cases hn : N ≤ n
    · have hc : #((fun x => g x n) '' S) < ℵ_ ((n : Ordinal) + 1) :=
        (mk_image_le.trans hs).trans_lt (hN n hn)
      obtain ⟨y, hy⟩ := exists_level_bound hc
      exact ⟨y, fun _ x hx => hy _ ⟨x, hx, rfl⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => (hn h).elim⟩
  choose h hh using aux
  exact ⟨h, N, hh⟩

/-- For each set C b, arbitrarily late coordinates strictly dominate all
earlier rows indexed by C b. Meeting the bound at equality suffices. -/
private theorem family (hd : ¬ SmallDom.{u}) (C : Ix.{u} → Set Ix.{u})
    (small : ∀ b, #(C b) < ℵ_ ω) :
    ∃ f : Ix.{u} → Seq.{u}, (∀ a b, a < b → EventLT (f a) (f b)) ∧
      ∀ a b (N : ℕ), ∃ n ≥ N, ∀ x < a, x ∈ C b → f x n < f a n := by
  let P (a : Ix.{u}) (g : Iio a → Seq.{u}) (z : Seq.{u}) : Prop :=
    ∀ b (N : ℕ), ∃ n ≥ N, ∀ x : Iio a, x.val ∈ C b → g x n < z n
  have step (a : Ix.{u}) (g : Iio a → Seq.{u}) (w : Seq.{u}) :
      ∃ z, w ≤ z ∧ P a g z := by
    choose h M hm using fun b => earlier_bound (small b) a g
    have hbad : ¬ ∀ z, ∃ b, EventLT z (h b) := fun hdom => hd ⟨h, hdom⟩
    unfold EventLT at hbad
    push Not at hbad
    obtain ⟨z, hz⟩ := hbad
    refine ⟨w ⊔ z, le_sup_left, fun b N => ?_⟩
    obtain ⟨n, hn, hzn⟩ := hz b (max N (M b))
    refine ⟨n, (le_max_left ..).trans hn, fun x hx => ?_⟩
    exact (hm b n ((le_max_right ..).trans hn) x hx).trans_le
      (hzn.trans ((show z ≤ w ⊔ z from le_sup_right) n))
  obtain ⟨f, hf, hP⟩ := increasing_family P step
  refine ⟨f, hf, fun a b N => ?_⟩
  obtain ⟨n, hn, hx⟩ := hP a b N
  exact ⟨n, hn, fun x hxa hxc => hx ⟨x, hxa⟩ hxc⟩

/-- Equal lengths on different rows below b give distinct prefixes. -/
def Separates (f : Ix.{u} → Seq.{u}) (b : Ix.{u}) (r : Ix.{u} → ℕ) : Prop :=
  ∀ x y, x < y → y < b → r x = r y → ∃ n < r x, f x n ≠ f y n

/-- Rows with a common next point in C inherit the separation already
constructed there. For different next points a single coordinate suffices.
Zero is reserved for the possible last row below b. -/
private theorem separate_step {f : Ix.{u} → Seq.{u}} (b : Ix.{u}) (C : Set Ix.{u})
    (hsub : C ⊆ Iio b) (hcof : ∀ x < b, ∃ d ∈ C, x ≤ d)
    (inc : ∀ a d, a < d → EventLT (f a) (f d))
    (frequent : ∀ a (N : ℕ), ∃ n ≥ N, ∀ x < a, x ∈ C → f x n < f a n)
    (ih : ∀ d < b, ∃ r, Separates f d r) :
    ∃ r, Separates f b r := by
  choose! r hr using ih
  have aux (x : Ix.{u}) : ∃ i : ℕ, (i = 0 ∧ ∀ d ∈ C, d ≤ x) ∨
      ∃ d ∈ C, x < d ∧ (∀ e ∈ C, x < e → d ≤ e) ∧
      ∃ n : ℕ, i = (Nat.pair (r d x) n).succ ∧ f x n < f d n ∧
        ∀ y < x, y ∈ C → f y n < f x n := by
    by_cases hx : (C ∩ Ioi x).Nonempty
    · obtain ⟨d, ⟨hd, hxd⟩, hmin⟩ := wellFounded_lt.has_min _ hx
      obtain ⟨N, hN⟩ := inc x d hxd
      obtain ⟨n, hn, hn'⟩ := frequent x N
      exact ⟨_, Or.inr ⟨d, hd, hxd, fun e he hxe => le_of_not_gt (hmin e ⟨he, hxe⟩),
        n, rfl, hN n hn, hn'⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, fun d hd => le_of_not_gt fun h => hx ⟨d, hd, h⟩⟩⟩
  choose k hk using aux
  refine ⟨k, fun x y hxy hy h => ?_⟩
  rcases hk x with ⟨-, hx⟩ | ⟨d, hd, hxd, hdmin, n, hkx, hfd, -⟩
  · obtain ⟨e, he, hye⟩ := hcof y hy
    exact (hxy.not_ge (hye.trans (hx e he))).elim
  rcases hk y with ⟨hy0, -⟩ | ⟨e, he, hye, hemin, m, hky, -, hfy⟩
  · exact (Nat.succ_ne_zero _ (hkx.symm.trans (h.trans hy0))).elim
  have hpair := Nat.pair_eq_pair.mp (Nat.succ.inj (hkx.symm.trans (h.trans hky)))
  obtain ⟨hrxy, rfl⟩ := hpair
  rw [hkx]
  by_cases hde : d = e
  · subst e
    obtain ⟨j, hj, hne⟩ := hr d (hsub hd) x y hxy hye hrxy
    exact ⟨j, hj.trans_le ((Nat.left_le_pair ..).trans (Nat.le_succ _)), hne⟩
  · have hdy : d ≤ y := by
      by_contra! hyd
      exact hde (le_antisymm (hdmin e he (hxy.trans hye)) (hemin d hd hyd))
    refine ⟨n, Nat.lt_succ_of_le (Nat.right_le_pair ..), ?_⟩
    rcases hdy.eq_or_lt with rfl | hdy
    · exact hfd.ne
    · exact (hfd.trans (hfy d hdy hd)).ne

theorem separating_family (hd : ¬ SmallDom.{u}) :
    ∃ f : Ix.{u} → Seq.{u}, ∀ b, ∃ r, Separates f b r := by
  choose C small hsub hcof using cofinal_set.{u}
  obtain ⟨f, inc, frequent⟩ := family hd C small
  refine ⟨f, fun b => wellFounded_lt.induction (C := fun a => ∃ r, Separates f a r) b ?_⟩
  intro a ih
  exact separate_step a (C a) (hsub a) (hcof a) inc (fun x => frequent x a) ih

end Erdos918.Large
