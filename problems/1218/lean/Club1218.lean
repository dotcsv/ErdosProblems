module

public import Triples1218

/-!
# Normal cofinal maps and the diagonal condition

Formalization by OpenAI Codex. The same cofinal enumeration supplies
the cardinals for the scale and the maps to the relevant suprema.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

variable {K V X : Type u} [LinearOrder K] [WellFoundedLT K] [IsRegularCardinalOrder K]
  [NoMaxOrder K] [LinearOrder V] [WellFoundedLT V] [LinearOrder X] [WellFoundedLT X]
  {mu lam : Cardinal.{u}}

/-- Build a continuous cofinal map by taking the least upper bound of
all earlier requests, each strictly above a prescribed cofinal value
and the previous value of the map. -/
theorem normal_cofinal (hk : ℵ₀ ≤ #K) (hco : Order.cof X = #K) :
    ∃ g : K → X, Order.IsNormal g ∧ IsCofinal (range g) := by
  have : NoMaxOrder X := by
    rw [← noTopOrder_iff_noMaxOrder, ← Order.cof_ne_one_iff, hco]
    exact (one_lt_aleph0.trans_le hk).ne'
  obtain ⟨A, hc, ha⟩ := Order.exists_cof_eq X
  obtain ⟨e⟩ := Cardinal.eq.mp (ha.trans hco).symm
  choose next hn using fun x : X => exists_gt x
  let raise (i : K) (x : X) := next (max x (e i).val)
  have step (i : K) (f : (j : K) → j < i → X) :
      ∃ y, IsLUB (range fun j : Iio i => raise j.val (f j.val j.property)) y := by
    let U := range fun j : Iio i => raise j.val (f j.val j.property)
    have hs : #U < Order.cof X :=
      mk_range_le.trans_lt ((mk_Iio_lt i ord_cardinalMk).trans_eq hco.symm)
    have hb : BddAbove U := .of_not_isCofinal fun h => hs.not_ge (Order.cof_le h)
    obtain ⟨y, hy⟩ := WellFoundedLT.exists_minimal inferInstance _ hb
    exact ⟨y, minimal_iff_isLeast.mp hy⟩
  let F (i : K) (f : (j : K) → j < i → X) := (step i f).choose
  let g : K → X := wellFounded_lt.fix (C := fun _ => X) F
  have he (i : K) : IsLUB (range fun j : Iio i => raise j.val (g j.val)) (g i) := by
    have h : g i = F i (fun j _ => g j) := wellFounded_lt.fix_eq F i
    rw [h]
    exact (step i (fun j _ => g j)).choose_spec
  have le (j i : K) (h : j < i) : raise j (g j) ≤ g i := (he i).1 ⟨⟨j, h⟩, rfl⟩
  refine ⟨g, Order.isNormal_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    exact ((le_max_left ..).trans_lt (hn _)).trans_le (le i j hij)
  · intro i hi y hy
    apply (he i).2
    rintro _ ⟨j, rfl⟩
    obtain ⟨k, hjk, hki⟩ := hi.lt_iff_nonempty_Ioo.mp j.property
    exact (le j.val k hjk).trans (hy k hki)
  · intro y
    obtain ⟨z, hz, hyz⟩ := hc y
    obtain ⟨j, hj⟩ := e.surjective ⟨z, hz⟩
    obtain ⟨i, hji⟩ := exists_gt j
    have hz' : z = (e j).val := (congrArg Subtype.val hj).symm
    refine ⟨g i, mem_range_self i, hyz.trans ?_⟩
    rw [hz']
    exact (le_max_right ..).trans ((hn _).le.trans (le j i hji))

theorem continuous_below {top : V} (hk : ℵ₀ ≤ #K) (hco : Order.cof (Iio top) = #K) :
    ∃ g : K → V, Order.IsNormal g ∧ Approaches g top := by
  obtain ⟨u, hu, hc⟩ := normal_cofinal hk hco
  let g (i : K) := (u i).val
  have hg : StrictMono g := fun _ _ h => hu.strictMono h
  refine ⟨g, Order.isNormal_iff.mpr ⟨hg, ?_⟩, fun i => (u i).property, ?_⟩
  · intro i hi y hy
    rcases lt_or_ge y top with h|h
    · exact (hu.le_iff_forall_le hi (b := ⟨y, h⟩)).mpr hy
    · exact (show g i < top from (u i).property).le.trans h
  · intro y hy
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hc ⟨y, hy⟩
    obtain ⟨i, hji⟩ := exists_gt j
    exact ⟨i, fun k hk' => lt_of_le_of_lt (show y ≤ g j from hj) (hg (hji.trans_le hk'))⟩

theorem scale_exists (hk : ℵ₀ ≤ #K) (hl : lam.IsSingular)
    (hcf : lam.ord.cof = #K) : Nonempty (Scale K lam) := by
  let X := lam.ord.ToType
  obtain ⟨u, hu, hc⟩ := normal_cofinal hk ((cof_toType lam.ord).trans hcf)
  let m (i : K) := max #K #(Iio (u i))
  refine ⟨⟨m, ?_, fun i => hk.trans (le_max_left ..), fun i => le_max_left .., ?_, ?_⟩⟩
  · intro i j hij
    exact max_le_max le_rfl (mk_le_mk_of_subset (fun _ hx => lt_of_lt_of_le hx (hu.monotone hij)))
  · intro i
    refine max_lt (hcf.symm.trans_lt hl.cof_ord_lt) ?_
    simpa only [mk_toType, card_ord] using mk_Iio_lt (u i) (by simp)
  · intro a ha
    have hs : a.ord < typeLT X := by
      rw [type_toType, ord_lt_ord]
      exact ha
    obtain ⟨x, hx⟩ := typein_surj LT.lt hs
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hc x
    have he : #(Iio x) = a := by
      have heq := congrArg Ordinal.card hx
      rw [card_typein, card_ord] at heq
      exact heq
    exact ⟨i, he.symm.trans_le ((mk_le_mk_of_subset (fun _ h => lt_of_lt_of_le h hi)).trans
      (le_max_right ..))⟩

omit [IsRegularCardinalOrder K] [WellFoundedLT K] [NoMaxOrder K] in
theorem Scale.cap_lt (S : Scale K lam) (a : K) : S.cap a < lam :=
  (ciSup_le' (fun i : Iio a => S.mono (le_of_lt i.property))).trans_lt (S.small a)

/-- A uniform local bound on the traces implies the diagonal bound. -/
theorem works_of_few {base top : V} (hk : ℵ₀ < #K) (hco : Order.cof (Iio top) = #K)
    (hbt : base < top) (S : Scale K lam) (L : Ladder V lam)
    (few : ∀ d > base, ∀ tau < lam, L.Few mu tau d top) : Works L S mu top := by
  have : Nonempty K := mk_ne_zero_iff.mp
    (zero_lt_one.trans (one_lt_aleph0.trans hk)).ne'
  obtain ⟨u, hn, hu⟩ := continuous_below hk.le hco
  obtain ⟨j, hj⟩ := hu.2 base hbt
  choose f hf using fun i : K => exists_gt i
  have hk' : Order.cof K ≠ ℵ₀ := (hk.trans_eq Order.cof_eq_cardinalMk.symm).ne'
  have hd := IsClub.diag (f := fun i => Ioi (f i)) hk' (fun i => isClub_Ioi (f i))
  refine ⟨u, hn, hu, ((hd.inter_Ioi j).isStationary hk').mono ?_⟩
  intro a ha
  have hl : Order.IsSuccLimit a := by
    refine ⟨not_isMin_iff.mpr ⟨j, ha.2⟩, fun i hi => ?_⟩
    exact (show f i < a from ha.1 i hi.lt).not_ge (hi.ge_of_gt (hf i))
  exact ⟨hl, few (u a) (hj a (le_of_lt ha.2)) _ (S.cap_lt a)⟩

theorem exists_base (lam : Cardinal.{u}) :
    ∃ b : Points lam, typein LT.lt b = lam.ord := by
  have h : lam.ord < typeLT (Points lam) := by
    rw [type_toType, ord_lt_ord]
    exact Order.lt_succ _
  exact typein_surj LT.lt h

theorem traces_of_few (hm : mu.IsSingular) (hl : lam.IsSingular)
    (hcf : lam.ord.cof = Order.succ mu) {base : Points lam}
    (hb : typein LT.lt base = lam.ord) (L : Ladder (Points lam) lam)
    (few : ∀ d > base, ∀ top, ∀ tau < lam, L.Few mu tau d top) :
    TraceCondition mu lam := by
  have := points_regular hm.aleph0_le
  have := points_no_max hm.aleph0_le
  have hk : ℵ₀ < #(Points mu) :=
    (hm.aleph0_le.trans_lt (Order.lt_succ mu)).trans_eq (points_card mu).symm
  obtain ⟨S⟩ := scale_exists hk.le hl (hcf.trans (points_card mu).symm)
  have ht := (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
  have hp : Nonempty mu.ord.cof.out :=
    mk_ne_zero_iff.mp ((mk_out _).trans_ne (zero_lt_one.trans (one_lt_aleph0.trans_le ht)).ne')
  refine ⟨base, hb, S, fun _ => L, fun top hbt hco => ⟨Classical.choice hp, ?_⟩⟩
  exact works_of_few hk hco hbt S L (fun d hd => few d hd top)

end Erdos1218
