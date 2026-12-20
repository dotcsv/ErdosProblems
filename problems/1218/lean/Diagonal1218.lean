module

public import Rows1218

/-!
# From the diagonal bound on traces to a positive test

Formalization by OpenAI Codex. To make every final segment of the cut
have size at least μ, we close the index under a choice of upper bounds
for μ points beyond each earlier index.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

variable {K V P : Type u} [LinearOrder K] [LinearOrder V] [WellFoundedLT V]
  {mu lam : Cardinal.{u}}

/-- The part of condition (T) for one supremum and one ladder system. -/
def Works (L : Ladder V lam) (S : Scale K lam) (mu : Cardinal.{u}) (top : V) : Prop :=
  ∃ u : K → V, Order.IsNormal u ∧ Approaches u top ∧
    IsStationary {a | Order.IsSuccLimit a ∧ L.Few mu (S.cap a) (u a) top}

/-- Condition (T) on the interval strictly above base. -/
def Diagonal (L : P → Ladder V lam) (S : Scale K lam) (mu : Cardinal.{u}) (base : V) : Prop :=
  ∀ top > base, Order.cof (Iio top) = #K → ∃ p, Works (L p) S mu top

variable [WellFoundedLT K] [IsRegularCardinalOrder K] [NoMaxOrder K] [OrderBot K]

omit [OrderBot K] [WellFoundedLT K] [IsRegularCardinalOrder K] in
theorem long_interval (hmu : mu < Order.cof K) (i : K) : ∃ j, mu ≤ #(Ioo i j) := by
  obtain ⟨A, hA, ha⟩ := subset_card (hmu.le.trans (Order.cof_le (isClub_Ioi i).isCofinal))
  obtain ⟨j, hj⟩ := not_isCofinal_iff.mp
    (show ¬IsCofinal A from fun hc => (ha.trans_lt hmu).not_ge (Order.cof_le hc))
  exact ⟨j, ha.symm.trans_le (mk_le_mk_of_subset (fun x hx => ⟨hA hx, hj x hx⟩))⟩

omit [WellFoundedLT V] [OrderBot K] in
theorem aligned_cut {r u : K → V} {top : V} (hmu : mu < Order.cof K)
    (hinf : ℵ₀ ≤ mu) (hr : Approaches r top) (hu : Approaches u top)
    (hn : Order.IsNormal u) (b : K → K) {W : Set K}
    (hs : IsStationary W) (hlim : ∀ a ∈ W, Order.IsSuccLimit a) :
    ∃ a ∈ W, Cut r a (u a) ∧ (∀ i < a, b i < a) ∧ ∀ i < a, mu ≤ #(Ioo i a) := by
  have step (i : K) : ∃ j, b i ≤ j ∧ r i < u j ∧ u i < r j ∧ mu ≤ #(Ioo i j) := by
    obtain ⟨v, hv⟩ := hu.2 _ (hr.1 i)
    obtain ⟨w, hw⟩ := hr.2 _ (hu.1 i)
    obtain ⟨z, hz⟩ := long_interval hmu i
    let j := max (max (b i) v) (max w z)
    have h₁ : b i ≤ j := (le_max_left ..).trans (le_max_left ..)
    have h₂ : v ≤ j := (le_max_right ..).trans (le_max_left ..)
    have h₃ : w ≤ j := (le_max_left ..).trans (le_max_right ..)
    have h₄ : z ≤ j := (le_max_right ..).trans (le_max_right ..)
    exact ⟨j, h₁, hv j h₂, hw j h₃,
      hz.trans (mk_le_mk_of_subset (fun _ hx => ⟨hx.1, hx.2.trans_le h₄⟩))⟩
  choose j hj using step
  have hd := IsClub.diag (f := fun i => Ioi (j i)) (hinf.trans_lt hmu).ne'
    (fun i => isClub_Ioi (j i))
  obtain ⟨a, ha, hdiag⟩ := hs hd
  have hja : ∀ i < a, j i < a := hdiag
  have hal := hlim a ha
  obtain ⟨v, hv⟩ := not_isMin_iff.mp hal.not_isMin
  refine ⟨a, ha, ⟨⟨u v, hn.strictMono hv⟩, ?_, ?_⟩,
    fun i hi => (hj i).1.trans_lt (hja i hi), ?_⟩
  · exact fun i hi => (hj i).2.1.trans (hn.strictMono (hja i hi))
  · intro y hy
    have hnle := (hn.le_iff_forall_le hal (b := y)).not.mp hy.not_ge
    push Not at hnle
    obtain ⟨i, hi, hi'⟩ := hnle
    exact ⟨j i, hja i hi, hi'.trans (hj i).2.2.1⟩
  · intro i hi
    exact (hj i).2.2.2.trans (mk_le_mk_of_subset
      (fun _ hx => ⟨hx.1, hx.2.trans (hja i hi)⟩))

omit [NoMaxOrder K] [IsRegularCardinalOrder K] in
theorem Ladder.sparse (L : Ladder V lam) (S : Scale K lam)
    (hl : lam.IsSingular) : Sparse (L.q S) lam := by
  intro i
  exact ⟨Order.succ (S.m i), hl.isSuccLimit.succ_lt (S.small i),
    (S.floor i).trans (Order.le_succ _), (S.inf i).trans (Order.le_succ _), L.column_small S i⟩

/-- At any good supremum, all separated rows lead to a repeated
vector and hence a positive test. -/
theorem Works.contradiction {L : Ladder V lam} {S : Scale K lam} {e : Pair K P mu}
    {H : Set V} {top : V} (hw : Works L S mu top) (D : Rows (L.q S) H top)
    (hinf : ℵ₀ ≤ mu) (hK : #K = Order.succ mu) (hz : e.Zero (L.q S) H) : False := by
  have hmu : mu < Order.cof K := (Order.lt_succ mu).trans_eq
    (hK.symm.trans Order.cof_eq_cardinalMk.symm)
  choose b hb using fun i => hz.row hmu (D.rows i)
  obtain ⟨u, hn, hu, hs⟩ := hw
  obtain ⟨a, ha, cut, bound, size⟩ := aligned_cut hmu hinf D.rlim hu hn b hs (fun _ h => h.1)
  have hsize : #(Iio a) ≤ mu := Order.lt_succ_iff.mp ((mk_Iio_lt a ord_cardinalMk).trans_eq hK)
  apply D.exclude hz cut size
  exact L.stabilize S hinf hmu hsize cut (hu.1 a) D.clim ha.2
    (fun i hi k hk => (hb i _ (D.cols k) hk).trans (bound i hi))

/-- Main combinatorial implication of the walk argument. -/
theorem Diagonal.hits [Nonempty P] {L : P → Ladder V lam} {S : Scale K lam}
    {base : V} (hT : Diagonal L S mu base) (e : Pair K P mu)
    (hinf : ℵ₀ ≤ mu) (hK : #K = Order.succ mu) (hl : lam.IsSingular)
    (hcf : lam.ord.cof = #K) (hV : lam < Order.cof V) (H : Set V)
    (hbase : H ⊆ Ioi base) (hH : #H = lam) :
    ¬∀ p, e.Zero ((L p).q S) H := by
  intro hz
  have hmu : mu < Order.cof K := (Order.lt_succ mu).trans_eq
    (hK.symm.trans Order.cof_eq_cardinalMk.symm)
  have hk : ℵ₀ ≤ #K := (hinf.trans hmu.le).trans_eq Order.cof_eq_cardinalMk
  obtain ⟨p⟩ := ‹Nonempty P›
  have hco := (hz p).cofinality hmu ((L p).sparse S hl) hH hcf
  obtain ⟨top, htop⟩ := exists_limit (hH.trans_lt hV) ((one_lt_aleph0.trans_le hk).trans_eq hco.symm)
  obtain ⟨x, hx⟩ := mk_ne_zero_iff.mp (hH.trans_ne hl.pos.ne')
  obtain ⟨j, hj⟩ := hT top ((show base < x from hbase hx).trans (htop.1 _ hx))
    (htop.cof.trans hco)
  obtain ⟨D⟩ := (hz j).separate hmu hk ((L j).sparse S hl) hH hcf htop
  exact hj.contradiction D hinf hK (hz j)

end Erdos1218
