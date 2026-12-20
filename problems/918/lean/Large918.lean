module

public import LargeFamily918
public import Tags918

/-!
# The graph when no small family dominates the product

Different rows can be adjacent at a bit where the labels differ if
their sequences agree at all earlier coordinates.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918
namespace Large

abbrev Vertex := Ix.{u} × Ht.{u}

def graph (f : Ix.{u} → Seq.{u}) : SimpleGraph Vertex.{u} where
  Adj v w := v.1 ≠ w.1 ∧ ∃ l : ℕ, tag v.2 l ≠ tag w.2 l ∧
    ∀ n < l, f v.1 n = f w.1 n
  symm := ⟨by
    rintro v w ⟨hne, l, hbit, h⟩
    exact ⟨hne.symm, l, hbit.symm, fun n hn => (h n hn).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem vertex_card : #Vertex.{u} = ℵ_ (ω + 1) := by
  rw [Vertex, mk_prod, Cardinal.lift_id, Cardinal.lift_id, ix_card, ht_card]
  exact mul_eq_left (aleph0_le_aleph _) (aleph_le_aleph.mpr (by simp)) (aleph_pos _).ne'

private theorem tag_coloring (f : Ix.{u} → Seq.{u}) :
    Nonempty ((graph f).Coloring (ω₁ : Ordinal.{u}).ToType) := by
  have he : Nonempty (Ht.{u} ≃ (ω₁ : Ordinal.{u}).ToType) := by
    apply Cardinal.eq.mp
    rw [ht_card]
    simp
  obtain ⟨e⟩ := he
  refine ⟨.mk (fun v => e v.2) ?_⟩
  rintro v w ⟨-, l, hbit, -⟩ h
  exact hbit (congrArg (fun p => tag p l) (e.injective h))

/-- A color, a bit position and a finite prefix use at most ℵω records. -/
private theorem records_small : #(ℕ × ℕ × List Point.{u}) ≤ ℵ_ ω := by
  simp only [mk_prod, mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
  have hm := aleph0_le_aleph.{u} ω
  have hl : #(List Point.{u}) ≤ ℵ_ ω :=
    (mk_list_le_max _).trans (max_le hm point_card_le)
  exact (mul_le_mul' hm ((mul_le_mul' hm hl).trans_eq (mul_eq_self hm))).trans_eq
    (mul_eq_self hm)

private def initial (x : Seq.{u}) (l : ℕ) : List Point.{u} :=
  List.ofFn fun i : Fin l => ⟨i.val, x i.val⟩

private theorem initial_eq {x y : Seq.{u}} {l : ℕ} (h : initial x l = initial y l) :
    ∀ n < l, x n = y n := by
  intro n hn
  have hn' := congrFun (List.ofFn_inj.mp h) ⟨n, hn⟩
  exact eq_of_heq (Sigma.mk.inj_iff.mp hn').2

/-- Two rows with equal records yield a monochromatic edge by choosing
the zero bit from one row and the one bit from the other. -/
private theorem no_countable_coloring (f : Ix.{u} → Seq.{u}) :
    ¬ Nonempty ((graph f).Coloring ℕ) := by
  rintro ⟨c⟩
  choose p q l hpair using fun a : Ix.{u} => tag_pair (fun t => c (a, t))
  let record (a : Ix.{u}) := (c (a, p a), l a, initial (f a) (l a))
  have hbad : ¬ Injective record := by
    intro h
    have hm := (mk_le_of_injective h).trans records_small
    rw [ix_card, aleph_le_aleph] at hm
    exact (lt_add_one _).not_ge hm
  obtain ⟨a, b, hrec, hne⟩ := not_injective_iff.mp hbad
  obtain ⟨hc, hr⟩ := Prod.mk.inj hrec
  obtain ⟨hl, hinit⟩ := Prod.mk.inj hr
  rw [← hl] at hinit
  apply c.valid (v := (a, p a)) (w := (b, q b)) _ (hc.trans (hpair b).1)
  refine ⟨hne, l a, ?_, initial_eq hinit⟩
  change tag (p a) (l a) ≠ tag (q b) (l a)
  rw [(hpair a).2.1, hl, (hpair b).2.2]
  exact Bool.false_ne_true

private def bits (p : Ht.{u}) (l : ℕ) : List Bool :=
  List.ofFn fun i : Fin l => tag p i.val

/-- Rows in a small induced subgraph are bounded. Record the separating
length and exactly that many bits of the label as a countable color. -/
private theorem local_coloring {f : Ix.{u} → Seq.{u}}
    (sep : ∀ b, ∃ r, Separates f b r)
    (W : Set Vertex.{u}) (hW : #W ≤ ℵ_ ω) :
    ((graph f).induce W).chromaticCardinal ≤ ℵ₀ := by
  have hsmall : #(Prod.fst '' W) < Order.cof Ix.{u} := by
    rw [ix_cof]
    exact (mk_image_le.trans hW).trans_lt (aleph_lt_aleph.mpr (lt_add_one _))
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp (fun h => hsmall.not_ge (Order.cof_le h))
  have hbound (v : W) : v.val.1 < b := hb _ ⟨v.val, v.property, rfl⟩
  obtain ⟨r, hr⟩ := sep b
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (ℕ × List Bool)
  apply le_aleph0_iff.mpr
  refine ⟨.mk (fun v => e (r v.val.1, bits v.val.2 (r v.val.1))) ?_⟩
  intro v w hadj h
  obtain ⟨hne, l, hbit, hinit⟩ := SimpleGraph.induce_adj.mp hadj
  obtain ⟨hlen, hbits⟩ := Prod.mk.inj (he h)
  rw [← hlen] at hbits
  rcases lt_or_ge l (r v.val.1) with hl | hl
  · exact hbit (congrFun (List.ofFn_inj.mp hbits) ⟨l, hl⟩)
  rcases hne.lt_or_gt with hvw | hwv
  · obtain ⟨n, hn, hdiff⟩ := hr _ _ hvw (hbound w) hlen
    exact hdiff (hinit n (hn.trans_le hl))
  · obtain ⟨n, hn, hdiff⟩ := hr _ _ hwv (hbound v) hlen.symm
    exact hdiff (hinit n (hn.trans_le (hlen.symm.le.trans hl))).symm

end Large

/-- The large cofinality branch of Erdős 918(ii). -/
theorem large_case (hd : ¬ SmallDom.{u}) : Goal.{u} := by
  obtain ⟨f, hsep⟩ := Large.separating_family hd
  exact ⟨Large.Vertex, Large.graph f, Large.vertex_card,
    eq_aleph1_iff.mpr ⟨Large.tag_coloring f, Large.no_countable_coloring f⟩,
    Large.local_coloring hsep⟩

end Erdos918
