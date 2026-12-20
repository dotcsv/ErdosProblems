module

public import Pairs1168

/-!
# The Erdős–Rado triple graph and a simultaneous domination criterion
-/

@[expose] public section
noncomputable section
open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
namespace Erdos1168

structure Triple (L : Type) [LinearOrder L] where
  a : L
  b : L
  c : L
  ab : a < b
  bc : b < c

namespace Triple

variable {L : Type} [LinearOrder L]

def Step (x y : Triple L) : Prop := x.b < y.a ∧ y.a < x.c ∧ x.c < y.b
def Edge (x y : Triple L) : Prop := Step x y ∨ Step y x

theorem Edge.flip {x y : Triple L} (e : Edge x y) : Edge y x := e.symm

theorem no_shortcut {x y z : Triple L} (h : Step x y) (k : Step y z) :
    ¬ Edge x z := by
  rintro (e|e)
  · exact lt_asymm e.2.1 (h.2.2.trans k.1)
  · exact lt_asymm e.1 (x.ab.trans (h.1.trans (y.ab.trans (k.1.trans z.ab))))

theorem no_triangle {x y z : Triple L} (h : Edge x y) (k : Edge x z) (l : Edge y z) :
    False := by
  rcases h with h|h
  · rcases l with l|l
    · exact no_shortcut h l k
    · rcases k with k|k
      · exact no_shortcut k l (Or.inl h)
      · exact no_shortcut k h (Or.inl l)
  · rcases k with k|k
    · exact no_shortcut h k l
    · rcases l with l|l
      · exact no_shortcut l k (Or.inl h)
      · exact no_shortcut l h (Or.inl k)

def Escapes (x : Triple L) (F : L → L) (z : L) : Prop :=
  F z < x.a ∧ F x.a < x.b ∧ F x.b < x.c

theorem escapes_mono {F H : L → L} (h : ∀ t, F t ≤ H t) {z : L} {x : Triple L}
    (hx : Escapes x H z) : Escapes x F z :=
  ⟨(h z).trans_lt hx.1, (h x.a).trans_lt hx.2.1, (h x.b).trans_lt hx.2.2⟩

theorem independent_bound [NoMaxOrder L] (J : Set (Triple L)) (z : L)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ Step x y) :
    ∃ F : L → L, ∀ x ∈ J, ¬ Escapes x F z := by
  let W (t : L) := {u | ∃ x ∈ J, x.b < t ∧ x.c = u}
  by_cases h : ∃ t, IsCofinal (W t)
  · obtain ⟨t, ht⟩ := h
    have hgt (s : L) : ∃ x ∈ J, x.b < t ∧ s < x.c := by
      obtain ⟨v, hv⟩ := exists_gt s
      obtain ⟨u, ⟨x, hx, hb, hc⟩, hu⟩ := ht v
      exact ⟨x, hx, hb, hc.symm ▸ hv.trans_le hu⟩
    choose x hx hxt using hgt
    refine ⟨fun s => max t (x s).c, ?_⟩
    intro y hy he
    exact hJ _ (hx y.a) y hy
      ⟨(hxt y.a).1.trans ((le_max_left _ _).trans_lt he.1), (hxt y.a).2,
        (le_max_right _ _).trans_lt he.2.1⟩
  · have hbd (s : L) : ∃ u, ∀ x ∈ J, x.b = s → x.c < u := by
      obtain ⟨t, ht⟩ := exists_gt s
      obtain ⟨u, hu⟩ := not_isCofinal_iff.mp (fun k => h ⟨t, k⟩)
      exact ⟨u, fun x hx he => hu _ ⟨x, hx, he.symm ▸ ht, rfl⟩⟩
    choose F hF using hbd
    exact ⟨F, fun x hx he => lt_asymm (hF x.b x hx rfl) he.2.2⟩

end Triple

/-- A single coordinate can accommodate any small family of requirements. -/
theorem triple_bound {n : ℕ} {A : Type} (s : Set A)
    (hs : #s ≤ ℵ_ (n : Ordinal)) (H : A → Level n → Level n) (z : Level n) :
    ∃ x : Triple (Level n), ∀ i ∈ s, x.Escapes (H i) z := by
  have up (v : Level n) : ∃ w, v < w ∧ ∀ i ∈ s, H i v < w := by
    have hsmall : #((fun i => H i v) '' s) < ℵ_ ((n : Ordinal) + 1) :=
      (mk_image_le.trans hs).trans_lt (aleph_lt_aleph.mpr (lt_add_one _))
    obtain ⟨u, hu⟩ := exists_level_bound hsmall
    obtain ⟨w, hw⟩ := exists_gt (max v u)
    exact ⟨w, (le_max_left _ _).trans_lt hw,
      fun i hi => (hu _ ⟨i, hi, rfl⟩).trans ((le_max_right _ _).trans_lt hw)⟩
  obtain ⟨a, _, ha⟩ := up z
  obtain ⟨b, hab, hb⟩ := up a
  obtain ⟨c, hbc, hc⟩ := up b
  exact ⟨⟨a,b,c,hab,hbc⟩, fun i hi => ⟨ha i hi, hb i hi, hc i hi⟩⟩

theorem negative_of_cover {H : Ix → Envelope} (hh : Covers H) : Negative := by
  classical
  let z : Seq := fun n => Classical.choice (level_nonempty n)
  have hrow (a : Ix) :
      ∃ r : (n : ℕ) → Triple (Level n), ∀ i < a, ∃ N : ℕ,
        ∀ n ≥ N, (r n).Escapes (H i n) (z n) := by
    obtain ⟨S, hs, hall⟩ := small_cover (ix_init a)
    choose r hr using fun n =>
      triple_bound (S n) (hs n) (fun i => H i.val n) (z n)
    refine ⟨r, ?_⟩
    intro i hi
    obtain ⟨N, hN⟩ := hall ⟨i,hi⟩
    exact ⟨N, fun n hn => hr n _ (hN n hn)⟩
  choose r hr using hrow
  apply negative_of_pieces (fun n a b => (r a n).Edge (r b n))
  · exact fun _ _ _ e => e.flip
  · exact fun _ _ _ _ => Triple.no_triangle
  · intro A hA
    by_contra hnot
    have single (n : ℕ) : ∃ F : Level n → Level n,
        ∀ a ∈ A, ¬ (r a n).Escapes F (z n) := by
      let J := (fun a => r a n) '' A
      have hind : ∀ x ∈ J, ∀ y ∈ J, ¬ x.Step y := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
        have hn : a ≠ b := by
          rintro rfl
          exact lt_asymm (r a n).ab e.1
        exact hnot ⟨a, ha, b, hb, hn, n, Or.inl e⟩
      obtain ⟨F, hF⟩ := Triple.independent_bound J (z n) hind
      exact ⟨F, fun a ha => hF _ ⟨a,ha,rfl⟩⟩
    choose F hF using single
    obtain ⟨i, hi⟩ := hh F
    have hc : IsCofinal A := by
      by_contra h
      obtain ⟨b, hb⟩ := not_isCofinal_iff.mp h
      have hle := (mk_le_mk_of_subset (show A ⊆ Iio b from fun x hx => hb x hx)).trans (ix_init b)
      rw [hA] at hle
      exact (aleph_lt_aleph.mpr (lt_add_one _)).not_ge hle
    obtain ⟨j, hij⟩ := exists_gt i
    obtain ⟨a, ha, hja⟩ := hc j
    obtain ⟨N, hN⟩ := hr a i (hij.trans_le hja)
    obtain ⟨n, hn, hdom⟩ := hi N
    exact hF n a ha (Triple.escapes_mono hdom (hN n hn))

end Erdos1168
