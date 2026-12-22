module

public import Graph918
public import Scale918

/-!
# Local colourings for the graph of finite tests

At a fixed level the points lie below one ordinal. Order them by the injection
into the preceding level. A point whose earlier neighbours have large codes is
recorded by its position, so equal colours on an edge recover the point itself.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

namespace Levels

private theorem budget {n : ℕ} (b : Level.{u} (n+1)) :
    ∃ h : Level (n+1) → Level n, ∀ x y, x < y → y < b →
      code y x < h x ∨ code y x < h y := by
  let prev (x : Level (n+1)) := {y | y < b ∧ code b y < code b x}
  let d (x y : Level (n+1)) := if x < y then code y x else code x y
  have small (x : Level (n+1)) : #(d x '' prev x) < #(Level n) := by
    let e : prev x → Iio (code b x) := fun y => ⟨code b y.val, y.property.2⟩
    have he : Injective e := fun y z h =>
      Subtype.ext (code_inj y.property.1 z.property.1 (congrArg Subtype.val h))
    exact (mk_image_le.trans (mk_le_of_injective he)).trans_lt
      (mk_Iio_lt (code b x) (by simp [Level]))
  choose h hh using fun x => bound (small x)
  refine ⟨h, fun x y hxy hy => ?_⟩
  rcases lt_or_gt_of_ne (show code b x ≠ code b y from
    fun he => hxy.ne (code_inj (hxy.trans hy) hy he)) with hlt|hgt
  · right
    have ha := hh y (d y x) (mem_image_of_mem _ (show x ∈ prev y from ⟨hxy.trans hy,hlt⟩))
    simpa only [d, ite_eq_right hxy.not_gt] using ha
  · left
    have ha := hh x (d x y) (mem_image_of_mem _ (show y ∈ prev x from ⟨hy,hgt⟩))
    simpa only [d, ite_eq_left hxy] using ha

private def enc {α : Type*} [Countable α] : α → ℕ := (Countable.exists_injective_nat α).choose

private theorem enc_inj {α : Type*} [Countable α] : Injective (enc (α := α)) :=
  (Countable.exists_injective_nat α).choose_spec

private def bits (k : ℕ) (p : Ht.{u}) := enc (fun i : Fin k => tag p i)

private theorem bit_bound {p q : Ht.{u}} {k l : ℕ} (h : tag p l ≠ tag q l)
    (he : bits k p = bits k q) : k ≤ l := by
  by_contra! hl
  exact h (congrFun (enc_inj he) ⟨l,hl⟩)

variable (A : Set Row.{u})

theorem bounded (n : ℕ) (b : Level.{u} n) :
    ∃ c : Vertex A → ℕ, ∀ v w, height v.1.val n < b → height w.1.val n < b →
      Step v w → c v ≠ c w := by
  classical
  induction n with
  | zero =>
    have : Countable (Iio b) := (ht_init b).to_subtype
    let c (v : Vertex A) := if h : height v.1.val 0 < b then
      enc (⟨height v.1.val 0,h⟩ : Iio b) else 0
    refine ⟨c, fun v w hv hw s he => ?_⟩
    obtain ⟨l, -, -, t⟩ := s
    simp only [c, hv, hw, ↓reduceDIte] at he
    exact (t.higher 0 (Nat.zero_le _)).ne (congrArg Subtype.val (enc_inj he))
  | succ n ih =>
    obtain ⟨h,hh⟩ := budget b
    choose c hc using ih
    let bad (v : Vertex A) := ∃ i, height v.1.val n < h (v.1.val (n+1) i)
    let extra (v : Vertex A) : Option (ℕ × ℕ × ℕ) :=
      if hv : bad v then
        some (hv.choose, bits (Nat.pair (n+1) hv.choose + 1) v.2,
          c (h (v.1.val (n+1) hv.choose)) v)
      else none
    refine ⟨fun v => enc (bits (n+1) v.2, extra v), fun v w hv hw s he => ?_⟩
    have pair := Prod.mk.inj (enc_inj he)
    obtain ⟨l, hbit, hword, t⟩ := s
    have hl := bit_bound hbit pair.1
    have eq := pair.2
    by_cases hv' : bad v
    · by_cases hw' : bad w
      · simp only [extra, hv', hw', ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at eq
        obtain ⟨hi, hp, hc'⟩ := eq
        rw [← hi] at hp hc'
        have hr := bit_bound hbit hp
        have hx := word_eq (hword _ (show Nat.pair (n+1) hv'.choose < l from hr))
        have hd := hw'.choose_spec
        rw [← hi, ← hx] at hd
        rw [← hx] at hc'
        exact hc _ v w hv'.choose_spec hd ⟨l, hbit, hword, t⟩ hc'
      · simp [extra, hv', hw'] at eq
    · by_cases hw' : bad w
      · simp [extra, hv', hw'] at eq
      · obtain ⟨i,j,hij,he'⟩ := t.cross n hl
        have hwb := (entry_le w.1.val (n+1) j).trans_lt hw
        rcases hh _ _ hij hwb with hi|hj
        · exact hv' ⟨i, ((t.higher n (Nat.le_of_succ_le hl)).trans_le he').trans hi⟩
        · exact hw' ⟨j, he'.trans_lt hj⟩

/-- The singular size causes no loss of colours. We use the index of the
first small piece containing the vertex as part of its colour. -/
theorem local_le (W : Set (Vertex A)) (hW : #W ≤ ℵ_ ω) :
    ((graph A).induce W).chromaticCardinal ≤ ℵ₀ := by
  obtain ⟨S,hS,hall⟩ := small_cover hW
  have next (n : ℕ) : #(S n) < #(Level n) := by
    rw [level_card]
    exact (hS n).trans_lt (aleph_lt_aleph.mpr (lt_add_one _))
  have heights (n : ℕ) : ∃ b : Level n, ∀ v ∈ S n, height v.val.1.val n < b := by
    let e (v : W) := height v.val.1.val n
    obtain ⟨b,hb⟩ := bound ((mk_image_le (f := e)).trans_lt (next n))
    exact ⟨b, fun v hv => hb _ (mem_image_of_mem e hv)⟩
  choose b hb using heights
  choose c hc using fun n => bounded A n (b n)
  choose r hr using hall
  have mem (v : W) := hb _ v (hr v _ le_rfl)
  apply le_aleph0_iff.mpr
  refine ⟨.mk (fun v => Nat.pair (r v) (c (r v) v.val)) ?_⟩
  intro v w e he
  obtain ⟨hrw, hcw⟩ := Nat.pair_eq_pair.mp he
  have hw := mem w
  rw [← hrw] at hcw hw
  rcases SimpleGraph.induce_adj.mp e with ev|ew
  · exact hc _ _ _ (mem v) hw ev hcw
  · exact hc _ _ _ hw (mem v) ew hcw.symm

end Levels

end Erdos918
