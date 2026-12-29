import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset

namespace SparseConvolution

section ManyCollisions

variable {G : Type*} [AddCommMonoid G] [Fintype G] [DecidableEq G]

def total (r : ℕ) (S : Finset G) (x : Fin r → S) : G := ∑ i, (x i : G)

def reps (r : ℕ) (S : Finset G) (y : G) : ℕ :=
  #{x : Fin r → S | total r S x = y}

def energy (r : ℕ) (S : Finset G) : ℕ := ∑ y, (reps r S y)^2

omit [Fintype G] in
lemma reps_mono (r : ℕ) {A S : Finset G} (h : A ⊆ S) (y : G) :
    reps r A y ≤ reps r S y := by
  let f : (Fin r → A) → (Fin r → S) :=
    fun x i => ⟨(x i).val, h (x i).property⟩
  apply card_le_card_of_injOn f
  · intro x hx
    apply mem_filter.mpr
    exact ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro x _ x' _ hxx'
    funext i
    exact Subtype.ext (congrArg (fun z : S => z.val) (congrFun hxx' i))

/-- If all r-tuples of A sum into B, their collisions already force this bound in S. -/
theorem flat_energy (r : ℕ) {A S B : Finset G} (h : A ⊆ S)
    (hs : ∀ x : Fin r → A, total r A x ∈ B) :
    A.card ^ (2*r) ≤ B.card * energy r S := by
  have eq : A.card ^ r = ∑ y ∈ B, reps r A y := by
    have H : Set.MapsTo (total r A) ↑(univ : Finset (Fin r → A)) ↑B :=
      fun x _ => hs x
    simpa [reps, Fintype.card_fun] using card_eq_sum_card_fiberwise H
  rw [Nat.mul_comm 2, pow_mul, eq]
  have cs := sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℕ)) (reps r A)
  have hc : (∑ y ∈ B, reps r A y) ^ 2 ≤ B.card * ∑ y ∈ B, (reps r A y)^2 := by
    simpa using cs
  refine hc.trans (Nat.mul_le_mul_left _ ?_)
  exact le_trans (sum_le_sum (fun y _ => Nat.pow_le_pow_left (reps_mono r h y) 2))
    (sum_le_sum_of_subset (subset_univ B))

end ManyCollisions

section Flats

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A translated subgroup of size at most p^d containing ≥ p/(2r)
points forces the energy scale p^(r+1) up to a constant. -/
theorem flat_bound {r d p : ℕ} (H : AddSubgroup G) [Fintype H] (a : G)
    {A S : Finset G} (h : A ⊆ S) (hA : ∀ x ∈ A, x - a ∈ H)
    (hH : Fintype.card H ≤ p^d) (hm : p ≤ 2*r*A.card) (hp : 0 < p) (hd : d < r) :
    p^(r+1) ≤ (2*r)^(2*r) * energy r S := by
  let B : Finset G := univ.image (fun z : H => z.val + r • a)
  have hc : B.card ≤ p^d := card_image_le.trans (by simpa using hH)
  have sums (x : Fin r → A) : total r A x ∈ B := by
    have hz : (∑ i, ((x i).val - a)) ∈ H :=
      H.sum_mem (fun i _ => hA (x i).val (x i).property)
    refine mem_image.mpr ⟨⟨_, hz⟩, mem_univ _, ?_⟩
    simp [sum_sub_distrib, total]
  have henergy := flat_energy r h sums
  have hle : d + (r+1) ≤ 2*r := by omega
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp d)
  calc
    p^d * p^(r+1) = p^(d+(r+1)) := (pow_add _ _ _).symm
    _ ≤ p^(2*r) := Nat.pow_le_pow_right hp hle
    _ ≤ (2*r*A.card)^(2*r) := Nat.pow_le_pow_left hm _
    _ = (2*r)^(2*r) * A.card^(2*r) := mul_pow _ _ _
    _ ≤ (2*r)^(2*r) * (p^d * energy r S) :=
      Nat.mul_le_mul_left _ (henergy.trans (Nat.mul_le_mul_right _ hc))
    _ = p^d * ((2*r)^(2*r) * energy r S) := by ring

end Flats

section Parabolas

variable {p : ℕ} [Fact p.Prime]

def plus (c : ZMod p) (xy : ZMod p × ZMod p) : ZMod p :=
  if xy.2 = xy.1^2 + c then 1 else 0

def minus (xy : ZMod p × ZMod p) : ZMod p :=
  if xy.2 = -xy.1^2 then 1 else 0

def conv (f g : ZMod p × ZMod p → ZMod p) (xy : ZMod p × ZMod p) : ZMod p :=
  ∑ uv, f uv * g (xy - uv)

lemma parabola_conv (hp : (2 : ZMod p) ≠ 0) (c x y : ZMod p) :
    conv (plus c) minus (x,y) = if x = 0 then 0 else 1 := by
  have eq : conv (plus c) minus (x,y) =
      ∑ t : ZMod p, if y - (t^2 + c) = -(x - t)^2 then (1 : ZMod p) else 0 := by
    unfold conv
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro t _
    simp only [plus, minus, Prod.fst_sub, Prod.snd_sub, ite_mul, zero_mul, one_mul]
    exact Fintype.sum_ite_eq' (t^2+c) (fun u => if y-u = -(x-t)^2 then 1 else 0)
  rw [eq]
  by_cases hx : x = 0
  · subst x
    have h (t : ZMod p) : y - (t^2 + c) = -(0 - t)^2 ↔ y = c := by
      rw [← sub_eq_zero, show y - (t^2+c) - -(0-t)^2 = y-c by ring, sub_eq_zero]
    simp only [h, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    simp
  · rw [if_neg hx]
    have h (t : ZMod p) :
        y - (t^2+c) = -(x-t)^2 ↔ t = (y-c+x^2)/(2*x) := by
      rw [eq_div_iff (mul_ne_zero hp hx), ← sub_eq_zero, ← sub_eq_zero (a := t * (2*x)),
        show y - (t^2+c) - -(x-t)^2 = -(t*(2*x)-(y-c+x^2)) by ring, neg_eq_zero]
    simp only [h]
    exact Fintype.sum_ite_eq' _ (fun _ => 1)

theorem parabola_zero (hp : (2 : ZMod p) ≠ 0) :
    conv (plus (0 : ZMod p) - plus 1) minus = 0 := by
  funext xy
  obtain ⟨x, y⟩ := xy
  simp only [conv, Pi.sub_apply, sub_mul, sum_sub_distrib, Pi.zero_apply]
  exact sub_eq_zero.mpr ((parabola_conv hp 0 x y).trans (parabola_conv hp 1 x y).symm)


def supp (f : ZMod p × ZMod p → ZMod p) : Finset (ZMod p × ZMod p) :=
  {z | f z ≠ 0}

def graph (k c : ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.image (fun t => (t, k * t^2 + c))

def line (a b d : ZMod p) : Finset (ZMod p × ZMod p) :=
  {z | a * z.1 + b * z.2 = d}

lemma graph_card (k c : ZMod p) : #(graph k c) ≤ p := by
  exact card_image_le.trans (by simp [ZMod.card])

lemma graph_line (a b d k c : ZMod p) (h : a ≠ 0 ∨ b ≠ 0) (hk : k ≠ 0) :
    #(graph k c ∩ line a b d) ≤ 2 := by
  let T := graph k c ∩ line a b d
  let f (t : ZMod p) := (t, k * t^2 + c)
  have he (z : ZMod p × ZMod p) (hz : z ∈ T) :
      z = f z.1 ∧ a*z.1 + b*(k*z.1^2+c) = d := by
    obtain ⟨hg, hl⟩ := mem_inter.mp hz
    obtain ⟨t, _, ht⟩ := mem_image.mp hg
    subst z
    exact ⟨rfl, (mem_filter.mp hl).2⟩
  by_cases hn : T.Nonempty
  · obtain ⟨z, hz⟩ := hn
    have hz' := (he z hz).2
    have sub : T ⊆ {z, f (-(a/(b*k))-z.1)} := by
      intro w hw
      have hw' := (he w hw).2
      have eq : (w.1 - z.1) * (a + b*k*(w.1+z.1)) = 0 := by
        rw [show (w.1 - z.1) * (a + b*k*(w.1+z.1)) =
          a*w.1 + b*(k*w.1^2+c) - (a*z.1 + b*(k*z.1^2+c)) by ring,
          hw', hz', sub_self]
      rcases mul_eq_zero.mp eq with heq | heq
      · have hx : w.1 = z.1 := sub_eq_zero.mp heq
        have hwz := (he w hw).1.trans ((congrArg f hx).trans (he z hz).1.symm)
        exact mem_insert.mpr (.inl hwz)
      · have hb : b ≠ 0 := by
          intro h0
          have ha := h.resolve_right (not_not.mpr h0)
          simp [h0, ha] at heq
        have hx : w.1 = -(a/(b*k))-z.1 := by
          rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]
          field_simp
          rw [mul_zero, show (w.1 + z.1) * b * k + a = a + b*k*(w.1+z.1) by ring]
          exact heq
        exact mem_insert.mpr (.inr (mem_singleton.mpr
          ((he w hw).1.trans (congrArg f hx))))
    exact (card_le_card sub).trans card_le_two
  · have eq := not_nonempty_iff_eq_empty.mp hn
    change #T ≤ 2
    simp [eq]

/-- A genuine obstruction to including r = 2, valid over every odd prime field. -/
theorem order_two_example (hp : (2 : ZMod p) ≠ 0) :
    ∃ f g : ZMod p × ZMod p → ZMod p, f ≠ 0 ∧ g ≠ 0 ∧
      #(supp f) ≤ 2*p ∧ #(supp g) ≤ p ∧ conv f g = 0 ∧
      ∀ a b d : ZMod p, a ≠ 0 ∨ b ≠ 0 →
        #(supp f ∩ line a b d) ≤ 4 ∧ #(supp g ∩ line a b d) ≤ 2 := by
  let f := plus (0 : ZMod p) - plus 1
  let g := minus (p := p)
  have hf : f ≠ 0 := by
    intro he
    have := congrFun he (0,0)
    simp [f, plus] at this
  have hg : g ≠ 0 := by
    intro he
    have := congrFun he (0,0)
    simp [g, minus] at this
  have hS : supp f ⊆ graph 1 0 ∪ graph 1 1 := by
    rintro ⟨x,y⟩ hxy
    by_cases h : y = x^2
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨x, mem_univ _, by simp [h]⟩))
    by_cases h' : y = x^2 + 1
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨x, mem_univ _, by simp [h']⟩))
    simp [supp, f, plus, h, h'] at hxy
  have hT : supp g ⊆ graph (-1) 0 := by
    rintro ⟨x,y⟩ hxy
    by_cases h : y = -x^2
    · exact mem_image.mpr ⟨x, mem_univ _, by simp [h]⟩
    simp [supp, g, minus, h] at hxy
  refine ⟨f, g, hf, hg, ?_, (card_le_card hT).trans (graph_card _ _),
    parabola_zero hp, ?_⟩
  · rw [two_mul]
    exact (card_le_card hS).trans ((card_union_le _ _).trans
      (Nat.add_le_add (graph_card _ _) (graph_card _ _)))
  intro a b d hab
  constructor
  · have hi := inter_subset_inter hS (Subset.refl (line a b d))
    rw [union_inter_distrib_right] at hi
    exact (card_le_card hi).trans ((card_union_le _ _).trans
      (Nat.add_le_add (graph_line _ _ _ _ _ hab one_ne_zero)
                       (graph_line _ _ _ _ _ hab one_ne_zero)))
  · exact (card_le_card (inter_subset_inter hT (Subset.refl _))).trans
      (graph_line _ _ _ _ _ hab (neg_ne_zero.mpr one_ne_zero))

end Parabolas

end SparseConvolution

#print axioms SparseConvolution.flat_energy
#print axioms SparseConvolution.flat_bound
#print axioms SparseConvolution.parabola_conv
#print axioms SparseConvolution.order_two_example
