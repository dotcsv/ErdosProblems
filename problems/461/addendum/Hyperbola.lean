import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset

/-!
Elementary finite estimates for the quadratic agreement theorem, §§5–6.
All congruence and counting statements below hold for arbitrary positive moduli.
In particular, no invertibility of 2 modulo the original modulus is assumed.
-/

namespace Erdos461

/-- Solutions to the product equation in a complete set of representatives. -/
def products (q d : ℕ) : Finset (ℕ × ℕ) :=
  ((range q) ×ˢ (range q)).filter fun z => z.1 * z.2 % q = d % q

theorem mem_products {q d x y : ℕ} :
    (x,y) ∈ products q d ↔ x < q ∧ y < q ∧ x*y ≡ d [MOD q] := by
  simp only [products, mem_filter, mem_product, mem_range, Nat.ModEq, and_assoc]

/-- If g = gcd(q,x), one can store floor(y/(q/g)) in the low part of x. -/
def encode (q : ℕ) (z : ℕ × ℕ) : ℕ × ℕ :=
  (q.gcd z.1, z.1 + z.2 / (q / q.gcd z.1))

private theorem quotient_small {q y g : ℕ} (hq : 0 < q) (hy : y < q)
    (hg : 0 < g) (hd : g ∣ q) : y / (q / g) < g := by
  have hp := Nat.div_pos (Nat.le_of_dvd hq hd) hg
  rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_div_cancel' hd]
  exact hy

private theorem next_multiple {x q g : ℕ} (hx : x < q) (hd : g ∣ q) (hm : g ∣ x) :
    x + g ≤ q := by
  obtain ⟨r,rfl⟩ := hd
  obtain ⟨k,rfl⟩ := hm
  have hk : k < r := lt_of_mul_lt_mul_left hx (Nat.zero_le _)
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left g hk

private theorem encode_mem {q d : ℕ} (hq : 0 < q) :
    Set.MapsTo (encode q) (products q d : Set (ℕ × ℕ))
      ((q.divisors ×ˢ range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨x,y⟩ hz
  obtain ⟨hx,hy,-⟩ := mem_products.mp hz
  have hd := Nat.gcd_dvd_left q x
  have hm := Nat.gcd_dvd_right q x
  have hs := quotient_small hq hy (Nat.gcd_pos_of_pos_left x hq) hd
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hq.ne'⟩, mem_range.mpr
    (lt_of_lt_of_le (Nat.add_lt_add_left hs x) (next_multiple hx hd hm))⟩

private theorem encode_inj {q d : ℕ} (hq : 0 < q) :
    Set.InjOn (encode q) (products q d : Set (ℕ × ℕ)) := by
  rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
  obtain ⟨-,hy,h1⟩ := mem_products.mp hxy
  obtain ⟨-,hv,h2⟩ := mem_products.mp huv
  change (q.gcd x, x + y / (q / q.gcd x)) = (q.gcd u, u + v / (q / q.gcd u)) at he
  obtain ⟨hg,hs⟩ := Prod.mk.inj he
  have hx := Nat.gcd_dvd_right q x
  have hu := Nat.gcd_dvd_right q u
  rw [← hg] at hu hs
  have small := quotient_small hq (g := q.gcd x) (y := y) hy
    (Nat.gcd_pos_of_pos_left x hq) (Nat.gcd_dvd_left q x)
  have small' := quotient_small hq (g := q.gcd x) (y := v) hv
    (Nat.gcd_pos_of_pos_left x hq) (Nat.gcd_dvd_left q x)
  have hrem := congrArg (fun z : ℕ => z % q.gcd x) hs
  rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hx, zero_add, Nat.mod_mod,
      Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hu, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt small'] at hrem
  rw [hrem] at hs
  have hxu := Nat.add_right_cancel hs
  subst u
  have hmod := Nat.ModEq.cancel_left_div_gcd hq (h1.trans h2.symm)
  change y % (q / q.gcd x) = v % (q / q.gcd x) at hmod
  have hyv : y = v := by
    calc
      y = _ := (Nat.mod_add_div y (q / q.gcd x)).symm
      _ = v := by rw [hmod,hrem,Nat.mod_add_div]
  exact Prod.ext rfl hyv

/-- The uniform zero-frequency estimate, including d=0 and repeated prime factors. -/
theorem product_count {q : ℕ} (hq : 0 < q) (d : ℕ) :
    (products q d).card ≤ q * q.divisors.card := by
  have h := Finset.card_le_card_of_injOn (encode q)
    (encode_mem (d := d) hq) (encode_inj hq)
  rw [card_product, card_range, mul_comm] at h
  exact h

/-- The two coordinates of the affine lift and its right hand side. -/
def X (a j l u v : ℤ) := 2*a*(u-v)+j-l
def Y (a b j l u v : ℤ) := 2*a*(u+v)+2*b+j+l
def D (b j l : ℤ) := (j-l)*(j+l+2*b)
def E (a b j l u v : ℤ) := a*(u^2-v^2)+(b+j)*u-(b+l)*v

theorem hyperbola_identity (a b j l u v : ℤ) :
    X a j l u v * Y a b j l u v - D b j l = 4*a*E a b j l u v := by
  unfold X Y D E
  ring

theorem lift_iff (q a b j l u v : ℤ) (ha : q.gcd a = 1) :
    X a j l u v * Y a b j l u v ≡ D b j l [ZMOD 4*q] ↔ q ∣ E a b j l u v := by
  have flip : ∀ x y : ℤ, (x ≡ y [ZMOD 4*q]) ↔ (y ≡ x [ZMOD 4*q]) :=
    fun _ _ => ⟨Int.ModEq.symm, Int.ModEq.symm⟩
  rw [flip, Int.modEq_iff_dvd, hyperbola_identity, mul_assoc,
    Int.mul_dvd_mul_iff_left (by decide : (4 : ℤ) ≠ 0)]
  exact ⟨fun h => Int.dvd_of_dvd_mul_right_of_gcd_one h ha,
    fun h => dvd_mul_of_dvd_right h a⟩

private theorem unitQ {q a : ℤ} (ha : (2*q).gcd a = 1) : q.gcd a = 1 := by
  have hd : q.gcd a ∣ 1 := by
    refine Int.gcd_dvd_iff.mpr ⟨2 * Int.gcdA (2*q) a, Int.gcdB (2*q) a, ?_⟩
    rw [← ha, Int.gcd_eq_gcd_ab (2*q) a]
    ring
  exact Nat.eq_one_of_dvd_one hd

/-- Two lift outputs determine the second coordinate modulo q, then the
first modulo 2q. The leading coefficient is a unit modulo 2q. -/
theorem lift_inj {q a b j l u v w z : ℤ} (ha : (2*q).gcd a = 1)
    (hv0 : 0 ≤ v) (hvq : v < q) (hz0 : 0 ≤ z) (hzq : z < q)
    (hx : X a j l u v ≡ X a j l w z [ZMOD 4*q])
    (hy : Y a b j l u v ≡ Y a b j l w z [ZMOD 4*q]) :
    u ≡ w [ZMOD 2*q] ∧ v = z := by
  rw [Int.modEq_iff_dvd] at hx hy
  have hd := Int.dvd_sub hy hx
  have hid : (Y a b j l w z - Y a b j l u v) - (X a j l w z - X a j l u v) =
      4*(a*(z-v)) := by unfold X Y; ring
  rw [hid] at hd
  have hv := Int.dvd_of_dvd_mul_right_of_gcd_one
    (Int.dvd_of_mul_dvd_mul_left (by decide : (4 : ℤ) ≠ 0) hd) (unitQ ha)
  have hvz : v = z := by
    have H := Int.modEq_iff_dvd.mpr hv
    change v % q = z % q at H
    rw [Int.emod_eq_of_lt hv0 hvq, Int.emod_eq_of_lt hz0 hzq] at H
    exact H
  subst z
  have he : X a j l w v - X a j l u v = 2*(a*(w-u)) := by unfold X; ring
  rw [he, show 4*q = 2*(2*q) by ring] at hx
  exact ⟨Int.modEq_iff_dvd.mpr (Int.dvd_of_dvd_mul_right_of_gcd_one
    (Int.dvd_of_mul_dvd_mul_left (by decide : (2 : ℤ) ≠ 0) hx) ha), rfl⟩

private def rep (q : ℕ) (u : ℤ) : ℕ := (u % (q : ℤ)).toNat

private theorem rep_lt {q : ℕ} (hq : 0 < q) (u : ℤ) : rep q u < q := by
  have h := Int.natCast_pos.mpr hq
  exact (Int.toNat_lt (Int.emod_nonneg u h.ne')).mpr (Int.emod_lt_of_pos u h)

private theorem rep_eq {q : ℕ} (hq : 0 < q) (u : ℤ) :
    (rep q u : ℤ) ≡ u [ZMOD (q : ℤ)] := by
  have h := Int.natCast_pos.mpr hq
  unfold rep Int.ModEq
  rw [Int.toNat_of_nonneg (Int.emod_nonneg u h.ne'), Int.emod_emod]

private theorem rep_equiv {q : ℕ} (hq : 0 < q) {u v : ℤ}
    (h : rep q u = rep q v) : u ≡ v [ZMOD (q : ℤ)] := by
  have hu := rep_eq hq u
  rw [h] at hu
  exact hu.symm.trans (rep_eq hq v)

/-- All solutions, with no unit condition on the two variables. -/
def collisions (q : ℕ) (a b j l : ℤ) : Finset (ℕ × ℕ) :=
  ((range q) ×ˢ (range q)).filter fun z => (q : ℤ) ∣ E a b j l z.1 z.2

private theorem mem_collisions {q x y : ℕ} {a b j l : ℤ} :
    (x,y) ∈ collisions q a b j l ↔ x < q ∧ y < q ∧ (q : ℤ) ∣ E a b j l x y := by
  simp only [collisions, mem_filter, mem_product, mem_range, and_assoc]

private def liftPair (q : ℕ) (a b j l : ℤ) (z : (ℕ × ℕ) × ℕ) :=
  (rep (4*q) (X a j l (z.1.1 + (q : ℤ) * z.2) z.1.2),
   rep (4*q) (Y a b j l (z.1.1 + (q : ℤ) * z.2) z.1.2))

private theorem lifted_mem {q : ℕ} {a b j l : ℤ} (hq : 0 < q)
    (ha : (2*(q : ℤ)).gcd a = 1) :
    Set.MapsTo (liftPair q a b j l)
      ↑(collisions q a b j l ×ˢ range 2)
      ↑(products (4*q) (rep (4*q) (D b j l))) := by
  rintro ⟨⟨u,v⟩,r⟩ hz
  obtain ⟨huv,-⟩ := mem_product.mp hz
  obtain ⟨-,-,hd⟩ := mem_collisions.mp huv
  have hp : 0 < 4*q := by omega
  have he : (q : ℤ) ∣ E a b j l (u + (q : ℤ) * r) v := by
    have hid : E a b j l (u + (q : ℤ)*r) v = E a b j l u v +
         q * (a*(2*(u : ℤ)*r + q*(r : ℤ)^2) + (b+j)*r) := by
      unfold E
      ring
    rw [hid]
    exact Int.dvd_add hd (Int.dvd_mul_right _ _)
  have hc := (lift_iff _ _ _ _ _ _ _ (unitQ ha)).mpr he
  rw [show (4 : ℤ)*q = ((4*q : ℕ) : ℤ) by simp] at hc
  change (_,_) ∈ products _ _
  refine mem_products.mpr ⟨rep_lt hp _, rep_lt hp _, ?_⟩
  apply Int.natCast_modEq_iff.mp
  rw [Nat.cast_mul]
  exact ((rep_eq hp _).mul (rep_eq hp _)).trans (hc.trans (rep_eq hp _).symm)

private theorem lifted_inj {q : ℕ} {a b j l : ℤ} (hq : 0 < q)
    (ha : (2*(q : ℤ)).gcd a = 1) :
    Set.InjOn (liftPair q a b j l) ↑(collisions q a b j l ×ˢ range 2) := by
  rintro ⟨⟨u,v⟩,r⟩ hz ⟨⟨w,z⟩,s⟩ hw he
  obtain ⟨huv,hr⟩ := mem_product.mp hz
  obtain ⟨hwz,hs⟩ := mem_product.mp hw
  obtain ⟨hu,hv,-⟩ := mem_collisions.mp huv
  obtain ⟨hw',hz',-⟩ := mem_collisions.mp hwz
  have hr' : r < 2 := mem_range.mp hr
  have hs' : s < 2 := mem_range.mp hs
  have hp : 0 < 4*q := by omega
  unfold liftPair at he
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  have hX := rep_equiv hp hx
  have hY := rep_equiv hp hy
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hX hY
  obtain ⟨hU,hV⟩ := lift_inj ha (Int.natCast_nonneg v) (Int.ofNat_lt.mpr hv)
    (Int.natCast_nonneg z) (Int.ofNat_lt.mpr hz') hX hY
  have hNat : u + q*r ≡ w + q*s [MOD 2*q] := by
    apply Int.natCast_modEq_iff.mp
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    exact hU
  have hsmall : ∀ i t : ℕ, i < q → t < 2 → i + q*t < 2*q := by
    intro i t hi ht
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp only [mul_zero, mul_one] <;> omega
  have H := hNat.eq_of_lt_of_lt (hsmall u r hu hr') (hsmall w s hw' hs')
  have hvz : v = z := by omega
  subst z
  have hrw : u = w ∧ r = s := by
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;>
      rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;>
      simp only [mul_zero, mul_one] at H <;> omega
  exact Prod.ext (Prod.ext hrw.1 rfl) hrw.2

/-- Two lift images per solution allow the factor 2 in §6.
This avoids any character estimates and remains valid when j=l. -/
theorem collision_count {q : ℕ} (hq : 0 < q) (a b j l : ℤ)
    (ha : (2*(q : ℤ)).gcd a = 1) :
    (collisions q a b j l).card ≤ 2*q * (4*q).divisors.card := by
  have hp : 0 < 4*q := by omega
  have h := Finset.card_le_card_of_injOn (liftPair q a b j l)
    (lifted_mem hq ha) (lifted_inj hq ha)
  rw [card_product, card_range] at h
  have h' := h.trans (product_count hp _)
  rw [show 4*q * (4*q).divisors.card = 2 * (2*q * (4*q).divisors.card) by ring] at h'
  omega

/-- Imposing any unit restrictions can only lower this zero-frequency count. -/
theorem restricted_count {q : ℕ} (hq : 0 < q) (a b j l : ℤ)
    (ha : (2*(q : ℤ)).gcd a = 1) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((collisions q a b j l).filter P).card ≤ 2*q * (4*q).divisors.card :=
  (card_le_card (filter_subset _ _)).trans (collision_count hq a b j l ha)

/-- The factor S_q(0,0) in the paper. -/
def zeroCount (q : ℕ) (a b j l : ℤ) : ℕ :=
  ((collisions q a b j l).filter fun z => Nat.Coprime (z.1*z.2) q).card

theorem zero_count {q : ℕ} (hq : 0 < q) (a b j l : ℤ)
    (ha : (2*(q : ℤ)).gcd a = 1) :
    zeroCount q a b j l ≤ 2*q * (4*q).divisors.card :=
  restricted_count hq a b j l ha (fun z => Nat.Coprime (z.1*z.2) q)

/-- Odd representative modulo q, with its unit condition at 2q. -/
theorem odd_representative {q a : ℤ} (ha : q.gcd a = 1) :
    ∃ c : ℤ, a ≡ c [ZMOD q] ∧ (2*q).gcd c = 1 := by
  obtain ⟨x,y,h⟩ := Int.gcd_dvd_iff.mp (by rw [ha] : q.gcd a ∣ 1)
  change (1 : ℤ) = q*x+a*y at h
  have H (c u : ℤ) (hc : 1 = q*u+c*y) (ho : c % 2 = 1) : (2*q).gcd c = 1 := by
    have hc' : (1 : ℤ) = 2 * (-(c / 2)) + c := by omega
    let t := -(c / 2)
    apply Nat.eq_one_of_dvd_one
    refine Int.gcd_dvd_iff.mpr ⟨u*t, q*u+2*y*t+c*y, ?_⟩
    change (1 : ℤ) = _
    calc
      (1 : ℤ) = (q*u+c*y)*(2*t+c) := by rw [← hc, one_mul]; exact hc'
      _ = _ := by ring
  by_cases odd : a % 2 = 1
  · exact ⟨a, Int.ModEq.refl _, H _ x h odd⟩
  have hq : q % 2 = 1 := by
    by_contra hn
    have hdq : 2 ∣ q := Int.dvd_iff_emod_eq_zero.mpr (by omega)
    have hda : 2 ∣ a := Int.dvd_iff_emod_eq_zero.mpr (by omega)
    have hd := Int.dvd_add (dvd_mul_of_dvd_left hdq x) (dvd_mul_of_dvd_left hda y)
    rw [← h] at hd
    exact (by decide : ¬ (2 : ℤ) ∣ 1) hd
  refine ⟨a+q, Int.modEq_iff_dvd.mpr (by simp), H _ (x-y) ?_ (by omega)⟩
  calc
    (1 : ℤ) = _ := h
    _ = _ := by ring

theorem collisions_congr {q : ℕ} {a c : ℤ} (hc : a ≡ c [ZMOD (q : ℤ)]) (b j l : ℤ) :
    collisions q a b j l = collisions q c b j l := by
  ext ⟨u,v⟩
  have h : E a b j l u v ≡ E c b j l u v [ZMOD (q : ℤ)] := by
    unfold E
    exact ((hc.mul (Int.ModEq.refl _)).add (Int.ModEq.refl _)).sub (Int.ModEq.refl _)
  rw [mem_collisions, mem_collisions, ← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  exact and_congr_right (fun _ => and_congr_right (fun _ =>
    ⟨h.symm.trans, h.trans⟩))

/-- The zero-frequency bound with precisely the hypothesis gcd(q,a)=1,
including even a for an odd modulus and negative coefficients. -/
theorem zero_count_general {q : ℕ} (hq : 0 < q) (a b j l : ℤ)
    (ha : (q : ℤ).gcd a = 1) :
    zeroCount q a b j l ≤ 2*q * (4*q).divisors.card := by
  obtain ⟨c,hc,hu⟩ := odd_representative ha
  unfold zeroCount
  rw [collisions_congr hc]
  exact zero_count hq c b j l hu

end Erdos461

#print axioms Erdos461.product_count
#print axioms Erdos461.hyperbola_identity
#print axioms Erdos461.lift_iff
#print axioms Erdos461.lift_inj
#print axioms Erdos461.collision_count
#print axioms Erdos461.restricted_count
#print axioms Erdos461.zero_count
#print axioms Erdos461.odd_representative
#print axioms Erdos461.collisions_congr
#print axioms Erdos461.zero_count_general
