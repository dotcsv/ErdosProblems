module

public import Diagonal1218
public import Pairs1218

/-!
# Coloring unordered triples

Formalization by OpenAI Codex. We use the two tests of Svyable, tagging
the test, the ladder system, and the positive pair color. An injection
into the ordinal palette sends the distinguished empty tag to zero.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos1218

abbrev Points (lam : Cardinal.{u}) := (Order.succ lam).ord.ToType

/-- A coloring on all subsets, with constraints only on unordered triples.
The color of ordinal index zero has target λ. Each other color has target 4. -/
def Negative (lam theta : Cardinal.{u}) : Prop :=
  ∃ c : Set (Points lam) → theta.ord.ToType,
    ∀ (H : Set (Points lam)) (p : theta.ord.ToType),
      (if typein LT.lt p = 0 then lam else 4) ≤ #H →
        ∃ A ⊆ H, #A = 3 ∧ c A ≠ p

variable {V K P T : Type u} [LinearOrder V] [LinearOrder K] {mu lam theta : Cardinal.{u}}

def White (c : V → V → V → Option T) (H : Set V) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → c x y z = none

def NoFour (c : V → V → V → Option T) : Prop :=
  ∀ x y z w, x < y → y < z → z < w → ∀ t,
    c x y z = some t → c x y w = some t → c x z w = some t → c y z w = some t → False

abbrev Tag (P : Type u) := (P × P) ⊕ (P × P)

/-- Choose one of the successful tests. -/
theorem tests (e : Pair K P mu) (q : P → V → V → K) :
    ∃ c : V → V → V → Option (Tag P), NoFour c ∧
      ∀ H, White c H → ∀ p, e.Zero (q p) H := by
  classical
  let R (x y z : V) : Tag P → Prop
    | .inl (p, a) => e.E a (q p x y) (q p x z)
    | .inr (p, a) => e.E a (q p x z) (q p y z)
  let c (x y z : V) := if h : ∃ t, R x y z t then some h.choose else none
  have ok {x y z : V} {t : Tag P} (h : c x y z = some t) : R x y z t := by
    unfold c at h
    split at h
    · rename_i h0
      rw [← Option.some.inj h]
      exact h0.choose_spec
    · contradiction
  refine ⟨c, ?_, ?_⟩
  · intro x y z w _ _ _ t h₁ h₂ h₃ h₄
    rcases t with ⟨p, a⟩|⟨p, a⟩
    · exact e.tri a (q p x y) (q p x z) (q p x w) (ok h₁) (ok h₂) (ok h₃)
    · exact e.tri a (q p x w) (q p y w) (q p z w) (ok h₂) (ok h₃) (ok h₄)
  · intro H h p x hx y hy z hz hxy hyz a
    have hn : ∀ t, ¬R x y z t := by
      intro t ht
      have hw := h x hx y hy z hz hxy hyz
      unfold c at hw
      rw [dite_eq_left (show ∃ s, R x y z s from ⟨t, ht⟩)] at hw
      contradiction
    exact ⟨hn (.inl (p,a)), hn (.inr (p,a))⟩

theorem sorted_unique {x y z a b d : V} (hxy : x < y) (hyz : y < z)
    (hab : a < b) (hbd : b < d) (he : ({x,y,z} : Set V) = {a,b,d}) :
    x = a ∧ y = b ∧ z = d := by
  have h₁ : x = a ∨ x = b ∨ x = d := by simpa [he] using (show x ∈ ({x,y,z} : Set V) by simp)
  have h₂ : z = a ∨ z = b ∨ z = d := by simpa [he] using (show z ∈ ({x,y,z} : Set V) by simp)
  have h₃ : a = x ∨ a = y ∨ a = z := by simpa [← he] using (show a ∈ ({a,b,d} : Set V) by simp)
  have h₄ : d = x ∨ d = y ∨ d = z := by simpa [← he] using (show d ∈ ({a,b,d} : Set V) by simp)
  have h₅ : y = a ∨ y = b ∨ y = d := by simpa [he] using (show y ∈ ({x,y,z} : Set V) by simp)
  grind

theorem unordered (c : V → V → V → Option T) :
    ∃ f : Set V → Option T, ∀ x y z, x < y → y < z → f {x,y,z} = c x y z := by
  classical
  let R (A : Set V) (t : Option T) := ∃ x y z, x < y ∧ y < z ∧ A = {x,y,z} ∧ t = c x y z
  let f (A : Set V) := if h : ∃ t, R A t then h.choose else none
  refine ⟨f, fun x y z hxy hyz => ?_⟩
  have h : ∃ t, R {x,y,z} t := ⟨c x y z, x, y, z, hxy, hyz, rfl, rfl⟩
  unfold f
  rw [dite_eq_left h]
  obtain ⟨a, b, d, hab, hbd, he, ht⟩ := h.choose_spec
  obtain ⟨rfl, rfl, rfl⟩ := sorted_unique hxy hyz hab hbd he
  exact ht

theorem triple_card {x y z : V} (hxy : x < y) (hyz : y < z) : #↥({x,y,z} : Set V) = 3 := by
  rw [mk_insert (by simp [hxy.ne, (hxy.trans hyz).ne]),
    mk_insert (by simp [hyz.ne]), mk_singleton]
  norm_cast

theorem peel [WellFoundedLT V] {A : Set V} {n : Cardinal.{u}} (h : n + 1 ≤ #A) :
    ∃ x ∈ A, ∃ B ⊆ A, n ≤ #B ∧ ∀ y ∈ B, x < y := by
  have hp : 0 < #A := zero_lt_one.trans_le ((self_le_add_left ..).trans h)
  obtain ⟨⟨x, hx⟩⟩ := mk_ne_zero_iff.mp hp.ne'
  obtain ⟨m, hm⟩ := WellFoundedLT.exists_minimal inferInstance A ⟨x, hx⟩
  have hmin := minimal_iff_isLeast.mp hm
  refine ⟨m, hm.1, A \ {m}, sdiff_subset, ?_, fun y hy =>
    lt_of_le_of_ne (hmin.2 hy.1) (fun he => hy.2 (show y = m from he.symm))⟩
  by_contra! hn
  have hl := (mk_insert_le (s := A \ {m}) (a := m)).trans_lt
    ((Cardinal.add_lt_add_iff_of_right_lt_aleph0 one_lt_aleph0).mpr hn)
  rw [insert_sdiff_self_of_mem hm.1] at hl
  exact hl.not_ge h

theorem four [WellFoundedLT V] {H : Set V} (h : 4 ≤ #H) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, ∃ w ∈ H, x < y ∧ y < z ∧ z < w := by
  obtain ⟨x, hx, A, hA, ha, hxa⟩ := peel (n := 3) (A := H) (by exact_mod_cast h)
  obtain ⟨y, hy, B, hB, hb, hyb⟩ := peel (n := 2) (A := A) (by exact_mod_cast ha)
  obtain ⟨z, hz, C, hC, hc, hzc⟩ := peel (n := 1) (A := B) (by exact_mod_cast hb)
  obtain ⟨⟨w, hw⟩⟩ := mk_ne_zero_iff.mp (zero_lt_one.trans_le hc).ne'
  exact ⟨x, hx, y, hA hy, z, hA (hB hz), w, hA (hB (hC hw)), hxa _ hy, hyb _ hz, hzc _ hw⟩

theorem palette (ht : ℵ₀ ≤ theta) (hp : #P = theta) :
    ∃ f : Option (Tag P) ↪ theta.ord.ToType, typein LT.lt (f none) = 0 := by
  classical
  have hsize : #(Option (Tag P)) = #theta.ord.ToType := by
    simp only [Tag, mk_option, mk_sum, mk_prod, Cardinal.lift_id, hp, mul_eq_self ht,
      add_eq_self ht, add_one_eq ht, mk_toType, card_ord]
  obtain ⟨e⟩ := Cardinal.eq.mp hsize
  have hpos : (0 : Ordinal) < typeLT theta.ord.ToType := by
    rw [type_toType, ord_pos]
    exact zero_lt_one.trans (one_lt_aleph0.trans_le ht)
  obtain ⟨p, hp'⟩ := typein_surj LT.lt hpos
  let g := e.trans (Equiv.swap (e none) p)
  refine ⟨g.toEmbedding, ?_⟩
  change typein LT.lt (Equiv.swap (e none) p (e none)) = 0
  rw [Equiv.swap_apply_left, hp']

theorem negative_of_ordered (ht : ℵ₀ ≤ theta) (hp : #P = theta)
    (c : Points lam → Points lam → Points lam → Option (Tag P))
    (h4 : NoFour c) (h0 : ∀ H : Set (Points lam), #H = lam → ¬White c H) : Negative lam theta := by
  obtain ⟨f, hf⟩ := palette ht hp
  obtain ⟨g, hg⟩ := unordered c
  refine ⟨fun A => f (g A), fun H p h => ?_⟩
  by_contra! hn
  have eq (x y z : Points lam) (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H)
      (hxy : x < y) (hyz : y < z) : f (c x y z) = p := by
    rw [← hg x y z hxy hyz]
    exact hn {x,y,z} (by
      rintro v (rfl|h)
      · exact hx
      rcases h with rfl|h
      · exact hy
      exact (show v = z from h).symm ▸ hz) (triple_card hxy hyz)
  split at h
  · rename_i he
    have heq : p = f none := (typein LT.lt).toRelEmbedding.injective (he.trans hf.symm)
    obtain ⟨B, hB, hb⟩ := subset_card h
    apply h0 B hb
    intro x hx y hy z hz hxy hyz
    exact f.injective ((eq _ _ _ (hB hx) (hB hy) (hB hz) hxy hyz).trans heq)
  · rename_i he
    obtain ⟨x, hx, y, hy, z, hz, w, hw, hxy, hyz, hzw⟩ := four h
    have h1 := eq _ _ _ hx hy hz hxy hyz
    cases ht' : c x y z with
    | none =>
      rw [ht'] at h1
      exact he (h1 ▸ hf)
    | some t =>
      rw [ht'] at h1
      exact h4 _ _ _ _ hxy hyz hzw t ht'
        (f.injective ((eq _ _ _ hx hy hw hxy (hyz.trans hzw)).trans h1.symm))
        (f.injective ((eq _ _ _ hx hz hw (hxy.trans hyz) hzw).trans h1.symm))
        (f.injective ((eq _ _ _ hy hz hw hyz hzw).trans h1.symm))

/-- Transport the tests to the full vertex order. -/
theorem Diagonal.negative [WellFoundedLT K] [IsRegularCardinalOrder K] [NoMaxOrder K]
    [OrderBot K] [IsRegularCardinalOrder (Points lam)] [NoMaxOrder (Points lam)]
    [Nonempty P] {L : P → Ladder (Points lam) lam} {S : Scale K lam} {base : Points lam}
    (hT : Diagonal L S mu base) (e : Pair K P mu) (ht : ℵ₀ ≤ theta) (hp : #P = theta)
    (hinf : ℵ₀ ≤ mu) (hk : #K = Order.succ mu) (hl : lam.IsSingular)
    (hcf : lam.ord.cof = #K) : Negative lam theta := by
  let f (x : Points lam) := (Order.enum (Ioi base) (isClub_Ioi base).isCofinal x).val
  have hf : StrictMono f := fun _ _ h => (Order.enum _ _).strictMono h
  let q (p : P) (x y : Points lam) := (L p).q S (f x) (f y)
  obtain ⟨c, hc, hw⟩ := tests e q
  apply negative_of_ordered ht hp c hc
  intro H hH h0
  have hV : lam < Order.cof (Points lam) := by
    rw [Order.cof_eq_cardinalMk]
    simpa only [Points, mk_toType, card_ord] using Order.lt_succ lam
  have hbase : f '' H ⊆ Ioi base := by
    rintro _ ⟨x, _, rfl⟩
    exact (Order.enum (Ioi base) (isClub_Ioi base).isCofinal x).property
  apply hT.hits e hinf hk hl hcf hV (f '' H) hbase ((mk_image_eq hf.injective).trans hH)
  rintro p _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hyz
  exact hw H h0 p x hx y hy z hz (hf.lt_iff_lt.mp hxy) (hf.lt_iff_lt.mp hyz)

/-- The diagonal hypothesis (T) formulated on initial ordinals. -/
def TraceCondition (mu lam : Cardinal.{u}) : Prop :=
  ∃ base : Points lam, typein LT.lt base = lam.ord ∧
    ∃ (S : Scale (Points mu) lam) (L : mu.ord.cof.out → Ladder (Points lam) lam),
      Diagonal L S mu base

theorem points_card (a : Cardinal.{u}) : #(Points a) = Order.succ a := by
  simp [Points]

theorem points_regular {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) :
    IsRegularCardinalOrder (Points a) := (isRegular_succ ha).isRegularCardinalOrder_toType

theorem points_nonempty (a : Cardinal.{u}) : Nonempty (Points a) :=
  mk_ne_zero_iff.mp ((points_card a).trans_ne (lt_of_le_of_lt (bot_le : 0 ≤ a) (Order.lt_succ _)).ne')

theorem points_no_max {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) : NoMaxOrder (Points a) := by
  have := points_nonempty a
  have := points_regular ha
  rw [← noTopOrder_iff_noMaxOrder, ← Order.one_lt_cof_iff, Order.cof_eq_cardinalMk, points_card]
  exact one_lt_aleph0.trans_le (ha.trans (Order.le_succ _))

/-- Theorem 5. All dependencies, including the pair construction and
the reduction to unordered triples, are proved in Lean. -/
theorem negative_of_traces (hm : mu.IsSingular) (hl : lam.IsSingular)
    (hcf : lam.ord.cof = Order.succ mu) (he : 2 ^ mu = Order.succ mu)
    (hT : TraceCondition mu lam) : Negative lam mu.ord.cof := by
  have := points_regular hm.aleph0_le
  have := points_regular hl.aleph0_le
  have := points_no_max hm.aleph0_le
  have := points_no_max hl.aleph0_le
  have := points_nonempty mu
  let := WellFoundedLT.toOrderBot (Points mu)
  have ht := (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
  have hp : #mu.ord.cof.out = mu.ord.cof := mk_out _
  have : Nonempty mu.ord.cof.out :=
    mk_ne_zero_iff.mp (hp.trans_ne (zero_lt_one.trans (one_lt_aleph0.trans_le ht)).ne')
  obtain ⟨base, _, S, L, hd⟩ := hT
  obtain ⟨e⟩ := pair_exists hm hp (points_card mu) (he.trans (points_card mu).symm)
  exact hd.negative e ht hp hm.aleph0_le (points_card mu) hl (hcf.trans (points_card mu).symm)

end Erdos1218
