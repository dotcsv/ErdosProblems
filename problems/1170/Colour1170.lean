module

public import Interfaces1170
public import Scheme1170

/-!
# A two-colouring with no separated rectangle

The active letters are a set, so repetitions in a word are harmless. The
threshold for each future omega block is fixed before the large common
letter is chosen. This leaves a single row to consider.
-/

@[expose] public section

open Set Cardinal Ordinal
noncomputable section
namespace Erdos1170
namespace Colour

abbrev Grid := ℕ × ℕ

/-- Only the slice with first coordinate zero of the general scheme is used. -/
def pad (A : Finset K) : Pat := A.image (fun v => (0, v))

def labels (D : Scheme) (t : L) (A : Finset K) : Finset Tag :=
  marks D.f t (pad A)

theorem mem_labels {D : Scheme} {t : L} {A : Finset K} {w : Tag} :
    w ∈ labels D t A ↔ ∃ v ∈ A, (0, v, D.f t v) = w := by
  simp only [labels, pad, marks, Finset.image_image, Function.comp_apply, Finset.mem_image]

theorem labels_union (D : Scheme) (t : L) (A B : Finset K) :
    labels D t (A ∪ B) = labels D t A ∪ labels D t B := by
  simp only [labels, marks, pad, Finset.image_union]

def active (D : Scheme) (m : K) (t : L) (A : Finset K) : Finset K :=
  A.filter (fun v => D.h t v ≤ m)

/-- Empty words can be assigned any colour. -/
def paint (D : Scheme) (A : Finset K) (t : L) : ZMod 2 :=
  if h : A.Nonempty then
    let m := A.max' h
    parity (D.g m) (labels D t (active D m t A))
  else 0

def colour (D : Scheme) (W : Words) (a t : L) : ZMod 2 :=
  paint D (W.x t a).toFinset t

/-- One upper bound suffices for countably many eventual conditions. -/
private theorem uniform_at {α : Type} [Countable α] (P : α → K → Prop)
    (hp : ∀ i, ∃ b : K, ∀ v ≥ b, P i v) :
    ∃ b : K, ∀ v ≥ b, ∀ i, P i v := by
  choose f hf using hp
  obtain ⟨b, hb⟩ := Scheme.upper_bound f
  exact ⟨b, fun v hv i => hf i v ((hb i).le.trans hv)⟩

def fixedTest (D : Scheme) (T : ℕ → ℕ → L) (R : ℕ → ℕ → Finset K) (n : ℕ) : Test :=
  fun i => labels D (T n i) (R n i)

structure Ready (D : Scheme) (T : ℕ → ℕ → L) (R : ℕ → ℕ → Finset K) (ξ : K) : Prop where
  suffix : ∀ i j, ∀ v ∈ R i j, v < ξ
  growth : ∀ v ≥ ξ, ∀ i j k l, T i j < T k l →
    D.f (T i j) v ≠ D.f (T k l) v ∧ D.h (T i j) v < D.h (T k l) v
  guard : ∀ y ≥ ξ, ∀ n (A : Finset K), (∀ v ∈ A, v ≤ y) →
    D.code (fun i => fixedTest D T R n i ∪ labels D (T n i) A) < D.h (T (n + 1) 0) y

theorem prepare (D : Scheme) (T : ℕ → ℕ → L) (ht : Tower T) (R : ℕ → ℕ → Finset K) :
    ∃ b : K, ∀ ξ ≥ b, Ready D T R ξ := by
  have su (w : Grid) : ∃ b : K, ∀ v ∈ R w.1 w.2, v < b := by
    obtain ⟨b, hb⟩ := Scheme.upper_bound (fun v : R w.1 w.2 => v.val)
    exact ⟨b, fun v hv => hb ⟨v, hv⟩⟩
  choose f hf using su
  obtain ⟨b₁, h₁⟩ := Scheme.upper_bound f
  let t : Grid → L := fun w => T w.1 w.2
  let P := fun w : Grid × Grid => fun v : K => t w.1 < t w.2 →
    D.f (t w.1) v ≠ D.f (t w.2) v ∧ D.h (t w.1) v < D.h (t w.2) v
  have gr (w : Grid × Grid) : ∃ b : K, ∀ v ≥ b, P w v := by
    by_cases h : t w.1 < t w.2
    · obtain ⟨b, hb⟩ := D.apart _ _ h
      obtain ⟨d, hd⟩ := D.grow _ _ h
      exact ⟨max b d, fun v hv _ =>
        ⟨hb v (le_of_max_le_left hv), hd v (le_of_max_le_right hv)⟩⟩
    · exact ⟨b₁, fun _ _ h' => False.elim (h h')⟩
  obtain ⟨b₂, h₂⟩ := uniform_at P gr
  let Q := fun n : ℕ => fun y : K => ∀ p : Pat, (∀ w ∈ p, w.2 ≤ y) →
    D.code (fun i => fixedTest D T R n i ∪ marks D.f (T n i) p) < D.h (T (n + 1) 0) y
  have gu (n : ℕ) : ∃ b : K, ∀ y ≥ b, Q n y :=
    D.guard _ (T n) (fixedTest D T R n) (fun i => ht.2 n (n + 1) (Nat.lt_succ_self n) i 0)
  obtain ⟨b₃, h₃⟩ := uniform_at Q gu
  refine ⟨max b₁ (max b₂ b₃), fun ξ hξ => ?_⟩
  obtain ⟨e₁, e₂, e₃⟩ := (show b₁ ≤ ξ ∧ b₂ ≤ ξ ∧ b₃ ≤ ξ by simpa only [max_le_iff] using hξ)
  refine ⟨fun i j v hv =>
    ((hf (i,j) v hv).trans (h₁ (i,j))).trans_le e₁, ?_, ?_⟩
  · exact fun v hv i j k l => h₂ v (e₂.trans hv) ((i,j),(k,l))
  · intro y hy n A ha
    apply h₃ y (e₃.trans hy) n (pad A)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact ha v hv

/-- Above the common marker the thresholds increase. Below it, we can make
all letters active by taking one sufficiently large row maximum. -/
structure Row (D : Scheme) (T : ℕ → ℕ → L) (R : ℕ → ℕ → Finset K)
    (P : Finset K) (ξ m : K) : Prop extends Ready D T R ξ where
  marker : ξ ∈ P
  attains : m ∈ P
  bound : ∀ v ∈ P, v ≤ m
  small : ∀ i j, ∀ v ≤ ξ, D.h (T i j) v ≤ m

theorem pick_row (D : Scheme) (W : Words) (T : ℕ → ℕ → L) (ht : Tower T)
    (A : Set L) (ha : ¬ Small A) (below : ∀ a ∈ A, a < T 0 0)
    (P : L → Finset K) (R : ℕ → ℕ → Finset K)
    (eq : ∀ a ∈ A, ∀ i j, (W.x (T i j) a).toFinset = P a ∪ R i j) :
    ∃ a ∈ A, ∃ ξ m, Row D T R (P a) ξ m := by
  obtain ⟨b, hb⟩ := prepare D T ht R
  obtain ⟨ξ, hξ, big⟩ := W.large _ _ ha below b
  have ready := hb ξ hξ
  haveI := (Scheme.countable_initial ξ).to_subtype
  obtain ⟨r, hr⟩ := Scheme.upper_bound (fun w : Grid × Iic ξ => D.h (T w.1.1 w.1.2) w.2)
  have ex : ∃ a ∈ A, ξ ∈ W.x (T 0 0) a ∧ ¬ (∀ v ∈ W.x (T 0 0) a, v ≤ r) := by
    by_contra! bad
    apply big
    apply (W.low (T 0 0) r).mono
    exact fun a h => ⟨below a h.1, fun v hv => bad a h.1 h.2 v hv⟩
  obtain ⟨a, ha', mem, high⟩ := ex
  have marker : ξ ∈ P a := by
    rw [← List.mem_toFinset, eq a ha', Finset.mem_union] at mem
    exact mem.resolve_right (fun h => (lt_irrefl ξ) (ready.suffix 0 0 ξ h))
  have hn : (P a).Nonempty := ⟨ξ, marker⟩
  let m := (P a).max' hn
  have bound : ∀ v ∈ P a, v ≤ m := fun v h => Finset.le_max' _ v h
  have rm : r < m := by
    by_contra! lem
    apply high
    intro v hv
    rw [← List.mem_toFinset, eq a ha', Finset.mem_union] at hv
    rcases hv with h | h
    · exact (bound v h).trans lem
    · exact (ready.suffix 0 0 v h).le.trans ((bound ξ marker).trans lem)
  exact ⟨a, ha', ξ, m, ready, marker, Finset.max'_mem _ hn, bound,
    fun i j v hv => ((hr ((i,j), ⟨v, hv⟩)).trans rm).le⟩

/-- A whole block and one further point have the same activity pattern.
Only comparisons between distinct blocks are needed here. -/
theorem stable (F : ℕ → ℕ → Finset K)
    (dec : ∀ i j, i < j → ∀ p q, F j q ⊆ F i p) :
    ∃ n, ∀ i, F n i = F (n + 1) 0 := by
  classical
  have ex : ∃ k : ℕ, ∃ i : ℕ, (F i 0).card = k := ⟨_, 0, rfl⟩
  obtain ⟨k, hk⟩ := Nat.find_spec ex
  let n := k + 1
  refine ⟨n, fun i => ?_⟩
  have aux : (F n i).card ≤ (F (n + 1) 0).card :=
    calc
      _ ≤ (F k 0).card := Finset.card_le_card (dec k n (Nat.lt_succ_self k) 0 i)
      _ = Nat.find ex := hk
      _ ≤ _ := Nat.find_min' ex ⟨n + 1, rfl⟩
  exact (Finset.eq_of_subset_of_card_le (dec n (n+1) (Nat.lt_succ_self n) i 0) aux).symm

namespace Row
variable {D : Scheme} {T : ℕ → ℕ → L} {R : ℕ → ℕ → Finset K} {P : Finset K} {ξ m : K}

theorem stabilize (r : Row D T R P ξ m) (ht : Tower T) :
    ∃ n, ∀ i, active D m (T n i) P = active D m (T (n + 1) 0) P := by
  apply stable (fun i j => active D m (T i j) P)
  intro i j h p q v hv
  obtain ⟨hv, hv'⟩ := Finset.mem_filter.mp hv
  refine Finset.mem_filter.mpr ⟨hv, ?_⟩
  rcases le_total v ξ with hle | hge
  · exact r.small i p v hle
  · exact ((r.growth v hge i p j q (ht.2 i j h p q)).2.le.trans hv')

theorem formula (r : Row D T R P ξ m) (n i : ℕ) :
    paint D (P ∪ R n i) (T n i) =
      parity (D.g m) (fixedTest D T R n i ∪ labels D (T n i) (active D m (T n i) P)) := by
  have mem : m ∈ P ∪ R n i := Finset.mem_union_left _ r.attains
  have non : (P ∪ R n i).Nonempty := ⟨m, mem⟩
  have hm : (P ∪ R n i).max' non = m := by
    apply (Finset.max'_eq_iff _ non m).mpr
    refine ⟨mem, fun v hv => ?_⟩
    exact (Finset.mem_union.mp hv).elim (r.bound v)
      (fun h => (r.suffix n i v h).le.trans (r.bound ξ r.marker))
  have clear : active D m (T n i) (R n i) = R n i :=
    Finset.filter_true_of_mem fun v hv => r.small n i v (r.suffix n i v hv).le
  have hu : active D m (T n i) (P ∪ R n i) = active D m (T n i) P ∪ R n i := by
    rw [active, Finset.filter_union]
    exact congrArg (active D m (T n i) P ∪ ·) clear
  unfold paint
  rw [dif_pos non]
  simp only [hm, hu, labels_union, fixedTest]
  rw [Finset.union_comm]

/-- An active marker distinguishes the tests of any two columns. -/
theorem distinct (r : Row D T R P ξ m) (ht : Tower T) (n : ℕ)
    (A : Finset K) (hξ : ξ ∈ A) :
    Function.Injective (fun i => fixedTest D T R n i ∪ labels D (T n i) A) := by
  let B := fun i => fixedTest D T R n i ∪ labels D (T n i) A
  have sep (i j : ℕ) (hij : i < j) : B i ≠ B j := by
    intro h
    have hw : (0, ξ, D.f (T n i) ξ) ∈ B i :=
      Finset.mem_union_right _ (mem_labels.mpr ⟨ξ, hξ, rfl⟩)
    rw [h] at hw
    change (0, ξ, D.f (T n i) ξ) ∈ labels D (T n j) (R n j) ∪ labels D (T n j) A at hw
    rw [← labels_union, mem_labels] at hw
    obtain ⟨v, _, he⟩ := hw
    obtain ⟨e, ef⟩ := Prod.mk.inj (Prod.mk.inj he).2
    subst v
    exact (r.growth ξ le_rfl n i n j (ht.1 n hij)).1 ef.symm
  intro i j h
  rcases lt_trichotomy i j with hi | he | hj
  · exact (sep i j hi h).elim
  · exact he
  · exact (sep j i hj h.symm).elim

theorem two_colours (r : Row D T R P ξ m) (ht : Tower T) :
    ∃ n i j, paint D (P ∪ R n i) (T n i) ≠ paint D (P ∪ R n j) (T n j) := by
  obtain ⟨n, stable'⟩ := r.stabilize ht
  let A := active D m (T (n + 1) 0) P
  have hξ : ξ ∈ A := Finset.mem_filter.mpr ⟨r.marker, r.small _ _ ξ le_rfl⟩
  have ne : A.Nonempty := ⟨ξ, hξ⟩
  let y := A.max' ne
  have high : ξ ≤ y := Finset.le_max' _ ξ hξ
  have lit : D.h (T (n + 1) 0) y ≤ m := (Finset.mem_filter.mp (A.max'_mem ne)).2
  let test : Test := fun i => fixedTest D T R n i ∪ labels D (T n i) A
  have hc : D.code test ≤ m :=
    (r.guard y high n A (fun v hv => Finset.le_max' _ v hv)).le.trans lit
  obtain ⟨i, j, hij⟩ := D.split m test (r.distinct ht n A hξ) hc
  refine ⟨n, i, j, ?_⟩
  rw [r.formula n i, r.formula n j, stable' i, stable' j]
  exact hij

end Row

/-- In fact some single row is nonconstant on a block of the tower. -/
theorem row_split (D : Scheme) (W : Words) (T : ℕ → ℕ → L) (ht : Tower T)
    (S : Set L) (hs : ¬ Small S) (hb : ∀ a ∈ S, a < T 0 0) :
    ∃ a ∈ S, ∃ n i j, colour D W a (T n i) ≠ colour D W a (T n j) := by
  obtain ⟨A, sub, ha, P, R, _, eq⟩ := W.joint T ht S hs hb
  let p := fun a => (P a).toFinset
  let f := fun i j => (R i j).toFinset
  have heq (a : L) (h : a ∈ A) (i j : ℕ) :
      (W.x (T i j) a).toFinset = p a ∪ f i j := by
    rw [(eq a h).2, List.toFinset_append]
  obtain ⟨a, h, _, _, r⟩ := pick_row D W T ht A ha (fun a h => hb a (sub h)) p f heq
  obtain ⟨n, i, j, hij⟩ := r.two_colours ht
  refine ⟨a, sub h, n, i, j, ?_⟩
  unfold colour
  rwa [heq a h, heq a h]

theorem no_rectangle (D : Scheme) (W : Words) : NoRect (colour D W) := by
  intro T ht S hs hb z all
  obtain ⟨a, ha, n, i, j, hij⟩ := row_split D W T ht S hs hb
  exact hij ((all a ha n i).trans (all a ha n j).symm)

end Colour
end Erdos1170
