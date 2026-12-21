/-
A conditional verification of the square-block projection for Erdős 70.
Developed by OpenAI Codex for the DotCSV project. Lean 4.37.1, Mathlib.
The hypotheses in Frame are explicitly assumed. The construction of such
frames, the Ramsey reductions and the forcing argument are not formalized.
-/
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.SplitIfs

namespace Erdos70

/-- Coordinates are read from level k down to level zero. Repeating a stamp
means using consecutive chunks of a single run, in their original order.
Equal stamps on the common prefix denote the same chunks. -/
abbrev Path := ℕ → ℕ

def Valid (x : Path) : Prop := ∀ i j, i ≤ j → x j ≤ x i

/-- Two supports split at a. Later chunks are disjoint across the two paths. -/
structure Split (k : ℕ) (x y : Path) (a : ℕ) : Prop where
  xok : Valid x
  yok : Valid y
  level : a ≤ k
  agree : ∀ q, a < q → q ≤ k → x q = y q
  first : x a < y a
  apart : ∀ p q, p ≤ a → q ≤ a → x p ≠ y q

def Match (a : ℕ) (x y u v : Path) : Prop :=
  ∀ p q, p ≤ a → q ≤ a → (x p < y q ↔ u p < v q)

def ThreeStamps (x : Path) : Prop :=
  ∃ d u v : ℕ, ∀ p, x p = d ∨ x p = u ∨ x p = v

def Gap (x y : Path) (a b : ℕ) : Prop :=
  ∀ p, p ≤ a → x p < y b ∨ y 0 < x p

variable {X : Type*} {before edge : X → X → Prop}
  {blue : X → X → X → Prop} {n k : ℕ}

/-- A blue clique has exactly n increasing vertices. -/
def HasBlue (n : ℕ) (before edge : X → X → Prop) (blue : X → X → X → Prop) : Prop :=
  ∃ f : Fin n → X, (∀ i j, i < j → before (f i) (f j) ∧ edge (f i) (f j)) ∧
    ∀ i j l, i < j → j < l → blue (f i) (f j) (f l)

/-- Input after choosing the k+1 retained levels of the finite tree.
The split at level 0 is the final chunk. The last field is only needed
for equal consecutive divergence levels. -/
structure Frame (k : ℕ) (before edge : X → X → Prop) (blue : X → X → X → Prop) where
  label : Path → X
  ordered : ∀ {x y : Path} {a}, Split k x y a →
    before (label x) (label y) ∧ edge (label x) (label y)
  decreasing : ∀ {x y z : Path} {a b}, Split k x y a → Split k y z b →
    ThreeStamps x → ThreeStamps y → a < b → ¬blue (label x) (label y) (label z)
  gap : ∀ {x y z : Path} {a b}, Split k x y a → Split k y z b → b ≤ a →
    Gap x y a b → ¬blue (label x) (label y) (label z)
  canon : ∀ {x y z u v w : Path} {a}, Split k x y a → Split k y z a →
    Split k u v a → Split k v w a → Match a x y u v →
    blue (label x) (label y) (label z) → blue (label u) (label v) (label w)

abbrev Slot (k : ℕ) := Fin k × ℕ × ℕ

def depth (x : Slot k) : ℕ := x.1.val + 1
def row (x : Slot k) : ℕ := 2 * Nat.pair x.1.val x.2.1 + 1
def last (x : Slot k) : ℕ := 2 * Nat.pair (Nat.pair x.1.val x.2.1) x.2.2 + 2

def earlier (x y : Slot k) : Prop :=
  x.1.val < y.1.val ∨ x.1 = y.1 ∧
    (x.2.1 < y.2.1 ∨ x.2.1 = y.2.1 ∧ x.2.2 < y.2.2)

def project (x : Slot k) : Path :=
  fun p => if p = 0 then last x else if p ≤ depth x then row x else 0

lemma three_project (x : Slot k) : ThreeStamps (project x) := by
  refine ⟨0, row x, last x, ?_⟩
  intro p
  unfold project
  split_ifs <;> simp

def breakAt (x y : Slot k) : ℕ :=
  if x.1 = y.1 ∧ x.2.1 = y.2.1 then 0 else depth y

lemma depths (x : Slot k) : 0 < depth x ∧ depth x ≤ k := by
  unfold depth
  omega

lemma stamps (x : Slot k) : 0 < row x ∧ row x < last x := by
  unfold row last
  have := Nat.left_le_pair (Nat.pair x.1.val x.2.1) x.2.2
  omega

lemma valid_project (x : Slot k) : Valid (project x) := by
  have := stamps x
  intro i j hij
  unfold project
  split_ifs <;> omega

lemma level_le {x y : Slot k} (h : earlier x y) : depth x ≤ depth y := by
  unfold depth
  rcases h with h | ⟨h, _⟩ <;> omega

lemma row_lt {x y : Slot k} (h : earlier x y) (d : depth x = depth y)
    (diff : ¬(x.1 = y.1 ∧ x.2.1 = y.2.1)) : row x < row y := by
  unfold depth at d
  rcases h with h | ⟨e, h | ⟨h, _⟩⟩
  · omega
  · have := Nat.pair_lt_pair_right y.1.val h
    unfold row
    rw [e]
    omega
  · exact (diff ⟨e, h⟩).elim

lemma split_project {x y : Slot k} (h : earlier x y) :
    Split k (project x) (project y) (breakAt x y) := by
  obtain ⟨dx,bx⟩ := depths x
  obtain ⟨dy,by'⟩ := depths y
  have de := level_le h
  obtain ⟨rx,tx⟩ := stamps x
  obtain ⟨ry,ty⟩ := stamps y
  have neq : last x ≠ last y := by
    unfold last
    intro hn
    have hh : Nat.pair (Nat.pair x.1.val x.2.1) x.2.2 =
        Nat.pair (Nat.pair y.1.val y.2.1) y.2.2 := by omega
    rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at hh
    unfold earlier at h
    omega
  unfold breakAt
  split
  next eq =>
    have deq : depth x = depth y := by unfold depth; rw [eq.1]
    have req : row x = row y := by unfold row; rw [eq.1, eq.2]
    have ht : x.2.2 < y.2.2 := by unfold earlier at h; omega
    have hlt : last x < last y := by
      have := Nat.pair_lt_pair_right (Nat.pair y.1.val y.2.1) ht
      unfold last
      rw [eq.1, eq.2]
      omega
    refine ⟨valid_project x, valid_project y, by omega, ?_, ?_, ?_⟩
    · intro q hq _
      simp [project, Nat.ne_of_gt hq, deq, req]
    · simpa [project]
    · intro p q hp hq
      have : p = 0 := by omega
      have : q = 0 := by omega
      subst p q
      exact neq
  next diff =>
    have rn : row x ≠ row y := by
      intro eq
      unfold row at eq
      have heq : Nat.pair x.1.val x.2.1 = Nat.pair y.1.val y.2.1 := by omega
      rw [Nat.pair_eq_pair] at heq
      exact diff ⟨Fin.ext heq.1, heq.2⟩
    have tnr : last x ≠ row y := by unfold row last; omega
    have rnt : row x ≠ last y := by unfold row last; omega
    refine ⟨valid_project x, valid_project y, by omega, ?_, ?_, ?_⟩
    · intro q hq _
      unfold project
      split_ifs <;> omega
    · have rxy := row_lt h
      by_cases he : depth x = depth y
      · have := rxy he diff
        simp [project, Nat.ne_of_gt dy, he, this]
      · have he' : ¬depth y ≤ depth x := by omega
        simp [project, Nat.ne_of_gt dy, he', ry]
    · intro p q hp hq
      unfold project
      split_ifs <;> omega


/-- In a trial clique every vertex has a common prefix above a, then
three consecutive chunks ending at i, 0 and the end respectively.
The first chunk is empty when i=a. -/
def trial (a i d u v : ℕ) : Path :=
  fun p => if p = 0 then v else if p ≤ i then u else if p ≤ a then d else 0

lemma valid_trial {a i d u v : ℕ} (h : d < u) (e : u < v) :
    Valid (trial a i d u v) := by
  intro p q hpq
  unfold trial
  split_ifs <;> omega

/-- Three orders of the terminal and penultimate chunks that admit
arbitrarily many repetitions. The parameters are actual stamps. -/
inductive Mode where
  | forward
  | middleRev
  | bothRev
  deriving DecidableEq

def testD (s : Fin n) : ℕ := s.val + 1
def testU (m : Mode) (s : Fin n) : ℕ :=
  if m = .forward then n + s.val + 1 else 2 * n - s.val
def testV (m : Mode) (s : Fin n) : ℕ :=
  if m = .bothRev then 3 * n - s.val else 2 * n + s.val + 1

def sample (a i : ℕ) (m : Mode) (s : Fin n) : Path :=
  trial a i (testD s) (testU m s) (testV m s)

def Fits (a i : ℕ) (m : Mode) : Prop :=
  0 < i ∧ i ≤ a ∧ (m = .forward ↔ i = a)

lemma valid_sample {a i : ℕ} {m : Mode} (_f : Fits a i m) (s : Fin n) :
    Valid (sample a i m s) := by
  apply valid_trial
  · unfold testD testU
    split_ifs <;> omega
  · unfold testU testV
    split_ifs <;> omega

lemma sample_split {a i : ℕ} {m : Mode} (f : Fits a i m) (ak : a ≤ k)
    {s t : Fin n} (st : s < t) : Split k (sample a i m s) (sample a i m t) a := by
  have ss : s.val < t.val := st
  obtain ⟨ip, ia, eq⟩ := f
  refine ⟨valid_sample ⟨ip,ia,eq⟩ s, valid_sample ⟨ip,ia,eq⟩ t, ak, ?_, ?_, ?_⟩
  · intro p hp _
    unfold sample trial
    split_ifs <;> omega
  · by_cases im : i = a
    · have hm := eq.mpr im
      simp [sample, trial, testU, hm, im, show a ≠ 0 by omega, ss]
    · simp [sample, trial, testD, show a ≠ 0 by omega, show ¬ a ≤ i by omega, ss]
  · intro p q hp hq
    simp only [sample, trial, hp, hq, ite_true, testD, testU, testV]
    cases m <;> simp only [reduceCtorEq, ↓reduceIte] <;> split_ifs <;> omega

/-- The finite-clique test takes the colour of the first two paths and
the next split. There is no condition on interleavings with the third path. -/
lemma pump (F : Frame k before edge blue)
    (hblue : ¬ HasBlue n before edge blue)
    {x y z : Path} {a i : ℕ} {m : Mode}
    (xy : Split k x y a) (yz : Split k y z a) (fit : Fits a i m)
    (hmatch : ∀ s t : Fin n, s < t → Match a x y (sample a i m s) (sample a i m t)) :
    ¬ blue (F.label x) (F.label y) (F.label z) := by
  intro h
  apply hblue
  refine ⟨fun s => F.label (sample a i m s), ?_, ?_⟩
  · exact fun _ _ st => F.ordered (sample_split fit xy.level st)
  · intro s t l st tl
    exact F.canon xy yz (sample_split fit xy.level st)
      (sample_split fit xy.level tl) (hmatch s t st) h


/-- First interleaving. The whole initial segment of the first path up to
its terminal chunk precedes the second initial segment. -/
lemma match_forward {x y : Slot k}
    (lt : row x < row y) (mid : row y < last x) (en : last x < last y)
    (s t : Fin n) (st : s < t) :
    Match (depth y) (project x) (project y)
      (sample (depth y) (depth y) .forward s)
      (sample (depth y) (depth y) .forward t) := by
  have sn : s.val < t.val := st
  have hy := stamps y
  intro p q hp hq
  simp only [sample, trial, project, hp, hq, testU, testV,
    reduceCtorEq, ↓reduceIte]
  split_ifs <;> omega

/-- Remaining two interleavings. Both have the middle runs reversed. -/
lemma match_reversed {x y : Slot k} (lt : row y < row x) (mid : row x < last y)
    {m : Mode} (hm : m ≠ .forward)
    (f : m = .middleRev → last x < last y)
    (g : m = .bothRev → last y < last x)
    (s t : Fin n) (st : s < t) :
    Match (depth y) (project x) (project y)
      (sample (depth y) (depth x) m s)
      (sample (depth y) (depth x) m t) := by
  have sn : s.val < t.val := st
  have hx := stamps x
  have hy := stamps y
  intro p q hp hq
  cases m with
  | forward => contradiction
  | middleRev =>
    have := f rfl
    simp only [sample, trial, project, hp, hq, testD, testU,
      testV, reduceCtorEq, ↓reduceIte]
    split_ifs <;> omega
  | bothRev =>
    have := g rfl
    simp only [sample, trial, project, hp, hq, testD, testU,
      testV, reduceCtorEq, ↓reduceIte]
    split_ifs <;> omega

lemma equal_case (F : Frame k before edge blue)
    (hblue : ¬HasBlue n before edge blue)
    {x y z : Slot k} (h : earlier x y)
    (xy : Split k (project x) (project y) (depth y))
    (yz : Split k (project y) (project z) (depth y)) :
    ¬blue (F.label (project x)) (F.label (project y)) (F.label (project z)) := by
  by_cases gap : Gap (project x) (project y) (depth y) (depth y)
  · exact F.gap xy yz (by omega) gap
  obtain ⟨dy, _⟩ := depths y
  obtain ⟨dx, _⟩ := depths x
  have dxy := level_le h
  have hx := stamps x
  have hy := stamps y
  have ny : project y (depth y) = row y := by
    simp [project, Nat.ne_of_gt dy]
  have nx : project x (depth x) = row x := by
    simp [project, Nat.ne_of_gt dx]
  have rt := xy.apart (depth x) 0 dxy (by omega)
  have tr := xy.apart 0 (depth y) (by omega) le_rfl
  have rr := xy.apart (depth x) (depth y) dxy le_rfl
  have tt := xy.apart 0 0 (by omega) (by omega)
  rw [ny] at tr
  rw [nx] at rt
  rw [nx, ny] at rr
  change last x ≠ row y at tr
  change row x ≠ last y at rt
  change last x ≠ last y at tt
  have yr : row y < last x := by
    by_contra bad
    apply gap
    intro p hp
    left
    rw [ny]
    exact lt_of_le_of_lt (valid_project x 0 p (by omega))
      (show project x 0 < row y from show last x < row y by omega)
  have xr : row x < last y := by
    by_contra bad
    apply gap
    intro p hp
    rw [ny]
    change project x p < row y ∨ last y < project x p
    unfold project
    split_ifs <;> omega
  by_cases lt : row x < row y
  · have ls : last x < last y := by
      by_contra bad
      apply gap
      intro p hp
      rw [ny]
      change project x p < row y ∨ last y < project x p
      unfold project
      split_ifs <;> omega
    exact pump F hblue xy yz (m := .forward) (i := depth y)
      ⟨dy, le_rfl, by simp⟩ (match_forward lt yr ls)
  have rev : row y < row x := by omega
  have ne : depth x ≠ depth y := by
    intro e
    have dd := xy.first
    rw [ny, ← e, nx] at dd
    omega
  by_cases ls : last x < last y
  · exact pump F hblue xy yz (i := depth x) (m := .middleRev)
      ⟨dx, dxy, by simp [ne]⟩
      (match_reversed rev xr (by decide) (fun _ => ls) (by simp))
  · exact pump F hblue xy yz (i := depth x) (m := .bothRev)
      ⟨dx, dxy, by simp [ne]⟩
      (match_reversed rev xr (by decide) (by simp) (fun _ => by omega))


lemma projected_red (F : Frame k before edge blue)
    (hblue : ¬HasBlue n before edge blue)
    {x y z : Slot k} (h : earlier x y) (g : earlier y z) :
    ¬blue (F.label (project x)) (F.label (project y)) (F.label (project z)) := by
  have xy := split_project h
  have yz := split_project g
  by_cases dec : breakAt x y < breakAt y z
  · exact F.decreasing xy yz (three_project x) (three_project y) dec
  by_cases zero : breakAt y z = 0
  · apply F.gap xy yz (by omega)
    rw [zero]
    intro p hp
    exact Nat.lt_or_gt_of_ne (xy.apart p 0 hp (by omega))
  have byz : breakAt y z = depth z := by
    unfold breakAt at *
    split_ifs at * <;> omega
  have yx : breakAt x y ≤ depth y := by
    unfold breakAt
    split <;> omega
  have := level_le g
  have eq1 : breakAt x y = depth y := by omega
  have eq2 : breakAt y z = depth y := by omega
  rw [eq1] at xy
  rw [eq2] at yz
  exact equal_case F hblue h xy yz

/-- The explicit ordered red alternative. When before is the strict order
on X, this is an ordered copy of k consecutive blocks of type omega squared. -/
def RedBlocks (k : ℕ) (before edge : X → X → Prop) (blue : X → X → X → Prop) : Prop :=
  ∃ f : Slot k → X, (∀ x y, earlier x y → before (f x) (f y) ∧ edge (f x) (f y)) ∧
    ∀ x y z, earlier x y → earlier y z → ¬blue (f x) (f y) (f z)

/-- Conditional on the combinatorial frame, with no assumptions added
to Lean itself. -/
theorem projection (F : Frame k before edge blue) (n : ℕ) :
    RedBlocks k before edge blue ∨ HasBlue n before edge blue := by
  by_cases h : HasBlue n before edge blue
  · exact Or.inr h
  · exact Or.inl ⟨fun x => F.label (project x),
      fun _ _ xy => F.ordered (split_project xy),
      fun _ _ _ xy yz => projected_red F h xy yz⟩

#print axioms projection

end Erdos70
