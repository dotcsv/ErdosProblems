module

public import Cross918
public import Local918
public import Tags918

/-!
# A countable colouring forces a monochromatic edge

For each row we only need a repeated colour, a distinguishing bit and an
initial segment of the row. Bounded finite patterns can all be defeated
at once by a single row from the closure lemma.
-/

@[expose] public section
noncomputable section

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal
universe u
namespace Erdos918

namespace Levels

abbrev Key := ℕ × (Σ l : ℕ, Fin l → Point.{u})

def supported (s : Finset Point.{u}) : Set Key.{u} :=
  {k | ∀ i, k.2.2 i ∈ s}

theorem key_countable (s : Finset Point.{u}) : (supported s).Countable := by
  let pack : (ℕ × (Σ l : ℕ, Fin l → ↥s)) → Key.{u} :=
    fun k => (k.1, ⟨k.2.1, fun i => (k.2.2 i).val⟩)
  refine (countable_range pack).mono ?_
  rintro ⟨j,l,t⟩ h
  exact ⟨(j,⟨l,fun i => ⟨t i, h i⟩⟩),rfl⟩

def Runs (A : Set Row.{u}) (c : Row.{u} → Ht.{u} → ℕ) (k : Key.{u}) : Set Row.{u} :=
  {a | a ∈ A ∧ (∀ i : Fin k.2.1, word a i = k.2.2 i) ∧
    (∃ p, c a p = k.1 ∧ tag p k.2.1 = false) ∧
    (∃ q, c a q = k.1 ∧ tag q k.2.1 = true)}

variable {A : Set Row.{u}}

/-- The closure property gives one record cofinal in the entire finite box
whose dimension is specified by that very record. -/
theorem cofinal_key (hA : ∀ F, ∃ a ∈ A, Hits a F) (c : Row.{u} → Ht.{u} → ℕ) :
    ∃ k : Key.{u}, Cof (Runs A c k) k.2.1 := by
  classical
  by_contra! hn
  have hb (k : Key.{u}) : ∃ d : Seq.{u}, ¬ ∃ a ∈ Runs A c k,
      ∀ j ≤ k.2.1, d j < height a j := not_forall.mp (hn k)
  choose d hd using hb
  have hu (s : Finset Point.{u}) (n : ℕ) :
      ∃ v : Level n, ∀ k ∈ supported s, d k n < v := by
    let f (k : Key.{u}) := d k n
    obtain ⟨v,hv⟩ := bound ((le_aleph0_iff_set_countable.mpr
      ((key_countable s).image f)).trans_lt (level_large n))
    exact ⟨v,fun k hk => hv _ (mem_image_of_mem f hk)⟩
  choose F hF using hu
  obtain ⟨a,ha,hit⟩ := hA F
  obtain ⟨p,q,l,hc,hp,hq⟩ := tag_pair (c a)
  let t (i : Fin l) := word a i
  let k : Key := (c a p, ⟨l,t⟩)
  have hk : a ∈ Runs A c k := ⟨ha, fun _ => rfl, ⟨p, rfl, hp⟩, ⟨q,hc.symm,hq⟩⟩
  let s := Finset.univ.image t
  have hs : (s : Set Point) ⊆ entries a := by
    intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hx
    exact word_mem a i
  have hsk : k ∈ supported s := fun i => Finset.mem_image_of_mem t (Finset.mem_univ i)
  apply hd k
  refine ⟨a, hk, ?_⟩
  intro n _
  obtain ⟨i, hi⟩ := hit s hs n
  exact ((hF s n k hsk).trans hi).trans_le (entry_le a n i)

theorem no_coloring (hA : ∀ F, ∃ a ∈ A, Hits a F) :
    ¬ Nonempty ((graph A).Coloring ℕ) := by
  classical
  rintro ⟨g⟩
  let c (a : Row.{u}) (p : Ht.{u}) : ℕ := if h : a ∈ A then g (⟨a,h⟩,p) else 0
  obtain ⟨k,hk⟩ := cofinal_key hA c
  obtain ⟨a, ⟨ha,ha',⟨p,hp,hp'⟩,-⟩, b, ⟨hb,hb',-,⟨q,hq,hq'⟩⟩, test⟩ := find_pair hk
  have step : Step (A := A) (⟨a,ha⟩,p) (⟨b,hb⟩,q) := by
    refine ⟨k.2.1, ?_, fun r hr => (ha' ⟨r,hr⟩).trans (hb' ⟨r,hr⟩).symm, test⟩
    change tag p _ ≠ tag q _
    rw [hp', hq']
    decide
  have eq := hp.trans hq.symm
  simp only [c, ha, hb, ↓reduceDIte] at eq
  exact g.valid (show (graph A).Adj (⟨a,ha⟩,p) (⟨b,hb⟩,q) from Or.inl step) eq

theorem of_rich (h : Rich.{u}) : Goal.{u} := by
  obtain ⟨A,hA,hF⟩ := h
  have hn := no_coloring hF
  have he := eq_aleph1_iff.mpr ⟨le_aleph1_iff.mp (graph_le A), hn⟩
  refine ⟨Vertex A, graph A, ?_, he, local_le A⟩
  apply le_antisymm
  · simp only [Vertex, mk_prod, Cardinal.lift_id, ht_card]
    have h1 : (ℵ₁ : Cardinal.{u}) ≤ ℵ_ (ω+1) := by rw [aleph_le_aleph]; simp
    exact (mul_le_mul' hA h1).trans_eq (mul_eq_self (aleph0_le_aleph _))
  · by_contra! hm
    rw [← succ_aleph, Order.lt_succ_iff] at hm
    have h' := local_le A univ (by simpa using hm)
    obtain ⟨f⟩ := le_aleph0_iff.mp h'
    exact hn ⟨.mk (fun v => f ⟨v,mem_univ _⟩) (fun e => f.valid (SimpleGraph.induce_adj.mpr e))⟩

end Levels

end Erdos918
