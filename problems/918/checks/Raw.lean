module

public import Audit918

/-! A check formulated with a binary relation and explicit palettes. -/

public section
open scoped Cardinal Ordinal
universe u

theorem Erdos918.raw :
    ∃ (V : Type u) (R : V → V → Prop) (C : Type u),
      Cardinal.mk V = Order.succ (Cardinal.aleph Ordinal.omega0) ∧
      Cardinal.mk C = Cardinal.aleph 1 ∧
      (∀ x y, R x y → R y x) ∧ (∀ x, ¬ R x x) ∧
      (∃ c : V → C, ∀ x y, R x y → c x ≠ c y) ∧
      (∀ c : V → ℕ, ∃ x y, R x y ∧ c x = c y) ∧
      ∀ W : Set V, Cardinal.mk W < Cardinal.mk V →
        ∃ c : W → ℕ, ∀ x y : W, R x.val y.val → c x ≠ c y := by
  obtain ⟨V, G, hV, hC, hn, hs⟩ := Erdos918.direct.{u}
  refine ⟨V, G.Adj, (ω₁ : Ordinal.{u}).ToType,
          ?_, ?_, fun x y h => h.symm, fun x => G.irrefl, hC, hn, ?_⟩
  · rw [Cardinal.succ_aleph, hV]
  · simp
  · intro W hW
    rw [hV, ← Cardinal.succ_aleph, Order.lt_succ_iff] at hW
    let H : G.Subgraph := (⊤ : G.Subgraph).induce W
    obtain ⟨c, hc⟩ := hs H hW
    exact ⟨c, fun x y h => hc x y ⟨x.property, y.property, h⟩⟩

#print axioms Erdos918.raw
