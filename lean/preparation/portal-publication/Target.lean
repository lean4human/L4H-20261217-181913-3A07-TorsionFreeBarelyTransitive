import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.GroupAction.Basic

def wishpool_target_prop : Prop :=
  ∃ (G X : Type) (_ : Group G) (_ : MulAction G X),
    Infinite G ∧ Infinite X ∧
    (∀ g : G, IsOfFinOrder g → g = 1) ∧
    (∀ g h : G, (∀ x : X, g • x = h • x) → g = h) ∧
    (∀ x y : X, ∃ g : G, g • x = y) ∧
    ∀ H : Subgroup G, H ≠ ⊤ → ∀ x : X, (Set.range fun h : H => (h : G) • x).Finite