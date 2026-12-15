module
public import Q.WeightedIrreducibilityBounds_M72748
public import Mathlib.Data.Nat.Nth

@[expose] public section

namespace FiniteCombinatorics_1
open Finset FiniteModularCombinatorics
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α V P : Type} [Fintype V]
  {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {en : P → Bool → V} {n n' : P → ℕ}
  {g g' : (V → Λ → W) → E}

lemma of_indicator_ne_zero {p : Prop} (h : (algebraic_independent_of_adjoin_eq_top p : E) ≠ 0) : p := by
  simpa [algebraic_independent_of_adjoin_eq_top] using h

def GradedFractionGenerators {k : ℕ} (en : P → Bool → V) (n : P → ℕ) (y : V → P × Fin k → W) : Prop :=
  ∀ p (j : Fin k), j < n p → y (en p false) (p, j) = y (en p true) (p, j)

end
end FiniteCombinatorics_1
