module
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10

def iteration_bound (n : ℕ) : ℕ := (4 * n + 5) ^ 2 ^ (2 * n + 2)

def is_dedekind_bound : Prop := ∀ n s : ℕ, 1 ≤ s →
  (s.divisors.card : ℝ) ≤ iteration_bound n * (s : ℝ) ^ (1 / (2 * n + 2) : ℝ)

end w_arith.PolynomialMeasure_10
