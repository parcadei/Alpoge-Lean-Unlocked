module
public import P.Data_M97282

@[expose] public section

noncomputable section
namespace w_arith.Roth_1

def complex_cubic_of_int (c : Fin 4 → ℤ) : Polynomial ℂ :=
  Polynomial.C (c 0 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (c 1 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (c 2 : ℂ) * Polynomial.X + Polynomial.C (c 3 : ℂ)

def real_polynomial_exponent_condition (β first_variable_not_mem_ideal : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → binary_cubic_value_1 c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y →
    15 * (complex_cubic_of_int c).mahlerMeasure * max 1 first_variable_not_mem_ideal ≤ y →
      ((complex_cubic_of_int c).mahlerMeasure * y) ^ (-weight_threshold β) / 150 < |α - x / y|

def real_polynomial_bound_condition : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ first_variable_not_mem_ideal : ℝ, real_polynomial_exponent_condition β first_variable_not_mem_ideal

def uniform_real_polynomial_bound (first_variable_not_mem_ideal : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → real_polynomial_exponent_condition (1 / ((n : ℝ) + 1)) (first_variable_not_mem_ideal n)

end w_arith.Roth_1
