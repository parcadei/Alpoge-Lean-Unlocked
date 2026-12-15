import P.ModelHeightCondition_M51804

namespace w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition

namespace basic_arithmetic_hypothesis

theorem parameter_bound_eq (q t : ℕ) : degree_growth_parameter_bound_1 q t = 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
  simp only [degree_growth_parameter_bound_1, six_mul_shifted_parameter_product, ValuationOperatorBounds.polynomial_size_bound_add_three, ValuationOperatorBounds.polynomial_size_bound_8, ValuationOperatorBounds.add_four, ValuationOperatorBounds.polynomial_degree_growth_bound_1]
  ring

theorem linear_product_le_shifted_square (q : ℕ) : 6 * (q + 1) * (7 * q + 41) ≤ 50 * (q + 6) ^ 2 := by
  nlinarith [Nat.zero_le q]

end basic_arithmetic_hypothesis

theorem arithmetic_condition_holds_1 : basic_arithmetic_hypothesis := by
  intro d q t
  have h1 := basic_arithmetic_hypothesis.linear_product_le_shifted_square q
  have h2 : (t + 1) * (6 * (q + 1) * (7 * q + 41)) ≤ (t + 1) * (50 * (q + 6) ^ 2) :=
    Nat.mul_le_mul_left _ h1
  have h3 : q + 300 ≤ 50 * (q + 6) ^ 2 := by nlinarith [Nat.zero_le q]
  rw [degree_growth_bound_2, basic_arithmetic_hypothesis.parameter_bound_eq]
  nlinarith [h2, h3]

end w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
