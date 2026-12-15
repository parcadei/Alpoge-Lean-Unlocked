import P.ExistsBranchedFibersAndPullback_M04679
import P.DiagonalBoundSpec_M82039

namespace w_arith.NatBounds.RationalSubfield

open Corollaries_1 Corollaries_1.NumberFieldPolynomials_4 NumberField Module ArithmeticLogBounds

def rational_height_bound_2 : ℕ → ℕ → ℕ → ℕ → ℕ := arithmetic_complexity_bound_2 ramification_height_degree_bound dedekind_height_bound_3 ExplicitConstantsForm_1.degree_step_bound

def rational_field_bound : ℕ → ℕ → ℕ → ℕ → ℕ := combined_arithmetic_bound_1 ramification_height_degree_bound dedekind_height_bound_3 ExplicitConstantsForm_1.sharpConstant_1

def rational_height_bound_1 (e H d n : ℕ) : ℕ := rational_height_bound_2 e H d n + logarithmic_height_bound e H n

theorem number_field_bound_of_rational_height : uniform_field_parameter_and_growth_bound (specialized_growth_bound rational_height_bound_2) :=
  number_field_bound_of_polynomial exists_branched_fibers_and_pullback

theorem polynomial_prime_bound_of_log_height :
    eventual_primitive_prime_divisor_bound (specialized_growth_bound fun e H _ n => logarithmic_field_bound 1 1 e H n) :=
  prime_bound_of_rational_estimate (by simpa only [finrank_self, Rat.numberField_discr, Int.natAbs_one] using number_field_log_discriminant_bound ℚ)

theorem rational_diagonal_bound : uniform_integer_condition (diagonal_bound_1 rational_field_bound 2) :=
  diagonal_bound_two_spec sharp_height_bound

theorem integer_ring_diagonal_bound : field_polynomial_bound_condition_2 (diagonal_bound_1 rational_field_bound) :=
  diagonal_integer_bound sharp_height_bound

theorem polynomial_diagonal_bound : diagonal_bound_condition (diagonal_bound_1 rational_field_bound) :=
  diagonal_polynomial_bound sharp_height_bound

theorem polynomial_diagonal_estimate : auxiliary_polynomial_bound_condition (diagonal_bound_1 rational_field_bound) :=
  polynomial_estimate_of_diagonal_bound sharp_height_bound

theorem polynomial_diagonal_bound_at_three : fixed_number_field_bound (diagonal_bound_1 rational_field_bound 3) :=
  diagonal_bound_three_spec sharp_height_bound

theorem finite_metric_log_growth_bounds :
    planar_set_line_count_condition (diagonal_growth_bound_3 fun e H _ n => logarithmic_height_bound e H n) ∧
      polynomial_height_bound_condition (diagonal_growth_bound_3 fun e H _ n => logarithmic_height_bound e H n) :=
  diagonal_growth_metric_estimates toric_dedekind_corollary

theorem finite_rational_height_growth_bound : planar_counting_bound (diagonal_growth_bound_3 rational_height_bound_2) :=
  diagonal_growth_bound_spec exists_branched_fibers_and_pullback

theorem rational_diagonal_growth_properties :
    uniform_coefficient_bound_1 (diagonal_growth_bound_3 rational_height_bound_1) ∧ polynomial_bound_condition_5 (diagonal_growth_bound_3 rational_height_bound_1) ∧
      diagonal_growth_bound_condition (diagonal_growth_bound_3 rational_height_bound_1) ∧ polynomial_height_bound_condition_2 (diagonal_growth_bound_3 rational_height_bound_1) :=
  diagonal_sum_polynomial_estimates exists_branched_fibers_and_pullback toric_dedekind_corollary

theorem polynomial_scaled_diagonal_bound : nonsquare_polynomial_test_bound fun r => (r + 1) * (diagonal_bound_1 rational_field_bound r + 1) :=
  scaled_diagonal_bound sharp_height_bound

theorem finite_rational_diagonal_growth_bound : polynomial_reduction_bound_condition (diagonal_growth_bound_3 rational_height_bound_1) :=
  diagonal_sum_finite_bound exists_branched_fibers_and_pullback toric_dedekind_corollary

end w_arith.NatBounds.RationalSubfield
