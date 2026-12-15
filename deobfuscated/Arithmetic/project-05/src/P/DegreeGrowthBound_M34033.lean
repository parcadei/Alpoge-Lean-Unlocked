import P.PrimeIdealBoundZero_M61731
import P.PowFourHalfSizeSubOne_M84298
import P.NumberFieldCoordinateConditions_M92926
import P.PrimitiveElementConstant_M44652
import P.HeightBoundOfDegreewiseEstimate_M26213

namespace w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition

def degree_growth_parameter_bound_1 (q t : ℕ) : ℕ := six_mul_shifted_parameter_product (ValuationOperatorBounds.polynomial_size_bound_add_three q) q t

def degree_growth_bound_5 (q t : ℕ) : ℕ := ValuationOperatorBounds.pow_four_half_size_sub_one q (degree_growth_parameter_bound_1 q t)

def degree_growth_parameter_bound (q t : ℕ) : ℕ := ValuationOperatorBounds.polynomial_complexity_bound_9 q (degree_growth_parameter_bound_1 q t)

def polynomial_complexity_bound_of_functions (d q t : ℕ) : ℕ := polynomial_complexity_bound_7 (ValuationOperatorBounds.polynomial_size_bound_add_three q) (ValuationOperatorBounds.pow_four_half_size_sub_one q) (ValuationOperatorBounds.polynomial_complexity_bound_9 q) d q t

def polynomial_matrix_block_bound (d q t : ℕ) : ℕ :=
  matrix_block_bound combined_polynomial_bound_1 E.constantZero_1 blockSize_1 (ValuationOperatorBounds.polynomial_size_bound_add_three q) (ValuationOperatorBounds.pow_four_half_size_sub_one q) (ValuationOperatorBounds.polynomial_complexity_bound_9 q) d q t

def degree_growth_bound_2 (d q t : ℕ) : ℕ := d + q + degree_growth_parameter_bound_1 q t

end w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
