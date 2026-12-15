import P.EventuallyUniformGaloisEstimate_M67830
import P.FiniteBoundOfHeightAndEncoding_M46977
import P.ExistsIntermediateFieldWithIndepGenera_M87671

set_option autoImplicit false
namespace BasicConstructions_4
open PolynomialMethods PolynomialMethods.J CoreConstructions
theorem finite_index_condition_of_finite_scale (h : ArithmeticDifferentials.FiniteScaleHypotheses) : finite_index_condition_7 :=
  have o := padic_complex_valuation_partial_deriv h
  ArithmeticPolynomials_9.bounded_span_condition.finite_bound_of_height_and_encoding (canonical_heights_of_paired_core_1 o) (box_approximation_of_paired_core_1 o) (approximation_of_paired_core o) (dehomogenization_coeff_of_paired_core o) (exists_bezout_on_zero_locus o) (exists_symplectic_shift_of_paired_core o) (relative_bounds_and_relative_abc h) (finite_scale_estimate h)
theorem exists_member_of_binary_open_cover (h : ArithmeticDifferentials.FiniteScaleHypotheses) : field_coordinate_relations :=
  have o := padic_complex_valuation_partial_deriv h
  ArithmeticPolynomials_9.PolynomialCharts.exists_member_of_binary_open_cover (canonical_heights_of_paired_core_1 o) (box_approximation_of_paired_core_1 o) (dehomogenization_coeff_of_paired_core o) (exists_bezout_on_zero_locus o) (paired_core_implies_box_condition o)
end BasicConstructions_4
