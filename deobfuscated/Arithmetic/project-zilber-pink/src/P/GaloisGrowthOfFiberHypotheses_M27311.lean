import P.NumberFieldPolynomialGrowthBound_M37361
import P.ExistsRightInverseMinorBound_M72383

set_option autoImplicit false
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
theorem galois_growth_of_fiber_hypotheses (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) (wt : FiniteVariableFamily) (h0 : integral_differential_tensor_lattice) (exists_congruent_lift_of_small_coordinates : differentiable_function_integral_estimate.square_corner_number_field_polynomial_condition) (al : indexed_infinite_place_condition 8) (h_arg_13969 : theta_locus_of_escaping_curve 8) :
    differentiable_function_integral_estimate.number_field_height_of_polynomial_height :=
  number_field_polynomial_growth_bound G l b.analytic_polynomial_condition_13 wt h0 (fun g M lv => ⟨_, _, (exists_congruent_lift_of_small_coordinates g M (lv.mono (by norm_num) le_rfl)).good⟩) al h_arg_13969 (exists_valuation_preserving_extension_1 G l b exists_congruent_lift_of_small_coordinates) (submodule_condition_of_graded_generators l)
end is_admissible_matrix.galois_equivariant_correspondence_growth
