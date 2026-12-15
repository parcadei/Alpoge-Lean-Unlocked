import P.IntegralMatrixHypothesesOfGrowth_M39117
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsIntertwiningMatrix_M89441
import P.ExistsPrimeLeOfDerivativeDetNotMem_M84500
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
namespace finite_scale_index.RankedValueSpace.X
theorem local_coefficients_of_trace_bounds (wei_130 : growth_subalgebra.witt_coordinate_lift_condition) (homogeneous_triple_comparison : polynomial_matrix_condition_1) (norm_lt_one_of_trace_bounds : growth_group_powers_conjugates_and_classes) : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 7)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) rational_matrix_algebra_condition_1 := finite_scale_index.RankedValueSpace.X.local_coefficient_condition.up ( local_coefficient_bound_3.mono fun e h3 _ _ _ _ _ m f =>
  let ⟨_, s⟩ := representation_mul_inv f; let ⟨v, u, t⟩ := B.exists_intertwiner_of_ad_equivariant s f.2.1 (B.mem_fixed_span_iff.1 (B.subgroup_mem_grid_at_three h3 wei_130 homogeneous_triple_comparison m))
  ⟨v, B.unipotent_le_growth_group norm_lt_one_of_trace_bounds e.hH.1 (e.hH.2.1.symm ▸ u), t.symm ▸ rfl⟩)
variable (ty : matrix_ideal_condition_2) (nat : matrix_ideal_condition_1) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) (fb : ideal_condition) (w : automorphic_norm_condition_1)
include ty nat exists_congruent_lift_of_small_coordinates fb w
theorem ideal_nat_condition : prime_ideal_lifting_condition := local_coefficient_prime_criterion (eventual_prime_determinant_bound ty nat exists_congruent_lift_of_small_coordinates fb w)
theorem prime_ideal_of_integrality (prime_ideal_compatibility_holds : ideal_matrix_condition_3) : prime_integral_condition → prime_integrality_condition → exists_transformed_differential_generators := local_prime_ideal_condition (eventual_prime_determinant_bound ty nat exists_congruent_lift_of_small_coordinates fb w) (local_coefficient_of_ideal_condition w prime_ideal_compatibility_holds)
variable (prime_ideal_criterion : prime_ideal_condition_5) (ideal_bound_of_congruent_lifts : ideal_matrix_condition_2) (prime_ideal_condition_of_lifting : subspace_weight_transfer)
include prime_ideal_criterion ideal_bound_of_congruent_lifts prime_ideal_condition_of_lifting
variable (valuation_eq_one_and_power_bound : bounded_product_prime_ideal_condition) (ideal_condition_of_translation : matrix_ideal_condition) (den : ideal_membership_condition)
include valuation_eq_one_and_power_bound ideal_condition_of_translation den
theorem prime_ideal_transfer : orbit_approximation_matrix_bounds → prime_level_condition := local_prime_integrality (local_coefficient_criterion_1 (local_coefficient_bound (eventual_prime_determinant_bound ty nat exists_congruent_lift_of_small_coordinates fb w) prime_ideal_criterion ideal_bound_of_congruent_lifts) prime_ideal_condition_of_lifting valuation_eq_one_and_power_bound ideal_condition_of_translation den)
theorem prime_ideal_of_prime_bound : orbit_approximation_matrix_bounds → prime_integral_condition → prime_integrality_condition → integral_prime_condition → prime_ideal_reduction_condition_2 := local_prime_bound (local_coefficient_criterion_1 (local_coefficient_bound (eventual_prime_determinant_bound ty nat exists_congruent_lift_of_small_coordinates fb w) prime_ideal_criterion ideal_bound_of_congruent_lifts) prime_ideal_condition_of_lifting valuation_eq_one_and_power_bound ideal_condition_of_translation den)
theorem prime_ideal_of_trace_bounds (exs : orbit_approximation_matrix_bounds) (integral_prime_property_1 : prime_integrality_condition) (prime_ideal_compatibility_holds : ideal_matrix_condition_3) (aut : growth_subalgebra.valuative_ideal_condition) (wei_130 : growth_subalgebra.witt_coordinate_lift_condition) (homogeneous_triple_comparison : polynomial_matrix_condition_1) (norm_lt_one_of_trace_bounds : growth_group_powers_conjugates_and_classes) : exists_unique_rational_box_approximation :=
  local_prime_comparison (local_coefficient_criterion_1 (local_coefficient_bound (eventual_prime_determinant_bound ty nat exists_congruent_lift_of_small_coordinates fb w) prime_ideal_criterion ideal_bound_of_congruent_lifts) prime_ideal_condition_of_lifting valuation_eq_one_and_power_bound ideal_condition_of_translation den) exs integral_prime_property_1 (local_coefficient_of_ideal_condition w prime_ideal_compatibility_holds) (local_coefficient_criterion (eventual_prime_determinant_bound ty nat exists_congruent_lift_of_small_coordinates fb w) aut) (local_coefficients_of_trace_bounds wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds)
end finite_scale_index.RankedValueSpace.X
