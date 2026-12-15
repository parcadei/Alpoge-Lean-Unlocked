import P.TotalDegreeMulLeOfAddLe_M24563
import P.GeneralPosition_M55112
import P.MemRelationWitnessSubsetsIff_M21679
set_option autoImplicit false

namespace SiegelGeometry.number_field_prime_condition_16

theorem unlikely_height_bound_of_matrix_conditions (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (hB : absolute_value_hypothesis) (hC : cyclotomic_action_on_cone_values) : unlikely_intersection_height_bound_2 := geometric_reduction_of_algebraic_tower l1 exists_square_decomposition_of_quartic hB hC
theorem finite_group_of_nondegenerate_matrix (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) : zilber_pink_height_condition_3 := group_condition_of_nondegenerate_matrix l1 exists_square_decomposition_of_quartic
theorem zilber_pink_height_of_coefficient_norm (l1 : coefficientNorm_1) : elimination_zilber_pink_height_bound := differential_property_of_coeff_norm l1
theorem height_of_nondegenerate_matrix (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) : height_condition := ring_property_of_nondegenerate l1 exists_square_decomposition_of_quartic
theorem polynomial_relation_of_unlikely_height (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (h : unlikely_intersection_height_bound_2) : polynomial_growth_condition_1 := fun _ _ τ τ' u hm N hN τ₁ h₁ =>
  exists_congruent_galois_level_lift l1 exists_square_decomposition_of_quartic h τ τ' u hm N hN τ₁ h₁
theorem polynomial_growth : mv_polynomial_growth_condition_1 := fun _ => ⟨rational_shift_phase, trace_span_comparison⟩

end SiegelGeometry.number_field_prime_condition_16
