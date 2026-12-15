module
public import P.SliceIntersectionDimensionBound_M93978
public import P.PrimeFieldCondition_M93139

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc

def auxiliary_condition_10 : Prop := polynomial_saturation_condition_2 → ValuationOperatorBounds

def basic_hypothesis_3 : Prop :=
  w_arith.V.SeparatingFormFamily.polynomial_elimination_condition_70 → w_arith.V.SeparatingFormFamily.polynomial_lifting_property_1 → w_arith.V.SeparatingFormFamily.polynomial_parametrization_condition_1 → polynomial_fiber_hypothesis → scaled_value_mem_witt_evaluation_submodule → polynomial_relation_condition_27

def arithmetic_hypothesis_10 : Prop := dedekind_domain_extension_condition → dedekind_ideal_condition_15

def dedekind_norm_bound_of_restricted_valuation : Prop := dedekind_domain_extension_condition → root_relation_place_condition → integral_witness_of_nontrivial_galois_action → admissible_sequence_family → homogeneous_test_restricted_valuation_condition → exists_orbit_coeff_diff_valuation_one → dedekind_norm_bound

def geometric_hypothesis : Prop := padic_coeff_lower_bound_of_domain_values → domain_values_of_padic_coeff_bounds → dedekind_prime_condition_2

def analytic_hypothesis_1 : Prop :=
  domain_vector_iff_le_padic_val_rat → dedekind_domain_extension_condition → padic_coeff_lower_bound_of_domain_values → domain_values_of_padic_coeff_bounds → admissible_sequence_family → dedekind_norm_bound → dedekind_ideal_condition_15 → dedekind_prime_condition_2 → number_field_integral_estimate

def algebraic_hypothesis : Prop := dedekind_domain_extension_condition → dedekind_ideal_condition_3 → general_position_with_affine_size_bounds

def effective_bound_condition_1 : Prop := arithmetic_integral_bound → algebraic_integer_property → domain_vector_of_integral_multiple → CommonModulusApproximation_1

def reduction_hypothesis_2 : Prop := polynomial_relation_condition_27 → w_arith.V.SeparatingFormFamily.witt_splitting_of_separable_reduction → scaled_evaluation_identity_in_prime_power

def polynomial_height_of_modulus_approximation : Prop := CommonModulusApproximation_1 → number_field_integral_estimate → prime_weight_threshold_condition → domain_vector_iff_le_padic_val_rat → normalized_residue_ratio_padic_integrality

def polynomial_degree_of_modulus_approximation : Prop := CommonModulusApproximation_1 → general_position_with_affine_size_bounds → normalized_residue_ratio_abs_bound

def arithmetic_system_criterion : Prop := ValuationOperatorBounds → scaled_evaluation_identity_in_prime_power → normalized_residue_ratio_padic_integrality → normalized_residue_ratio_abs_bound → cyclotomic_coordinate_condition → integral_comparison_condition → w_arith.exists_symplectic_action_with_shift.Core.local_arithmetic_of_indexed_substitution

end w_arith.exists_symplectic_action_with_shift.Loc
