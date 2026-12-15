import P.ProjectiveImageCriterion_M76847

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

structure BoundedPolynomialPresentation : Prop where
  ring_law : unique_laurent_map_of_uniformizer
  submodule_eq_2 : mv_polynomial_absolute_value_condition_2
  root : LocalPeriodChart
  core_identity_2 : absolute_polynomial_bound
  move : PhasedCongruenceEquiv
  polynomial_linear_independence : multivariate_abs_estimate
  relation : polynomial_absolute_value_bound
  pair : Pair
  generate : Generate_1
  finite_absolute_value_bound : gap_basis_coeff_abs_bounds

structure CoreHypotheses : Prop where
  specializes_to_endomorphism_polynomial : BoundedPolynomialPresentation
  finite_set_bound_12 : number_field_size_condition
  multivariate_polynomial_condition_82 : pair_compatibility_polynomial_criterion
  exists_lift_of_jacobian_ne_zero : absolute_value_compatibility
  eq_of_coefficient_map_eq : rational_exponent_condition
  normalForm : BoundedIntegralPolynomialData
  finite_integer_condition_3 : exists_unit_multiplier_extension
  parabolic_factorization_criterion : number_field_absolute_bound
  finset_ring_eq : fixed_pair_decomposition_over_subalgebras
  extensions : place_height_condition
  model : ProjectiveImageCriterion
  exists_center_of_affine_open : valuation_compatible_subalgebra
  exists_integral_tuple_of_valuation_bounds : period_witness_condition
  finset_integral_spec : projective_image_absolute_value_bound_condition
  valuation_polynomial_spec : is_search_approximation
  integral_ideal_eq : geometrically_integrally_closed
  natural_bound_2 : global_absolute_value_estimate
  natural_index_condition_1 : absolute_value_height_comparison
  ring_identity : absolute_value_uniform_bound_1

def auxiliary_condition_1 : Prop := unique_laurent_map_of_uniformizer → mv_polynomial_absolute_value_condition_2

def compatible_ring_elements : Prop := unique_laurent_map_of_uniformizer → mv_polynomial_absolute_value_condition_2 → LocalPeriodChart

def base_change_condition : Prop := mv_polynomial_absolute_value_condition_2 → absolute_polynomial_bound

def phased_congruence_of_interpolation : Prop := mv_polynomial_absolute_value_condition_2 → absolute_polynomial_bound → PhasedCongruenceEquiv

def basis_condition : Prop := absolute_polynomial_bound → multivariate_abs_estimate

def polynomial_abs_bound_of_valuation_chain : Prop := absolute_polynomial_bound → multivariate_abs_estimate → polynomial_absolute_value_bound

def auxiliary_relation_condition : Prop := absolute_polynomial_bound → polynomial_absolute_value_bound → Pair → Generate_1

def height_bound_hypothesis : Prop := absolute_polynomial_bound → polynomial_absolute_value_bound → laurent_coeff_absolute_value_bounds → gap_basis_coeff_abs_bounds

def core_relation_condition : Prop := BoundedPolynomialPresentation → number_field_size_condition

def recursive_estimate_condition : Prop := BoundedPolynomialPresentation → number_field_size_condition → pair_compatibility_polynomial_criterion

def absolute_value_valuation_property : Prop := BoundedPolynomialPresentation → absolute_value_compatibility

def ring_structure_condition : Prop := BoundedPolynomialPresentation → number_field_size_condition → absolute_value_compatibility → rational_exponent_condition

def mv_polynomial_condition_2 : Prop := BoundedPolynomialPresentation → number_field_size_condition → BoundedIntegralPolynomialData

def normalization_condition : Prop := BoundedPolynomialPresentation → BoundedIntegralPolynomialData → exists_unit_multiplier_extension

def height_finiteness_condition : Prop := BoundedPolynomialPresentation → number_field_size_condition → pair_compatibility_polynomial_criterion → absolute_value_compatibility → BoundedIntegralPolynomialData → number_field_absolute_bound

def representation_condition_1 : Prop := BoundedPolynomialPresentation → number_field_size_condition → pair_compatibility_polynomial_criterion → rational_exponent_condition → ideal_sheaf_locus_condition → fixed_pair_decomposition_over_subalgebras

def dedekind_place_condition_1 : Prop := BoundedPolynomialPresentation → ProjectiveImageCriterion

def core_local_condition : Prop := BoundedPolynomialPresentation → number_field_size_condition → exists_unit_multiplier_extension → number_field_absolute_bound → place_height_condition → ProjectiveImageCriterion → valuation_compatible_subalgebra

def intermediate_differential_condition : Prop := BoundedPolynomialPresentation → CompactDomainData

def period_witness_of_valuation_norm_mean : Prop := BoundedPolynomialPresentation → number_field_size_condition → exists_unit_multiplier_extension → place_height_condition → ProjectiveImageCriterion → valuation_compatible_subalgebra → CompactDomainData → period_witness_condition

def uniform_lift_condition : Prop := BoundedPolynomialPresentation → projective_image_absolute_value_bound_condition

def recursive_bound_condition : Prop := BoundedPolynomialPresentation → is_search_approximation

def normalized_basis_condition : Prop := BoundedPolynomialPresentation → geometrically_integrally_closed

def auxiliary_family_condition : Prop := BoundedPolynomialPresentation → is_search_approximation → geometrically_integrally_closed → global_absolute_value_estimate

def core_global_criterion : Prop := BoundedPolynomialPresentation → BoundedIntegralPolynomialData → exists_unit_multiplier_extension → ProjectiveImageCriterion → geometrically_integrally_closed → absolute_value_height_comparison

def comparison_condition_6 : Prop := BoundedPolynomialPresentation → absolute_value_uniform_bound_1

structure ModelLiftingPrinciples : Prop where
  ring_law : unique_laurent_map_of_uniformizer
  submodule_eq_2 : auxiliary_condition_1
  root : compatible_ring_elements
  core_identity_2 : base_change_condition
  move : phased_congruence_of_interpolation
  polynomial_linear_independence : basis_condition
  relation : polynomial_abs_bound_of_valuation_chain
  pair : Pair
  polynomial_identity_eq_1 : laurent_coeff_absolute_value_bounds
  generate : auxiliary_relation_condition
  finite_absolute_value_bound : height_bound_hypothesis
  finite_set_bound_12 : core_relation_condition
  multivariate_polynomial_condition_82 : recursive_estimate_condition
  exists_lift_of_jacobian_ne_zero : absolute_value_valuation_property
  eq_of_coefficient_map_eq : ring_structure_condition
  normalForm : mv_polynomial_condition_2
  finite_integer_condition_3 : normalization_condition
  parabolic_factorization_criterion : height_finiteness_condition
  minimal_polynomial_condition : ideal_sheaf_locus_condition
  finset_ring_eq : representation_condition_1
  extensions : place_height_condition
  model : dedekind_place_condition_1
  exists_center_of_affine_open : core_local_condition
  filtered_independent_frame : intermediate_differential_condition
  exists_integral_tuple_of_valuation_bounds : period_witness_of_valuation_norm_mean
  finset_integral_spec : uniform_lift_condition
  valuation_polynomial_spec : recursive_bound_condition
  integral_ideal_eq : normalized_basis_condition
  natural_bound_2 : auxiliary_family_condition
  natural_index_condition_1 : core_global_criterion
  ring_identity : comparison_condition_6

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) : CoreHypotheses := by
  have ring_law : unique_laurent_map_of_uniformizer := s.ring_law
  have submodule_eq_2 : mv_polynomial_absolute_value_condition_2 := s.submodule_eq_2 ring_law
  have root : LocalPeriodChart := s.root ring_law submodule_eq_2
  have core_identity_2 : absolute_polynomial_bound := s.core_identity_2 submodule_eq_2
  have move : PhasedCongruenceEquiv := s.move submodule_eq_2 core_identity_2
  have polynomial_linear_independence : multivariate_abs_estimate := s.polynomial_linear_independence core_identity_2
  have relation : polynomial_absolute_value_bound := s.relation core_identity_2 polynomial_linear_independence
  have pair : Pair := s.pair
  have polynomial_identity_eq_1 : laurent_coeff_absolute_value_bounds := s.polynomial_identity_eq_1
  have generate : Generate_1 := s.generate core_identity_2 relation pair
  have finite_absolute_value_bound : gap_basis_coeff_abs_bounds := s.finite_absolute_value_bound core_identity_2 relation polynomial_identity_eq_1
  have specializes_to_endomorphism_polynomial : BoundedPolynomialPresentation :=
    ⟨ring_law, submodule_eq_2, root, core_identity_2, move, polynomial_linear_independence, relation, pair, generate, finite_absolute_value_bound⟩
  have finite_set_bound_12 : number_field_size_condition := s.finite_set_bound_12 specializes_to_endomorphism_polynomial
  have multivariate_polynomial_condition_82 : pair_compatibility_polynomial_criterion := s.multivariate_polynomial_condition_82 specializes_to_endomorphism_polynomial finite_set_bound_12
  have exists_lift_of_jacobian_ne_zero : absolute_value_compatibility := s.exists_lift_of_jacobian_ne_zero specializes_to_endomorphism_polynomial
  have eq_of_coefficient_map_eq : rational_exponent_condition := s.eq_of_coefficient_map_eq specializes_to_endomorphism_polynomial finite_set_bound_12 exists_lift_of_jacobian_ne_zero
  have normalForm : BoundedIntegralPolynomialData := s.normalForm specializes_to_endomorphism_polynomial finite_set_bound_12
  have finite_integer_condition_3 : exists_unit_multiplier_extension := s.finite_integer_condition_3 specializes_to_endomorphism_polynomial normalForm
  have parabolic_factorization_criterion : number_field_absolute_bound := s.parabolic_factorization_criterion
    specializes_to_endomorphism_polynomial finite_set_bound_12 multivariate_polynomial_condition_82 exists_lift_of_jacobian_ne_zero normalForm
  have minimal_polynomial_condition : ideal_sheaf_locus_condition := s.minimal_polynomial_condition
  have finset_ring_eq : fixed_pair_decomposition_over_subalgebras := s.finset_ring_eq
    specializes_to_endomorphism_polynomial finite_set_bound_12 multivariate_polynomial_condition_82 eq_of_coefficient_map_eq minimal_polynomial_condition
  have extensions : place_height_condition := s.extensions
  have model : ProjectiveImageCriterion := s.model specializes_to_endomorphism_polynomial
  have exists_center_of_affine_open : valuation_compatible_subalgebra := s.exists_center_of_affine_open
    specializes_to_endomorphism_polynomial finite_set_bound_12 finite_integer_condition_3 parabolic_factorization_criterion extensions model
  have filtered_independent_frame : CompactDomainData := s.filtered_independent_frame specializes_to_endomorphism_polynomial
  have exists_integral_tuple_of_valuation_bounds : period_witness_condition := s.exists_integral_tuple_of_valuation_bounds
    specializes_to_endomorphism_polynomial finite_set_bound_12 finite_integer_condition_3 extensions model exists_center_of_affine_open filtered_independent_frame
  have finset_integral_spec : projective_image_absolute_value_bound_condition := s.finset_integral_spec specializes_to_endomorphism_polynomial
  have valuation_polynomial_spec : is_search_approximation := s.valuation_polynomial_spec specializes_to_endomorphism_polynomial
  have integral_ideal_eq : geometrically_integrally_closed := s.integral_ideal_eq specializes_to_endomorphism_polynomial
  have natural_bound_2 : global_absolute_value_estimate := s.natural_bound_2 specializes_to_endomorphism_polynomial valuation_polynomial_spec integral_ideal_eq
  have natural_index_condition_1 : absolute_value_height_comparison := s.natural_index_condition_1
    specializes_to_endomorphism_polynomial normalForm finite_integer_condition_3 model integral_ideal_eq
  have ring_identity : absolute_value_uniform_bound_1 := s.ring_identity specializes_to_endomorphism_polynomial
  have cells : CoreHypotheses :=
    ⟨specializes_to_endomorphism_polynomial, finite_set_bound_12, multivariate_polynomial_condition_82, exists_lift_of_jacobian_ne_zero, eq_of_coefficient_map_eq, normalForm, finite_integer_condition_3, parabolic_factorization_criterion, finset_ring_eq, extensions,
      model, exists_center_of_affine_open, exists_integral_tuple_of_valuation_bounds, finset_integral_spec, valuation_polynomial_spec, integral_ideal_eq, natural_bound_2, natural_index_condition_1, ring_identity⟩
  exact cells

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
