import P.ExistsMapOfAevalEqZeroIff_M30198
import P.ExistsIntertwiningCongruenceElement_M34576

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralValuations.P


theorem tower_1 (transfer_invariant_valuation_predicate : exists_adjoint_weight_projector) (integral_field_realization_norm_of_coords : weighted_residue_transform) (ge : product_locus_dimension_bound_1) (ja : polynomial_boundedness) (le : multivariate_polynomial_condition_14) (pb : frobenius_monomials_and_derivation_constants) (galois_valuation_estimate : matrix_descent_1) :
    ratio_data_of_finite_fiber_images ∧ general_type_finite_sup_condition ∧ graded_family_bound_of_height_growth ∧ independent_multiples_small_span_bound ∧ indexed_substitution_condition ∧ exists_dual_derivation_basis_3 ∧ ratio_multiplier_intermediate_valuation_condition ∧ continuous_differential_condition ∧ commuting_family_product_condition ∧ sized_presentation_condition :=
  have a := inj ge
  have b := section_of_specialization transfer_invariant_valuation_predicate integral_field_realization_norm_of_coords ge ja le
  have c := integral_valuation_of_independence ja pb
  have d := coordinate_derivative_of_simple_root c pb (homogeneous_descent_of_ratio_generation c galois_valuation_estimate)
  ⟨a, power_series_map_of_derivations a, b, derivation_frame_base_change integral_field_realization_norm_of_coords le, bounded_comparison_of_total_degree integral_field_realization_norm_of_coords le b (derivation_frame_base_change integral_field_realization_norm_of_coords le), c, homogeneous_descent_of_ratio_generation c galois_valuation_estimate, d, list_condition_of_different_bound a (power_series_map_of_derivations a) c, exists_bounded_degree_map a (power_series_map_of_derivations a) (list_condition_of_different_bound a (power_series_map_of_derivations a) c) d⟩

end finite_scale_index.IntegralValuations.P
