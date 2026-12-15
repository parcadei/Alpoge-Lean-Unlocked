import P.LeExpShiftIffMulLeExp_M28144
import P.Core_M62950

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem valuation_bound_of_growth_duality : GrowthDualityHypotheses → valuation_and_linear_form_conditions := fun T =>
have h_loc_24695 : valued_matrix_condition := matrix_entry_valuation_bound
  have det_eq_schur_complement_of_one : number_field_tower_condition := matrix_integrality T.val.pole h_loc_24695
  have h_loc_6390 : matrix_valuation_bound_1 := determinant_valuation_bound T.exists_map_of_projective_relations.valuation_group_data
  have h_loc_381 : valued_matrix_condition_1 := matrix_valuation_estimate_1
  have h_loc_2317 : valued_matrix_criterion := matrix_product_valuation_bound T.exists_map_of_projective_relations.valuation_group_data h_loc_6390 h_loc_381
  have avoid : root_relation_place_condition := valuation_interpolation_condition_holds
  have absolute_value_independence_holds : graded_expansion_absolute_value_independence := matrix_valuation_finsupp_bound T
  have ideal : valuation_extension_condition := projective_vanishing_ideal T
  have mean : PlaceAveragingData := subfield_valuation_estimate_holds T ideal
  have exists_polynomial_quotients_and_remainder : local_scalar_congruence := matrix_valuation_support_bound T ideal
  have aev_100 : residue_derivation_compatible := matrix_valuation_real_bound T ideal
  have h_loc_13639 : valued_matrix_hypothesis := matrix_valuation_comparison_2 T
  have h_loc_8095 : matrix_reduction_condition := real_valuation_matrix_bound T absolute_value_independence_holds ideal aev_100 h_loc_13639
  have h_loc_19896 : matrix_lift_condition_1 := minor_valuation_condition_holds T
  have h_loc_5475 : valued_matrix_integrality_condition := inverse_valuation_condition_holds T
  have h_loc_14566 : valued_matrix_property := matrix_valuation_support_estimate T h_loc_19896 h_loc_5475
  have extend_derivation_family_1 : CompatibleResidueCoordinates := matrix_valuation_finset_bound T h_loc_19896 h_loc_5475 h_loc_14566
  have exact : BlockNormalForm := natural_field_criterion T absolute_value_independence_holds ideal mean extend_derivation_family_1
  have h_loc_3880 : valued_matrix_law := matrix_valuation_finite_estimate T
  have h_loc_10919 : tagged_map_preserves_marked_fibers_and_degree := valuation_matrix_estimate T.loc.skel
  have h_loc_1253 : matrix_valuation_criterion := matrix_valuation_finite_comparison T h_loc_10919
  have short : bounded_embedding_set := modular_independence_criterion T h_loc_3880 h_loc_1253
  have h_loc_12082 : matrix_valuation_hypothesis := matrix_valuation_criterion_1 T ideal mean
  have h_loc_188 : section_nonvanishing_under_specialization := matrix_inverse_bound_holds T
  have h_loc_20127 : matrix_valuation_comparison := matrix_valuation_lemma T absolute_value_independence_holds h_loc_12082 h_loc_188
  have h_loc_14063 : matrix_valuation_law := matrix_valuation_finset_estimate T absolute_value_independence_holds ideal
  have logarithmic_weight : rational_approximation_region := matrix_valuation_finite_bound T absolute_value_independence_holds ideal exists_polynomial_quotients_and_remainder h_loc_14063
  have combine : exists_section_with_local_order_bounds := matrix_valuation_condition_holds T avoid absolute_value_independence_holds ideal h_loc_8095 extend_derivation_family_1
  have pick : local_coordinates_polynomial_valuation_bound := valued_extension_of_finite_support T absolute_value_independence_holds h_loc_8095 combine
  have solve : polynomial_elimination_principle := polynomial_relation_of_interpolation T absolute_value_independence_holds ideal logarithmic_weight
  have finset_operator_sum : scaled_section_pair_decomposition := matrix_valuation_real_estimate T absolute_value_independence_holds ideal
  have span : Span := multivariate_polynomial_condition_holds_8 T absolute_value_independence_holds ideal pick solve finset_operator_sum
  have h_loc_4473 : graded_product_approximation := matrix_valuation_comparison_1 T absolute_value_independence_holds ideal mean exact
  have residue_point_subspace : matrix_valuation_axiom := valuation_matrix_criterion T h_loc_6390 absolute_value_independence_holds mean
  have h_loc_6998 : trace_bound_valuation_extension_condition := valuation_matrix_bound_holds T
  have h_loc_11662 : valued_matrix_bound := matrix_valuation_conclusion T det_eq_schur_complement_of_one h_loc_2317 residue_point_subspace h_loc_6998
  have scale : RationalUltrascale := binary_monomial_value T h_loc_6998
  have colon : local_height_condition := finite_absolute_value
  have wide : valued_matrix_condition_2 := exponential_bound_of_residue_coordinates T extend_derivation_family_1 h_loc_20127 h_loc_11662
  ⟨T.val.field_algebra_condition_14, h_loc_6998, finite_bound_of_valuation_estimate T h_loc_6998 wide, finite_bound_of_scale_estimate T h_loc_24695 absolute_value_independence_holds (valuation_matrix_of_block_normal_form T absolute_value_independence_holds ideal mean exact)
    short span h_loc_4473 h_loc_6998 scale colon wide⟩

end w_arith.ValuedFieldExtensions_5.Loc
