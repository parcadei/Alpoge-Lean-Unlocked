import P.LiftWittPolynomials_M08444

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open w_arith.E.finsupp_integer_weight_compatibility (polynomial_relation_existence_condition mv_polynomial_presentation_condition integer_specialization_conversion_condition matrix_transform_condition_1)

theorem polynomial_presentation_reduction (hH : polynomial_relation_existence_condition) (hΦ : mv_polynomial_presentation_condition) (hB : integer_specialization_conversion_condition) (hW : matrix_transform_condition_1) (h_inj_100 : is_polynomial_identity) (h_loc_1282 : has_polynomial_representation)
    (hRT : weighted_polynomial_reduction_2) (h_le_7061 : is_polynomial_composition) (h_arg_8998 : polynomial_depth_condition) (hN : packing_parameter_and_degree_bounds) (hC : weighted_polynomial_comparison) (hSc : teichmuller_scaling_eval)
    (h_ne_79 : transform_preserves_witt_evaluation) (h_loc_7879 : scaled_witt_evaluation_formula) (hE : prime_polynomial_reduction_2) (h_loc_11628 : polynomial_witness_of_weight_and_ring) : polynomial_witness_condition :=
  h_loc_11628 (hC hH hΦ (hRT hH hΦ hB hW h_inj_100 h_loc_1282) h_le_7061 h_arg_8998 hN) (hE hH hΦ hSc h_ne_79 h_loc_7879)

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
