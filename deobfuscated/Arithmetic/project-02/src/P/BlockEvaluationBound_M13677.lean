import P.ResidueBasisLifts_M35447

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

theorem block_evaluation_bound (d : ideal_bound_predicate) (h2 : place_estimate_1) (a1 : intermediate_field_polynomial_presentation) (a2 : intermediate_field_polynomial_evaluation) (a3 : intermediate_field_polynomial_relation_15) (le_one_sub_inv_mul : polynomial_bound_of_height_interpolation)
    (h4 : intermediate_field_polynomial_generation) (h5 : intermediate_field_polynomial_elimination)
    (abv_100 : number_field_abs_extension_condition) (h7 : polynomial_extension_condition_48) (h_loc_9582 : intermediate_polynomial_condition_17) (h_loc_102 : prime_decomposition_condition_1) (hlo_156 : polynomial_condition_of_ideal_bound) (h_loc_5274 : intermediate_field_polynomial_specialization) (h12 : intermediate_field_polynomial_bound_12)
    (h13 : polynomial_extension_condition_38) (h_le_3817 : polynomial_field_hypothesis) (h_lt_190 : intermediate_field_polynomial_condition_21) (s : polynomial_descent_condition_14) (h_loc_7572 : polynomial_field_comparison) (h_le_5742 : intermediate_polynomial_condition_alias)
    (h_loc_4145 : intermediate_field_generation_2) (h_le_6587 : number_field_abs_growth_condition) (h21 : algebraic_specialization_condition_3) (h_loc_5346 : polynomial_relation_bound_1) (h23 : algebraic_specialization_condition_2)
    (h_loc_19667 : polynomial_embedding_condition_1) (h_loc_10886 : intermediate_field_polynomial_reduction_3) (h_loc_12469 : polynomial_field_extension_condition_1) (h_loc_8971 : field_polynomial_criterion_1) (c : Bou_101)
    (p : binary_polynomial_value_condition) : (Core → derivation_scalar_integrality) ∧ field_integer_condition ∧ field_integer_hypothesis :=
  have e : intermediate_equation_condition := ⟨a1 c, a2 c (a1 c), a3 c (a1 c) (a2 c (a1 c)), le_one_sub_inv_mul c d (a1 c)⟩
  ⟨fun k => h_lt_190 c p k (h2 c) e (h4 c e) (h7 e) (h_loc_102 c h_loc_9582) (hlo_156 d) (h_loc_5274 c p) (h12 c p) (h13 (h5 c d e) (abv_100 c))
      (h_le_3817 c (abv_100 c)), h_loc_7572 c p d (abv_100 c) (h7 e) (h_loc_102 c h_loc_9582) s,
    h_loc_8971 (h5 c d e) (h_loc_19667 c p d (h_loc_5274 c p) (h23 c p d (h_loc_5346 h_le_5742 h_loc_4145 (h_le_6587 c) (h21 c) s))) (h_loc_10886 c p d e (h_loc_5274 c p)) (h_loc_12469 c)⟩

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
