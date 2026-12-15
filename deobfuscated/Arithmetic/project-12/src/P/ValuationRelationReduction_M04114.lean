import P.FieldValuedPoint_M60787

namespace w_arith.ExtValProp
open w_arith.BaseValGeom

def arithmetic_core_condition_3 : Prop := Choice → pol_109 → pol_112 → com_104 → exists_translated_frame_and_top_parameter → sub_100 → monomial_parameter_condition → valuative_field_condition_1 → GeneratedSublatticeEmbedding

theorem valuation_relation_reduction (r : Bou_100) (c : choice_of_bounded_algebraic_correspondence) (t : polynomial_valuation_hypothesis_2) (h1 : FermionicVacuumRelations box_directional_max_first_coord_eq) (h2 : FermionicVacuumRelations box_directional_base_agreement) (h3 : pol_109)
    (h4 : pol_112) (h5 : com_104) (abv_100 : FermionicVacuumRelations valuation_extension_condition_19) (h7 : FermionicVacuumRelations box_flat_of_top_and_full) (h_loc_9582 : FermionicVacuumRelations box_directional_vanishing_condition) (h_loc_102 : FermionicVacuumRelations intermediate_valuation_hypothesis_3)
    (hlo_156 : FermionicVacuumRelations sub_100) (h_lt_190 : monomial_parameter_condition) (h_loc_5274 : FermionicVacuumRelations valuative_field_condition_1) (h_le_3817 : FermionicVacuumRelations FieldValuedPoint) (g1 : valued_field_of_valuation_hypotheses) (g2 : polynomial_valuation_condition_15)
    (lift_compatibility_of_intertwining : arithmetic_core_condition_3) (level_subgroup_of_matrix_and_polynomial : wronskian_product_span_inclusion) (determinant_bounds_of_local_subgroups : logarithmic_sum_bound) : Local_1 :=
  have c := c r
  have t := t r c
  have e := g1 t (h1 r c t) (h2 r c t) h3 h4 h5
  determinant_bounds_of_local_subgroups level_subgroup_of_matrix_and_polynomial (g2 c t h3 h4 h5 e (abv_100 r c t) (h7 r c t) (h_loc_9582 r c t) (h_loc_102 r c t))
    (lift_compatibility_of_intertwining c h3 h4 h5 e (hlo_156 r c t) h_lt_190 (h_loc_5274 r c t)) (h_le_3817 r c t)

end w_arith.ExtValProp
