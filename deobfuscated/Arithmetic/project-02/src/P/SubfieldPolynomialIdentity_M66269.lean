import P.ParameterizedFamilyPrecomp_M98405
namespace w_arith.EffectiveForm_1

theorem subfield_polynomial_identity : polynomial_adjoin_condition := fun intermediate_field_matrix_2 hD hT h_loc_13041 h_finite_24 h_loc_22298 lattice_period_condition_holds hK =>
  { toLocalSectionElimination := hK
    transcendental_place_condition := fun hC => PolynomialSubstitution_4.exists_summable_field_degree_bound h_loc_22298 hC
    zero := fun hC => PolynomialSubstitution_4.compatible_field_section_zero hT hK hC
    one := fun hC => PolynomialSubstitution_4.compatible_field_section_one hT hK hC
    nat := fun hC first_factor_relation_of_product => PolynomialSubstitution_4.compatible_section_nat_cast hT hK hC first_factor_relation_of_product
    sub := fun hC hφ hψ => PolynomialSubstitution_4.compatible_section_sub hT hK hC hφ hψ
    div := fun hC hφ hψ => PolynomialSubstitution_4.compatible_section_div hT hK hC hφ hψ
    smul := fun hC ha hφ => PolynomialSubstitution_4.compatible_field_section_smul hT hK hC ha hφ
    pow := fun hC hφ first_factor_relation_of_product => PolynomialSubstitution_4.compatible_section_pow hD hT hK h_loc_13041 hC hφ first_factor_relation_of_product
    zpow := fun hC hφ first_factor_relation_of_product => PolynomialSubstitution_4.compatible_section_pow_1 hD hT hK h_loc_13041 hC hφ first_factor_relation_of_product
    sum := fun hC blo_104 hφ => PolynomialSubstitution_4.compatible_field_section_sum hD hT hK h_loc_13041 hC blo_104 hφ
    prod := fun hC blo_104 hφ => PolynomialSubstitution_4.compatible_field_section_prod hD hT hK h_loc_13041 hC blo_104 hφ
    cont_diff_and_polynomial_of_linear_generators := fun hC packing_degree_bound_1 hφ hψ hy => PolynomialSubstitution_4.compatible_section_of_pair_family hD hT hK h_loc_13041 hC packing_degree_bound_1 hφ hψ hy
    exists_polynomial_witness := fun e hC cartan_sum_bracket_generators hb h => PolynomialSubstitution_4.analytic_section_compatibility hK e hC cartan_sum_bracket_generators hb h
    polynomial_bound_eq_2 := fun e hC cartan_sum_bracket_generators hb h => PolynomialSubstitution_4.compatible_section_pullback hD hK e hC cartan_sum_bracket_generators hb h
    aev_100 := fun hC hX hφ => PolynomialSubstitution_4.compatible_field_section_map hD hT hK h_loc_13041 h_finite_24 h_loc_22298 lattice_period_condition_holds hC hX hφ
    polynomial_matrix_witness := fun e hC cartan_sum_bracket_generators hb h => PolynomialSubstitution_4.exists_local_section_of_rank_bound hD hK intermediate_field_matrix_2 h_finite_24 e hC cartan_sum_bracket_generators hb h
    indep := fun hC blo_104 hφ => PolynomialSubstitution_4.eventually_linear_independent hD hT hK h_loc_13041 hC blo_104 hφ
    span := fun hC blo_104 hφ hψ => PolynomialSubstitution_4.eventually_mem_span hD hT hK h_loc_13041 hC blo_104 hφ hψ }

end w_arith.EffectiveForm_1

