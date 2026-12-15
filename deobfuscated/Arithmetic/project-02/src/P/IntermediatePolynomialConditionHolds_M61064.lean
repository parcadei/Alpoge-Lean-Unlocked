import P.CompatibleFieldSectionAdd_M53260
import P.InvariantSiegelFamily_M87830
namespace w_arith.EffectiveForm_1

theorem intermediate_polynomial_condition_holds_6 : intermediate_polynomial_condition_56 := fun hD hT h_loc_13041 _ hP hR =>
  { el := fun hC packing_degree_bound_1 hy => PolynomialAtlas.compatible_section_base_change hD hT hP hR hC packing_degree_bound_1 hy
    eq := fun hC hφ hψ => PolynomialAtlas.matrix_abs_value_section_eq hD hT hP hR hC hφ hψ
    const := fun hC ha => PolynomialAtlas.compatible_field_section_algebra_map hD hT hP hR hC ha
    gen := fun j hC => PolynomialAtlas.compatible_field_section_coordinate hD hT hP hR hC j
    add := fun hC hφ hψ => PolynomialAtlas.compatible_field_section_add hD hT h_loc_13041 hP hR hC hφ hψ
    mul := fun hC hφ hψ => PolynomialAtlas.compatible_field_section_mul hD hT h_loc_13041 hP hR hC hφ hψ
    inv := fun hC hφ => PolynomialAtlas.compatible_field_section_inv hD hT h_loc_13041 hP hR hC hφ
    graph := fun hC cartan_sum_bracket_generators he h => PolynomialAtlas.local_section_pullback_condition hD hT hP hR hC cartan_sum_bracket_generators he h
    ex := fun e hC cartan_sum_bracket_generators hb h => PolynomialAtlas.exists_local_section_with_bound hD hT hP hR hC e cartan_sum_bracket_generators hb h }

end w_arith.EffectiveForm_1

