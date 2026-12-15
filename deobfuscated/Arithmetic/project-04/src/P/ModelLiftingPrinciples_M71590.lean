import P.ResidueBasisLifts_M39371
import P.GrowthDualityHypotheses_M12494

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds residue_model_polynomial_vector_condition

def compatibility_hypothesis_1 : Prop := absolute_height_condition_26 → FieldExtensionData.valuation_compatibility_with_absolute_values → FieldExtensionData.absolute_value_valuation_condition_1 → MonotoneChainCompleteness.ArithmeticValuations.global_height_condition_5 →
  ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → HeightTransfer_1.differential_point_height_condition G → log_derivative_unit_det_criterion.log_derivative_mem_valuation_subring G → valuation_tower_bound G'
def auxiliary_sum_condition : Prop := absolute_height_condition_26 → AbsoluteValueExtensionLaws → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ded_100 G →
  MonotoneChainCompleteness.ArithmeticValuations.local_jacobian_norm_lower_bound G → polynomial_submodule_integrality_condition.finite_place_valuation_bound G → vojta_approximation_condition G'
def auxiliary_product_condition : Prop := ∀ G, MonotoneChainCompleteness.number_field_local_bound_10 G → vojta_height_condition_3 G

structure ModelLiftingPrinciples : Prop where
  present : absolute_height_condition_26
  maps : valued_field_condition_11
  divisors : valuation_tower_condition_15
  power : valuation_tower_comparison
  absolute_value_extension_estimate : valuation_tower_descent
  clear : mv_polynomial_restriction
  subfield : valuation_specialization_condition_19
  space : valuation_field_condition_24
  intermediate_field_valuation_condition_70 : local_field_extension_condition
  round : valued_extension_growth_lift
  intermediate_field_valuation_bound_11 : intermediate_valuation_compatibility_3
  step : fixed_degree_log_reduction
  steps : valuation_restriction_condition_83
  small : valuation_tower_lifting
  difference_eq_sum_self_pairings : orthogonality_data_of_extension_laws
  pow_dvd_of_mem_sup_span : local_section_derivative_bound
  placewise_absolute_value_bound_holds_1 : placewise_absolute_value_bound
  frames : divisorial_derivations_of_place_bounds
  rational_family_bound : directional_estimate_of_valuation_lifting
  integral_integer_condition_4 : derivation_height_integrality
  laurent : SmallPolynomialParametrization
  scale : divisor_space_polynomial_system_condition
  cone : cone_valuation_bound_of_polynomial_system
  slice : frame_multiplier_of_cone_bound
  restrict : absolute_value_valuation_compatibility
  valuation_polynomial_spec : vojta_truncation_condition
  ultrascale_sqrt_bound : vojta_divisor_condition
  values : admissibility_core_hypothesis_1
  evaluation_at_injective_places : vojta_height_condition_1
  intermediate_number_field_2 : vojta_condition
  integral : vojta_uniformity_condition
  number_field_tower_condition_7 : vojta_effectivity_condition
  number_field_subextension_condition_9 : vojta_conjecture_2
  score : vojta_degree_condition
  height_bound_of_error_estimate : vojta_arithmetic_condition
  polynomial_coefficient_condition_58 : polynomial_elimination_condition_10
  polynomial_evaluation_condition_28 : number_field_polynomial_condition_79
  height_one_prime_over_1 : PadicPlaceEmbedding
  free : polynomial_relation_condition_11
  field : polynomial_interpolation_condition_10
  solutions : polynomial_vanishing_condition_7
  filtered_piece_le_homogeneous_image : polynomial_growth_condition_28
  model : is_defined_over_subfield
  root : polynomial_uniformity_condition_3
  polynomial_degree_condition_75 : arithmetic_polynomial_condition_33
  choice : polynomial_height_estimate_1
  polynomial_height_condition_39 : arithmetic_polynomial_condition_67
  height : number_field_polynomial_condition_165
  norm_convexity : compatibility_hypothesis_1
  submodule_exp_condition : auxiliary_sum_condition
  adelic_height : auxiliary_product_condition

structure RationalPlaceSumHypotheses (G : ℕ → ℕ) : Prop where
  exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws
  sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12
  abelian_height_galois_bound : DenseRationalPlaceSystem.extension_discriminant_place_bound
  dedekind_number_field_data : Curves_1.number_field_polynomial_degree_condition_2
  pair : StableLiftFamily G^[99 ^ 0] MonotoneChainCompleteness.ArithmeticValuations.local_jacobian_norm_lower_bound
  regular : StableLiftFamily G^[99 ^ 0] polynomial_submodule_integrality_condition.finite_place_valuation_bound
  adelic_height : StableLiftFamily G^[99 ^ 0] MonotoneChainCompleteness.number_field_local_bound_10

variable {G : ℕ → ℕ}

theorem stable_lift_family_of_lifting_principles (t : GrowthDualityHypotheses G) (e : residue_model_polynomial_vector_condition.ModelLiftingPrinciples) (p : ModelLiftingPrinciples) :
    StableLiftFamily (jump_1 (jump_1 (jump_1 (jump_1 G))))^[99 ^ 1] exists_bounded_compatible_element := by
  have h₀ := t.good
  have h₁ := h₀.jump_1
  have h₂ := h₁.jump_1
  have h₃ := h₂.jump_1
  have h₄ := h₃.jump_1
  have map_tensor_action_1 := p.maps t.dual t.ext
  have differential_system_pairing := p.divisors p.present (e.integral_valuation_condition_11 t.integral_submodule_valuation_data t.field_valuation_condition_1 t.integral_submodule_data)
    (e.valuation_integrality_bound t.field_valuation_condition_1 t.dual t.ext)
  have ul := h₀.stable_lift_family_succ 0 fun _ h => e.integral_valuation_condition_4 t.conductor _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 0) (t.generator.at h₀ 0)
  have zero_free_polydisc_iff_ring_bifiltration := h₀.stable_lift_family_succ 0 fun _ h => e.bounded_degree_values t.pole _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 0) (t.generator.at h₀ 0)
  have eventually_one_le_weighted_norm_sq := h₀.stable_lift_family_succ 0 fun _ h => e.cut _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 0)
  have cl := h₀.stable_lift_family_succ 0 fun _ h => p.clear _ _ h
  have chart_coordinate_criterion := h₀.stable_lift_family_succ 1 fun _ h => p.absolute_value_extension_estimate p.present _ _ h (ul.at h₀ 1) (zero_free_polydisc_iff_ring_bifiltration.at h₀ 1)
    (e.valuation_integrality_condition_11 t.pole _ (t.integral_extension_condition_iterate_jump.at h₀ 1)) (eventually_one_le_weighted_norm_sq.at h₀ 1)
  have sp := h₀.stable_lift_family_succ 2 fun _ h => p.space t.pole map_tensor_action_1 differential_system_pairing _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 2) (chart_coordinate_criterion.at h₀ 2) (cl.at h₀ 2)
  have transformed_chart_value := h₀.stable_lift_family_succ 0 fun _ h => p.round t.integral_submodule_data (e.valuation_integrality_condition_19 t.valuation_polynomial_data_2) _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 0)
    (t.prime_condition_change_point.at h₀ 0) (t.der_100.at h₀ 0)
  have l₁ := t.exists_bihomogeneous_coordinates.next h₀
  have fr := h₁.stable_lift_family_succ 0 fun _ h => p.norm_convexity p.present t.dual t.ext t.valuation_polynomial_condition_29 _ _ h (l₁.at h₁ 0)
    ((t.global_valuation_condition_holds_1.next h₀).at h₁ 0) (t.is_algebraic_of_is_integral_adjoin.at h₁ 0) (t.model.at h₁ 0)
  have separating_coordinates_smul := h₁.stable_lift_family_succ 1 fun _ h => p.intermediate_field_valuation_condition_70 _ _ h (l₁.at h₁ 1) ((t.global_valuation_condition_holds_1.next h₀).at h₁ 1)
    ((chart_coordinate_criterion.next h₀).at h₁ 1) (fr.at h₁ 1)
  have derivation_residue_set := h₁.stable_lift_of_theta_locus fun _ h => p.intermediate_field_valuation_bound_11 _ _ h ((transformed_chart_value.next h₀).at h₁ 0)
  have l₂ := l₁.next h₁
  have st := h₂.stable_lift_family_succ 0 fun _ h => p.step map_tensor_action_1 _ _ h (l₂.at h₂ 0) (((chart_coordinate_criterion.next h₀).next h₁).at h₂ 0)
    ((separating_coordinates_smul.next h₁).at h₂ 0) (derivation_residue_set.at h₂ 0)
  have al := h₃.stable_lift_of_theta_locus fun _ h => p.steps _ _ h ((st.next h₂).at h₃ 0)
  exact h₄.stable_lift_family_succ 0 fun _ h => p.small map_tensor_action_1 (p.power differential_system_pairing) _ _ h (((l₂.next h₂).next h₃).at h₄ 0)
    (((((cl.next h₀).next h₁).next h₂).next h₃).at h₄ 0) (((((sp.next h₀).next h₁).next h₂).next h₃).at h₄ 0)
    (al.at h₄ 0)

theorem stable_lift_double_jump (t : GrowthDualityHypotheses G) (p : ModelLiftingPrinciples) {H : ℕ → ℕ} (h₀ : Num_100 H) (le : ∀ b, G b ≤ H b)
    (q : RationalPlaceSumHypotheses H) (small : StableLiftFamily H^[99 ^ 1] exists_bounded_compatible_element) : StableLiftFamily (jump_1 (jump_1 H)) function_field_height_of_differential_exactness := by
  have up : ∀ {P}, StableLiftFamily G^[99 ^ 0] P → StableLiftFamily H^[99 ^ 0] P := fun f _ h => f _ fun b => (le b).trans (h b)
  have la := up t.exists_bihomogeneous_coordinates
  have ce := up t.global_valuation_condition_holds_1
  have ge := up t.generator
  have map_tensor_action_1 := p.maps t.dual t.ext
  have sr := p.valuation_polynomial_spec p.restrict
  have sl := p.slice map_tensor_action_1 (p.difference_eq_sum_self_pairings t.dual t.ext) p.pow_dvd_of_mem_sup_span (p.rational_family_bound map_tensor_action_1 (p.frames t.field_valuation_condition_1 t.dual p.placewise_absolute_value_bound_holds_1))
    p.integral_integer_condition_4 p.laurent p.scale (p.cone t.dual t.ext p.scale)
  have va := h₀.stable_lift_family_succ 0 fun _ h => p.values _ _ h (la.at h₀ 0)
  have cl := h₀.stable_lift_family_succ 0 fun _ h => p.clear _ _ h
  have exists_injective_matrix_extension := h₀.stable_lift_family_succ 0 fun _ h => p.subfield map_tensor_action_1 _ _ h (la.at h₀ 0) (ge.at h₀ 0)
  have subgroup_image_eq_orbit := h₀.stable_lift_family_succ 0 fun _ h => p.solutions _ _ h (la.at h₀ 0)
  have transformed_chart_value := h₀.stable_lift_family_succ 0 fun _ h => p.root _ _ h (la.at h₀ 0)
  have chart_linear_comp_eq_transition := h₀.stable_lift_family_succ 1 fun _ h => p.evaluation_at_injective_places q.exists_finsupp_finite_place_exponents _ _ h (cl.at h₀ 1) (va.at h₀ 1)
  have im := h₀.stable_lift_family_succ 1 fun _ h => p.intermediate_number_field_2 t.integral_submodule_data _ _ h (la.at h₀ 1) (va.at h₀ 1)
  have definable_formula_forall_of_reindex := h₀.stable_lift_family_succ 1 fun _ h => p.integral sr _ _ h (la.at h₀ 1) (ge.at h₀ 1) (va.at h₀ 1)
  have fa := h₀.stable_lift_family_succ 1 fun _ h => p.submodule_exp_condition p.present q.exists_finsupp_finite_place_exponents _ _ h (la.at h₀ 1) (va.at h₀ 1) (q.pair.at h₀ 1)
    (q.regular.at h₀ 1)
  have group_action_of_lie_data := h₀.stable_lift_family_succ 1 fun _ h => p.field t.dual t.ext p.height_one_prime_over_1 _ _ h (la.at h₀ 1) (ce.at h₀ 1) (va.at h₀ 1)
  have definable_of_prime_presentations := h₀.stable_lift_family_succ 1 fun _ h => p.filtered_piece_le_homogeneous_image _ _ h (la.at h₀ 1) (ce.at h₀ 1) (va.at h₀ 1) (subgroup_image_eq_orbit.at h₀ 1)
  have matrix_transform_bound_mono_1 := h₀.stable_lift_family_succ 1 fun _ h => p.polynomial_degree_condition_75 map_tensor_action_1 p.scale sl _ _ h (la.at h₀ 1) (exists_injective_matrix_extension.at h₀ 1) (transformed_chart_value.at h₀ 1)
    (small.at h₀ 1)
  have ch := h₀.stable_lift_family_succ 1 fun _ h => p.choice map_tensor_action_1 _ _ h (la.at h₀ 1) (va.at h₀ 1) (transformed_chart_value.at h₀ 1)
  have local_congruence_of_intertwining := h₀.stable_lift_family_succ 2 fun _ h => p.model p.scale _ _ h (la.at h₀ 2) (va.at h₀ 2) (group_action_of_lie_data.at h₀ 2) (definable_of_prime_presentations.at h₀ 2)
  have sf := h₀.stable_lift_family_succ 2 fun _ h => p.number_field_tower_condition_7 map_tensor_action_1 p.restrict _ _ h (la.at h₀ 2) (va.at h₀ 2) (fa.at h₀ 2)
  have sc := h₀.stable_lift_family_succ 2 fun _ h => p.score q.exists_finsupp_finite_place_exponents p.present _ _ h (va.at h₀ 2) (chart_linear_comp_eq_transition.at h₀ 2)
    (p.adelic_height _ (q.adelic_height.at h₀ 2))
  have gp := h₀.stable_lift_family_succ 3 fun _ h => p.number_field_subextension_condition_9 q.exists_finsupp_finite_place_exponents _ _ h (la.at h₀ 3) (va.at h₀ 3) (im.at h₀ 3) (definable_formula_forall_of_reindex.at h₀ 3)
    (sf.at h₀ 3)
  have exists_witness_of_auxiliary_minor := h₀.stable_lift_family_succ 4 fun _ h => p.height_bound_of_error_estimate q.exists_finsupp_finite_place_exponents map_tensor_action_1 (p.ultrascale_sqrt_bound q.sums_1 q.abelian_height_galois_bound q.dedekind_number_field_data p.restrict) _ _ h
    (chart_linear_comp_eq_transition.at h₀ 4) (fa.at h₀ 4) (gp.at h₀ 4) (sc.at h₀ 4)
  have mul_height_le_exp_of_log_height := h₀.stable_lift_family_succ 5 fun _ h => p.polynomial_height_condition_39 q.exists_finsupp_finite_place_exponents q.sums_1 _ _ h (la.at h₀ 5) (ce.at h₀ 5) (va.at h₀ 5)
    (matrix_transform_bound_mono_1.at h₀ 5) (ch.at h₀ 5) (exists_witness_of_auxiliary_minor.at h₀ 5)
  intro G' h
  refine p.height q.sums_1 (p.polynomial_coefficient_condition_58 q.sums_1 p.scale p.restrict sr) (p.polynomial_evaluation_condition_28 q.exists_finsupp_finite_place_exponents q.sums_1 p.scale p.restrict)
    _ _ h₀.jump_1 (fun g N F _ _ y hN => ?_) (local_congruence_of_intertwining _ (h₀.iterate_pow_le_jump (by norm_num))) (mul_height_le_exp_of_log_height _ (h₀.iterate_pow_le_jump (by norm_num)))
  obtain ⟨s, n, T, a, b, c, d⟩ := p.free _ h₀.jump_1 g N F y hN
  exact ⟨s, n, T, a, b, c.trans (h g), d⟩

end w_arith.PolynomialLinearAlgebra_1.Cone
