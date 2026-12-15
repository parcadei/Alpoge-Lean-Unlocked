import P.IsNonsingularCoordinateSystem_M17084

open w_arith.V.SchemeSetting_1

namespace w_arith.ValuedFieldExtensions_1

def number_field_extension_condition_43 : Prop := absolute_value_condition_12 → bombieri_bound_condition → CenteredValuation → polynomial_submodule_integrality_condition

def valuation_integrality_reduction_1 : Prop := absolute_value_condition_12 → weak_bombieri_lang → bombieri_bound_condition → mem_base_ring_of_valuation_tests

def finite_support_local_height_contribution : Prop := CenteredValuation → finite_projective_valuation_support

def meromorphic_valuation_of_comparison : Prop := absolute_value_condition_12 → bombieri_bound_condition → pol_104 → meromorphic_valuation_condition

def valuation_bound_of_integral_submodule : Prop := polynomial_submodule_integrality_condition → projective_coordinate_units_and_separated_basis

def extension_degree_condition : Prop := valued_field_comparison_1 → derivation_intermediate_valuation_condition → valuation_tuple_compatibility → polynomial_submodule_integrality_condition → finite_projective_valuation_support → ProjectivePresentationMap → global_valuation_bound → meromorphic_valuation_condition →
    projective_coordinate_units_and_separated_basis → transform_valuation_condition

def point_coordinates_of_common_modulus_lift : Prop := CosetPolynomialFamily → Generate_1 → affine_ratio_cover_point_coordinates

def kobayashi_chain_of_valuation_growth : Prop := CosetPolynomialFamily → ProjectiveKobayashiChain

def field_height_condition_3 : Prop := CosetPolynomialFamily → independent_ratios_iff_of_scalar_extension

def relative_height_bound : Prop := CosetPolynomialFamily → ProjectiveKobayashiChain → derivation_det_product_expansion

def arithmetic_descent_hypothesis : Prop := pol_104 → Order

def number_field_tower_condition_2 : Prop := CenteredValuation → valuation_subring_weight_dichotomy

def field_embedding_condition_3 : Prop := CenteredValuation → mem_base_ring_of_valuation_tests → affine_ratio_cover_point_coordinates → absolute_value_growth_condition → derivation_det_product_expansion → Order → valuation_subring_weight_dichotomy →
    extension_condition_for_valuations

def extension_height_bound_3 : Prop := exists_valuation_normalized_jacobian_data → CenteredValuation → ProjectiveKobayashiChain → global_height_condition_5 → pluriform_measure_transfer

def number_field_extension_condition_37 : Prop := exists_valuation_normalized_jacobian_data → valuation_extension_property_4 → relative_polynomial

def arithmetic_extension_condition_4 : Prop := valued_field_comparison_1 → valuation_tuple_compatibility → global_valuation_bound → relative_place_bound

def number_field_generation_condition_5 : Prop := valuation_tuple_compatibility → transform_valuation_condition → extension_condition_for_valuations → valued_field_extension_condition_1 → pluriform_measure_transfer → relative_polynomial → derivation_det_integral_valuation_condition

def intermediate_field_height_condition_8 : Prop := CosetPolynomialFamily → exists_valuation_normalized_jacobian_data → transform_valuation_condition → independent_ratios_iff_of_scalar_extension → extension_condition_for_valuations → pluriform_measure_transfer →
    relative_polynomial → derivation_det_integral_valuation_condition → valuation_condition_iff_differential_coordinates

def number_field_extension_condition_25 : Prop := valued_field_comparison_1 → parameter_size_condition_1 → derivation_intermediate_valuation_condition → independent_ratios_iff_of_scalar_extension → pluriform_measure_transfer → relative_polynomial →
    relative_place_bound → derivation_det_integral_valuation_condition → valuation_condition_iff_differential_coordinates → number_field_valuation_condition_27

def number_field_descent_condition_10 : Prop := CosetPolynomialFamily → CenteredValuation → intermediate_field_valuation_hypothesis

def nonsingular_coordinates_of_lift : Prop := parameter_size_condition_1 → polynomial_chart_coordinate_space → Isn_100

def rational_point_condition : Prop := affine_ratio_cover_point_coordinates → fraction_field_place_extending_evaluation → polynomial_chart_coordinate_space → number_field_generation_condition_4

def galois_compatibility_condition : Prop := derivation_intermediate_valuation_condition → Isn_100 → number_field_generation_condition_4 → finite_descent_of_polynomial_relations → intermediate_field_degree_bound_9

def field_of_definition_bound : Prop := intermediate_field_degree_bound_9 → absolute_value_valuation_compatibility_1 → projective_coordinate_specialization_formula → polynomial_image_of_admissible_values

def polynomial_estimate_reduction : Prop := valuation_condition_iff_differential_coordinates → derivation_det_integral_valuation_condition → intermediate_field_degree_bound_9 → absolute_value_valuation_compatibility_1 → projective_coordinate_specialization_formula → admissible_vector_of_finite_place_coordinates →
    number_field_polynomial_condition_27

def point_descent_condition : Prop := valuation_condition_iff_differential_coordinates → derivation_det_integral_valuation_condition → number_field_extension_condition_141

structure SmoothCenterResolutionWithNormalizedGap : Prop where
  extension_algebra_condition : valued_field_comparison_1
  PolynomialCoefficients_11 : absolute_value_condition_12
  parameters : parameter_size_condition_1
  generate : Generate_1
  ideal_valuation_condition_6 : bombieri_bound_condition
  prime_ideal_condition_3 : weak_bombieri_lang
  valuation_compatibility_12 : exists_valuation_normalized_jacobian_data
  differentials : CosetPolynomialFamily

structure ModelLiftingPrinciples : Prop where
  trdeg : derivation_intermediate_valuation_condition
  centre : valuation_tuple_compatibility
  discrete : CenteredValuation
  integral_submodule_inequalities : number_field_extension_condition_43
  mem_range_of_mem_all_dvr : valuation_integrality_reduction_1
  finiteSupport : finite_support_local_height_contribution
  restriction : ProjectivePresentationMap
  refine : global_valuation_bound
  dependent : pol_104
  base_condition_10 : meromorphic_valuation_of_comparison
  intermediate_field_condition_67 : valuation_bound_of_integral_submodule
  idempotent_fixed_of_congruence : extension_degree_condition
  exists_derivation_test_family : point_coordinates_of_common_modulus_lift
  expand : absolute_value_growth_condition
  chain : kobayashi_chain_of_valuation_growth
  adjoin_ratios_of_span : field_height_condition_3
  number_field_extension_1 : relative_height_bound
  order : arithmetic_descent_hypothesis
  intermediate_field_condition_40 : number_field_tower_condition_2
  intermediate_field_condition_80 : field_embedding_condition_3
  prime_valuation_condition_13 : valued_field_extension_condition_1
  valuation_polynomial_condition_29 : global_height_condition_5
  intermediate_field_condition_116 : extension_height_bound_3
  integer_compatibility : valuation_extension_property_4
  baseField : number_field_extension_condition_37
  subextension_condition : arithmetic_extension_condition_4
  valued_field_algebra_criterion : number_field_generation_condition_5
  number_field_valuation_condition_holds_7 : intermediate_field_height_condition_8
  valuation_condition_of_model_lifting_1 : number_field_extension_condition_25
  intermediate_field_valuation_condition_holds_6 : number_field_descent_condition_10
  ideal_condition_3 : fraction_field_place_extending_evaluation
  chart_quotient_relations : polynomial_chart_coordinate_space
  simple : nonsingular_coordinates_of_lift
  intermediate_field_compatibility_3 : rational_point_condition
  definition : finite_descent_of_polynomial_relations
  intermediate_field_condition_20 : galois_compatibility_condition
  constants : absolute_value_valuation_compatibility_1
  complex_coordinate_domain : projective_coordinate_specialization_formula
  number_field_ideal_condition_21 : admissible_vector_of_finite_place_coordinates
  intermediate_polynomial_condition_2 : intermediate_field_hypothesis_5
  transfer : HeightTransfer_1
  subfield_hypothesis : field_of_definition_bound
  integer_pair_scale : polynomial_estimate_reduction
  valued_extension_algebra : point_descent_condition

theorem empty_family_prime_condition (h : parameter_size_condition_1) {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K]
    {X : ProjectiveImageCriterion L K} {n : ℕ} (hn : HasTrdeg_1 L K n) (hX : projective_image_condition X) :
    indexed_number_field_valuation_condition (GradedEquationFamily.empty X) n :=
  ⟨hn, hX, fun j => j.elim0, fun b q hq => (h L K X n b q hn hX hq).elim fun z hz =>
    ⟨z, fun j => j.elim0, hz, fun j => j.elim0, fun j => j.elim0⟩⟩

theorem empty_family_eq_compatible_points {L K F : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra F L] (X : ProjectiveImageCriterion L K) :
    {y : Fin (X.M + 1) → F | admissible_value_vector (GradedEquationFamily.empty X) ∅ y} =
      {y | point_character_compatible X (algebraMap F L ∘ y)} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun j => j.elim0, fun j => j.elim0, fun _ _ j => j.elim0⟩⟩

theorem number_field_top_fg (F : Type) [Field F] [NumberField F] : (⊤ : IntermediateField ℚ F).FG :=
  IntermediateField.fg_of_noetherian ⊤

theorem dyadic_derivation_of_model_lifting (i : SmoothCenterResolutionWithNormalizedGap) (s : ModelLiftingPrinciples) : bombieri_lang_conjecture_12 ∧ finite_place_condition_21 ∧ finite_valuation_of_dense_admissible_vectors ∧ global_number_field_condition_2 ∧
    number_field_polynomial_condition_27 ∧ valuation_condition_iff_differential_coordinates ∧ number_field_valuation_condition_27 ∧ number_field_extension_condition_141 ∧ intermediate_field_valuation_hypothesis ∧ derivation_det_integral_valuation_condition := by
  have trdeg : derivation_intermediate_valuation_condition := s.trdeg
  have centre : valuation_tuple_compatibility := s.centre
  have discrete : CenteredValuation := s.discrete
  have integral_submodule_inequalities : polynomial_submodule_integrality_condition := s.integral_submodule_inequalities i.PolynomialCoefficients_11 i.ideal_valuation_condition_6 discrete
  have mem_range_of_mem_all_dvr : mem_base_ring_of_valuation_tests := s.mem_range_of_mem_all_dvr i.PolynomialCoefficients_11 i.prime_ideal_condition_3 i.ideal_valuation_condition_6
  have finiteSupport : finite_projective_valuation_support := s.finiteSupport discrete
  have restriction : ProjectivePresentationMap := s.restriction
  have refine : global_valuation_bound := s.refine
  have dependent : pol_104 := s.dependent
  have base_condition_10 : meromorphic_valuation_condition := s.base_condition_10 i.PolynomialCoefficients_11 i.ideal_valuation_condition_6 dependent
  have intermediate_field_condition_67 : projective_coordinate_units_and_separated_basis := s.intermediate_field_condition_67 integral_submodule_inequalities
  have idempotent_fixed_of_congruence : transform_valuation_condition := s.idempotent_fixed_of_congruence i.extension_algebra_condition trdeg centre integral_submodule_inequalities finiteSupport restriction refine base_condition_10
    intermediate_field_condition_67
  have exists_derivation_test_family : affine_ratio_cover_point_coordinates := s.exists_derivation_test_family i.differentials i.generate
  have expand : absolute_value_growth_condition := s.expand
  have chain : ProjectiveKobayashiChain := s.chain i.differentials
  have adjoin_ratios_of_span : independent_ratios_iff_of_scalar_extension := s.adjoin_ratios_of_span i.differentials
  have number_field_extension_1 : derivation_det_product_expansion := s.number_field_extension_1 i.differentials chain
  have order : Order := s.order dependent
  have intermediate_field_condition_40 : valuation_subring_weight_dichotomy := s.intermediate_field_condition_40 discrete
  have intermediate_field_condition_80 : extension_condition_for_valuations := s.intermediate_field_condition_80 discrete mem_range_of_mem_all_dvr exists_derivation_test_family expand number_field_extension_1 order
    intermediate_field_condition_40
  have prime_valuation_condition_13 : valued_field_extension_condition_1 := s.prime_valuation_condition_13
  have valuation_polynomial_condition_29 : global_height_condition_5 := s.valuation_polynomial_condition_29
  have intermediate_field_condition_116 : pluriform_measure_transfer := s.intermediate_field_condition_116 i.valuation_compatibility_12 discrete chain valuation_polynomial_condition_29
  have integer_compatibility : valuation_extension_property_4 := s.integer_compatibility
  have baseField : relative_polynomial := s.baseField i.valuation_compatibility_12 integer_compatibility
  have subextension_condition : relative_place_bound := s.subextension_condition i.extension_algebra_condition centre refine
  have valued_field_algebra_criterion : derivation_det_integral_valuation_condition := s.valued_field_algebra_criterion centre idempotent_fixed_of_congruence intermediate_field_condition_80 prime_valuation_condition_13 intermediate_field_condition_116 baseField
  have number_field_valuation_condition_holds_7 : valuation_condition_iff_differential_coordinates := s.number_field_valuation_condition_holds_7 i.differentials i.valuation_compatibility_12 idempotent_fixed_of_congruence adjoin_ratios_of_span intermediate_field_condition_80
    intermediate_field_condition_116 baseField valued_field_algebra_criterion
  have valuation_condition_of_model_lifting_1 : number_field_valuation_condition_27 := s.valuation_condition_of_model_lifting_1 i.extension_algebra_condition i.parameters trdeg adjoin_ratios_of_span
    intermediate_field_condition_116 baseField subextension_condition valued_field_algebra_criterion number_field_valuation_condition_holds_7
  have intermediate_field_valuation_condition_holds_6 : intermediate_field_valuation_hypothesis := s.intermediate_field_valuation_condition_holds_6 i.differentials discrete
  have ideal_condition_3 : fraction_field_place_extending_evaluation := s.ideal_condition_3
  have chart_quotient_relations : polynomial_chart_coordinate_space := s.chart_quotient_relations
  have simple : Isn_100 := s.simple i.parameters chart_quotient_relations
  have intermediate_field_compatibility_3 : number_field_generation_condition_4 := s.intermediate_field_compatibility_3 exists_derivation_test_family ideal_condition_3 chart_quotient_relations
  have definition : finite_descent_of_polynomial_relations := s.definition
  have intermediate_field_condition_20 : intermediate_field_degree_bound_9 := s.intermediate_field_condition_20 trdeg simple intermediate_field_compatibility_3 definition
  have constants : absolute_value_valuation_compatibility_1 := s.constants
  have complex_coordinate_domain : projective_coordinate_specialization_formula := s.complex_coordinate_domain
  have number_field_ideal_condition_21 : admissible_vector_of_finite_place_coordinates := s.number_field_ideal_condition_21
  have intermediate_polynomial_condition_2 : intermediate_field_hypothesis_5 := s.intermediate_polynomial_condition_2
  have transfer : HeightTransfer_1 := s.transfer
  have subfield_hypothesis : polynomial_image_of_admissible_values := s.subfield_hypothesis intermediate_field_condition_20 constants complex_coordinate_domain
  have integer_pair_scale : number_field_polynomial_condition_27 := s.integer_pair_scale number_field_valuation_condition_holds_7 valued_field_algebra_criterion intermediate_field_condition_20 constants complex_coordinate_domain number_field_ideal_condition_21
  have valued_extension_algebra : number_field_extension_condition_141 := s.valued_extension_algebra number_field_valuation_condition_holds_7 valued_field_algebra_criterion
  have hom_polynomial_submodule : global_number_field_condition_2 := by
    intro L K _ _ _ _ X Δ n E Y hΔ hE
    obtain ⟨-, p, -, hp, -⟩ := id hE
    obtain ⟨-, h₃⟩ := number_field_valuation_condition_holds_7 L K X Δ n hΔ
    obtain ⟨m, τ, f, hf⟩ := (h₃ E p ⟨Y⟩ hp).1 hE
    obtain ⟨G, g, hG, h_loc_23661, hfin⟩ :=
      subfield_hypothesis L K X Δ p m E Y τ f hΔ.2.1 hp ((valued_field_algebra_criterion L K X Δ n p m _ _ hΔ).1 hf)
    refine ⟨G, g, hG, h_loc_23661, fun F _ _ _ S => ?_, hfin⟩
    obtain ⟨T, -, hT⟩ := number_field_ideal_condition_21 F S
    exact (hfin F T (number_field_top_fg F)).subset fun Q ⟨hQ, y, hy, h_loc_22216⟩ => ⟨hQ, y, hT L K X Δ y hy, h_loc_22216⟩
  have dense : finite_valuation_of_dense_admissible_vectors := by
    intro L K _ _ _ _ X Δ n hΔ
    constructor
    · intro F _ _ _ S hd E _ hE
      obtain ⟨⟨Y⟩, p, hp0, hp, -⟩ := id hE
      obtain ⟨G, g, hG, h_loc_23661, hfin, -⟩ := hom_polynomial_submodule L K X Δ n E Y hΔ hE
      exact intermediate_polynomial_condition_2 L K X E Y p g G F _ hp0 hp hG h_loc_23661 (hfin F S) hd
    · intro F _ _ _ T hF hd E _ hE
      obtain ⟨⟨Y⟩, p, hp0, hp, -⟩ := id hE
      obtain ⟨G, g, hG, h_loc_23661, -, hfin⟩ := hom_polynomial_submodule L K X Δ n E Y hΔ hE
      exact intermediate_polynomial_condition_2 L K X E Y p g G F _ hp0 hp hG h_loc_23661 (hfin F T hF) hd
  refine ⟨?_, ?_, dense, hom_polynomial_submodule, integer_pair_scale, number_field_valuation_condition_holds_7, valuation_condition_of_model_lifting_1, valued_extension_algebra, intermediate_field_valuation_condition_holds_6, valued_field_algebra_criterion⟩
  · intro L K _ _ _ _ X F _ _ _ hF hd E hc hE
    obtain ⟨X', hX', -⟩ := i.extension_algebra_condition L K X
    obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
    obtain ⟨F', hF', hd'⟩ := transfer L K X X' F hF hd
    rw [← empty_family_eq_compatible_points] at hd'
    exact (dense L K X' _ n (empty_family_prime_condition i.parameters hn hX')).2 F' ∅ hF' hd' E hc (subextension_condition L K X' E hE)
  · intro L K _ _ _ _ X E Y hX hE
    obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
    obtain ⟨G, g, hG, h_loc_23661, -, hfin⟩ :=
      hom_polynomial_submodule L K X _ n E Y (empty_family_prime_condition i.parameters hn hX) (subextension_condition L K X E hE)
    exact ⟨G, g, hG, h_loc_23661, fun F _ _ _ hF => empty_family_eq_compatible_points (F := F) X ▸ hfin F ∅ hF⟩

end w_arith.ValuedFieldExtensions_1
