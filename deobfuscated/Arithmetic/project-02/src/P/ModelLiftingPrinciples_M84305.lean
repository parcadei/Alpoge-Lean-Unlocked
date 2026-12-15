import P.SeparatingFormFamily_M28235
import P.DifferentialExactness_M04239

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open scoped NNReal

structure ModelLiftingPrinciples : Prop where
  absolute_value_lifting : valuation_absolute_value_compatibility
  integral_presentation_affine : valuation_field_condition_4
  valuation_presentation_transfer : valuation_extension_condition_206
  valuation_extension_step : place_restriction_condition_2
  exists_valuation_extension : place_extension_condition_4
  valuation_condition_of_restriction : valuation_extension_condition_43
  valuation_extension_compatibility_2 : valuation_subfield_condition_4
  weighted_fiber_estimate : absolute_height_hypothesis_1
  weighted_fiber_transfer : valued_extension_condition_40
  fiber_valuation_comparison : place_normalization_condition_2
  modular_independence : modular_independence_condition_2
  of_weighted_fiber_estimate : valuation_comparison_condition_63
  valuation_bound_transfer : valuation_restriction_condition_64
  valuation_group_comparison : valued_subfield_condition
  valuation_comparison_step : valuation_restriction_hypothesis
  valuation_group_lifting : residue_extension_condition
  local_valuation_transfer_1 : valuation_descent_condition_16
  extension_comparison : intermediate_field_valuation_condition_67
  valuation_reduction_step : valued_extension_condition_6
  matrix_valuation_estimate_2 : residue_derivation_compat_of_growth_duality
  ideal_lifting : ideal_height_condition_10
  bounded_fiber_interpolation : valued_field_embedding_condition_1
  valuation_group_condition_1 : valuation_lifting_condition_4
  interpolation_transfer : uniformizer_existence_condition
  group_valuation_bound : valued_intermediate_field_condition_13
  interpolation_comparison : place_finiteness_condition
  interpolation_reduction : place_function_condition
  polynomial_interpolation_lift : polynomial_integrability_property
  norm_pi_eq_prod : valued_field_tower_condition
  norm_transfer : valuation_approximation_condition_8
  residue_independence_1 : modular_basis_lifting_condition
  valuation_model_construction : valued_extension_bound_4
  valuation_of_interpolation : valued_field_base_change_condition
  valuation_model_transfer : residue_extension_condition_3
  differential_matrix_model : valuation_field_extension_property
  of_differential_matrix_model : valued_subfield_condition_14
  polynomial_lifting_2 : dedekind_height_of_bounded_interpolation
  subfield_valuation_condition : valuation_interpolation_condition
  valuation_level_transfer : valuation_field_extension_1
  interpolated_valuation_bound : valued_extension_condition_4
  prime_measure_of_interpolation : valuation_field_extension_condition_1
  valuation_subgroup_condition : integral_pair_condition
  valuation_atlas_transfer : valued_subfield_assumption
  local_model_transfer : valued_extension_estimate_1
  interpolated_place_condition : valued_extension_hypothesis_4
  place_model_lifting : valued_subfield_axiom
  place_comparison : valued_extension_criterion
  place_reduction : valued_extension_property_3
  integral_place_lifting : subfield_valuation_criterion
  auxiliary_model_lifting : analytic_growth_of_normal_level_subgroup
  place_bound_of_interpolation : valuation_transfer_of_height_interpolation
  place_extension_1 : valued_extension_assertion
  local_interpolation : valued_extension_hypothesis_1
  place_valuation_transfer : valued_extension_premise
  tuple_reduction : valued_extension_statement
  tuple_compatibility_transfer : valued_extension_assumption
  geometric_condition_3 : separated_basis_arithmetic_scheme_condition
  invariant_family_estimate : valued_extension_requirement
  exists_place_for_finset : valued_extension_postulate
  finite_place_transfer : valued_extension_claim
  place_condition_transfer : valued_extension_conjecture
  interpolation_specialization : valued_germ_condition
  specialization_transfer : valuation_restriction_condition_33
  graded_coefficient_lifting : valued_extension_auxiliary_condition
  height_transfer_1 : index_block_hypothesis
  valuation_of_height_transfer : valuation_reduction_condition
  interpolation_height_bound_1 : valuation_extension_condition_8
  polynomial_model_transfer : valued_extension_main_condition
  weierstrass_model_lifting : szpiro_conjecture_condition
  tuple_interpolation : valued_extension_local_condition
  valuation_tuple_transfer : valued_extension_global_condition
  tuple_model_lifting : valued_extension_comparison_condition
  tuple_comparison : valuation_family_condition_2
  local_place_interpolation : valued_extension_reduction_condition
  global_place_interpolation : valued_extension_compatibility_condition
  valuation_restriction_condition_15 : indexed_configuration_of_discriminant_error
  group_place_transfer : valued_intermediate_field_condition_2
  group_interpolation : valued_extension_existence_condition
  group_place_bound : valued_extension_finiteness_condition
  group_model_lifting : valued_extension_bound_condition
  group_extension_transfer : valued_extension_regularity_condition

theorem polynomial_valuation_condition_holds_7 : polynomial_valuation_condition_54 := by
  intro hA hE hN L Ω F _ _ _ _ _ b hb _ X B hB hr
  obtain ⟨S, V, f, hV, hT, hw⟩ := hE L Ω F b hb X B hB hr
  obtain ⟨S', V', hV', hn, hrange, ht⟩ := hN L Ω F b S V hb hV X B f hT
  obtain ⟨sp, par, hM⟩ := hA L Ω F b S' V' hb hV' f X hn fun β hβ => (ht β hβ).elim fun a h => ⟨_, h⟩
  refine ⟨S', ⟨V', sp, par⟩, hM, fun w => ?_, fun β hβ => (ht β hβ).elim fun a h => ⟨a, h.2⟩⟩
  rw [← hw w]
  exact Set.ext_iff.1 hrange w

theorem block_evaluation_bound (s : ModelLiftingPrinciples) (hC : Bou_101) (hA : ValuationNormMeanHypotheses) : simultaneous_model_existence_condition ∧ presentation_parameter_condition ∧ compatible_valuation_reductions_exist := by
  have h_loc_23645 := s.absolute_value_lifting
  have h_loc_6801 := s.integral_presentation_affine
  have h_loc_6792 := s.valuation_presentation_transfer h_loc_23645
  have h_loc_4819 := s.valuation_extension_step h_loc_23645
  have h_loc_10950 := s.exists_valuation_extension
  have h_loc_4718 := s.valuation_condition_of_restriction
  have h_loc_5045 := s.valuation_extension_compatibility_2 h_loc_23645 h_loc_6792 h_loc_4718
  have h_loc_12862 := s.weighted_fiber_estimate h_loc_23645
  have h_loc_16666 := s.weighted_fiber_transfer h_loc_10950 h_loc_4718 h_loc_12862
  have h_loc_15604 := s.fiber_valuation_comparison h_loc_4819 h_loc_10950 h_loc_5045 h_loc_16666
  have h_loc_3424 := s.modular_independence hC h_loc_23645 h_loc_6801 h_loc_6792
  have h_loc_18656 := s.of_weighted_fiber_estimate h_loc_12862
  have h_loc_294 := s.valuation_bound_transfer h_loc_18656
  have h_loc_24758 := s.valuation_group_comparison hA h_loc_10950 h_loc_4718 h_loc_16666 h_loc_294
  have h_loc_1575 := s.valuation_comparison_step h_loc_5045 h_loc_24758
  have h_loc_6718 := s.valuation_group_lifting hA h_loc_23645 h_loc_6792 h_loc_1575
  have h_loc_18903 := s.local_valuation_transfer_1 h_loc_6792 h_loc_1575 h_loc_5045
  have h_loc_9607 := s.extension_comparison h_loc_6792 h_loc_18903 h_loc_5045
  have h_loc_2622 := s.valuation_reduction_step h_loc_23645 h_loc_6792
  have h_loc_4808 := s.matrix_valuation_estimate_2 h_loc_6792 h_loc_5045 h_loc_12862 h_loc_15604 h_loc_1575 h_loc_9607 h_loc_2622
  have h_loc_15756 := s.ideal_lifting hC h_loc_6801 h_loc_4808
  have h_loc_3307 := s.bounded_fiber_interpolation hC h_loc_6801 h_loc_6792 h_loc_5045 h_loc_12862 h_loc_15604 h_loc_6718 h_loc_15756
  have h_loc_5038 := s.valuation_group_condition_1 hA
  have h_loc_5953 := s.interpolation_transfer hC h_loc_23645 h_loc_6801 h_loc_5045
  have h_loc_12708 := s.group_valuation_bound hA h_loc_3307 h_loc_5953
  have h_loc_2394 := s.interpolation_comparison hC h_loc_23645 h_loc_6801 h_loc_6792 h_loc_18903
  have h_loc_19586 := s.interpolation_reduction hC h_loc_23645 h_loc_5953 h_loc_2394
  have h_loc_24102 := s.polynomial_interpolation_lift hC h_loc_23645 h_loc_6801 h_loc_5953 h_loc_19586
  have h_loc_9451 := s.norm_pi_eq_prod
  have h_loc_18861 := s.norm_transfer h_loc_9451
  have h_loc_1482 := s.residue_independence_1 hC h_loc_23645 h_loc_6801 h_loc_6792 h_loc_12862 h_loc_1575 h_loc_5953
  have h_loc_2423 := s.valuation_model_construction h_loc_23645 h_loc_6792 h_loc_5953 h_loc_18861 h_loc_1482
  have h_loc_19934 := s.valuation_of_interpolation hC
  have h_loc_22053 := s.valuation_model_transfer h_loc_23645
  have h_loc_16415 := s.differential_matrix_model hC h_loc_23645 h_loc_6801 h_loc_5953 h_loc_2423 h_loc_19934 h_loc_22053
  have h_loc_2315 := s.of_differential_matrix_model hC h_loc_6801 h_loc_5953 h_loc_16415
  have h_loc_23777 := s.polynomial_lifting_2 h_loc_24102
  have h_loc_587 := s.subfield_valuation_condition hC h_loc_23645 h_loc_6792 h_loc_5953 h_loc_24102 h_loc_16415 h_loc_22053
  have h_loc_11925 := s.valuation_level_transfer hC h_loc_6801 h_loc_24102 h_loc_587
  have h_loc_9282 := s.interpolated_valuation_bound hC h_loc_6801 h_loc_5953 h_loc_24102
  have h_loc_2468 := s.prime_measure_of_interpolation hC h_loc_6801 h_loc_5953 h_loc_24102
  have h_loc_13341 := s.valuation_subgroup_condition hC h_loc_5953 h_loc_24102 h_loc_16415 h_loc_23777 h_loc_11925 h_loc_2468
  have h_loc_10889 := s.valuation_atlas_transfer hC h_loc_23645 h_loc_6792 h_loc_12862 h_loc_5953 h_loc_24102 h_loc_13341
  have h_loc_8232 := s.local_model_transfer h_loc_5953
  have h_loc_19690 := s.interpolated_place_condition hC
  have h_loc_16454 := s.place_model_lifting hC h_loc_6801 h_loc_6718 h_loc_5953 h_loc_24102 h_loc_2315 h_loc_8232 h_loc_19690
  have h_loc_19024 := s.place_comparison hC h_loc_5953 h_loc_24102 h_loc_16454
  have h_le_3544 := s.place_reduction hC h_loc_5953 h_loc_24102 h_loc_19024
  have h_loc_2464 := s.integral_place_lifting hC h_loc_5953 h_loc_24102 h_le_3544
  have h_loc_23414 := s.auxiliary_model_lifting hC h_loc_5953 h_loc_24102 h_loc_10889 h_loc_19024 h_le_3544 h_loc_2464
  have h_loc_5559 := s.place_bound_of_interpolation hC
  have h_loc_17385 := s.place_extension_1 hC h_loc_5953 h_loc_5559
  have h_loc_18264 := s.local_interpolation hC h_loc_5953
  have h_loc_10357 := s.place_valuation_transfer hC h_loc_5953 h_loc_17385 h_loc_18264
  have h_loc_6686 := s.tuple_reduction h_loc_9282
  have h_loc_450 := s.tuple_compatibility_transfer h_loc_6801 h_loc_24102 h_loc_11925 h_loc_2464
  have h_loc_16887 := s.geometric_condition_3 hC h_loc_24102 h_loc_11925 h_loc_9282 h_loc_19024 h_loc_23414 h_loc_6686 h_loc_450
  have h_loc_10211 := s.invariant_family_estimate hC h_loc_6801 h_loc_4808 h_loc_5953 h_loc_12708 h_loc_19024 h_loc_10357 h_loc_16887
  have h_loc_6020 := s.exists_place_for_finset
  have h_loc_7047 := s.finite_place_transfer h_loc_23645 h_loc_6801 h_loc_6792
  have h_loc_2158 := s.place_condition_transfer h_loc_6801
  have h_loc_17522 := s.interpolation_specialization hC
  have h_loc_3915 := s.specialization_transfer hC h_loc_5953
  have h_loc_7799 := s.graded_coefficient_lifting hC h_loc_6801 h_loc_6792 h_loc_15604 h_loc_3424 h_loc_5953 h_loc_6020 h_loc_7047
    h_loc_2158 h_loc_17522 h_loc_3915
  have h_loc_14069 := s.height_transfer_1 hC h_loc_5953 h_loc_24102
  have h_loc_17871 := s.valuation_of_height_transfer hC h_loc_6801 h_loc_5953 h_loc_24102 h_loc_14069
  have h_loc_8924 := s.interpolation_height_bound_1 hC
  have h_loc_13094 := s.polynomial_model_transfer hC h_loc_5953 h_loc_24102 h_loc_10889 h_loc_8924
  have h_loc_10495 := s.weierstrass_model_lifting hC h_loc_5953 h_loc_24102 h_loc_10889 h_loc_17871 h_loc_8924 h_loc_13094
  have h_loc_980 := s.tuple_interpolation hC h_loc_24102 h_loc_11925 h_loc_8924
  have h_loc_23748 := s.valuation_tuple_transfer h_loc_24102 h_loc_16454
  have h_loc_5060 := s.tuple_model_lifting h_loc_24102 h_loc_10495 h_loc_980 h_loc_23748
  have h_loc_11705 := s.tuple_comparison h_loc_24102 h_loc_5060
  have h_loc_588 := polynomial_valuation_condition_holds_7 h_loc_10211 h_loc_7799 h_loc_11705
  have h_loc_9185 := s.local_place_interpolation hC h_loc_5953
  have h_loc_18403 := s.global_place_interpolation hC h_loc_8924
  have h_loc_7245 := s.valuation_restriction_condition_15
  have h_loc_12269 := s.group_place_transfer hA h_loc_6801 h_loc_5038
  have h_loc_20563 := s.group_interpolation hC hA h_loc_23645 h_loc_6792 h_loc_5038
  have h_loc_4321 := s.group_place_bound hA h_loc_5038
  have h_loc_15570 := s.group_model_lifting hC hA h_loc_23645 h_loc_6792 h_loc_15604 h_loc_18903 h_loc_5038 h_loc_8924 h_loc_20563
    h_loc_4321
  have h_loc_18498 := s.group_extension_transfer hA h_loc_5038 h_loc_588 h_loc_9185 h_loc_18403 h_loc_12269 h_loc_15570
  refine ⟨fun L Ω F _ _ _ _ _ _ t ht _ C => ⟨fun b => ?_, h_loc_18498 L Ω F t ht C⟩,
    fun L Ω F _ _ _ _ _ _ t ht _ X b S M hM => h_loc_9185 L Ω F b.1 (h_loc_5038 L Ω t ht b) X S M hM,
    fun L Ω F _ _ _ _ _ _ t ht b w z hw => ?_⟩
  · obtain ⟨B, hB, hr, hγ⟩ := h_loc_18403 L Ω F t ht C
    obtain ⟨S, M, hM, hw, -⟩ := h_loc_588 L Ω F b.1 (h_loc_5038 L Ω t ht b) C.X B hB hr
    exact ⟨S, M, hM, h_loc_7245 L Ω F t ht C b B S M hγ hw⟩
  · have hb := h_loc_5038 L Ω t ht b
    have hfin := (hC.divisor_degree_1 Ω F z ((h_loc_6801 L Ω F b.1 hb w z).2 hw).2.2.1).1
    refine ⟨((h_loc_5045 L Ω F b.1 hb w z hw).2.2 inferInstance).2, fun a => h_loc_4808 L Ω F b.1 hb w z a hw hfin,
      h_loc_3307 L Ω F b.1 hb w z hw, ?_⟩
    obtain ⟨S, V, e, hV, he⟩ := h_loc_3424 L Ω F b.1 hb Unit (fun _ => w) (fun _ => z)
      (fun _ _ _ => rfl) fun _ => hw
    exact ⟨S, V, hV, he⟩

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
