module
public import P.Local_M12374
public import P.EffectiveBoundConditionHolds_M10341
public import P.LogHeightNatCastLeFinrankMulLog_M23685
public import P.EffectiveFormBoundMono_M85713
public import P.EffectiveFormBoundMono_M10649
public import P.EffectiveBoundOfCosetTransfer_M46050

@[expose] public section

namespace w_arith.V.EffectiveHeightBounds
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses w_arith.Variants_1.residue_model_polynomial_vector_condition.Field

theorem minpoly_bound_of_polynomial_bound (gate : effective_faltings_coset_bound) : resolution_of_theta_locus_and_coset_bound := by
  intro G G' hG hc
  have g₀ := hG.1
  have g₁ := g₀.jump_1
  have h₀ : Num_100 (jump_1 (jump_1 (jump_1 G))) := g₁.jump_1.jump_1
  have la : StableLiftFamily (jump_1 (jump_1 (jump_1 G)))^[99 ^ 0] Pol_100.EquivariantRadialContraction := fun _ h => effective_bound_condition_holds _ _ ⟨g₀, h⟩
  have scaled_observable_preserves_invariant_tensors : StableLiftFamily (jump_1 (jump_1 (jump_1 G)))^[99 ^ 0] field_coordinate_bound_for_projective_data := fun _ h => gate _ _ ⟨g₀, h⟩ hc
  have am := g₀.stable_lift_family_succ 0 fun _ h => Pol_100.intermediate_field_integrality_criterion_1 _ _ h
  have bounded_relation_complexity_of_section_coordinate := g₁.stable_lift_of_theta_locus fun _ h => Pol_100.integral_extension_property_3 _ _ h ((am.next g₀).at g₁ 0)
  have am := ((am.next g₀).next g₁).next g₁.jump_1
  have bounded_relation_complexity_of_section_coordinate := bounded_relation_complexity_of_section_coordinate.next g₁.jump_1
  have cr := h₀.stable_lift_family_succ 0 fun _ h => Pol_100.polynomial_size_integrality_bound _ _ h (am.at h₀ 0) (bounded_relation_complexity_of_section_coordinate.at h₀ 0)
  have he := h₀.stable_lift_family_succ 0 fun _ h => effective_faltings_coset_bound_holds _ _ h
  have ta := h₀.stable_lift_family_succ 0 fun _ h => effective_coset_transfer_holds _ _ h
  have chart_linear_comp_eq_transition := h₀.stable_lift_family_succ 0 fun _ h => bounded_polynomial_representation _ _ h (la.at h₀ 0)
  have exists_residue_hom := h₀.stable_lift_family_succ 1 fun _ h => lift_radial_finite_bound _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.stable_lift_family_succ 0 fun _ h => lifted_place_bound_holds _ _ h (la.at h₀ 0)
  have ge := h₀.stable_lift_family_succ 0 fun _ h => archimedean_bound_holds _ _ h (la.at h₀ 0)
  have ex := h₀.stable_lift_family_succ 0 fun _ h => lifted_absolute_estimate _ _ h (la.at h₀ 0)
  have local_congruence_of_intertwining := h₀.stable_lift_family_succ 1 fun _ h =>
    transfer_local_bound ParametricPolynomialPresentation.intermediate_field_polynomial_condition_holds_10 ParametricPolynomialPresentation.multivariate_polynomial_comparison_1 ParametricPolynomialPresentation.finite_ring_condition_holds
      (absolute_height_condition_holds_2 ParametricPolynomialPresentation.matrix_field_condition_holds) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.stable_lift_family_succ 2 fun _ h => absolute_value_field_property _ _ h (la.at h₀ 2) (local_congruence_of_intertwining.at h₀ 2) (scaled_observable_preserves_invariant_tensors.at h₀ 2)
  have transformed_chart_value := h₀.stable_lift_family_succ 0 fun _ h => lifted_local_condition_holds _ _ h (la.at h₀ 0)
  have co := h₀.stable_lift_family_succ 1 fun _ h =>
    absolute_value_bound_holds_1 (compare_integral_absolute_values FieldExtensionData.valuation_compatibility_holds_1 FieldExtensionData.integral_extension_principle)
      (FieldExtensionData.absolute_value_valuation_condition_holds_2 (FieldExtensionData.absolute_value_valuation_condition_holds_1 FieldExtensionData.valuation_compatibility_holds_1 FieldExtensionData.integral_valuation_condition_holds
        FieldExtensionData.integral_extension_condition_iterate_jump FieldExtensionData.absolute_value_valuation_condition_holds_3))
      FieldExtensionData.linear_matrix_property FieldExtensionData.integral_extension_principle _ _ h (la.at h₀ 1) (de.at h₀ 1) (transformed_chart_value.at h₀ 1)
  have eval_eq_zero_of_aeval_eq_zero_of_indep := h₀.stable_lift_family_succ 0 fun _ h => polynomial_specialization_of_lift _ _ h (la.at h₀ 0)
  exact ⟨(la.next h₀) _ hG.2, (cr.next h₀) _ hG.2, (he.next h₀) _ hG.2, (ta.next h₀) _ hG.2, (ga.next h₀) _ hG.2,
    (co.next h₀) _ hG.2, (transformed_chart_value.next h₀) _ hG.2, (chart_linear_comp_eq_transition.next h₀) _ hG.2, (exists_residue_hom.next h₀) _ hG.2, (eval_eq_zero_of_aeval_eq_zero_of_indep.next h₀) _ hG.2⟩

end w_arith.V.EffectiveHeightBounds
