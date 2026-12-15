import P.FieldCompatibilityCondition_M34928
import P.Local_M12374
import P.EffectiveBoundConditionHolds_M32890

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

theorem field_structure_criterion : field_embedding_compatibility_condition := by
  intro G h₀ hc
  have h₁ := h₀.jump_1
  have h₂ := h₁.jump_1
  let growth_duality_hypotheses_of_size_bounds := V.growth_duality
  let lattice := V.symplectic_matrix_criterion
  let witt_variable_renaming_of_polynomial_bounds := is_adapted_family.witt_variable_renaming_of_polynomial_bounds is_adapted_family.number_field_polynomial_bound_holds_6 is_adapted_family.arithmetic_polynomial_relation_holds_1
  let denominator := is_adapted_family.auxiliary_mv_polynomial is_adapted_family.number_field_polynomial_bound_holds_6
  have wi := h₀.stable_lift_family_succ 0 fun _ h => FiniteIndexData.polynomial_height_condition_verified_1 _ _ h hc
  have derivative_transformed_section := h₀.stable_lift_family_succ 0 fun _ h => FiniteIndexData.arithmetic_filtration_condition_holds _ _ h
  have al := h₀.stable_lift_family_succ 1 fun _ h => FiniteIndexData.arithmetic_degree_condition_holds growth_duality_hypotheses_of_size_bounds _ _ h (derivative_transformed_section.at h₀ 1)
  have sp := h₀.stable_lift_family_succ 0 fun _ h => FiniteIndexData.number_field_polynomial_condition_of_lift_3 _ _ h
  have sh := h₀.stable_lift_family_succ 0 fun _ h => (FiniteIndexData.polynomial_point_condition_holds_1 lattice _ _ h).2
  have st := h₁.stable_lift_of_theta_locus fun _ h => FiniteIndexData.finite_support_polynomial_bound witt_variable_renaming_of_polynomial_bounds _ _ h ((wi.next h₀).at h₁ 0)
    ((al.next h₀).at h₁ 0) ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.stable_lift_of_theta_locus fun _ h => FiniteIndexData.single_lift_of_prime _ _ h
  have ws := h₁.stable_lift_of_theta_locus fun _ h => FiniteIndexData.single_lift_constraint_holds _ _ h
  have he := h₂.stable_lift_family_succ 0 fun _ h => effective_faltings_coset_bound_holds _ _ h
  have re := h₂.stable_lift_family_succ 0 fun _ h => (FiniteIndexData.polynomial_point_condition_holds_1 lattice _ _ h).1
  have coordinate_evaluation_condition := h₂.stable_lift_family_succ 0 fun _ h => FiniteIndexData.conditional_lift_invariant_holds growth_duality_hypotheses_of_size_bounds _ _ h
  have map_tensor_action_1 := h₂.stable_lift_family_succ 1 fun _ h => FiniteIndexData.polynomial_lift _ _ h (coordinate_evaluation_condition.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have mul_idempotent_both := h₂.stable_lift_family_succ 1 fun _ h => FiniteIndexData.arithmetic_polynomial_relation_holds witt_variable_renaming_of_polynomial_bounds denominator _ _ h (re.at h₂ 1)
  have auxiliary_polynomial_substitution_1 := h₂.stable_lift_family_succ 0 fun _ h => FiniteIndexData.exists_affine_solution _ _ h
  have matrix_family_bilinear_form := h₂.stable_lift_family_succ 0 fun _ h => FiniteIndexData.polynomial_field_bound_holds growth_duality_hypotheses_of_size_bounds _ _ h (sp.at h₂ 0)
  have bounded_relation_complexity_of_section_coordinate := h₂.stable_lift_family_succ 2 fun _ h => FiniteIndexData.arithmetic_specialization denominator _ _ h (map_tensor_action_1.at h₂ 2) (mul_idempotent_both.at h₂ 2) (auxiliary_polynomial_substitution_1.at h₂ 2)
    (matrix_family_bilinear_form.at h₂ 2) (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.stable_lift_family_succ 0 fun _ h => FiniteIndexData.polynomial_size_estimate_3 _ _ h (rj.at h₂ 0)
  have bounded_aeval_int := h₂.stable_lift_family_succ 0 fun _ h => FiniteIndexData.polynomial_system_2 _ _ h
  have fd := h₂.stable_lift_family_succ 1 fun _ h => FiniteIndexData.number_field_degree_condition_holds_1 SeparatingFormFamily.augmented_substitution _ _ h (tr.at h₂ 1)
  have pf := h₂.stable_lift_family_succ 3 fun _ h => FiniteIndexData.arithmetic_predicate_lift_to_true FiniteIndexData.number_field_polynomial_condition_holds_20 _ _ h (ws.at h₂ 3) (bounded_aeval_int.at h₂ 3)
    (fd.at h₂ 3) (bounded_relation_complexity_of_section_coordinate.at h₂ 3)
  have top : StableLiftFamily (jump_1^[3] G) fun G' => FiniteIndexData.arithmetic_predicate_condition G' fun _ => True := pf.next h₂
  simpa only [← Function.iterate_add_apply] using stable_lift_iterate_jump_1 (h₀.prime_power_window_iterate_jump_1 3) top 5

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
