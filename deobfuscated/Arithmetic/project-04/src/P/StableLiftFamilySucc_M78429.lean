module
public import P.Jump_M35996
public import P.AdmissibleMultiIndex_M34581
public import P.NumberFieldPolynomialCondition_M04412

@[expose] public section

namespace w_arith.V.EffectiveForm_1
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem StableLiftFamily.at {i : ℕ} (h : StableLiftFamily G^[99 ^ i] P) (hG : Num_100 G) (j : ℕ) (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.polynomial_cost_le_iterate hij)

theorem StableLiftFamily.next {i : ℕ} (h : StableLiftFamily G^[99 ^ i] P) (hG : Num_100 G) (hi : i ≤ 99 := by norm_num) :
    StableLiftFamily (jump_1 G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.iterate_pow_le_jump hi b).trans (h' b)

theorem Num_100.stable_lift_family_succ (hG : Num_100 G) (i : ℕ) (h : ∀ G', Lift G^[99 ^ i] G' → P G') : StableLiftFamily G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.lift_iterate_of_prime_power_window i h')

theorem Num_100.stable_lift_of_theta_locus (hG : Num_100 G) (h : ∀ G', theta_locus_at 1 G^[99 ^ 0] G' → P G') : StableLiftFamily (EffectiveForm_1.jump_1 G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

open Pol_100 in
theorem integral_intermediate_field_condition_holds : integral_intermediate_field_condition_4 := by
  intro alg_size_arithmetic exists_bounded_rational_representation count dependent relative root base cramer above quot span simple deriv norm relation h_arg_11056 etale
    normal minpoly integral exists_relation_nonzero_mod_residue G G' hG
  have h₀ := hG.1
  have h₁ := h₀.jump_1
  have h₂ := h₁.jump_1
  have am := h₀.stable_lift_family_succ 0 fun _ h => alg_size_arithmetic _ _ h
  have co := h₀.stable_lift_family_succ 0 fun _ h => count _ _ h
  have de := h₀.stable_lift_family_succ 1 fun _ h => dependent _ _ h (am.at h₀ 1) (co.at h₀ 1)
  have exists_invariant_of_bounded_degree := h₀.stable_lift_family_succ 2 fun _ h => relative _ _ h (de.at h₀ 2)
  have bounded_relation_complexity_of_section_coordinate := h₁.stable_lift_of_theta_locus fun _ h => exists_bounded_rational_representation _ _ h ((am.next h₀).at h₁ 0)
  have no := h₁.stable_lift_of_theta_locus fun _ h => normal _ _ h ((am.next h₀).at h₁ 0) ((exists_invariant_of_bounded_degree.next h₀).at h₁ 0)
  replace am := (am.next h₀).next h₁
  replace co := (co.next h₀).next h₁
  replace de := (de.next h₀).next h₁
  replace exists_invariant_of_bounded_degree := (exists_invariant_of_bounded_degree.next h₀).next h₁
  have transformed_chart_value := h₂.stable_lift_family_succ 0 fun _ h => root _ _ h
  have bounded_aeval_int := h₂.stable_lift_family_succ 1 fun _ h => base _ _ h (transformed_chart_value.at h₂ 1)
  have cr := h₂.stable_lift_family_succ 0 fun _ h => cramer _ _ h (am.at h₂ 0) (bounded_relation_complexity_of_section_coordinate.at h₂ 0)
  have norm_bound_operator_action := h₂.stable_lift_family_succ 1 fun _ h => above _ _ h (am.at h₂ 1) (cr.at h₂ 1)
  have le_pow_of_exponent_le := h₂.stable_lift_family_succ 2 fun _ h => quot _ _ h (bounded_relation_complexity_of_section_coordinate.at h₂ 2) (de.at h₂ 2) (bounded_aeval_int.at h₂ 2) (norm_bound_operator_action.at h₂ 2)
  have sp := h₂.stable_lift_family_succ 3 fun _ h =>
    span _ _ h (am.at h₂ 3) (bounded_relation_complexity_of_section_coordinate.at h₂ 3) (de.at h₂ 3) (cr.at h₂ 3) (norm_bound_operator_action.at h₂ 3) (le_pow_of_exponent_le.at h₂ 3)
  have is_term_sum := h₂.stable_lift_family_succ 0 fun _ h => simple _ _ h
  have exists_monic_division_degree_bound := h₂.stable_lift_family_succ 1 fun _ h => deriv _ _ h (am.at h₂ 1) (bounded_relation_complexity_of_section_coordinate.at h₂ 1) (is_term_sum.at h₂ 1)
  have nm := h₂.stable_lift_family_succ 0 fun _ h => norm _ _ h (bounded_relation_complexity_of_section_coordinate.at h₂ 0)
  have re := h₂.stable_lift_family_succ 0 fun _ h => relation _ _ h (co.at h₂ 0)
  have exists_unique_adic_variable_lift := h₂.stable_lift_family_succ 1 fun _ h => etale _ _ h h_arg_11056 (re.at h₂ 1)
  have it := h₂.stable_lift_family_succ 4 fun _ h => integral _ _ h minpoly (bounded_relation_complexity_of_section_coordinate.at h₂ 4) (exists_invariant_of_bounded_degree.at h₂ 4) (sp.at h₂ 4) (no.at h₂ 4)
  have pr := h₂.stable_lift_family_succ 0 fun _ h => exists_relation_nonzero_mod_residue _ _ h (bounded_relation_complexity_of_section_coordinate.at h₂ 0) (exists_invariant_of_bounded_degree.at h₂ 0)
  exact ⟨(am.next h₂) _ hG.2, (bounded_relation_complexity_of_section_coordinate.next h₂) _ hG.2, (de.next h₂) _ hG.2, (exists_invariant_of_bounded_degree.next h₂) _ hG.2, (le_pow_of_exponent_le.next h₂) _ hG.2,
    (sp.next h₂) _ hG.2, (is_term_sum.next h₂) _ hG.2, (exists_monic_division_degree_bound.next h₂) _ hG.2, (nm.next h₂) _ hG.2, (exists_unique_adic_variable_lift.next h₂) _ hG.2,
    (it.next h₂) _ hG.2, (pr.next h₂) _ hG.2⟩

open FiniteIndexData in
theorem taylor_congruence_integrality_transfer (growth_duality_hypotheses_of_size_bounds : exists_symplectic_action_with_shift.cartier_image_condition.GrowthDualityHypotheses) (lattice : exists_symplectic_action_with_shift.Core.matrix_determinant_condition)
    (witt_variable_renaming_of_polynomial_bounds : is_adapted_family.witt_variable_renaming_condition) (denominator : is_adapted_family.bounded_common_denominator) (tangent_finrank_eq_trdeg_of_adjoin_eq_top : SeparatingFormFamily.FieldTuple)
    (fixed : local_taylor_congruence.support_coeff_mem_filtration) (local_taylor_congruence_1 : local_taylor_congruence.intermediate_field_integrality_condition) (clear : local_taylor_congruence.mv_polynomial_degree_condition_3) (h_arg_6297 : ArithmeticReduction.exists_filtered_etale_chart_at_succ)
    (padic_matrix_local_exactness : ∀ (p : ℕ) [Fact p.Prime], exists_symplectic_action_with_shift.DifferentialExactness.comparison_map_specialization_condition p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) (choice : ArithmeticReduction.archimedean_bound_4)
    (height : effective_coset_bound_of_lift) (wide : polynomial_field_of_lift_and_coset_bound) (exists_supported_symplectic_reduction : arithmetic_filtration_condition) (algebra : arithmetic_polynomial_condition_of_lift)
    (exi_118 : number_field_polynomial_condition_of_lift_1) (integer_ring_data : polynomial_bounds_of_lift_and_determinant) (model_lifting_principles_1 : polynomial_criterion_of_finite_index_lift)
    (witt_bound_of_growth_duality : conditional_lift_invariant) (bounded_representation_of_valuation_tests : polynomial_lift_condition) (merge : polynomial_condition_of_effective_lift) (presentation_relation : has_affine_solution)
    (input : polynomial_field_bound) (holomorphic_family_compact_estimate : polynomial_specialization_condition_4) (exists_nonsingular_derivative_matrix : single_lift_condition) (trace : arithmetic_degree_of_lift)
    (weights : single_lift_constraint) (base : field_polynomial_bound_of_lift) (submodule_descent : coefficient_condition_of_lift_and_degree) (lifts : number_field_polynomial_condition_4)
    (cover : number_field_polynomial_condition_21) (witt_polynomial_lift_2 : polynomial_lift_criterion) (taylor : iterated_lift_condition)
    (effective_form_of_lift : single_step_lift_bound) (family : paired_lift_criterion) (exists_universal_chart_overlap : lift_target_condition)
    (classes : polynomial_lift_invariant) (count : number_field_polynomial_bound_of_lift) (filtered_piece_le_homogeneous_image : arithmetic_vanishing_of_lift_and_relation) (formula : lift_polynomial_constraints)
    (gate : number_field_relation_condition_3) : effective_faltings_coset_bound := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.jump_1
  have h₂ := h₁.jump_1
  have wi := h₀.stable_lift_family_succ 0 fun _ h => wide _ _ h hc
  have derivative_transformed_section := h₀.stable_lift_family_succ 0 fun _ h => exists_supported_symplectic_reduction _ _ h
  have al := h₀.stable_lift_family_succ 1 fun _ h => algebra growth_duality_hypotheses_of_size_bounds _ _ h (derivative_transformed_section.at h₀ 1)
  have sp := h₀.stable_lift_family_succ 0 fun _ h => exi_118 _ _ h
  have sh := h₀.stable_lift_family_succ 0 fun _ h => (integer_ring_data lattice _ _ h).2
  have st := h₁.stable_lift_of_theta_locus fun _ h => model_lifting_principles_1 witt_variable_renaming_of_polynomial_bounds _ _ h ((wi.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0)
    ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.stable_lift_of_theta_locus fun _ h => exists_nonsingular_derivative_matrix _ _ h
  have ws := h₁.stable_lift_of_theta_locus fun _ h => weights _ _ h
  have el := h₁.stable_lift_of_theta_locus fun _ h => effective_form_of_lift clear _ _ h
  have he := h₂.stable_lift_family_succ 0 fun _ h => height _ _ h
  have re := h₂.stable_lift_family_succ 0 fun _ h => (integer_ring_data lattice _ _ h).1
  have coordinate_evaluation_condition := h₂.stable_lift_family_succ 0 fun _ h => witt_bound_of_growth_duality growth_duality_hypotheses_of_size_bounds _ _ h
  have map_tensor_action_1 := h₂.stable_lift_family_succ 1 fun _ h => bounded_representation_of_valuation_tests _ _ h (coordinate_evaluation_condition.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have mul_idempotent_both := h₂.stable_lift_family_succ 1 fun _ h => merge witt_variable_renaming_of_polynomial_bounds denominator _ _ h (re.at h₂ 1)
  have auxiliary_polynomial_substitution_1 := h₂.stable_lift_family_succ 0 fun _ h => presentation_relation _ _ h
  have matrix_family_bilinear_form := h₂.stable_lift_family_succ 0 fun _ h => input growth_duality_hypotheses_of_size_bounds _ _ h (sp.at h₂ 0)
  have bounded_relation_complexity_of_section_coordinate := h₂.stable_lift_family_succ 2 fun _ h => holomorphic_family_compact_estimate denominator _ _ h (map_tensor_action_1.at h₂ 2) (mul_idempotent_both.at h₂ 2) (auxiliary_polynomial_substitution_1.at h₂ 2) (matrix_family_bilinear_form.at h₂ 2)
    (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.stable_lift_family_succ 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have bounded_aeval_int := h₂.stable_lift_family_succ 0 fun _ h => base _ _ h
  have fd := h₂.stable_lift_family_succ 1 fun _ h => submodule_descent tangent_finrank_eq_trdeg_of_adjoin_eq_top _ _ h (tr.at h₂ 1)
  have pf := h₂.stable_lift_family_succ 3 fun _ h => cover lifts _ _ h (ws.at h₂ 3) (bounded_aeval_int.at h₂ 3) (fd.at h₂ 3) (bounded_relation_complexity_of_section_coordinate.at h₂ 3)
  have transfer_definable_iff_from_distinguished_model := h₂.stable_lift_family_succ 0 fun _ h => witt_polynomial_lift_2 fixed local_taylor_congruence_1 _ _ h
  have ta := h₂.stable_lift_family_succ 1 fun _ h => taylor clear _ _ h (transfer_definable_iff_from_distinguished_model.at h₂ 1)
  have fa := h₂.stable_lift_family_succ 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.stable_lift_family_succ 0 fun _ h => exists_universal_chart_overlap _ _ h
  have cc := h₂.stable_lift_family_succ 0 fun _ h => classes _ _ h
  have cn := h₂.stable_lift_family_succ 0 fun _ h => count _ _ h
  have definable_of_prime_presentations := h₂.stable_lift_family_succ 1 fun _ h => filtered_piece_le_homogeneous_image h_arg_6297 padic_matrix_local_exactness _ _ h (un.at h₂ 1)
  have cf := h₂.stable_lift_family_succ 4 fun _ h => formula _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.stable_lift_family_succ 5 fun _ h => gate choice _ _ h (definable_of_prime_presentations.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2

open Field in
theorem field_extension_of_polynomial_identities (dual : number_field_arithmetic_condition_7) (projection_mul_transport_absorb : FieldExtensionData.valuation_compatibility_with_absolute_values) (ext : FieldExtensionData.absolute_value_valuation_condition_1)
    (h_arg_4642 : FieldExtensionData.valuation_comparison_condition_7) (minor : FieldExtensionData.absolute_valuation_condition_10) (indexed_block_matrix : ParametricPolynomialPresentation.intermediate_field_polynomial_condition_60)
    (free : ParametricPolynomialPresentation.intermediate_field_polynomial_condition_57) (covers : ParametricPolynomialPresentation.field_elimination_condition)
    (identities : ParametricPolynomialPresentation.intermediate_field_polynomial_condition_48) (compare : has_negligible_height.weighted_eval_absolute_value_condition) (height : effective_coset_bound_of_lift)
    (tangent : effective_coset_transfer) (lift : independent_specialization) (etale : coordinate_condition_of_specialization) (transcendence_basis_derivations : absolute_value_lift_criterion)
    (basis : absolute_value_reduction_3) (point : bounded_polynomial_representation_3) (exists_bounded_rational_representation : lift_radial_finite_bound_1) (deriv : lifted_place_bound)
    (generator : absolute_value_condition_of_radial_contraction) (exchange : lifted_abs_estimate) (tree : coordinate_tree_of_column_exchange)
    (model : local_bound_transfer) (gate : differential_product_condition) (choice : absolute_value_comparison_7) (root : lifted_local_condition)
    (contraction : jacobian_comparison_of_lift) (relation : uniform_point_condition_1) (step : coset_growth_of_vojta_and_lift) : coset_growth_of_stable_lifts := by
  intro G G' hG (la : StableLiftFamily G^[99 ^ 0] _) (scaled_observable_preserves_invariant_tensors : StableLiftFamily G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.stable_lift_family_succ 0 fun _ h => height _ _ h
  have ta := h₀.stable_lift_family_succ 0 fun _ h => tangent _ _ h
  have group_action_of_lie_data := h₀.stable_lift_family_succ 0 fun _ h => transcendence_basis_derivations dual lift etale _ _ h (la.at h₀ 0)
  have chart_linear_comp_eq_transition := h₀.stable_lift_family_succ 0 fun _ h => point _ _ h (la.at h₀ 0)
  have exists_residue_hom := h₀.stable_lift_family_succ 1 fun _ h => exists_bounded_rational_representation _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.stable_lift_family_succ 0 fun _ h => deriv _ _ h (la.at h₀ 0)
  have ge := h₀.stable_lift_family_succ 0 fun _ h => generator _ _ h (la.at h₀ 0)
  have ex := h₀.stable_lift_family_succ 0 fun _ h => exchange _ _ h (la.at h₀ 0)
  have local_congruence_of_intertwining := h₀.stable_lift_family_succ 1 fun _ h =>
    model free covers identities (tree indexed_block_matrix) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.stable_lift_family_succ 2 fun _ h => gate _ _ h (la.at h₀ 2) (local_congruence_of_intertwining.at h₀ 2) (scaled_observable_preserves_invariant_tensors.at h₀ 2)
  have transformed_chart_value := h₀.stable_lift_family_succ 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.stable_lift_family_succ 1 fun _ h =>
    contraction (choice projection_mul_transport_absorb ext) h_arg_4642 minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (transformed_chart_value.at h₀ 1)
  have sr := h₀.stable_lift_family_succ 3 fun _ h => relation compare _ _ h (la.at h₀ 3) (exists_residue_hom.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.stable_lift_family_succ 4 fun _ h => step (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (group_action_of_lie_data.at h₀ 4) (chart_linear_comp_eq_transition.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2

open GeometricAuxiliaryHypotheses in
theorem bounded_representation_of_field_transfer (dual : number_field_arithmetic_condition_7) (ext : FieldExtensionData.absolute_value_valuation_condition_1) (le : has_negligible_height.height_approximation_condition_1)
    (euler : ValuationIntegralityCriterion.projective_number_field_polynomial_condition) (sum : AffineRatioCover.number_field_polynomial_bound_10) (count : AffineRatioCover.arithmetic_mv_polynomial_condition_1)
    (height : effective_coset_bound_of_lift) (tangent : effective_coset_transfer) (point : Field.bounded_polynomial_representation_3)
    (exists_bounded_rational_representation : Field.lift_radial_finite_bound_1) (frames : size_function_condition) (quot : polynomial_condition_of_lift_and_coset_bounds)
    (exists_finsupp_finite_place_exponents : minor_log_height_bound_of_lift) (selected_monomial_transform : exceptional_of_lift_independent_triples) (normal : local_solution_of_lift_and_polynomial_data) (the_104 : scalar_integrality_of_leading_height_bounds)
    (pow_dvd_of_mem_sup_span : degree_coeff_bounds_of_lift_local_solution) (valuation_monomial_lt_comparison : exponent_growth_of_polynomial_lift) (integers : height_bound_or_relation_of_lift) (zero : arithmetic_bound_of_lift_radial_contraction)
    (filtered_piece_le_homogeneous_image : polynomial_integrality_of_lift_bound) (exists_quotient_derivation_of_etale : lift_absolute_value_bounds) (field : lift_radial_polynomial_bound)
    (absolute_value_extension_estimate : algebraic_point_of_lift_radial_contraction) (number_field_polynomial_condition_33 : lift_equivariant_estimates) (height_bound_of_error_estimate : faltings_coset_height_reduction) : uniform_faltings_coset_bound := by
  intro G G' hG (la : StableLiftFamily G^[99 ^ 0] _) (integral_field_realization_norm_of_coords : StableLiftFamily G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.stable_lift_family_succ 0 fun _ h => height _ _ h
  have ta := h₀.stable_lift_family_succ 0 fun _ h => tangent _ _ h
  have chart_linear_comp_eq_transition := h₀.stable_lift_family_succ 0 fun _ h => point _ _ h (la.at h₀ 0)
  have exists_residue_hom := h₀.stable_lift_family_succ 1 fun _ h => exists_bounded_rational_representation _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.stable_lift_family_succ 1 fun _ h => frames le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (integral_field_realization_norm_of_coords.at h₀ 1)
  have finite_type_of_open_fiber_point := h₀.stable_lift_family_succ 2 fun _ h => quot _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.stable_lift_family_succ 0 fun _ h => exists_finsupp_finite_place_exponents _ _ h
  have ho := h₀.stable_lift_family_succ 0 fun _ h => selected_monomial_transform _ _ h
  have nb := h₀.stable_lift_family_succ 3 fun _ h => normal euler _ _ h (finite_type_of_open_fiber_point.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.stable_lift_family_succ 4 fun _ h => pow_dvd_of_mem_sup_span the_104 _ _ h (nb.at h₀ 4)
  have cartan_sum_bracket_generators := h₀.stable_lift_family_succ 3 fun _ h => valuation_monomial_lt_comparison _ _ h (finite_type_of_open_fiber_point.at h₀ 3)
  have it := h₀.stable_lift_family_succ 4 fun _ h => integers _ _ h (cartan_sum_bracket_generators.at h₀ 4)
  have nz := h₀.stable_lift_family_succ 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have exists_support_pairing := h₀.stable_lift_family_succ 1 fun _ h => filtered_piece_le_homogeneous_image _ _ h (nz.at h₀ 1)
  have hy := h₀.stable_lift_family_succ 5 fun _ h => exists_quotient_derivation_of_etale _ _ h (exists_support_pairing.at h₀ 5) (ga.at h₀ 5)
  have admissible_weight_valuation_bound_1 := h₀.stable_lift_family_succ 2 fun _ h => field _ _ h (la.at h₀ 2) (exists_residue_hom.at h₀ 2) (fr.at h₀ 2)
  have eval_eq_zero_of_aeval_eq_zero_of_indep := h₀.stable_lift_family_succ 0 fun _ h => absolute_value_extension_estimate _ _ h (la.at h₀ 0)
  have exists_orbit_parameters := h₀.stable_lift_family_succ 3 fun _ h => number_field_polynomial_condition_33 sum count _ _ h (la.at h₀ 3) (chart_linear_comp_eq_transition.at h₀ 3) (eval_eq_zero_of_aeval_eq_zero_of_indep.at h₀ 3) (admissible_weight_valuation_bound_1.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (cartan_sum_bracket_generators.next h₀) _ hG.2, (it.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    height_bound_of_error_estimate dual ext _ ((exists_orbit_parameters.next h₀) _ hG.2)⟩

end w_arith.V.EffectiveForm_1
