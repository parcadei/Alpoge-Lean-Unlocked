import P.StableLiftFamilySucc_M78429
import P.IterateUpperBound_M49271

namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open w_arith.V
open w_arith.V.EffectiveForm_1 (Num_100 jump_1 Lift theta_locus_at StableLiftFamily effective_faltings_coset_bound_candidate effective_coset_bound_of_lift effective_coset_transfer)

def effective_faltings_coset_bound : Prop := ∀ G G', theta_locus_at 3 G G' → polynomial_height_bound_5 G → field_coordinate_bound_for_projective_data G'
def coset_growth_of_stable_lifts : Prop := ∀ G G', theta_locus_at 1 G G' → StableLiftFamily G EffectiveForm_1.Pol_100.EquivariantRadialContraction → StableLiftFamily G field_coordinate_bound_for_projective_data → coset_growth_condition G'
def effective_faltings_coset_bound_transfer : Prop := ∀ G G', theta_locus_at 2 G G' → effective_faltings_coset_bound_candidate G → coset_growth_condition G → exceptional_of_large_coset_height_sum G'
def uniform_faltings_coset_bound : Prop := ∀ G G', theta_locus_at 1 G G' → StableLiftFamily G EffectiveForm_1.Pol_100.EquivariantRadialContraction → StableLiftFamily G exceptional_of_large_coset_height_sum → coset_bound_condition G'

structure LocalHeightEstimates : Prop where
  local_log_height : number_field_extension_condition_5
  remainder : integral_basis_independence_condition
  denominator : logarithmic_height_finite_place_condition
  cancel : model_lifting_polynomial_condition
  abelian_height_galois_bound : bounded_trace_dual_denominator
  denominator_ideal : height_inequality_condition
  aeval_aeval_eq_zero_or_pow_mul_unit : dominating_integral_linear_combination
  place : finite_place_common_denominator
  choice : archimedean_bound_4

open EffectiveForm_1.FiniteIndexData in
theorem taylor_congruence_integrality_transfer (f : LocalHeightEstimates) (growth_duality_hypotheses_of_size_bounds : exists_symplectic_action_with_shift.cartier_image_condition.GrowthDualityHypotheses) (tangent_finrank_eq_trdeg_of_adjoin_eq_top : SeparatingFormFamily.FieldTuple) (fixed : local_taylor_congruence.support_coeff_mem_filtration)
    (local_taylor_congruence_1 : local_taylor_congruence.intermediate_field_integrality_condition) (clear : local_taylor_congruence.mv_polynomial_degree_condition_3) (h_arg_6297 : ArithmeticReduction.exists_filtered_etale_chart_at_succ)
    (padic_matrix_local_exactness : ∀ (p : ℕ) [Fact p.Prime], exists_symplectic_action_with_shift.DifferentialExactness.comparison_map_specialization_condition p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) (height : effective_coset_bound_of_lift)
    (exi_118 : number_field_polynomial_condition_of_lift_1) (witt_bound_of_growth_duality : conditional_lift_invariant) (presentation_relation : has_affine_solution)
    (input : polynomial_field_bound) (exists_nonsingular_derivative_matrix : single_lift_condition) (trace : arithmetic_degree_of_lift) (weights : single_lift_constraint)
    (base : field_polynomial_bound_of_lift) (submodule_descent : coefficient_condition_of_lift_and_degree) (witt_polynomial_lift_2 : polynomial_lift_criterion) (taylor : iterated_lift_condition)
    (effective_form_of_lift : single_step_lift_bound) (family : paired_lift_criterion) (exists_universal_chart_overlap : lift_target_condition)
    (classes : polynomial_lift_invariant) (count : number_field_polynomial_bound_of_lift) (filtered_piece_le_homogeneous_image : arithmetic_vanishing_of_lift_and_relation) (wide : number_field_polynomial_degree_condition)
    (short : polynomial_bound_lift) (algebra : ExplicitInequalities_1.arithmetic_polynomial_condition_of_lift) (model_lifting_principles_1 : ExplicitInequalities_1.polynomial_criterion_of_finite_index_lift)
    (bounded_representation_of_valuation_tests : height_bound_composition) (merge : ExplicitInequalities_1.polynomial_condition_of_effective_lift) (holomorphic_family_compact_estimate : ExplicitInequalities_1.polynomial_specialization_condition_4)
    (lifts : ExplicitInequalities_1.number_field_polynomial_condition_4) (cover : ExplicitInequalities_1.number_field_polynomial_condition_21) (formula : ExplicitInequalities_1.lift_polynomial_constraints)
    (gate : number_field_polynomial_coefficient_condition) : effective_faltings_coset_bound := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.jump_1
  have h₂ := h₁.jump_1
  have wi := h₀.stable_lift_family_succ 0 fun _ h => wide f.local_log_height _ _ h hc
  have al := h₀.stable_lift_family_succ 0 fun _ h => algebra growth_duality_hypotheses_of_size_bounds _ _ h
  have sp := h₀.stable_lift_family_succ 0 fun _ h => exi_118 _ _ h
  have sh := h₀.stable_lift_family_succ 0 fun _ h => short f.abelian_height_galois_bound f.remainder _ _ h
  have st := h₀.stable_lift_family_succ 1 fun _ h => model_lifting_principles_1 f.local_log_height f.cancel _ _ h (wi.at h₀ 1) (al.at h₀ 1) (sh.at h₀ 1) (sp.at h₀ 1)
  replace st := (st.next h₀).next h₁
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.stable_lift_of_theta_locus fun _ h => exists_nonsingular_derivative_matrix _ _ h
  have ws := h₁.stable_lift_of_theta_locus fun _ h => weights _ _ h
  have el := h₁.stable_lift_of_theta_locus fun _ h => effective_form_of_lift clear _ _ h
  have he := h₂.stable_lift_family_succ 0 fun _ h => height _ _ h
  have coordinate_evaluation_condition := h₂.stable_lift_family_succ 0 fun _ h => witt_bound_of_growth_duality growth_duality_hypotheses_of_size_bounds _ _ h
  have map_tensor_action_1 := h₂.stable_lift_family_succ 1 fun _ h => bounded_representation_of_valuation_tests f.local_log_height _ _ h (coordinate_evaluation_condition.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have mul_idempotent_both := h₂.stable_lift_family_succ 0 fun _ h => merge f.denominator_ideal f.aeval_aeval_eq_zero_or_pow_mul_unit f.place _ _ h
  have auxiliary_polynomial_substitution_1 := h₂.stable_lift_family_succ 0 fun _ h => presentation_relation _ _ h
  have matrix_family_bilinear_form := h₂.stable_lift_family_succ 0 fun _ h => input growth_duality_hypotheses_of_size_bounds _ _ h (sp.at h₂ 0)
  have bounded_relation_complexity_of_section_coordinate := h₂.stable_lift_family_succ 2 fun _ h =>
    holomorphic_family_compact_estimate f.local_log_height f.denominator _ _ h (map_tensor_action_1.at h₂ 2) (mul_idempotent_both.at h₂ 2) (auxiliary_polynomial_substitution_1.at h₂ 2) (matrix_family_bilinear_form.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.stable_lift_family_succ 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have bounded_aeval_int := h₂.stable_lift_family_succ 0 fun _ h => base _ _ h
  have fd := h₂.stable_lift_family_succ 1 fun _ h => submodule_descent tangent_finrank_eq_trdeg_of_adjoin_eq_top _ _ h (tr.at h₂ 1)
  have pf := h₂.stable_lift_family_succ 3 fun _ h => cover f.local_log_height lifts _ _ h (ws.at h₂ 3) (bounded_aeval_int.at h₂ 3) (fd.at h₂ 3) (bounded_relation_complexity_of_section_coordinate.at h₂ 3)
  have transfer_definable_iff_from_distinguished_model := h₂.stable_lift_family_succ 0 fun _ h => witt_polynomial_lift_2 fixed local_taylor_congruence_1 _ _ h
  have ta := h₂.stable_lift_family_succ 1 fun _ h => taylor clear _ _ h (transfer_definable_iff_from_distinguished_model.at h₂ 1)
  have fa := h₂.stable_lift_family_succ 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.stable_lift_family_succ 0 fun _ h => exists_universal_chart_overlap _ _ h
  have cc := h₂.stable_lift_family_succ 0 fun _ h => classes _ _ h
  have cn := h₂.stable_lift_family_succ 0 fun _ h => count _ _ h
  have definable_of_prime_presentations := h₂.stable_lift_family_succ 1 fun _ h => filtered_piece_le_homogeneous_image h_arg_6297 padic_matrix_local_exactness _ _ h (un.at h₂ 1)
  have cf := h₂.stable_lift_family_succ 4 fun _ h => formula f.local_log_height _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.stable_lift_family_succ 5 fun _ h => gate f.local_log_height f.choice _ _ h (definable_of_prime_presentations.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2

open EffectiveForm_1.Field in
theorem field_extension_of_polynomial_identities (exists_bihomogeneous_coordinates : dedekind_factorial_bound_context_condition) (local_log_height : number_field_extension_condition_5) (dual : number_field_arithmetic_condition_7) (projection_mul_transport_absorb : FieldExtensionData.valuation_compatibility_with_absolute_values)
    (ext : FieldExtensionData.absolute_value_valuation_condition_1) (h_arg_4642 : FieldExtensionData.valuation_comparison_condition_7) (minor : FieldExtensionData.absolute_valuation_condition_10)
    (indexed_block_matrix : ParametricPolynomialPresentation.intermediate_field_polynomial_condition_60) (free : ParametricPolynomialPresentation.intermediate_field_polynomial_condition_57) (covers : ParametricPolynomialPresentation.field_elimination_condition)
    (identities : ParametricPolynomialPresentation.intermediate_field_polynomial_condition_48) (compare : has_negligible_height.weighted_eval_absolute_value_condition) (height : effective_coset_bound_of_lift)
    (tangent : effective_coset_transfer) (lift : independent_specialization) (etale : coordinate_condition_of_specialization) (transcendence_basis_derivations : absolute_value_lift_criterion)
    (basis : absolute_value_reduction_3) (point : bounded_polynomial_representation_3) (exists_bounded_rational_representation : lift_radial_finite_bound_1) (deriv : lifted_place_bound)
    (generator : absolute_value_condition_of_radial_contraction) (exchange : lifted_abs_estimate) (tree : coordinate_tree_of_column_exchange)
    (model : local_bound_transfer) (choice : absolute_value_comparison_7) (root : lifted_local_condition) (contraction : jacobian_comparison_of_lift)
    (gate : ExplicitInequalities_1.differential_product_condition) (relation : ExplicitInequalities_1.uniform_point_condition_1) (step : ExplicitInequalities_1.coset_growth_of_vojta_and_lift) : coset_growth_of_stable_lifts := by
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
  have ga := h₀.stable_lift_family_succ 2 fun _ h => gate local_log_height _ _ h (la.at h₀ 2) (local_congruence_of_intertwining.at h₀ 2) (scaled_observable_preserves_invariant_tensors.at h₀ 2)
  have transformed_chart_value := h₀.stable_lift_family_succ 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.stable_lift_family_succ 1 fun _ h =>
    contraction (choice projection_mul_transport_absorb ext) h_arg_4642 minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (transformed_chart_value.at h₀ 1)
  have sr := h₀.stable_lift_family_succ 3 fun _ h => relation exists_bihomogeneous_coordinates compare _ _ h (la.at h₀ 3) (exists_residue_hom.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.stable_lift_family_succ 4 fun _ h => step exists_bihomogeneous_coordinates (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (group_action_of_lie_data.at h₀ 4) (chart_linear_comp_eq_transition.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2

theorem effective_faltings_cosets_of_bounds (exists_bihomogeneous_coordinates : dedekind_factorial_bound_context_condition) (absolute_value_extension_estimate : EffectiveForm_1.iterate_and_jump_growth_laws) (level : finite_log_condition_2) (final : intermediate_field_degree_condition_8) :
    effective_faltings_coset_bound_transfer := fun G _ h next step =>
  final exists_bihomogeneous_coordinates _ _ ((absolute_value_extension_estimate G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2 (level exists_bihomogeneous_coordinates G _ ⟨h.1, fun _ => le_rfl⟩ next step)

theorem bounded_representation_of_field_transfer (exists_bihomogeneous_coordinates : dedekind_factorial_bound_context_condition) (dual : number_field_arithmetic_condition_7) (ext : FieldExtensionData.absolute_value_valuation_condition_1) (le : has_negligible_height.height_approximation_condition_1)
    (euler : ValuationIntegralityCriterion.projective_number_field_polynomial_condition) (sum : AffineRatioCover.number_field_polynomial_bound_10) (count : AffineRatioCover.arithmetic_mv_polynomial_condition_1)
    (height : effective_coset_bound_of_lift) (tangent : effective_coset_transfer) (point : EffectiveForm_1.Field.bounded_polynomial_representation_3)
    (exists_bounded_rational_representation : EffectiveForm_1.Field.lift_radial_finite_bound_1) (exists_finsupp_finite_place_exponents : EffectiveForm_1.GeometricAuxiliaryHypotheses.minor_log_height_bound_of_lift)
    (selected_monomial_transform : EffectiveForm_1.GeometricAuxiliaryHypotheses.exceptional_of_lift_independent_triples) (zero : EffectiveForm_1.GeometricAuxiliaryHypotheses.arithmetic_bound_of_lift_radial_contraction) (filtered_piece_le_homogeneous_image : EffectiveForm_1.GeometricAuxiliaryHypotheses.polynomial_integrality_of_lift_bound)
    (absolute_value_extension_estimate : EffectiveForm_1.GeometricAuxiliaryHypotheses.algebraic_point_of_lift_radial_contraction) (frames : size_function_condition) (quot : polynomial_condition_of_lift_and_coset_bounds) (normal : local_solution_of_lift_and_polynomial_data)
    (pow_dvd_of_mem_sup_span : degree_coeff_bounds_of_lift_local_solution) (valuation_monomial_lt_comparison : exponent_growth_of_polynomial_lift) (exists_quotient_derivation_of_etale : lift_absolute_value_bounds) (field : lift_radial_polynomial_bound)
    (number_field_polynomial_condition_33 : lift_equivariant_estimates) (height_bound_of_error_estimate : faltings_coset_height_reduction) : uniform_faltings_coset_bound := by
  intro G G' hG (la : StableLiftFamily G^[99 ^ 0] _) (integral_field_realization_norm_of_coords : StableLiftFamily G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.stable_lift_family_succ 0 fun _ h => height _ _ h
  have ta := h₀.stable_lift_family_succ 0 fun _ h => tangent _ _ h
  have chart_linear_comp_eq_transition := h₀.stable_lift_family_succ 0 fun _ h => point _ _ h (la.at h₀ 0)
  have exists_residue_hom := h₀.stable_lift_family_succ 1 fun _ h => exists_bounded_rational_representation _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.stable_lift_family_succ 1 fun _ h => frames exists_bihomogeneous_coordinates le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (integral_field_realization_norm_of_coords.at h₀ 1)
  have finite_type_of_open_fiber_point := h₀.stable_lift_family_succ 2 fun _ h => quot exists_bihomogeneous_coordinates _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.stable_lift_family_succ 0 fun _ h => exists_finsupp_finite_place_exponents _ _ h
  have ho := h₀.stable_lift_family_succ 0 fun _ h => selected_monomial_transform _ _ h
  have nb := h₀.stable_lift_family_succ 3 fun _ h => normal exists_bihomogeneous_coordinates euler _ _ h (finite_type_of_open_fiber_point.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.stable_lift_family_succ 4 fun _ h => pow_dvd_of_mem_sup_span exists_bihomogeneous_coordinates _ _ h (nb.at h₀ 4)
  have cartan_sum_bracket_generators := h₀.stable_lift_family_succ 3 fun _ h => valuation_monomial_lt_comparison exists_bihomogeneous_coordinates _ _ h (finite_type_of_open_fiber_point.at h₀ 3)
  have nz := h₀.stable_lift_family_succ 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have exists_support_pairing := h₀.stable_lift_family_succ 1 fun _ h => filtered_piece_le_homogeneous_image _ _ h (nz.at h₀ 1)
  have hy := h₀.stable_lift_family_succ 5 fun _ h => exists_quotient_derivation_of_etale exists_bihomogeneous_coordinates _ _ h (exists_support_pairing.at h₀ 5) (ga.at h₀ 5)
  have admissible_weight_valuation_bound_1 := h₀.stable_lift_family_succ 2 fun _ h => field exists_bihomogeneous_coordinates _ _ h (la.at h₀ 2) (exists_residue_hom.at h₀ 2) (fr.at h₀ 2)
  have eval_eq_zero_of_aeval_eq_zero_of_indep := h₀.stable_lift_family_succ 0 fun _ h => absolute_value_extension_estimate _ _ h (la.at h₀ 0)
  have exists_orbit_parameters := h₀.stable_lift_family_succ 3 fun _ h =>
    number_field_polynomial_condition_33 exists_bihomogeneous_coordinates sum count _ _ h (la.at h₀ 3) (chart_linear_comp_eq_transition.at h₀ 3) (eval_eq_zero_of_aeval_eq_zero_of_indep.at h₀ 3) (admissible_weight_valuation_bound_1.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (cartan_sum_bracket_generators.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    height_bound_of_error_estimate dual ext _ ((exists_orbit_parameters.next h₀) _ hG.2)⟩

theorem effective_coset_bound_of_height (exists_bihomogeneous_coordinates : dedekind_factorial_bound_context_condition) (absolute_value_extension_estimate : EffectiveForm_1.iterate_and_jump_growth_laws) (base : iterate_field_degree_condition) (next : EffectiveForm_1.effective_coset_condition_4)
    (size : EffectiveForm_1.effective_bound_condition_9) (gate : effective_faltings_coset_bound) (step : coset_growth_of_stable_lifts) (exists_supported_symplectic_reduction : effective_faltings_coset_bound_transfer) (independence_bounds_of_model_lifting_jump : uniform_faltings_coset_bound) {B : ℕ → ℕ}
    (curve_equation_bounds : polynomial_height_bound_5 B) : coset_bound_condition (vojtaBound_1 B) := by
  obtain ⟨h₀, hc⟩ := base exists_bihomogeneous_coordinates B curve_equation_bounds
  unfold vojtaBound_1
  generalize baseBound_1 B = G at h₀ hc
  have up : ∀ i j, theta_locus_at i G (jump_1^[i + j] G) := (absolute_value_extension_estimate _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, Num_100 (jump_1^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (absolute_value_extension_estimate _ ih).2.2.1
  have mid : ∀ i j, theta_locus_at j (jump_1^[i] G) (jump_1^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : coset_growth_condition (jump_1^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : effective_faltings_coset_bound_candidate (jump_1^[4] G) := next _ _ ((absolute_value_extension_estimate _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact independence_bounds_of_model_lifting_jump _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => exists_supported_symplectic_reduction _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
