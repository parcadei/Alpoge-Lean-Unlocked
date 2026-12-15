import P.Bounded_M98742

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

theorem polynomial_matrix_induction_step (k : NormalLevelSubgroup) (it : effective_form_valuation_extension_condition) (h1 : ResidueDerivationData) (h2 : field_extension_type) (h3 : Uniform_1) (h4 : absolute_value_sum_dedekind_condition) (h5 : ramification_index_bound_1)
    (abv_100 : is_admissible_prime_weight) (h7 : degree_valuation_restriction_condition) (h_loc_9582 : valued_subfield_condition_3) (h_loc_102 : branch_index_type) (hlo_156 : bombieri_lang_height_hypothesis) (h_loc_5274 : weighted_integral_identity) (h12 : polynomial_map_pair_and_map_condition) (h13 : is_polynomial_degree_bound)
    (h_le_3817 : bilinear_form_fiber_pairing_identities) (h_lt_190 : local_extension_condition_2) (h_lt_382 : ideal_sequence_condition) : PointSubgroupData := by
  intro L Ω F _ _ _ _ _ _ t hB hg C r ξ d₀ a hd hL ha hk φ hφ hc
  obtain ⟨ρ, E, η, hX, hE, hκ⟩ := h1 L Ω F t hB hg C r ξ d₀ a hd hL ha hk
  obtain ⟨hK, hn, A, A', hA, hA'⟩ := h2 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨B, hI⟩ := it L Ω (AlgebraicClosure F) t _ hB hK
  have exi_136 := k.valuation_group_data.mean L Ω t hB
  have hχ : (0 : ℝ) < 2 * prime_matrix_condition_of_siegel_geometry Ω F - 2 := by
    have : (2 : ℝ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
    linarith
  set χ : ℝ := 2 * prime_matrix_condition_of_siegel_geometry Ω F - 2 with h_loc_9567
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, n, hy, h_arg_11126, hex⟩ := h3 L Ω F t hB hg ρ r E η ξ hE φ (ε / 2) hφ (hX ▸ hc) (by positivity)
  obtain ⟨d, hG⟩ := h4 L Ω F t hB hg ρ r E η ξ hE y n hy hex
  obtain ⟨N, -⟩ := hy.1
  obtain ⟨hN, π₀, hπ₀, -⟩ := exi_136.exists_finsupp_finite_place_exponents N
  obtain ⟨b₀, -⟩ := hπ₀ (@Nonempty.some _ (@Infinite.nonempty _ (k.has_100.algebraic_field_condition_1 L N.1)))
  have hadm := (hG b₀).1.adm
  obtain ⟨ν, hν, hball⟩ := h5 L Ω t hB F ρ d hadm.base.1 hadm.base.2
  have exh_100 := abv_100 L Ω t hB ρ ν hν E.κ fun b => by
    obtain ⟨c, hc⟩ := (hG b).1.valuation_matrix_eq
    exact ⟨c, fun v wed_100 => hc v ((hball b v).1 wed_100)⟩
  obtain ⟨-, hls, hl⟩ := h7 L Ω t hB ρ ν hν r E.Ξ
  obtain ⟨n', π, κ', ν', hν', hle, hκ', h_loc_10335, hst, exists_weighted_homogeneous_monic_relation⟩ :=
    h_loc_9582 L Ω t hB ρ ν hν r E.Ξ E.κ (ε / 2 / χ) hκ exh_100 (by positivity)
  have s1 : Isn_100 ((1 / 3 : ℝ) • y) := exi_136.map₂ (fun u _ => (1 / 3 : ℝ) * u) y y (by simp) hy hy
  have s2 : Isn_100 ((-χ / 3) • local_log_height ν E.Ξ) := exi_136.map₂ (fun u _ => (-χ / 3) * u) _ _ (by simp) hls hls
  have hz : Isn_100 ((1 / 3 : ℝ) • y + (-χ / 3) • local_log_height ν E.Ξ) := exi_136.map₂ (fun u v => u + v) _ _ (by simp) s1 s2
  have hm : mul_volume_ball_le_lintegral_of_circle_average ((1 / 3 : ℝ) • y + (-χ / 3) • local_log_height ν E.Ξ) = 1 / 3 * mul_volume_ball_le_lintegral_of_circle_average y + -χ / 3 * mul_volume_ball_le_lintegral_of_circle_average (local_log_height ν E.Ξ) := by
    rw [exi_136.valuation_extension_condition_77.add _ _ s1 s2, exi_136.valuation_extension_condition_77.smul _ _ hy, exi_136.valuation_extension_condition_77.smul _ _ hls]
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := h_loc_102 L Ω F t hB hg ρ r E η ξ hE y _ n d hz hG fun b z' ⟨m, m', p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ => by
    have := hl b m m' (fun v wed_100 => p1 v ((hball b v).1 wed_100)) (fun j => ⟨(hball b _).2 (p2 j).1, (p2 j).2⟩) projection_eq_of_bracket_eq_zero
    have := mul_le_mul_of_nonneg_left this hχ.le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨h_loc_9220, G, hS⟩ := hlo_156 L Ω F t hB hg ρ r E η ξ hE _ hK B hI A A' n d ν hA' (fun b => (hG b).1) hν hball
  have hs : (algebraMap F (AlgebraicClosure F) ∘ fun i : d => i.1.s) ≠ 0 := fun h =>
    ((h_lt_382 L Ω F t hB hg ρ r E η ξ hE).2 n d hadm).1.1 (funext fun i => by simpa using congrFun h i)
  obtain ⟨P', G', e, hS'⟩ := h_loc_5274 L Ω _ t _ hB hK A A' hA ρ (n' + 1) E.κ ν _ G d _ _ _ hs hS π κ' ν' hν' hle hκ' h_loc_10335
  have hN := h12 L Ω F t hB hg ρ r E η ξ hE _ hK B hI n d _ e hadm hz h_loc_9220 m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply
  have e1 := h13 L Ω _ t _ hB hK A A' hA n' κ' ν' P' G' _ _ _ hS' B _ hI hN hst
  obtain ⟨-, -, e2⟩ := h_le_3817 L Ω F t hB hg ρ r E η ξ hE _ hK B hI
  have spe_100 := h_lt_190 L Ω F t hB hg ρ r E η ξ hE _ hK B hI C hX.symm
  have hn' : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast hn
  have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left e1 hn'.le
  rw [mul_add, mul_left_comm, e2, mul_left_comm, mul_div_cancel₀ _ hn'.ne', hm] at finite_prime_condition_of_max_valuation_diff
  have integral_polynomial_hypothesis_of_aux_conditions := mul_le_mul_of_nonneg_right exists_weighted_homogeneous_monic_relation hχ.le
  rw [add_mul, div_mul_cancel₀ _ hχ.ne'] at integral_polynomial_hypothesis_of_aux_conditions
  linarith

theorem block_evaluation_bound
    (valuation_submodule_property_1 : valuation_extension_condition_199) (valuation_tower_criterion_1 : valuation_dimension_condition) (matrix_bound_holds : valuation_restriction_of_witt_homogeneity) (valued_matrix_submodule_criterion : valuation_extension_condition_157) (valued_submodule_independence : valuation_extension_condition_179)
    (valuation_basis_criterion : valued_extension_bound_2) (valued_linear_independence_1 : valuation_independence_of_coordinate_frame) (valued_linear_independence : valued_extension_criterion_1) (valuation_extension_bound_holds : valuation_extension_bound_10)
    (valued_subfield_condition_holds_1 : valued_subfield_condition_20) (valuation_extension_condition_holds_21 : valuation_extension_condition_182) (valuation_intersection_condition_holds : valuation_intersection_condition) (absolute_value_submodule_criterion : archimedean_log_sum_of_slope_comparison)
    (polynomial_valuation_submodule_bound : valued_polynomial_property) (place_restriction_condition_holds : place_restriction_condition_3) (place_extension_condition_holds : place_extension_condition_5) (valuation_extension_criterion_holds_1 : valuation_extension_criterion_9) (valuation_field_comparison_holds : valuation_field_comparison_11)
    (valuation_matrix_property_1 : valuation_field_approximation) (subfield_matrix_bound : intermediate_field_valuation_condition_35) (degree_bound_of_polynomial_substitution : shifted_hom_congruence_condition) (valuative_reduction_condition_holds : valuative_reduction_condition) (ring_condition_holds : ring_structure_condition)
    (relative_place_criterion : intermediate_valuation_extension_2) (local_field_condition_holds_1 : place_averaging_of_discriminant_error) (valued_extension_independence : intermediate_valuation_restriction_2) (valuation_condition_of_matrix : hypersurface_chart_condition)
    (valuation_restriction_criterion_1 : intermediate_valuation_independence) (valued_field_extension_bound : indexed_configuration_of_discriminant_error) (intermediate_place_criterion : intermediate_valuation_locality) (mv_polynomial_condition_holds_3 : multivariate_polynomial_condition_11) (valued_extension_condition_holds : valuation_extension_of_discriminant_error)
    (intermediate_valuation_finiteness_holds : intermediate_valuation_finiteness) (valued_field_comparison_holds : intermediate_valuation_separation_1) (relative_valuation_criterion : intermediate_valuation_generation) (intermediate_valuation_descent_holds : intermediate_valuation_descent)
    (valuation_intermediate_field_bound_1 : intermediate_valuation_lifting_1) (valuation_compatibility_of_normal_level_1 : valuation_compatibility_of_normal_level) (integral_pair_condition_holds : integral_pair_condition) (intermediate_valuation_specialization_holds : intermediate_valuation_specialization)
    (place_extension_criterion : intermediate_valuation_approximation_1) (valued_subfield_comparison : integral_symplectic_affine_map_of_normal_level) (valuation_restriction_property_holds : valuation_restriction_property_8) (integral_extension_condition_holds : field_extension_type_of_theta_locus)
    (matrix_valuation_extension : valued_field_extension_condition_5) (valuation_matrix_comparison : valuation_lifting_property_1) (finsupp_valuation_criterion : valuation_comparison_property_3) (polynomial_degree_bound_of_valuation_laws : valuation_extension_condition_3)
    (scheme_valuation_criterion : ultrascale_valuation_submodule_condition) (ideal_height_condition_holds_1 : ideal_height_condition_10) (place_extension_hypothesis_holds : place_extension_hypothesis) (valued_matrix_estimate : absolute_height_comparison) (number_field_polynomial_condition_holds : pole_bound_data_of_witt_specialization)
    (valuation_submodule_condition_holds : valuation_restriction_condition_68) (valued_extension_transfer_holds_1 : valued_extension_transfer) (integer_matrix_criterion : dedekind_condition_of_valuation_restriction) (valuation_span_condition_holds : valuation_extension_condition_83) (valuation_submodule_criterion_1 : ideal_sequence_of_normal_level_subgroup)
    (matrix_transfer : abstract_core_condition) (valuation_restriction_condition_5 : valuation_restriction_condition_22) (valuation_extension_property_holds_2 : valuation_extension_property_2) (relative_valuation_condition_holds : valuation_tower_condition_3) (valued_tower_condition_holds : differential_valuation_condition_12)
    (intermediate_field_condition_holds_9 : intermediate_field_condition_12) (intermediate_field_place_bound_1 : valuation_extension_condition_118) :
    NormalLevelSubgroup → DiscriminantErrorHypotheses → respects_degree_bound.padic_complex_valuation_condition → effective_form_valuation_extension_condition → valuation_lifting_condition → valuation_restriction_condition_13 → PointSubgroupData := by
  intro k transcendence_basis_specialization_step sum_mul_map_sub_sum it matrix_transform_bound_mono_1 m768693
  have h_loc_15421 : ramification_index_bound_1 := valuation_submodule_property_1 k
  have h_loc_11642 : is_admissible_prime_weight := valuation_tower_criterion_1 k
  have h_loc_23564 : degree_valuation_restriction_condition := matrix_bound_holds k
  have h_loc_11958 : IsSubadditiveDegree := valued_matrix_submodule_criterion k h_loc_23564
  have h_loc_15177 : independent_family_height_approximation := valued_submodule_independence k
  have h_loc_19438 : diagonal_valuation_formula := valuation_basis_criterion k
  have h_loc_21751 : is_valuation_independent := valued_linear_independence_1 k transcendence_basis_specialization_step h_loc_19438
  have h_loc_12297 : valued_subfield_condition_3 := valued_linear_independence k h_loc_11958 h_loc_15177 h_loc_21751
  have h_loc_11050 : exists_nonsingular_matrix := valuation_extension_bound_holds k transcendence_basis_specialization_step
  have h_loc_10012 : finite_fiber_dedekind_condition := valued_subfield_condition_holds_1
  have h_loc_13963 : intermediate_field_valuation_extension_condition_1 := valuation_extension_condition_holds_21 k transcendence_basis_specialization_step h_loc_10012
  have h_loc_8724 : bilinear_form_condition_last_and_sum := valuation_intersection_condition_holds k transcendence_basis_specialization_step h_loc_10012
  have h_loc_6326 : archimedean_log_sum_bound := absolute_value_submodule_criterion
  have h_loc_4378 : polynomial_value_valuation_bound := polynomial_valuation_submodule_bound
  have h_loc_12392 : valuation_bound_with_constant := place_restriction_condition_holds sum_mul_map_sub_sum h_loc_6326 h_loc_4378
  have h_loc_13358 : weighted_integral_identity := place_extension_condition_holds k transcendence_basis_specialization_step h_loc_10012
  have h_loc_915 : complex_realization_from_interpolation := valuation_extension_criterion_holds_1 k transcendence_basis_specialization_step h_loc_10012 h_loc_12392
  have h_loc_9505 : restricted_valuation_condition_1 := valuation_field_comparison_holds k transcendence_basis_specialization_step h_loc_10012
  have h_loc_24115 : general_position_of_diagonal_entries := valuation_matrix_property_1 k transcendence_basis_specialization_step h_loc_10012
  have h_loc_7587 : intermediate_field_valuation_extension_condition := subfield_matrix_bound k transcendence_basis_specialization_step h_loc_10012 h_loc_19438 h_loc_13963 h_loc_8724 h_loc_24115
  have h_loc_23943 : is_polynomial_degree_bound := degree_bound_of_polynomial_substitution k transcendence_basis_specialization_step h_loc_10012 matrix_transform_bound_mono_1 m768693 h_loc_19438 h_loc_11050 h_loc_915 h_loc_9505 h_loc_7587
  have h_loc_9588 : LocalDivisorSpaces := valuative_reduction_condition_holds k transcendence_basis_specialization_step
  have h_loc_15555 : rational_exponent_condition := ring_condition_holds k transcendence_basis_specialization_step h_loc_9588
  have h_loc_11318 : has_valuation_lift := relative_place_criterion k transcendence_basis_specialization_step
  have h_loc_23875 : PlaceAveragingData := local_field_condition_holds_1 k transcendence_basis_specialization_step
  have h_loc_6330 : invariant_spanning_basis_change := valued_extension_independence k transcendence_basis_specialization_step h_loc_23875
  have h_loc_1556 : FieldPointFunctor := valuation_condition_of_matrix k transcendence_basis_specialization_step
  have h_loc_15355 : valuation_subring_local_section_condition := valuation_restriction_criterion_1 k transcendence_basis_specialization_step h_loc_23875 h_loc_1556
  have h_loc_10204 : indexed_configuration := valued_field_extension_bound k transcendence_basis_specialization_step
  have h_loc_23679 : exists_frame_translation := intermediate_place_criterion k transcendence_basis_specialization_step h_loc_15555 h_loc_10204
  have h_loc_14373 : Span := mv_polynomial_condition_holds_3 k transcendence_basis_specialization_step h_loc_10204
  have h_loc_4698 : valuation_extension_condition := valued_extension_condition_holds k transcendence_basis_specialization_step
  have h_loc_2132 : frame_at_infinity_condition := intermediate_valuation_finiteness_holds k transcendence_basis_specialization_step
  have h_loc_1923 : exists_admissible_degree := valued_field_comparison_holds k transcendence_basis_specialization_step h_loc_9588 h_loc_14373 h_loc_4698 h_loc_2132
  have h_loc_4934 : small_range_analytic_section_condition := relative_valuation_criterion k transcendence_basis_specialization_step h_loc_11318
  have h_loc_4155 : is_valuation_restriction := intermediate_valuation_descent_holds k transcendence_basis_specialization_step h_loc_11318
  have h_loc_16593 : valuation_subring_of_trace_realization := valuation_intermediate_field_bound_1 k transcendence_basis_specialization_step
  have h_loc_23215 : valuation_compatibility_2 := valuation_compatibility_of_normal_level_1 k
  have h_loc_10652 : is_unramified_extension_1 := integral_pair_condition_holds k transcendence_basis_specialization_step
  have h_loc_12502 : valuation_subring_condition := intermediate_valuation_specialization_holds k transcendence_basis_specialization_step h_loc_11318 h_loc_10652
  have h_loc_16932 : invertible_frame_change := place_extension_criterion k
  have h_loc_7926 : IntegralSymplecticAffineMap := valued_subfield_comparison k
  have h_loc_11834 : ResidueDerivationData := valuation_restriction_property_holds k transcendence_basis_specialization_step
  have h_loc_3973 : field_extension_type := integral_extension_condition_holds k
  have h_loc_16828 : exists_larger_index := matrix_valuation_extension k
  have h_loc_7034 : tower_valuation_condition := valuation_matrix_comparison k
  have h_loc_16418 : valued_tower_condition_2 := finsupp_valuation_criterion k
  have h_loc_17550 : MonotoneSubadditiveFunctional := polynomial_degree_bound_of_valuation_laws k
  have h_loc_13853 : RationalUltrascale := scheme_valuation_criterion k
  have h_loc_7691 : PoleBoundData := number_field_polynomial_condition_holds k
  have h_loc_17791 : weighted_dimension_bound_1 := valuation_submodule_condition_holds k transcendence_basis_specialization_step
  have h_loc_25202 : is_local_equation_pair := valuation_span_condition_holds
  have h_loc_2873 : ideal_sequence_condition := valuation_submodule_criterion_1 k
  have h_loc_13778 : BoundedSpecialization := valuation_restriction_condition_5 k transcendence_basis_specialization_step h_loc_2873
  have h_loc_3750 : scaled_rank_bound_of_local_growth := valuation_extension_property_holds_2 k h_loc_25202 h_loc_2873 h_loc_13778
  have h_loc_17815 : bilinear_form_fiber_pairing_identities := relative_valuation_condition_holds k transcendence_basis_specialization_step h_loc_2873
  have h_loc_403 : local_extension_condition_2 := valued_tower_condition_holds k transcendence_basis_specialization_step h_loc_11318 h_loc_17791 h_loc_2873 h_loc_17815
  have h_loc_4129 : polynomial_map_pair_and_map_condition := intermediate_field_place_bound_1 k h_loc_3973 h_loc_2873 h_loc_3750 h_loc_17815 h_loc_403
  have h_loc_10559 : finite_variable_condition := number_field_polynomial_of_local_data h_loc_6330 h_loc_15355 h_loc_23679 h_loc_1923 h_loc_4934 h_loc_4155
    h_loc_16593 h_loc_23215 h_loc_12502 h_loc_16932 h_loc_7926
  have h_loc_23702 : Bounded_1 := ideal_height_condition_holds_1 k transcendence_basis_specialization_step h_loc_2873
  have h_loc_21830 : valuation_cube_identity := place_extension_hypothesis_holds k transcendence_basis_specialization_step h_loc_2873
  have h_loc_19808 : Int_103 := valued_matrix_estimate k transcendence_basis_specialization_step h_loc_2873 h_loc_21830
  have h_loc_4023 : Uniform_1 := valued_extension_transfer_holds_1 k h_loc_9588 h_loc_10559 h_loc_16828 h_loc_7034 h_loc_16418 h_loc_17791
  have h_loc_15444 : absolute_value_sum_dedekind_condition := integer_matrix_criterion k h_loc_16828 h_loc_7034 h_loc_16418 h_loc_17550 h_loc_13853 h_loc_23702 h_loc_21830 h_loc_19808 h_loc_7691
  have h_loc_21833 : branch_index_type := matrix_transfer k h_loc_16828 h_loc_16418 h_loc_21830 h_loc_25202 h_loc_2873
  have h_loc_2806 : bombieri_lang_height_hypothesis := intermediate_field_condition_holds_9 k transcendence_basis_specialization_step h_loc_10012 h_loc_2873 h_loc_21830
  exact polynomial_matrix_induction_step k it h_loc_11834 h_loc_3973 h_loc_4023 h_loc_15444 h_loc_15421 h_loc_11642 h_loc_23564 h_loc_12297 h_loc_21833 h_loc_2806 h_loc_13358 h_loc_4129
    h_loc_23943 h_loc_17815 h_loc_403 h_loc_2873

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
