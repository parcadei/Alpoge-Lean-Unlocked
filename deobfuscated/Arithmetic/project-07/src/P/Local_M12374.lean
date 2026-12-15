module
public import P.StableLiftFamilySucc_M78429
public import P.FiniteSetLogBound_M32997

@[expose] public section

namespace w_arith.V.EffectiveHeightBounds
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses exponential_integrability_inequality HeightTransfer_1 is_surjective_mod_prime MatrixImplicationChain Moc_101
variable {G : ℕ → ℕ}

def SmoothCenterResolutionWithNormalizedGap (G : ℕ → ℕ) : Prop := Pol_100.EquivariantRadialContraction G ∧ Pol_100.linear_system_solution_quot_size_bound G ∧ quot_of_size_height_bound G ∧ effective_growth_condition_2 G ∧ iterate_bound_intermediate_field_condition G ∧
  number_field_condition_22 G ∧ absolute_height_condition_37 G ∧ log_height_bound_of_nonvanishing G ∧ sized_number_field_absolute_value_condition G ∧ algebraic_point_condition_1 G

def resolution_of_theta_locus_and_coset_bound : Prop := ∀ G G', theta_locus_at 4 G G' → faltings_coset_bound_1 G → SmoothCenterResolutionWithNormalizedGap G'

def Local_1 (G : ℕ → ℕ) : Prop := SmoothCenterResolutionWithNormalizedGap G ∧ ded_100 G ∧ intermediate_field_condition_121 G ∧ intermediate_extension_bound_2 G ∧ prime_absolute_value_condition_4 G ∧
  prime_absolute_value_condition_2 G ∧ prime_absolute_value_condition_3 G ∧ absolute_value_poly_condition G ∧ chart_density_inequality_of_place_bounds G ∧ polynomial_system_elimination_condition G ∧
  number_field_extension_condition_15 G ∧ chart_gluing_field_extension_condition G ∧ number_field_polynomial_log_estimate G ∧ specialized_height_estimate G ∧ number_field_norm_property G ∧ has_bounded_coefficients G

def minimal_polynomial_growth_condition (G : ℕ → ℕ) : Prop := degree_height_bound_condition G G ∧ uniform_growth_condition_3 G G ∧ degree_height_condition_1 G G

structure WittHomogeneityHypotheses : Prop where
  dual : number_field_arithmetic_condition_7
  projection_mul_transport_absorb : FieldExtensionData.valuation_compatibility_with_absolute_values
  ext : FieldExtensionData.absolute_value_valuation_condition_1
  expansion : weighted_order_bound.directional_derivative_nonneg_criterion.arithmetic_field_extension_condition
  weighted_order_integrality : weighted_order_bound.directional_derivative_nonneg_criterion.derivation_commutes_with_field_embedding
  finite_place_sum_bound : weighted_order_bound.directional_derivative_nonneg_criterion.intermediate_field_iteration_condition
  exists_finsupp_finite_place_exponents : weighted_order_bound.is_surjective_mod_prime.AbsoluteValueExtensionLaws
  bracket : weighted_order_bound.absolute_value_independence_condition
  presentation_relation : weighted_order_bound.absolute_value_linear_condition
  short : weighted_order_bound.small_dual_vector_or_bounded_matrix
  wronskian : weighted_order_bound.MatrixImplicationChain.polynomial_reduction_condition
  simple : bombieri_lang_height_hypothesis.is_search_approximation
  exists_uniform_weight_relation : bombieri_lang_height_hypothesis.absolute_value_valuation_condition_14
  mab_100 : bombieri_lang_height_hypothesis.absolute_valuation_condition_15
  closure : bombieri_lang_height_hypothesis.derivation_extends_to_algebraic_closure
  above : weighted_order_bound.Moc_101.tower_local_absolute_value_condition
  rankOne : weighted_order_bound.Moc_101.det_rank_one_update_bound
  compare : has_negligible_height.weighted_eval_absolute_value_condition
  le : has_negligible_height.height_approximation_condition_1
  sum : AffineRatioCover.number_field_polynomial_bound_10
  count : AffineRatioCover.arithmetic_mv_polynomial_condition_1
  etale : coordinate_condition_of_specialization
  tangent : uniform_polynomial_condition

structure PolynomialLiftingPrinciples : Prop where
  mono : wronskian_product_bounds_transfer
  values : admissibility_core_hypothesis_1
  lift : section_frame_intermediate_field_condition
  cut : subfield_descent_condition
  exists_chart_for_parameter_fiber : intermediate_field_condition_of_lift
  next : arithmetic_subfield_condition_1
  kernel : intermediate_number_field_condition
  relative : intermediate_number_field_generator_bound
  push : algebraic_bound_lifting
  global_valuation_condition_holds_1 : arithmetic_field_condition_3
  root : number_field_absolute_value_comparison_1
  minpoly : archimedean_bound_2
  is_algebraic_of_is_integral_adjoin : absolute_height_of_theta_locus_and_contraction
  factor : local_absolute_value_condition_3
  simple : absolute_value_bound_of_lift_and_contraction
  extend : absolute_value_condition_of_theta_locus
  transfer : field_absolute_bound
  exists_integral_tuple_of_valuation_bounds : number_field_absolute_bound_9
  exists_relation_nonzero_mod_residue : product_formula_condition_2
  expansion : global_absolute_value_condition_1
  pivot : block_normalization_of_lift
  absolute_value_extension_estimate : determinant_bounds_of_block_normalization
  prime_abs_value_condition_1 : prime_abs_of_extension_laws
  prime_absolute_value_condition_1 : local_prime_condition_2
  prime_absolute_value_condition_5 : local_jacobian_bounds_of_derivation_data
  exists_large_parameter_threshold : absolute_value_poly_condition_of_lift
  presentation_relation : adapted_basis_of_log_derivative_data
  local_exponent_sum_sub_correction : prime_abs_value_condition_2
  level : logarithmic_sum_condition
  dichotomy : prime_absolute_value_condition_15
  commuting : polynomial_family_of_lift
  wronskian : degree_condition_of_polynomial_reduction
  differential_membership_iff : multivariate_degree_of_theta_locus
  minpoly_polynomial_condition : polynomial_identity_of_lift_and_degree
  degree : polynomial_relation_of_lift_and_prime_abs
  exi_130 : number_field_extension_of_elimination
  minpoly_auxiliary_condition : height_condition_of_lift_and_prime_abs
  evaluation_at_injective_places : polynomial_support_of_lift
  leading : polynomial_relation_condition_3
  order : coefficient_condition_of_degree_and_support
  complex_matrix_reduction_consequences : field_extension_of_theta_locus
  projection_mul_transport_absorb : polynomial_expansion_of_lift
  split : multivariate_coefficient_bound
  gate : polynomial_extension_of_lift
  quotient : polynomial_elimination_of_lift
  space : mv_polynomial_reduction_condition_1
  tower_1 : polynomial_evaluation_condition_6
  number_field_extension_data : num_104
  sum : arithmetic_degree_condition_4

structure AdjoinHeightConditions : Prop where
  level : number_field_extension_property_1
  adjoin : section_frame_number_field_adjoin_condition
  finite_submodule_data : is_prime_absolute_value
  height : rational_height_bound_of_extension_laws
  mono : local_prime_absolute_condition
  step : arithmetic_polynomial_of_padic_section
  exists_large_parameter_threshold : field_model_condition_1
  free : height_growth_condition_4
  exists_uniform_bound_of_induction : evaluation_height_bound_1
  pole : number_field_polynomial_condition_of_contraction
  tower_1 : finite_log_bound_of_estimate
  base : exists_section_with_wronskian_product_bounds
  minpoly : minpoly_coeff_height_bound_1
  minimal_polynomial_condition_11 : polynomial_evaluation_of_finite_log_bound
  frames : algebraic_coordinate_condition_2
  quot : finite_log_arithmetic_polynomial_condition
  valuation_monomial_lt_comparison : uniform_growth_of_polynomial_lift
  field : bounded_extension_condition_1
  number_field_polynomial_condition_33 : arithmetic_coordinate_property
  height_bound_of_error_estimate : arithmetic_specialization_condition_2

theorem stable_lift_fourfold_jump (k : WittHomogeneityHypotheses) (s : PolynomialLiftingPrinciples) (h₀ : Num_100 G) (reduction_lifts_iff_dvd_sub : StableLiftFamily G^[99 ^ 0] SmoothCenterResolutionWithNormalizedGap) :
    StableLiftFamily (jump_1^[4] G) Local_1 := by
  have h₁ := h₀.jump_1
  have h₂ := h₁.jump_1
  have h₃ := h₂.jump_1
  have exists_injective_matrix_extension := s.prime_abs_value_condition_1 k.exists_finsupp_finite_place_exponents
  have wr := s.wronskian k.wronskian
  have va := h₀.stable_lift_family_succ 0 fun _ h => s.values _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 0).1 (reduction_lifts_iff_dvd_sub.at h₀ 0).2.2.1
  have ch := h₀.stable_lift_family_succ 0 fun _ h => s.exists_chart_for_parameter_fiber k.dual s.lift k.etale _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 0).1
  have mem_succ_of_bounded_iteration := h₀.stable_lift_family_succ 0 fun _ h => s.next s.cut _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 0).2.2.1
  have ke := h₀.stable_lift_family_succ 0 fun _ h => s.kernel _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 0).2.2.1
  have eval_append_rename_right := h₀.stable_lift_family_succ 1 fun _ h => s.relative _ _ h (ke.at h₀ 1)
  have pu := h₀.stable_lift_family_succ 2 fun _ h => s.push k.projection_mul_transport_absorb k.expansion _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 2).1 (va.at h₀ 2) (eval_append_rename_right.at h₀ 2)
  have ce := h₀.stable_lift_family_succ 0 fun _ h => s.global_valuation_condition_holds_1 _ _ h
  have transformed_chart_value := h₀.stable_lift_family_succ 0 fun _ h => s.root _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 0).1
  have mp := h₀.stable_lift_family_succ 0 fun _ h => s.minpoly _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 0).1
  have fa := h₀.stable_lift_family_succ 1 fun _ h => s.factor _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 1).1 (transformed_chart_value.at h₀ 1)
  have matrix_transform_bound_mono_1 := h₀.stable_lift_family_succ 2 fun _ h => s.simple k.projection_mul_transport_absorb _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 2).1 (ce.at h₀ 2) (transformed_chart_value.at h₀ 2) (fa.at h₀ 2)
  have filtered_prime_power_condition := h₀.stable_lift_family_succ 0 fun _ h => s.transfer _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 0).1 (reduction_lifts_iff_dvd_sub.at h₀ 0).2.2.2.2.2.2.1
  have complex_coordinate_components := h₀.stable_lift_family_succ 0 fun _ h => s.pivot _ _ h
  have chart_coordinate_criterion := h₀.stable_lift_family_succ 1 fun _ h => s.absolute_value_extension_estimate _ _ h (complex_coordinate_components.at h₀ 1)
  have de := h₀.stable_lift_family_succ 0 fun _ h => s.prime_absolute_value_condition_1 k.expansion _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 0).1 (reduction_lifts_iff_dvd_sub.at h₀ 0).2.1
  have exists_witness_of_auxiliary_minor := h₀.stable_lift_family_succ 1 fun _ h => s.prime_absolute_value_condition_5 k.exists_finsupp_finite_place_exponents k.expansion _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 1).1 (va.at h₀ 1) (de.at h₀ 1)
  have valuation_bound_polynomial_eval := h₀.stable_lift_family_succ 2 fun _ h =>
    s.exists_large_parameter_threshold k.expansion k.ext exists_injective_matrix_extension _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 2).1 (de.at h₀ 2) (exists_witness_of_auxiliary_minor.at h₀ 2) (chart_coordinate_criterion.at h₀ 2).2.2
  have cs := h₀.stable_lift_family_succ 1 fun _ h => s.presentation_relation k.expansion k.bracket k.presentation_relation _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 1).1 (de.at h₀ 1)
  have cg := h₀.stable_lift_family_succ 2 fun _ h => s.local_exponent_sum_sub_correction k.exists_finsupp_finite_place_exponents exists_injective_matrix_extension k.bracket _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 2).1 (va.at h₀ 2) (de.at h₀ 2)
    (exists_witness_of_auxiliary_minor.at h₀ 2) (chart_coordinate_criterion.at h₀ 2).1 (chart_coordinate_criterion.at h₀ 2).2.1
  have differential_system_pairing := h₀.stable_lift_family_succ 2 fun _ h => s.dichotomy k.exists_finsupp_finite_place_exponents k.short _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 2).1 (de.at h₀ 2) (exists_witness_of_auxiliary_minor.at h₀ 2)
  have valuation_det_le_of_span := h₀.stable_lift_family_succ 1 fun _ h => s.commuting k.expansion _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 1).1 (va.at h₀ 1) (de.at h₀ 1)
  have dg := h₀.stable_lift_family_succ 1 fun _ h => s.degree _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 1).1 (de.at h₀ 1)
  have is_semisimple_ad_of_commuting := h₀.stable_lift_family_succ 2 fun _ h => s.exi_130 _ _ h (va.at h₀ 2) (de.at h₀ 2) (dg.at h₀ 2)
  have eigenvalue_valuation_eq_of_integral_left_mul := h₀.stable_lift_family_succ 2 fun _ h => s.minpoly_auxiliary_condition k.exists_finsupp_finite_place_exponents exists_injective_matrix_extension _ _ h (exists_witness_of_auxiliary_minor.at h₀ 2)
  have fd := h₀.stable_lift_family_succ 0 fun _ h => s.projection_mul_transport_absorb k.projection_mul_transport_absorb k.expansion _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 0).1
  have sd := h₀.stable_lift_family_succ 0 fun _ h => s.split k.expansion _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 0).1
  have sg := h₀.stable_lift_family_succ 3 fun _ h => s.gate s.mono k.dual k.weighted_order_integrality k.finite_place_sum_bound _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 3).1 (va.at h₀ 3)
    (ce.at h₀ 3) (pu.at h₀ 3) (reduction_lifts_iff_dvd_sub.at h₀ 3).2.2.2.2.1
  have cartan_sum_bracket_generators := h₀.stable_lift_family_succ 1 fun _ h => s.tower_1 k.dual k.ext s.lift _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 1).1 (transformed_chart_value.at h₀ 1)
  have cf := h₀.stable_lift_family_succ 0 fun _ h =>
    s.number_field_extension_data k.dual k.ext k.compare _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 0).1 (reduction_lifts_iff_dvd_sub.at h₀ 0).2.2.1 (reduction_lifts_iff_dvd_sub.at h₀ 0).2.2.2.2.2.1
  have exists_subst_hom_preserving_constant := h₀.stable_lift_family_succ 0 fun _ h => s.sum k.above k.rankOne _ _ h
  have norm_bound_operator_action := h₁.stable_lift_of_theta_locus fun _ h => s.is_algebraic_of_is_integral_adjoin k.simple k.exists_uniform_weight_relation k.mab_100 _ _ h ((reduction_lifts_iff_dvd_sub.next h₀).at h₁ 0).1
    ((transformed_chart_value.next h₀).at h₁ 0) ((mp.next h₀).at h₁ 0)
  have wo := h₀.stable_lift_of_theta_locus fun _ h => s.differential_membership_iff _ _ h (reduction_lifts_iff_dvd_sub.at h₀ 0).1
  have i₁ := reduction_lifts_iff_dvd_sub.next h₀
  have io := h₁.stable_lift_family_succ 0 fun _ h => s.minpoly_polynomial_condition k.expansion wr _ _ h (i₁.at h₁ 0).1 (wo.at h₁ 0)
  have function_subring_on := h₁.stable_lift_family_succ 0 fun _ h => s.evaluation_at_injective_places k.exists_finsupp_finite_place_exponents s.level _ _ h (i₁.at h₁ 0).1 ((va.next h₀).at h₁ 0)
    ((de.next h₀).at h₁ 0) ((exists_witness_of_auxiliary_minor.next h₀).at h₁ 0) (wo.at h₁ 0)
  have mem_of_compatible_ring_lift := h₁.stable_lift_family_succ 1 fun _ h => s.order k.exists_finsupp_finite_place_exponents s.leading _ _ h (i₁.at h₁ 1).1 ((va.next h₀).at h₁ 1)
    ((de.next h₀).at h₁ 1) ((exists_witness_of_auxiliary_minor.next h₀).at h₁ 1) (wo.at h₁ 1) (function_subring_on.at h₁ 1)
  have two : ∀ {P i}, StableLiftFamily G^[99 ^ i] P → i ≤ 99 → StableLiftFamily (jump_1 (jump_1 G))^[99 ^ 0] P := fun h hi => (h.next h₀ hi).next h₁
  have three : ∀ {P i}, StableLiftFamily G^[99 ^ i] P → i ≤ 99 → StableLiftFamily (jump_1 (jump_1 (jump_1 G)))^[99 ^ 0] P :=
    fun h hi => (two h hi).next h₂
  have i₂ := i₁.next h₁
  have i₃ := i₂.next h₂
  have al := h₂.stable_lift_of_theta_locus fun _ h => s.complex_matrix_reduction_consequences wr _ _ h (i₂.at h₂ 0).1 ((two va (by norm_num)).at h₂ 0)
    ((two exists_witness_of_auxiliary_minor (by norm_num)).at h₂ 0) ((wo.next h₁).at h₂ 0) ((two valuation_det_le_of_span (by norm_num)).at h₂ 0) ((io.next h₁).at h₂ 0)
    ((two is_semisimple_ad_of_commuting (by norm_num)).at h₂ 0) ((two eigenvalue_valuation_eq_of_integral_left_mul (by norm_num)).at h₂ 0) ((mem_of_compatible_ring_lift.next h₁).at h₂ 0)
  have ex := h₂.stable_lift_of_theta_locus fun _ h => s.extend _ _ h (norm_bound_operator_action.at h₂ 0) ((two matrix_transform_bound_mono_1 (by norm_num)).at h₂ 0)
  have le := h₂.stable_lift_family_succ 0 fun _ h => s.expansion k.ext k.closure s.exists_integral_tuple_of_valuation_bounds _ _ h (i₂.at h₂ 0).1
    ((two ce (by norm_num)).at h₂ 0) (norm_bound_operator_action.at h₂ 0) ((two filtered_prime_power_condition (by norm_num)).at h₂ 0)
  have lp := h₃.stable_lift_family_succ 0 fun _ h => s.exists_relation_nonzero_mod_residue k.projection_mul_transport_absorb k.ext k.closure s.exists_integral_tuple_of_valuation_bounds _ _ h (i₃.at h₃ 0).1
    ((three ce (by norm_num)).at h₃ 0) (ex.at h₃ 0) ((three filtered_prime_power_condition (by norm_num)).at h₃ 0)
  have lq := h₃.stable_lift_family_succ 1 fun _ h => s.quotient _ _ h (i₃.at h₃ 1).1 ((three va (by norm_num)).at h₃ 1)
    ((three de (by norm_num)).at h₃ 1) ((three exists_witness_of_auxiliary_minor (by norm_num)).at h₃ 1) ((three fd (by norm_num)).at h₃ 1)
    ((three sd (by norm_num)).at h₃ 1) (lp.at h₃ 1)
  have separating_coordinates_smul := h₃.stable_lift_family_succ 2 fun _ h => s.space s.mono k.exists_finsupp_finite_place_exponents _ _ h ((three va (by norm_num)).at h₃ 2)
    ((three exists_witness_of_auxiliary_minor (by norm_num)).at h₃ 2) ((three fd (by norm_num)).at h₃ 2) ((three sg (by norm_num)).at h₃ 2)
    (lq.at h₃ 2)
  intro G' hG
  have four : ∀ {P i}, StableLiftFamily G^[99 ^ i] P → i ≤ 99 → P G' := fun h hi => ((three h hi).next h₃) _ hG
  exact ⟨four reduction_lifts_iff_dvd_sub (by norm_num), four va (by norm_num), four ch (by norm_num), four mem_succ_of_bounded_iteration (by norm_num),
    four de (by norm_num), four exists_witness_of_auxiliary_minor (by norm_num), four cs (by norm_num), four valuation_bound_polynomial_eval (by norm_num), four cg (by norm_num),
    four differential_system_pairing (by norm_num), (al.next h₃) _ hG, (separating_coordinates_smul.next h₃) _ hG, four cartan_sum_bracket_generators (by norm_num), four cf (by norm_num),
    ((le.next h₂).next h₃) _ hG, four exists_subst_hom_preserving_constant (by norm_num)⟩

theorem iterated_jump_relation (t : AdjoinHeightConditions) (h : Num_100 G) (loc : StableLiftFamily G Local_1) : arithmetic_polynomial_condition (jump_1 G) (jump_1^[3] G)^[99 ^ 0] :=
  have l := loc _ h.le_jump_of_two_iterate_bounds
  t.adjoin _ (jump_1^[2] G) _ ⟨h.prime_power_window_iterate_jump_1 2, fun _ => le_rfl⟩ (t.level _ _ ⟨h.jump_1, fun _ => le_rfl⟩ l.2.2.1 l.2.2.2.1)

theorem window_bound_of_iterated_jump (h : Num_100 G) (i : ℕ) {G' : ℕ → ℕ} (hG : ∀ b, (jump_1^[3] G)^[99 ^ (i + 1)] b ≤ G' b) :
    PadicSectionData G (jump_1 G) (jump_1^[3] G)^[99 ^ i] G' :=
  ⟨theta_locus_at.lift (i := 0) ⟨h, fun _ => le_rfl⟩,
    fun b => (h.iterate_jump_le_add 1 2 b).trans ((h.prime_power_window_iterate_jump_1 3).polynomial_cost_le_iterate (Nat.zero_le i) b), (h.prime_power_window_iterate_jump_1 3).lift_iterate_of_prime_power_window i hG⟩

theorem transfer_of_polynomial_solution (k : WittHomogeneityHypotheses) (s : PolynomialLiftingPrinciples) (t : AdjoinHeightConditions) (h : Num_100 G) (loc : StableLiftFamily G Local_1) :
    StableLiftFamily (exists_uniform_bound_of_induction G) fun G' => admissible_degree_predicate G' fun _ => True := by
  have step : ∀ {G}, Num_100 G → StableLiftFamily G Local_1 → derivation_family_rank_reduction G (jump_1^[3] G)^[99 ^ 1] := fun h loc =>
    have ⟨⟨la, _, he, _⟩, va, _, _, de, exists_witness_of_auxiliary_minor, cs, valuation_bound_polynomial_eval, cg, _⟩ := loc _ fun _ => le_rfl
    t.step s.mono (t.finite_submodule_data k.expansion k.ext) (t.height k.exists_finsupp_finite_place_exponents) s.level _ _ _ _ (window_bound_of_iterated_jump h 0 fun _ => le_rfl)
      la he va de exists_witness_of_auxiliary_minor cs valuation_bound_polynomial_eval cg (iterated_jump_relation t h loc)
  have top : ∀ n b, (jump_1^[3] (jump_1^[4 * n] G))^[99 ^ (1 + 1)] b ≤ jump_1^[4 * n + 4] G b := fun n b => by
    rw [Nat.add_comm (4 * n), Function.iterate_add_apply]
    exact ((h.prime_power_window_iterate_jump_1 _).prime_power_window_iterate_jump_1 3).iterate_pow_le_jump (by norm_num) b
  have up : ∀ n, StableLiftFamily (jump_1^[4 * n] G) Local_1 := fun n _ hG => loc _ fun b => by
    have := h.iterate_jump_le_add 0 (4 * n) b
    rw [Nat.zero_add] at this
    exact this.trans (hG b)
  have below : ∀ n, degree_condition_3 (jump_1^[4 * n] G) n := fun n => by
    induction n with
    | zero => exact fun _ _ _ _ _ _ _ hr => absurd hr (Nat.not_lt_zero _)
    | succ n ih =>
      obtain ⟨-, va, -, -, -, -, -, valuation_bound_polynomial_eval, -, differential_system_pairing, al, separating_coordinates_smul, -⟩ := up n _ fun _ => le_rfl
      exact t.exists_large_parameter_threshold s.mono n _ _ _ _ (window_bound_of_iterated_jump (h.prime_power_window_iterate_jump_1 _) 1 (top n)) va differential_system_pairing (t.mono _ valuation_bound_polynomial_eval) al separating_coordinates_smul
        (step (h.prime_power_window_iterate_jump_1 _) (up n)) ih
  refine (t.exists_uniform_bound_of_induction s.mono G h).2.2 fun n => ?_
  obtain ⟨-, va, -, -, -, -, -, -, -, differential_system_pairing, -⟩ := up n _ fun _ => le_rfl
  exact t.free s.mono k.expansion n _ _ _ _ (window_bound_of_iterated_jump (h.prime_power_window_iterate_jump_1 _) 1 (top n)) va differential_system_pairing (step (h.prime_power_window_iterate_jump_1 _) (up n)) (below n)

theorem stable_lift_iterate_one {P : (ℕ → ℕ) → Prop} (h : StableLiftFamily G P) : StableLiftFamily G^[99 ^ 0] P := h

theorem stable_lift_iterate_jump_1 {P : (ℕ → ℕ) → Prop} (hG : Num_100 G) (h : StableLiftFamily G P) (n : ℕ) : StableLiftFamily (jump_1^[n] G) P :=
  fun _ h' => h _ fun b => (Nat.zero_add n ▸ hG.iterate_jump_le_add 0 n b :).trans (h' b)

theorem finite_log_bound_iterate_jump (k : WittHomogeneityHypotheses) (s : PolynomialLiftingPrinciples) (t : AdjoinHeightConditions) (h : Num_100 G) (loc : StableLiftFamily G Local_1)
    (free : admissible_degree_predicate G fun _ => True) : finite_set_log_bound (jump_1^[3 + 1] G) := by
  have h₃ := h.prime_power_window_iterate_jump_1 3
  have pole : number_field_polynomial_log_condition (jump_1^[3] G)^[99 ^ (0 + 1)] :=
    t.pole s.mono k.ext k.exists_finsupp_finite_place_exponents s.level _ _ _ _ (window_bound_of_iterated_jump h 0 fun _ => le_rfl) (loc _ fun _ => le_rfl).1.1
      (loc _ fun _ => le_rfl).2.1 free (iterated_jump_relation t h loc)
  obtain ⟨⟨la, -⟩, va, -, -, -, -, -, -, -, -, -, -, -, cf, le, exists_subst_hom_preserving_constant⟩ := (stable_lift_iterate_one (stable_lift_iterate_jump_1 h loc 3)).at h₃ (0 + 1)
  rw [Function.iterate_succ_apply']
  exact t.tower_1 s.mono _ _ (h₃.lift_iterate_of_prime_power_window (0 + 1) (h₃.iterate_pow_le_jump (by norm_num))) la va cf le pole exists_subst_hom_preserving_constant

theorem evaluation_condition_iterate_jump (k : WittHomogeneityHypotheses) (s : PolynomialLiftingPrinciples) (t : AdjoinHeightConditions) (h : Num_100 G) (loc : StableLiftFamily G Local_1)
    (tower_1 : finite_set_log_bound G) : height_discriminant_specialization_criterion (jump_1^[3 + 1] G) := by
  obtain ⟨⟨la, -, -, ta, -⟩, -, -, -, -, -, -, -, -, -, -, -, cartan_sum_bracket_generators, -⟩ := loc _ fun _ => le_rfl
  rw [Function.iterate_succ_apply']
  exact t.minimal_polynomial_condition_11 s.mono t.base t.minpoly k.tangent _ _ _ _ (window_bound_of_iterated_jump h 0 ((h.prime_power_window_iterate_jump_1 3).iterate_pow_le_jump (by norm_num)))
    la ta cartan_sum_bracket_generators tower_1 (iterated_jump_relation t h loc)

theorem arithmetic_growth_of_auxiliary_bounds (k : WittHomogeneityHypotheses) (t : AdjoinHeightConditions) (h : Num_100 G) (loc : StableLiftFamily G Local_1) (integral_field_realization_norm_of_coords : height_discriminant_specialization_criterion G) :
    minimal_polynomial_growth_condition (jump_1 G) := by
  have reduction_lifts_iff_dvd_sub : StableLiftFamily G^[99 ^ 0] SmoothCenterResolutionWithNormalizedGap := fun _ h' => (loc _ h').1
  have fr := h.stable_lift_family_succ 0 fun _ h' => t.frames k.le _ _ h' (reduction_lifts_iff_dvd_sub.at h 0).2.2.1 (reduction_lifts_iff_dvd_sub.at h 0).2.2.2.1 integral_field_realization_norm_of_coords
  have finite_type_of_open_fiber_point := h.stable_lift_family_succ 1 fun _ h' => t.quot _ _ h' (reduction_lifts_iff_dvd_sub.at h 1).2.2.1 (fr.at h 1)
  have tm := h.stable_lift_family_succ 2 fun _ h' => t.valuation_monomial_lt_comparison _ _ h' (finite_type_of_open_fiber_point.at h 2)
  have admissible_weight_valuation_bound_1 := h.stable_lift_family_succ 1 fun _ h' => t.field _ _ h' (reduction_lifts_iff_dvd_sub.at h 1).1 (reduction_lifts_iff_dvd_sub.at h 1).2.2.2.2.2.2.2.2.1 (fr.at h 1)
  have exists_orbit_parameters := h.stable_lift_family_succ 2 fun _ h' => t.number_field_polynomial_condition_33 k.sum k.count _ _ h' (reduction_lifts_iff_dvd_sub.at h 2).1 (reduction_lifts_iff_dvd_sub.at h 2).2.2.2.2.2.2.2.1
    (reduction_lifts_iff_dvd_sub.at h 2).2.2.2.2.2.2.2.2.2 (admissible_weight_valuation_bound_1.at h 2)
  exact ⟨fr _ (h.iterate_pow_le_jump (by norm_num)), tm _ (h.iterate_pow_le_jump (by norm_num)),
    t.height_bound_of_error_estimate k.dual k.ext _ (exists_orbit_parameters _ (h.iterate_pow_le_jump (by norm_num)))⟩

theorem minpoly_bound_of_block_condition (k : WittHomogeneityHypotheses) (s : PolynomialLiftingPrinciples) (t : AdjoinHeightConditions) (base : iterate_field_degree_condition) (stable_lift_resolution_of_section_frames : resolution_of_theta_locus_and_coset_bound)
    {B blockSize_1 : ℕ → ℕ} (curve_equation_bounds : polynomial_bound_condition B) (pass : block_size_condition blockSize_1) : minimal_polynomial_growth_condition (block_growth B blockSize_1) := by
  obtain ⟨h₀, hc⟩ := base B blockSize_1 curve_equation_bounds pass
  have exists_complementary_rational_matrices : ∀ {α : Type} (f : α → α) x, f^[8] x = f^[4] (f^[4] x) := fun _ _ => rfl
  have nine : ∀ {α : Type} (f : α → α) x, f^[9] x = f (f^[3 + 1] (f^[3 + 1] x)) := fun _ _ => rfl
  rw [block_growth, exists_complementary_rational_matrices, nine]
  generalize baseBound_1 B blockSize_1 = G at h₀ hc
  have reduction_lifts_iff_dvd_sub : StableLiftFamily (jump_1^[4] G) SmoothCenterResolutionWithNormalizedGap := fun _ h => stable_lift_resolution_of_section_frames _ _ ⟨h₀, h⟩ hc
  have loc := stable_lift_fourfold_jump k s (h₀.prime_power_window_iterate_jump_1 4) (stable_lift_iterate_one reduction_lifts_iff_dvd_sub)
  have h₈ := (h₀.prime_power_window_iterate_jump_1 4).prime_power_window_iterate_jump_1 4
  obtain ⟨hC, hle, -⟩ := t.exists_uniform_bound_of_induction s.mono _ h₈
  have free := transfer_of_polynomial_solution k s t h₈ loc _ fun _ => le_rfl
  replace loc : StableLiftFamily (exists_uniform_bound_of_induction (jump_1^[4] (jump_1^[4] G))) Local_1 := fun _ h => loc _ fun b => (hle b).trans (h b)
  exact arithmetic_growth_of_auxiliary_bounds k t ((hC.prime_power_window_iterate_jump_1 _).prime_power_window_iterate_jump_1 _) (stable_lift_iterate_jump_1 (hC.prime_power_window_iterate_jump_1 _) (stable_lift_iterate_jump_1 hC loc _) _)
    (evaluation_condition_iterate_jump k s t (hC.prime_power_window_iterate_jump_1 _) (stable_lift_iterate_jump_1 hC loc _) (finite_log_bound_iterate_jump k s t hC loc free))

end w_arith.V.EffectiveHeightBounds
