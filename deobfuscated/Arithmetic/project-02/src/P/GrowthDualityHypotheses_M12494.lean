import P.LogGrowthCondition_M55739

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

structure GrowthDualityHypotheses (G : ℕ → ℕ) : Prop where
  good : Num_100 G
  pole : FieldExtensionData.valuation_unit_ratio_representation
  dual : FieldExtensionData.valuation_compatibility_with_absolute_values
  ext : FieldExtensionData.absolute_value_valuation_condition_1
  valuation_polynomial_condition_29 : MonotoneChainCompleteness.ArithmeticValuations.global_height_condition_5
  integral_submodule_valuation_data : integrality_of_nonzero_coordinate_1
  field_valuation_condition_1 : uniform_test_valuation_integrality_condition
  integral_submodule_data : polynomial_expansion_condition_2
  valuation_polynomial_data_2 : exists_simple_residue_equation
  conductor : SzpiroConjectureSharp_1
  lift : independent_specialization
  etale : coordinate_condition_of_specialization
  count : AffineRatioCover.arithmetic_mv_polynomial_condition_1
  exists_bihomogeneous_coordinates : StableLiftFamily G^[99 ^ 0] Pol_100.EquivariantRadialContraction
  global_valuation_condition_holds_1 : StableLiftFamily G^[99 ^ 0] adapted_basis_valuation_condition
  integral_extension_condition_iterate_jump : StableLiftFamily G^[99 ^ 0] Pol_100.siegel_family_integral_extension_condition
  generator : StableLiftFamily G^[99 ^ 0] valuation_extension_bound
  prime_condition_change_point : StableLiftFamily G^[99 ^ 0] Sub_100
  der_100 : StableLiftFamily G^[99 ^ 0] UniformTestBounds
  is_algebraic_of_is_integral_adjoin : StableLiftFamily (jump_1 G)^[99 ^ 0] HeightTransfer_1.differential_point_height_condition
  model : StableLiftFamily (jump_1 G)^[99 ^ 0] log_derivative_unit_det_criterion.log_derivative_mem_valuation_subring

structure ModelLiftingPrinciples : Prop where
  integral_valuation_condition_11 : integral_valuation_condition_5
  valuation_integrality_condition_19 : integral_valuation_extension_6
  valuation_integrality_bound : integral_valuation_restriction
  power : integral_valuation_comparison
  integral_valuation_condition_4 : integral_valuation_locality
  denominator : extension_condition_of_finite_place_and_integral
  bounded_degree_values : integral_valuation_condition_16
  integral_valuation_condition_9 : integral_valuation_descent
  log_bound_2 : real_log_bound_1
  valuation_integrality_condition_11 : integral_valuation_lifting
  cut : cut_out_in_weight_of_norm_mean
  valuation_integrality_condition_20 : integral_valuation_specialization
  round : valuation_integrality_condition_6
  valuation_ring_condition_7 : integral_valuation_extension
  step : cone_tangent_specialization_condition
  shrink : size_hypothesis
  integral_element_bound : integral_valuation_finiteness
  log_estimate_1 : logarithmic_bound_lift
  exists_supported_symplectic_reduction : number_field_height_bound_condition
  compatibility_condition_25 : local_section_analytic_derivative_condition_1
  points : logarithmic_growth_lift
  logarithmic_bounds : four_term_bounds_of_polynomial_relation

structure ArithmeticHypotheses : Prop where
  size : finite_log_bound
  finite_index_condition_55 : vandermonde_linear_factor_bound
  finite_polynomial_system_estimate : homogeneous_polynomial_condition_1
  divisors : number_field_polynomial_bound_33
  integers : number_field_polynomial_evaluation
  complex : number_field_polynomial_interpolation
  number_field_polynomial_condition_156 : number_field_polynomial_generation
  monic : arithmetic_coefficient_bound_4
  integral_polynomial_bound_spec_of_log_height : arithmetic_polynomial_condition_10
  arithmetic_polynomial_condition_19 : arithmetic_polynomial_condition_69
  growth_condition_polynomial_size_bound : number_field_polynomial_separation
  canonical : number_field_polynomial_reduction_10
  powers : number_field_polynomial_specialization_3

variable {G : ℕ → ℕ}

theorem stable_lift_iterated_jump (t : GrowthDualityHypotheses G) (p : ModelLiftingPrinciples) (filtered_piece_le_homogeneous_image : weighted_power_valuation_bound) :
    StableLiftFamily (jump_1 (jump_1 (jump_1 (jump_1 G))))^[99 ^ 1] exists_common_form_multiplier := by
  have h₀ := t.good
  have h₁ := h₀.jump_1
  have h₂ := h₁.jump_1
  have h₃ := h₂.jump_1
  have h₄ := h₃.jump_1
  have pl := p.integral_valuation_condition_11 t.integral_submodule_valuation_data t.field_valuation_condition_1 t.integral_submodule_data
  have ul := h₀.stable_lift_family_succ 0 fun _ h => p.integral_valuation_condition_4 t.conductor _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 0) (t.generator.at h₀ 0)
  have zero_free_polydisc_iff_ring_bifiltration := h₀.stable_lift_family_succ 0 fun _ h => p.bounded_degree_values t.pole _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 0) (t.generator.at h₀ 0)
  have fs := h₀.stable_lift_family_succ 1 fun _ h =>
    p.integral_valuation_condition_9 pl _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 1) (p.denominator t.pole pl _ (ul.at h₀ 1)) (zero_free_polydisc_iff_ring_bifiltration.at h₀ 1)
  have eventually_one_le_weighted_norm_sq := h₀.stable_lift_family_succ 0 fun _ h => p.cut _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 0)
  have transformed_chart_value := h₀.stable_lift_family_succ 0 fun _ h => p.round t.integral_submodule_data (p.valuation_integrality_condition_19 t.valuation_polynomial_data_2) _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 0)
    (t.prime_condition_change_point.at h₀ 0) (t.der_100.at h₀ 0)
  have l₁ := t.exists_bihomogeneous_coordinates.next h₀
  have sf := h₁.stable_lift_family_succ 0 fun _ h => p.log_bound_2 t.dual t.ext t.valuation_polynomial_condition_29 _ _ h (l₁.at h₁ 0)
    ((t.global_valuation_condition_holds_1.next h₀).at h₁ 0) (t.is_algebraic_of_is_integral_adjoin.at h₁ 0) (t.model.at h₁ 0)
  have lw := h₁.stable_lift_family_succ 1 fun _ h => p.valuation_integrality_condition_20 _ _ h (l₁.at h₁ 1) ((t.global_valuation_condition_holds_1.next h₀).at h₁ 1) (sf.at h₁ 1)
    (p.valuation_integrality_condition_11 t.pole _ ((t.integral_extension_condition_iterate_jump.next h₀).at h₁ 1))
  have rw := h₁.stable_lift_of_theta_locus fun _ h => p.valuation_ring_condition_7 _ _ h ((transformed_chart_value.next h₀).at h₁ 0)
  have l₂ := l₁.next h₁
  have st := h₂.stable_lift_family_succ 0 fun _ h => p.step _ _ h (l₂.at h₂ 0) (((eventually_one_le_weighted_norm_sq.next h₀).next h₁).at h₂ 0)
    ((lw.next h₁).at h₂ 0) (rw.at h₂ 0)
  have sh := h₃.stable_lift_of_theta_locus fun _ h => p.shrink _ _ h ((st.next h₂).at h₃ 0)
  exact h₄.stable_lift_family_succ 0 fun _ h => p.integral_element_bound filtered_piece_le_homogeneous_image (p.power (p.valuation_integrality_bound t.field_valuation_condition_1 t.dual t.ext)) _ _ h
    (((l₂.next h₂).next h₃).at h₄ 0) (((((fs.next h₀).next h₁).next h₂).next h₃).at h₄ 0) (sh.at h₄ 0)

theorem stable_lift_of_degree_height (t : GrowthDualityHypotheses G) (p : ModelLiftingPrinciples) (sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) {G₀ H : ℕ → ℕ} (h₀ : Num_100 H)
    (h_le_7118 : ∀ b, G₀ b ≤ H b) (le : ∀ b, G b ≤ H b) (small : StableLiftFamily H^[99 ^ 1] exists_common_form_multiplier) :
    (polynomial_submodule_integrality_condition.degree_height_condition_1 G₀ → StableLiftFamily (jump_1 (jump_1 H))^[99 ^ 1] (four_term_bounds vector_height_discriminant_bound)) ∧
      (log_growth_condition G₀ → StableLiftFamily (jump_1 (jump_1 H))^[99 ^ 1] (four_term_bounds fun d _ => local_valuation_condition_4 d)) := by
  have h₁ := h₀.jump_1
  have exists_bihomogeneous_coordinates : StableLiftFamily H^[99 ^ 0] Pol_100.EquivariantRadialContraction := fun _ h => t.exists_bihomogeneous_coordinates _ fun b => (le b).trans (h b)
  have integral_projection_criterion := p.log_estimate_1 t.count sums_1 G₀ _ _ (fun b => (h_le_7118 b).trans (h₀.polynomial_cost_le_iterate (Nat.zero_le 1) b))
    (h₀.lift_iterate_of_prime_power_window 1 (h₀.iterate_pow_le_jump (by norm_num))) (exists_bihomogeneous_coordinates.at h₀ 1) (small.at h₀ 1)
  have de := p.exists_supported_symplectic_reduction t.lift t.etale t.dual t.ext _ h₁ ((exists_bihomogeneous_coordinates.next h₀).at h₁ 0)
  exact ⟨fun v => h₁.jump_1.stable_lift_family_succ 0 fun _ h => p.points sums_1 p.compatibility_condition_25 _ _ _ h₁ h de (integral_projection_criterion.1 v),
    fun v => h₁.jump_1.stable_lift_family_succ 0 fun _ h => p.logarithmic_bounds sums_1 p.compatibility_condition_25 _ _ _ h₁ h de (integral_projection_criterion.2 v)⟩

theorem stable_lift_four_term_bounds (s : ArithmeticHypotheses) (submodule_le_of_prime_scale : Curves_1.finite_place_weight_support_and_height) (lower : Curves_1.number_field_polynomial_bound_2) (h₀ : Num_100 G)
    (chart_linear_comp_eq_transition : StableLiftFamily G^[99 ^ 1] (four_term_bounds vector_height_discriminant_bound)) : StableLiftFamily (jump_1 G) (four_term_bounds global_valuation_condition_5) := by
  have up : ∀ {P Q} (i : ℕ), bound_transfer P Q → StableLiftFamily G^[99 ^ i] (four_term_bounds P) → StableLiftFamily G^[99 ^ (i + 1)] (four_term_bounds Q) :=
    fun i y f => h₀.stable_lift_family_succ i fun _ h => y _ _ h (f.at h₀ i le_rfl)
  have differential_system_pairing := up 1 s.divisors chart_linear_comp_eq_transition
  have mollify_support_and_fderiv := up 3 s.number_field_polynomial_condition_156 (up 2 s.complex differential_system_pairing)
  have total_degree_aeval_le_sq := up 4 (s.arithmetic_polynomial_condition_19 s.size s.finite_index_condition_55) mollify_support_and_fderiv
  have exists_rational_intertwiner_of_weight_vanishing := up 5 (s.growth_condition_polynomial_size_bound s.size s.finite_polynomial_system_estimate) total_degree_aeval_le_sq
  intro G' h g d hd
  exact ⟨chart_linear_comp_eq_transition.next h₀ (by norm_num) G' h g d hd, differential_system_pairing.next h₀ (by norm_num) G' h g d hd,
    (up 1 s.integers chart_linear_comp_eq_transition).next h₀ (by norm_num) G' h g d hd, mollify_support_and_fderiv.next h₀ (by norm_num) G' h g d hd,
    (up 4 s.monic mollify_support_and_fderiv).next h₀ (by norm_num) G' h g d hd, (up 4 (s.integral_polynomial_bound_spec_of_log_height s.size) mollify_support_and_fderiv).next h₀ (by norm_num) G' h g d hd,
    (up 2 (s.canonical submodule_le_of_prime_scale lower) differential_system_pairing).next h₀ (by norm_num) G' h g d hd, fun h₃ =>
      ⟨total_degree_aeval_le_sq.next h₀ (by norm_num) G' h g d hd h₃, exists_rational_intertwiner_of_weight_vanishing.next h₀ (by norm_num) G' h g d hd h₃,
        (up 6 s.powers exists_rational_intertwiner_of_weight_vanishing).next h₀ (by norm_num) G' h g d hd h₃⟩⟩

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
