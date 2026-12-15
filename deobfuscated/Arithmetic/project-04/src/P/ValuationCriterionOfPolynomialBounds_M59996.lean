import P.GrowthDualityHypotheses_M12494
import P.EffectiveBoundConditionHolds_M10341
import P.ExistsPolynomialGlCurveOfNilpotent_M39644
import P.AlgOfSizeMono_M82928
import P.AlgOfSizeMono_M73624
import P.AlgOfSizeMono_M76235
import P.AlgOfSizeMono_M16210
import P.FiniteTypeFieldCondition_M09392
import P.AevalMemIntermediateField_M37839
import P.ValuationPolynomialSpec_M92332
import P.ValuedFieldCriterion_M74520
import P.ValuationProdCoeffLtOne_M96604
import P.ExistsDerivationExtensionToAlgebraicCl_M79550
import P.AbsoluteValueValuationTransfer_M60172
import P.EffectiveFormBoundMono_M09560
import P.RestrictedJacobianDetNeZero_M92582
import P.AbsoluteHeightConditionHolds_M93650
import P.ProjectiveHeightFormulaAndNonneg_M27166
import P.ModelLiftingPrinciples_M06075
import P.AbsoluteValueConditionHolds_M97680
import P.ComapNeTopOfAlgebraic_M89505
import P.ExistsAlgOfSizeOfBasis_M16693
import P.CoeffLeDegreeOfNonneg_M92092
import P.PowMulInvPowAdd_M73233
import P.ModularIndependenceCondition_M85917
import P.MemOfIntegralFraction_M76870
import P.LePowOfLeSq_M95899
import P.TendstoOfFlatValuationTransfer_M30608
import P.SharpSzpiroOfTransfer_M29202
import P.IteratedDerivationProductFormula_M30267
import P.ExistsClearedNumerator_M67177
import P.DerivationMvPolynomialAeval_M54200
import P.AlgOfSizeCoord_M08486
import P.AlgOfSizeCoord_M84548
import P.MemOfIntegralFraction_M82876
import P.DerivationAevalOption_M94691

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.polynomial_submodule_integrality_condition

theorem valuation_criterion_of_polynomial_bounds_1 {G : ℕ → ℕ} (h₀ : Num_100 G) (exists_bihomogeneous_coordinates : StableLiftFamily G^[99 ^ 0] Pol_100.EquivariantRadialContraction) : GrowthDualityHypotheses (jump_1 G) := by
  have h₁ := h₀.jump_1
  have l := log_derivative_unit_det_criterion.model_lifting_principles_1
  have lb := integral_valuation_condition_holds_3 (bombieri_lang_height_hypothesis.absolute_value_valuation_transfer bombieri_lang_height_hypothesis.valuation_polynomial_spec bombieri_lang_height_hypothesis.valued_field_criterion_3 bombieri_lang_height_hypothesis.invariant_complex_weight)
    bombieri_lang_height_hypothesis.exists_derivation_extension_to_algebraic_closure
  have un := has_adic_valuation_holds common_modulus_approximation integral_denominator_exists modular_independence_condition_1 lb sharp_szpiro_of_transfer
  have valuation_eq_uniformizer_pow_2 := l.pole (l.finite FieldExtensionData.absolute_value_valuation_condition_holds_3 l.place)
  have ce := h₀.stable_lift_family_succ 0 fun _ h => HeightTransfer_1.arithmetic_field_condition_holds_1 _ _ h
  have transformed_chart_value := h₀.stable_lift_family_succ 0 fun _ h => HeightTransfer_1.absolute_value_comparison_of_theta_locus _ _ h (exists_bihomogeneous_coordinates.at h₀ 0)
  have m768693 := h₀.stable_lift_family_succ 0 fun _ h => HeightTransfer_1.archimedean_bound_holds_1 _ _ h (exists_bihomogeneous_coordinates.at h₀ 0)
  have fa := h₀.stable_lift_family_succ 1 fun _ h => HeightTransfer_1.number_field_abs_estimate_1 _ _ h (exists_bihomogeneous_coordinates.at h₀ 1) (transformed_chart_value.at h₀ 1)
  have al := h₀.stable_lift_family_succ 1 fun _ h => l.is_algebraic_of_is_integral_adjoin valuation_eq_uniformizer_pow_2 _ _ h (exists_bihomogeneous_coordinates.at h₀ 1) (ce.at h₀ 1) (m768693.at h₀ 1)
  have is_term_sum := h₀.stable_lift_family_succ 2 fun _ h => l.simple _ _ h (exists_bihomogeneous_coordinates.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have local_congruence_of_intertwining := h₀.stable_lift_family_succ 0 fun _ h => Field.archimedean_bound_holds _ _ h (exists_bihomogeneous_coordinates.at h₀ 0)
  have re := h₀.stable_lift_family_succ 0 fun _ h => integral_matrix_condition_holds_4 common_modulus_approximation _ _ h (exists_bihomogeneous_coordinates.at h₀ 0)
  have ge := h₀.stable_lift_family_succ 1 fun _ h =>
    polynomial_height_condition_holds common_modulus_approximation FieldExtensionData.finite_type_field_condition _ _ h (exists_bihomogeneous_coordinates.at h₀ 1) (local_congruence_of_intertwining.at h₀ 1)
  have uniform_bound_self_adjoint_integral_matrix := h₀.stable_lift_family_succ 2 fun _ h => integral_derivation_condition_holds common_modulus_approximation exists_simple_residue_equation_1 integral_denominator_exists modular_independence_condition_1
    restricted_valuation_of_arithmetic_atlas integrality_of_nonzero_coordinate un valuation_integrality_condition_holds_1 _ _ h (exists_bihomogeneous_coordinates.at h₀ 2) (ge.at h₀ 2)
  have st := h₀.stable_lift_family_succ 3 fun _ h =>
    ring_condition_holds_1 exists_simple_residue_equation_1 polynomial_expansion_condition_holds _ _ h (exists_bihomogeneous_coordinates.at h₀ 3) (re.at h₀ 3) (uniform_bound_self_adjoint_integral_matrix.at h₀ 3)
  exact ⟨h₁, FieldExtensionData.absolute_value_valuation_condition_holds_3, FieldExtensionData.valuation_compatibility_holds_1, FieldExtensionData.integral_extension_principle,
    MonotoneChainCompleteness.ArithmeticValuations.absolute_value_condition_holds_5 FieldExtensionData.absolute_value_valuation_condition_holds_3 l.place MonotoneChainCompleteness.ArithmeticValuations.bounded_local_height,
    integrality_of_nonzero_coordinate, lb, polynomial_expansion_condition_holds, exists_simple_residue_equation_1, sharp_szpiro_of_transfer, Field.independent_specialization_holds,
    Field.absolute_height_condition_holds_3, AffineRatioCover.projective_height_formula_and_nonneg, exists_bihomogeneous_coordinates.next h₀, ce.next h₀,
    h₀.stable_lift_of_theta_locus fun _ h => Pol_100.integral_size_bound_1 _ _ h (exists_bihomogeneous_coordinates.at h₀ 0).1 (exists_bihomogeneous_coordinates.at h₀ 0).2.2.2.1,
    ge.next h₀, re.next h₀, st.next h₀,
    h₁.stable_lift_of_theta_locus fun _ h => HeightTransfer_1.number_field_abs_comparison bombieri_lang_height_hypothesis.valuation_polynomial_spec bombieri_lang_height_hypothesis.valued_field_criterion_3 bombieri_lang_height_hypothesis.invariant_complex_weight _ _ h
      ((exists_bihomogeneous_coordinates.next h₀).at h₁ 0) ((transformed_chart_value.next h₀).at h₁ 0) ((m768693.next h₀).at h₁ 0),
    h₁.stable_lift_of_theta_locus fun _ h => l.model _ _ h ((exists_bihomogeneous_coordinates.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((is_term_sum.next h₀).at h₁ 0)⟩

theorem degree_height_condition_mono (p : residue_model_polynomial_vector_condition.ModelLiftingPrinciples) (s : ArithmeticHypotheses) (sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) (submodule_le_of_prime_scale : Curves_1.finite_place_weight_support_and_height)
    (lower : Curves_1.number_field_polynomial_bound_2) (filtered_piece_le_homogeneous_image : weighted_power_valuation_bound) {G₀ G : ℕ → ℕ} (h₀ : Num_100 G) (h_le_7118 : ∀ b, G₀ b ≤ G b) :
    (polynomial_submodule_integrality_condition.degree_height_condition_1 G₀ → StableLiftFamily (jump_1^[11] G) (four_term_bounds global_valuation_condition_5)) ∧
      (log_growth_condition G₀ → StableLiftFamily (jump_1^[11] G) (four_term_bounds fun d _ => local_valuation_condition_4 d)) := by
  have t := valuation_criterion_of_polynomial_bounds_1 (h₀.prime_power_window_iterate_jump_1 3) fun _ h => effective_bound_condition_holds _ _ ⟨h₀, h⟩
  have le := fun b => ((h_le_7118 b).trans (h₀.iterate_jump_le_add 0 3 b)).trans ((h₀.prime_power_window_iterate_jump_1 3).le_jump_of_two_iterate_bounds b)
  have h_loc_7841 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[11] G = f (f (f (f (f (f (f (f (f^[3] G)))))))) := fun _ => rfl
  rw [h_loc_7841]
  generalize jump_1 (jump_1^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.jump_1.jump_1.jump_1.jump_1
  have up := fun b => (((h₄.le_jump_of_two_iterate_bounds b).trans (h₄.jump_1.le_jump_of_two_iterate_bounds b)).trans (h₄.jump_1.jump_1.le_jump_of_two_iterate_bounds b)).trans
    (h₄.jump_1.jump_1.jump_1.le_jump_of_two_iterate_bounds b)
  have chart_linear_comp_eq_transition := stable_lift_of_degree_height t p sums_1 h₈ (fun b => (le b).trans (up b)) up (stable_lift_iterated_jump t p filtered_piece_le_homogeneous_image)
  exact ⟨fun v => stable_lift_four_term_bounds s submodule_le_of_prime_scale lower h₈.jump_1.jump_1 (chart_linear_comp_eq_transition.1 v),
    fun v _ h => chart_linear_comp_eq_transition.2 v _ fun b => (h₈.jump_1.jump_1.iterate_pow_le_jump (by norm_num) b).trans (h b)⟩

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
