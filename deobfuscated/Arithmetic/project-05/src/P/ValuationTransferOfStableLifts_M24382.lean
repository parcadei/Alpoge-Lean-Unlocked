module
public import P.LocalValuationCondition_M30898
public import P.ArithmeticHypotheses_M29925

@[expose] public section

namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.SchemeSetting_1

structure ValuationBaseChangeLaws : Prop where
  valuation_geometry_1 : is_etale_at_place_1
  comap : has_bounded_local_height
  base : finite_place_condition
  valuation_polynomial_condition_29 : ultrafilter_box_absolute_value_condition
  valuation_model : local_field_criterion_of_etale_approximation
  generators : satisfies_product_formula
  local_valuation_condition_holds_3 : local_valuation_of_absolute_value_extension
  norm_convexity : valuation_chain_reduction
  number_field_valuation_data : local_valuation_hypothesis_of_lift
  vojta_bounds_diagonal : local_valuation_condition_7
  finite_arithmetic_data : weighted_ideal_sheaf_reduction
  encard_bounded_polynomial_pairs_le : modular_independence_reduction_2

theorem stable_lift_family_of_contraction (k : log_derivative_unit_det_criterion.WittHomogeneityHypotheses) (l : log_derivative_unit_det_criterion.ModelLiftingPrinciples) (p : ValuationBaseChangeLaws) {G : ℕ → ℕ} (h₀ : Num_100 G)
    (exists_bihomogeneous_coordinates : StableLiftFamily G Pol_100.EquivariantRadialContraction) : StableLiftFamily (jump_1 (jump_1 G))^[99 ^ 1] bounded_jacobian_witness_of_divisorial_tests := by
  replace exists_bihomogeneous_coordinates : StableLiftFamily G^[99 ^ 0] Pol_100.EquivariantRadialContraction := exists_bihomogeneous_coordinates
  have h₁ := h₀.jump_1
  have h₂ := h₁.jump_1
  have valuation_eq_uniformizer_pow_2 := l.pole (l.finite k.pole l.place)
  have ce := h₀.stable_lift_family_succ 0 fun _ h => k.global_valuation_condition_holds_1 _ _ h
  have transformed_chart_value := h₀.stable_lift_family_succ 0 fun _ h => k.root _ _ h (exists_bihomogeneous_coordinates.at h₀ 0)
  have m768693 := h₀.stable_lift_family_succ 0 fun _ h => k.minpoly _ _ h (exists_bihomogeneous_coordinates.at h₀ 0)
  have fa := h₀.stable_lift_family_succ 1 fun _ h => k.factor _ _ h (exists_bihomogeneous_coordinates.at h₀ 1) (transformed_chart_value.at h₀ 1)
  have al := h₀.stable_lift_family_succ 1 fun _ h => l.is_algebraic_of_is_integral_adjoin valuation_eq_uniformizer_pow_2 _ _ h (exists_bihomogeneous_coordinates.at h₀ 1) (ce.at h₀ 1) (m768693.at h₀ 1)
  have is_term_sum := h₀.stable_lift_family_succ 2 fun _ h => l.simple _ _ h (exists_bihomogeneous_coordinates.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have local_congruence_of_intertwining := h₁.stable_lift_of_theta_locus fun _ h => l.model _ _ h ((exists_bihomogeneous_coordinates.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((is_term_sum.next h₀).at h₁ 0)
  have norm_bound_operator_action := h₁.stable_lift_of_theta_locus fun _ h => k.is_algebraic_of_is_integral_adjoin _ _ h ((exists_bihomogeneous_coordinates.next h₀).at h₁ 0) ((transformed_chart_value.next h₀).at h₁ 0)
    ((m768693.next h₀).at h₁ 0)
  exact h₂.stable_lift_family_succ 0 fun _ h => p.norm_convexity k.dual k.ext (p.valuation_polynomial_condition_29 k.pole l.place p.comap) _ _ h
    (((exists_bihomogeneous_coordinates.next h₀).next h₁).at h₂ 0) (((ce.next h₀).next h₁).at h₂ 0) (norm_bound_operator_action.at h₂ 0) (local_congruence_of_intertwining.at h₂ 0)

theorem valuation_transfer_of_stable_lifts (k : WittHomogeneityHypotheses) (s : ArithmeticHypotheses) (p : ValuationBaseChangeLaws) {H : ℕ → ℕ} (h₁ : Num_100 H) (tendsto_coeff_sum_smul : StableLiftFamily H^[99 ^ 0] EffectiveResolutionBounds)
    (fr : StableLiftFamily H^[99 ^ 1] bounded_jacobian_witness_of_divisorial_tests) :
    number_field_place_criterion (jump_1 H) ∧ (StableLiftFamily H^[99 ^ 0] Moc_101.finite_log_bound_arithmetic_polynomial_condition → algebraic_place_condition (jump_1 H)) := by
  have exists_bihomogeneous_coordinates : ∀ i, Pol_100.EquivariantRadialContraction H^[99 ^ i] := fun i => (tendsto_coeff_sum_smul.at h₁ i (Nat.zero_le i)).stable_lift_resolution_of_section_frames.1
  have ce := h₁.stable_lift_family_succ 0 fun _ h => k.global_valuation_condition_holds_1 _ _ h
  have filtered_prime_power_condition := h₁.stable_lift_family_succ 0 fun _ h => k.transfer _ _ h (exists_bihomogeneous_coordinates 0) (tendsto_coeff_sum_smul.at h₁ 0).stable_lift_resolution_of_section_frames.2.2.2.2.2.2.1
  have hs := h₁.stable_lift_family_succ 0 fun _ h =>
    k.sections _ _ h (exists_bihomogeneous_coordinates 0) (tendsto_coeff_sum_smul.at h₁ 0).stable_lift_resolution_of_section_frames.2.2.2.2.2.2.2.1 (tendsto_coeff_sum_smul.at h₁ 0).finite_tuple_height
  have gp := h₁.stable_lift_family_succ 0 fun _ h => s.genericPoint _ _ h (exists_bihomogeneous_coordinates 0)
  have pt := h₁.stable_lift_family_succ 1 fun _ h => s.absolute_value_data_1 s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 1) (filtered_prime_power_condition.at h₁ 1)
  have witt_linear_map := h₁.stable_lift_family_succ 1 fun _ h => (s.adelic_height s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 1) (ce.at h₁ 1)).2 (tendsto_coeff_sum_smul.at h₁ 1).number_field_polynomial_theorem_1
  have pa := h₁.stable_lift_family_succ 2 fun _ h => p.number_field_valuation_data s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 2) (ce.at h₁ 2) (pt.at h₁ 2) (fr.at h₁ 2)
  have transform_germ_index := h₁.stable_lift_family_succ 2 fun _ h => s.arithmetic_finset_data s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 2) (pt.at h₁ 2)
  have hb := h₁.stable_lift_family_succ 2 fun _ h => s.arithmetic_polynomial_data s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 2) (pt.at h₁ 2) (hs.at h₁ 2)
  have eval_eq_zero_of_aeval_eq_zero_of_indep := h₁.stable_lift_family_succ 2 fun _ h => s.arithmetic_polynomial_principle_1 s.exists_finsupp_finite_place_exponents s.centre _ _ h (exists_bihomogeneous_coordinates 2) (pt.at h₁ 2) (gp.at h₁ 2)
  have top := p.vojta_bounds_diagonal s.exists_finsupp_finite_place_exponents (s.dualBasis s.rank k.basis k.dual) s.rank k.evaluation
    (s.number_field_valuation_relation s.geometric_valuation_condition_7 (s.scheme_data s.exists_affine_denominator) k.wedge)
    (p.valuation_model p.valuation_geometry_1 s.rank k.evaluation p.base) _ _ (h₁.lift_iterate_of_prime_power_window 3 (h₁.iterate_pow_le_jump (by norm_num)))
    (exists_bihomogeneous_coordinates 3) (gp.at h₁ 3) (eval_eq_zero_of_aeval_eq_zero_of_indep.at h₁ 3) (pa.at h₁ 3) (transform_germ_index.at h₁ 3) (hb.at h₁ 3)
  refine ⟨top.2 (witt_linear_map.at h₁ 3), fun height_bound_of_log_estimate => top.1 ?_⟩
  exact (h₁.stable_lift_family_succ 1 fun _ h => (s.adelic_height s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 1) (ce.at h₁ 1)).1 (height_bound_of_log_estimate.at h₁ 1)).at h₁ 3

theorem explicit_inequalities_of_lifting (k : WittHomogeneityHypotheses) (k' : log_derivative_unit_det_criterion.WittHomogeneityHypotheses) (l : log_derivative_unit_det_criterion.ModelLiftingPrinciples) (s : ArithmeticHypotheses) (p : ValuationBaseChangeLaws) (w : computable_field_condition)
    (e : computable_field_condition_1) : ExplicitInequalities_1 := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  have up : ∀ {G P}, Num_100 G → StableLiftFamily G P → StableLiftFamily (jump_1 (jump_1 G))^[99 ^ 0] P := fun h₀ h _ h' =>
    h _ fun b => ((h₀.le_jump_of_two_iterate_bounds b).trans (h₀.jump_1.le_jump_of_two_iterate_bounds b)).trans (h' b)
  have a := valuation_transfer_of_stable_lifts k s p w.1.jump_1.jump_1 (up w.1 w.2.2) (stable_lift_family_of_contraction k' l p w.1 fun _ h => (w.2.2 _ h).stable_lift_resolution_of_section_frames.1)
  have b := valuation_transfer_of_stable_lifts k s p e.1.jump_1.jump_1 (up e.1 fun _ h => (e.2.2 _ h).weak)
    (stable_lift_family_of_contraction k' l p e.1 fun _ h => (e.2.2 _ h).weak.stable_lift_resolution_of_section_frames.1)
  unfold ExplicitInequalities_1 iterated_degree_bound_2 field_computation_bound_1
  rw [three, three]
  exact ⟨⟨k.computable_prime_zero_specialization _ (k.computable_prime_zero_specialization _ (k.computable_prime_zero_specialization _ e.2.1)), b.2 (up e.1 fun _ h => (e.2.2 _ h).number_field_polynomial_theorem_1)⟩,
    k.computable_prime_zero_specialization _ (k.computable_prime_zero_specialization _ (k.computable_prime_zero_specialization _ w.2.1)), a.1⟩

theorem ideal_bounds_of_explicit_inequalities (k : WittHomogeneityHypotheses) (s : ArithmeticHypotheses) (p : ValuationBaseChangeLaws) (h₀ : MonotoneChainCompleteness.ExplicitInequalities_1) (h : ExplicitInequalities_1) :
    height_place_sum_discriminant_inequality ∧ arithmetic_valuation_condition_31 ∧ weighted_divisor_discriminant_inequality := by
  have atlas := s.atlas k.exists_relation_nonzero_mod_residue s.exists_derivation_test_family s.exists_affine_denominator (s.scheme_data s.exists_affine_denominator)
  have dual := s.dualBasis s.rank k.basis k.dual
  have poly := s.number_field_valuation_condition_holds_11 s.exists_finsupp_finite_place_exponents
  have of := p.finite_arithmetic_data s.exists_finsupp_finite_place_exponents atlas
    (s.intermediate_number_field_condition_5 (s.intermediate_natural_condition s.polynomial_valuation_5 s.intermediate_polynomial_condition_51) atlas dual s.centre) dual s.rank k.evaluation poly
    (s.local_valuation_condition_holds_3 s.exists_finsupp_finite_place_exponents poly s.scheme_data_1) s.geometric_field_data p.generators
    (p.local_valuation_condition_holds_3 s.exists_finsupp_finite_place_exponents poly s.scheme_data_1) _ h₀.2.2.2
  exact ⟨(of _).1 h.1.2, (of _).2 h.2.2, p.encard_bounded_polynomial_pairs_le s.exists_finsupp_finite_place_exponents s.exists_derivation_test_family ((of _).1 h.1.2)⟩

end w_arith.MonotoneChainCompleteness.ArithmeticValuations
