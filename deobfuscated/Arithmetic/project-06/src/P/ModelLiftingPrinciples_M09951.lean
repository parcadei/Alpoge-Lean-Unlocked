import P.Count_M51156

namespace w_arith.LogarithmicHeights_1
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.V.number_field_polynomial_2 w_arith.MonotoneChainCompleteness

structure ValuationGrowthHypotheses : Prop where
  sizes : polynomial_submodule_integrality_condition.CommonModulusApproximation_1
  valuation_polynomial_data_2 : polynomial_submodule_integrality_condition.exists_simple_residue_equation
  fraction : polynomial_submodule_integrality_condition.exists_integral_denominator
  relation_of_nonmembership : polynomial_submodule_integrality_condition.ideal_growth_bound
  descend : polynomial_submodule_integrality_condition.homogeneous_test_restricted_valuation_condition
  integral_submodule_valuation_data : polynomial_submodule_integrality_condition.integrality_of_nonzero_coordinate_1
  aeval_unramified_of_derivations_eq_zero : polynomial_submodule_integrality_condition.torus_place_compatibility
  integral_submodule_polynomial : polynomial_submodule_integrality_condition.iterated_derivation_quotient_bounds
  integral_submodule_data : polynomial_submodule_integrality_condition.polynomial_expansion_condition_2
  trivial_integrality_condition : log_derivative_unit_det_criterion.rational_subalgebra_criterion fun _ _ _ _ => True
  valuation_polynomial_condition_29 : ArithmeticValuations.global_height_condition_5
  base : ArithmeticValuations.finite_place_condition
  closure : bombieri_lang_height_hypothesis.derivation_extends_to_algebraic_closure
  exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws
  count : AffineRatioCover.arithmetic_mv_polynomial_condition_1
  trdeg : bombieri_lang_conjecture_17
  basis : bombieri_lang_condition_4
  evaluation : bombieri_lang_conjecture_15
  basic : Pol_100.alg_size_arithmetic_closure
  monic : Pol_100.exists_bounded_monic_relation_after_scaling
  charpoly : Pol_100.polynomial_specialization_condition_50
  polynomial_size_data : Pol_100.mv_polynomial_relation_condition_2
  polynomial_bound_data : Pol_100.alg_of_size_of_scaled_root
  power_growth_bound : CoprimeSumHypotheses.siegel_generator_iteration_bounds
  root : Lang_1.specialized_root_height_bound (CoprimeSumHypotheses.power_growth_bound 0)^[9]
  height : quot_of_size_height_bound (CoprimeSumHypotheses.power_growth_bound 0)^[9]
  sized : absolute_value_integrality_condition_1
  reg : absolute_value_integral_condition
  regular : equivariant_domain_map_of_sized
  transfer : number_field_polynomial_2.number_field_valuation_condition_174

structure ModelLiftingPrinciples : Prop where
  global_valuation_condition_holds_1 : LogarithmicHeights_1.adapted_basis_valuation_condition
  polynomial_valuation_data_1 : LogarithmicHeights_1.is_integral_at_valuation
  matrix_submodule_polynomial : LogarithmicHeights_1.integral_matrix_condition_2
  integral_of_differential_matrix_model : LogarithmicHeights_1.valuation_extension_polynomial_height_condition
  coefficient_valuation_data_1 : LogarithmicHeights_1.integral_derivation_condition
  ring_condition_holds_2 : LogarithmicHeights_1.lang_silverman_bound_of_witt_and_ideal_data
  evaluation_valuation_data_1 : LogarithmicHeights_1.valuation_bound_lift
  integral_polynomial_theorem : LogarithmicHeights_1.valuation_extension_reduction_1
  local_valuation_condition_of_lift : LogarithmicHeights_1.local_valuation_of_lift_and_global_bounds
  integral_valuation_data : LogarithmicHeights_1.integral_closure_condition_3
  valuation_ring_data : LogarithmicHeights_1.valuation_ring_integrality_condition
  height_one_prime_data : LogarithmicHeights_1.integral_submodule_lift_1
  number_field_place_data : LogarithmicHeights_1.valuation_equivalence_condition_1
  number_field_valuation_condition_34 : LogarithmicHeights_1.finite_place_bound_of_valuation_growth
  number_field_valuation_data_1 : LogarithmicHeights_1.local_valuation_bound_of_finite_place_bound
  number_field_polynomial_data : LogarithmicHeights_1.lifted_basis_valuation_condition_1
  number_field_coefficient_data : LogarithmicHeights_1.number_field_valuation_restriction_condition
  finite_place_polynomial_estimate : LogarithmicHeights_1.submodule_group_condition_2
  number_field_valuation_condition_holds_5 : LogarithmicHeights_1.lifted_basis_number_field_valuation_condition
  number_field_mv_polynomial_property : LogarithmicHeights_1.lifted_basis_valuation_bound
  number_field_polynomial_data_7 : LogarithmicHeights_1.number_field_valuation_comparison_condition
  number_field_polynomial_condition_77 : LogarithmicHeights_1.polynomial_height_condition_33
  polynomial_system_data_1 : LogarithmicHeights_1.number_field_polynomial_of_abs_integrality
  number_field_evaluation_condition_5 : LogarithmicHeights_1.polynomial_degree_condition_101
  natural_parameter : LogarithmicHeights_1.iterated_growth_le_depth_size
  log_exp_polynomial_bound : LogarithmicHeights_1.finite_log_bound_of_estimate
  intermediate_field_polynomial_data : LogarithmicHeights_1.has_bounded_degree
  number_field_polynomial_bounds_2 : LogarithmicHeights_1.prime_condition_of_bounded_degree
  number_field_logarithm : LogarithmicHeights_1.field_tower_condition_3
  sharp_mordell_all_of_mordell_point_bound : LogarithmicHeights_1.prime_field_condition_13

theorem siegel_generator_step_of_iterate_gap {a : ℕ} {G : ℕ → ℕ} (h : ∀ i, 0 < i → SublatticeShiftAndTailConditions a G^[i]) {i j : ℕ} (hi : 0 < i) (hij : 99 * i ≤ j) :
    SiegelGeneratorStep a G^[i] G^[j] := by
  refine ⟨h i hi, fun b => ?_⟩
  have h₁ := h 1 one_pos
  have le : id ≤ G := fun x => by
    have := (Nat.le_self_pow (n := 4) (by norm_num) (a + x + 2)).trans (h₁.scaled_span_pow_mul_mem x)
    simp only [Function.iterate_one] at this
    change x ≤ G x
    omega
  rw [← Function.iterate_mul]
  exact Function.monotone_iterate_of_id_le le (by omega) b

theorem polynomial_condition_of_model_lifting (k : ValuationGrowthHypotheses) (p : ModelLiftingPrinciples) : bounded_sum_absolute_value_iterate :=
  p.number_field_evaluation_condition_5 k.power_growth_bound (p.number_field_polynomial_condition_77 k.basic k.monic k.charpoly k.polynomial_size_data k.polynomial_bound_data) (p.polynomial_system_data_1 k.sized) k.root
    k.height

theorem valuation_bound_of_model_lifting (k : ValuationGrowthHypotheses) (p : ModelLiftingPrinciples) (a : ℕ) : integral_valuation_condition a (finrank_span_aeval_le a)^[99 ^ 2 * (2 * a + 1)] := by
  have inertia_action_of_finite_order := polynomial_condition_of_model_lifting k p a
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * a + 1 := ⟨_, rfl⟩
  rw [← hc]
  have st : ∀ i j, 0 < i → 99 * i ≤ j → SiegelGeneratorStep a (finrank_span_aeval_le a)^[i] (finrank_span_aeval_le a)^[j] := fun _ _ => siegel_generator_step_of_iterate_gap inertia_action_of_finite_order
  have tm := p.integral_valuation_data _ _ (finrank_span_aeval_le a)^[99 * c] (inertia_action_of_finite_order 99 (by norm_num))
    (fun b => by rw [← Function.iterate_mul, hc]) (p.integral_polynomial_theorem k.trivial_integrality_condition p.global_valuation_condition_holds_1 _ _ _ (st 1 99 one_pos le_rfl))
    (p.local_valuation_condition_of_lift p.global_valuation_condition_holds_1 _ _ _ (st 1 99 one_pos le_rfl))
  exact p.valuation_ring_data k.closure k.integral_submodule_data k.valuation_polynomial_condition_29 p.polynomial_valuation_data_1 _ _ _
    (st (99 * c) (99 ^ 2 * c) (by omega) (by omega)) tm

theorem polynomial_value_reconstruction_of_blocks (k : ValuationGrowthHypotheses) (p : ModelLiftingPrinciples) (g : ℕ) : Core g (size (depth g)) := by
  have inertia_action_of_finite_order := polynomial_condition_of_model_lifting k p (g + 1)
  have bound := p.natural_parameter g
  have affine_lie_morphism_of_torsion_fixed := valuation_bound_of_model_lifting k p (g + 1)
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * (g + 1) + 1 := ⟨_, rfl⟩
  rw [← hc] at bound affine_lie_morphism_of_torsion_fixed
  have st : ∀ i j, 0 < i → 99 * i ≤ j → SiegelGeneratorStep (g + 1) (finrank_span_aeval_le (g + 1))^[i] (finrank_span_aeval_le (g + 1))^[j] :=
    fun _ _ => siegel_generator_step_of_iterate_gap inertia_action_of_finite_order
  have re := fun j hj => p.matrix_submodule_polynomial _ _ _ (st 1 j one_pos hj)
  have ge := p.integral_of_differential_matrix_model _ _ _ (st 1 99 one_pos le_rfl)
  have uniform_bound_self_adjoint_integral_matrix := p.coefficient_valuation_data_1 k.valuation_polynomial_data_2 k.fraction k.relation_of_nonmembership k.descend k.integral_submodule_valuation_data k.aeval_unramified_of_derivations_eq_zero
    k.integral_submodule_polynomial _ _ _ (st 99 (99 ^ 2) (by norm_num) (by norm_num)) ge
  have exists_subst_hom_preserving_constant := p.ring_condition_holds_2 k.valuation_polynomial_data_2 k.integral_submodule_data _ _ _ (st (99 ^ 2) (99 ^ 3) (by norm_num) (by norm_num))
    (re _ (by norm_num)) uniform_bound_self_adjoint_integral_matrix
  have prime_condition_of_exponent_one := p.evaluation_valuation_data_1 k.integral_submodule_data _ _ _ (st (99 ^ 3) (99 ^ 4) (by norm_num) (by norm_num)) (re _ (by norm_num)) exists_subst_hom_preserving_constant
  have la := fun j hj => p.number_field_place_data k.exists_finsupp_finite_place_exponents _ _ _ (st (99 ^ 2 * c) j (by omega) hj) affine_lie_morphism_of_torsion_fixed
  have zero_free_polydisc_iff_ring_bifiltration := fun j hj => p.number_field_polynomial_data k.exists_finsupp_finite_place_exponents _ _ _ (st 1 j one_pos hj)
  have transformed_chart_value := p.height_one_prime_data _ _ _ (st (99 ^ 4) (99 ^ 6 * c) (by norm_num) (by omega)) prime_condition_of_exponent_one
  have bounded_relation_complexity_of_section_coordinate := p.number_field_valuation_condition_34 k.exists_finsupp_finite_place_exponents _ _ _ (st (99 ^ 6 * c) (99 ^ 7 * c) (by omega) (by omega)) (la _ (by omega)) transformed_chart_value
  have fa := p.number_field_valuation_data_1 k.exists_finsupp_finite_place_exponents _ _ _ (st (99 ^ 7 * c) (99 ^ 8 * c) (by omega) (by omega)) (zero_free_polydisc_iff_ring_bifiltration _ (by omega))
    (la _ (by omega)) bounded_relation_complexity_of_section_coordinate
  have hg := p.number_field_coefficient_data k.exists_finsupp_finite_place_exponents k.count _ _ _ (st (99 ^ 8 * c) (99 ^ 9 * c) (by omega) (by omega))
    (zero_free_polydisc_iff_ring_bifiltration _ (by omega)) fa
  exact ⟨_, inertia_action_of_finite_order _ (by omega), zero_free_polydisc_iff_ring_bifiltration _ (by omega), hg, p.finite_place_polynomial_estimate _ _ _ (st 1 _ one_pos (by omega)), bound⟩

theorem sharp_abc_reduction (k : ValuationGrowthHypotheses) (p : ModelLiftingPrinciples)
    (h : exponent_error_bound (fun n β d => degree_growth_bound (n + d) β) fun n β d L => L + degree_growth_bound (n + d) β) :
    genus_degree_height_condition ∧ number_field_tower_condition_1 ∧ intermediate_field_condition_3 := by
  have good := p.number_field_polynomial_bounds_2 k.reg k.regular k.transfer p.global_valuation_condition_holds_1 p.intermediate_field_polynomial_data _ _ h
  beta_reduce at good
  obtain ⟨h₁, h₂, h₃⟩ := p.sharp_mordell_all_of_mordell_point_bound (p.log_exp_polynomial_bound k.power_growth_bound)
  have lang := h₂ (p.number_field_mv_polynomial_property k.sizes _ _ _ _ (polynomial_value_reconstruction_of_blocks k p) (fun _ _ _ hL => add_nonneg hL (Nat.cast_nonneg _)) good)
  refine ⟨h₁ (p.number_field_valuation_condition_holds_5 k.sizes _ _ _ _ (polynomial_value_reconstruction_of_blocks k p) (fun _ _ _ hL => add_nonneg hL (Nat.cast_nonneg _)) good), lang, ?_⟩
  unfold number_field_tower_condition_1 polynomial_submodule_integrality_condition.bombieri_lang_height_condition_1 at lang
  have projective_valuation_criterion := p.number_field_polynomial_data_7 k.trdeg k.basis k.evaluation k.base _ _ _ lang
  beta_reduce at projective_valuation_criterion
  exact h₃ projective_valuation_criterion

theorem number_field_condition_conjunction (k : ValuationGrowthHypotheses) (p : ModelLiftingPrinciples) (E : ℕ → ℕ → ℕ) (hE : ∀ g, E (g + 1) (genus_depth_size_bound g) = rational_family_bound g)
    (h : exponent_error_bound (fun n β _ => E n β) fun n β d L => E n β * (d * (1 + Real.log d) ^ E n β + L) + d) :
    logarithmic_bound_condition_3 ∧ genus_log_degree_height_error ∧ uniform_error_with_log_degree_bound := by
  have good := p.number_field_polynomial_bounds_2 k.reg k.regular k.transfer p.global_valuation_condition_holds_1 p.intermediate_field_polynomial_data _ _ h
  simp only [hE] at good
  have nonneg : ∀ (g d : ℕ) (L : ℝ), 0 ≤ L → 0 ≤ rational_family_bound g * (d * (1 + Real.log d) ^ rational_family_bound g + L) + d :=
    fun g d L hL => by
      have := Real.log_natCast_nonneg d
      positivity
  obtain ⟨h₁, h₂, h₃⟩ := p.number_field_logarithm (p.log_exp_polynomial_bound k.power_growth_bound)
  have lang := h₂ (p.number_field_mv_polynomial_property k.sizes _ _ _ _ (polynomial_value_reconstruction_of_blocks k p) nonneg good)
  refine ⟨h₁ (p.number_field_valuation_condition_holds_5 k.sizes _ _ _ _ (polynomial_value_reconstruction_of_blocks k p) nonneg good), lang, ?_⟩
  unfold genus_log_degree_height_error at lang
  have projective_valuation_criterion := p.number_field_polynomial_data_7 k.trdeg k.basis k.evaluation k.base _ _ _ lang
  beta_reduce at projective_valuation_criterion
  exact h₃ projective_valuation_criterion

end w_arith.LogarithmicHeights_1
