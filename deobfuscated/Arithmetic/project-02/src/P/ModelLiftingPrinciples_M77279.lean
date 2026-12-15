module
public import P.IntegralDifferentialBasis_M66931
public import P.ValuationTransferOfStableLifts_M24382

@[expose] public section

namespace w_arith.polynomial_submodule_integrality_condition
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness

structure ValuationGrowthHypotheses : Prop where
  is_algebraic_of_is_integral_adjoin : bombieri_lang_height_hypothesis.absolute_value_bound_condition_2
  closure : bombieri_lang_height_hypothesis.derivation_extends_to_algebraic_closure
  dual : number_field_arithmetic_condition_7
  monic : Field.absolute_value_condition_of_radial_contraction
  count : AffineRatioCover.arithmetic_mv_polynomial_condition_1
  trdeg : bombieri_lang_conjecture_17
  basis : bombieri_lang_condition_4
  evaluation : bombieri_lang_conjecture_15

structure ModelLiftingPrinciples : Prop where
  sizes : CommonModulusApproximation_1
  valuation_polynomial_data_2 : exists_simple_residue_equation
  fraction : exists_integral_denominator
  relation_of_nonmembership : ideal_growth_bound
  descend : homogeneous_test_restricted_valuation_condition
  integral_submodule_valuation_data : integrality_of_nonzero_coordinate_1
  field_valuation_condition_1 : valuation_integrality_of_absolute_bounds
  conductor : SzpiroConjectureSharp_1
  aeval_unramified_of_derivations_eq_zero : has_adic_valuation
  integral_submodule_polynomial : iterated_derivation_quotient_bounds
  integral_submodule_data : polynomial_expansion_condition_2
  prime_condition_change_point : integral_matrix_condition_2
  generator : valuation_extension_polynomial_height_condition
  coefficient_valuation_data : integral_derivation_condition
  der_100 : lang_silverman_bound_of_witt_and_ideal_data
  evaluation_valuation_data : valuation_bound_lift
  shadow : normalized_valuation_condition_1
  round : valuation_integrality_condition_6
  valuation_bound_near_unity : integral_submodule_lift_1
  number_field_valuation_condition_164 : finite_place_bound_of_valuation_growth
  number_field_valuation_data_2 : local_valuation_bound_of_finite_place_bound
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : arithmetic_valuation_condition_4
  number_field_polynomial_data_5 : lifted_basis_valuation_condition_1
  polynomial_evaluation_data : lifted_basis_valuation_condition_2
  height_bound_of_error_estimate : lifted_basis_number_field_valuation_condition
  lang : lifted_basis_valuation_bound
  scheme_bombieri_lang_conjecture : local_valuation_bound_4

theorem stable_lift_double_jump_1 (k : MonotoneChainCompleteness.WittHomogeneityHypotheses) (s : ArithmeticHypotheses) (a : ValuationGrowthHypotheses) (p : ModelLiftingPrinciples) {G : ℕ → ℕ} (h₀ : Num_100 G)
    (tendsto_coeff_sum_smul : StableLiftFamily G EffectiveResolutionBounds) : StableLiftFamily (jump_1 (jump_1 G))^[99 ^ 0] fun H => valuation_growth_principle H fun _ => True := by
  replace tendsto_coeff_sum_smul : StableLiftFamily G^[99 ^ 0] EffectiveResolutionBounds := tendsto_coeff_sum_smul
  have exists_bihomogeneous_coordinates : ∀ i, Pol_100.EquivariantRadialContraction G^[99 ^ i] := fun i => (tendsto_coeff_sum_smul.at h₀ i (Nat.zero_le i)).stable_lift_resolution_of_section_frames.1
  have un := p.aeval_unramified_of_derivations_eq_zero p.sizes p.fraction p.relation_of_nonmembership (p.field_valuation_condition_1 a.is_algebraic_of_is_integral_adjoin a.closure) p.conductor
  have ce := h₀.stable_lift_family_succ 0 fun _ h => k.global_valuation_condition_holds_1 _ _ h
  have filtered_prime_power_condition := h₀.stable_lift_family_succ 0 fun _ h => k.transfer _ _ h (exists_bihomogeneous_coordinates 0) (tendsto_coeff_sum_smul.at h₀ 0).stable_lift_resolution_of_section_frames.2.2.2.2.2.2.1
  have local_congruence_of_intertwining := h₀.stable_lift_family_succ 0 fun _ h => a.monic _ _ h (exists_bihomogeneous_coordinates 0)
  have re := h₀.stable_lift_family_succ 0 fun _ h => p.prime_condition_change_point p.sizes _ _ h (exists_bihomogeneous_coordinates 0)
  have pt := h₀.stable_lift_family_succ 1 fun _ h => s.absolute_value_data_1 s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 1) (filtered_prime_power_condition.at h₀ 1)
  have ge := h₀.stable_lift_family_succ 1 fun _ h => p.generator p.sizes a.dual _ _ h (exists_bihomogeneous_coordinates 1) (local_congruence_of_intertwining.at h₀ 1)
  have sh := h₀.stable_lift_family_succ 2 fun _ h => p.shadow _ _ h (exists_bihomogeneous_coordinates 2) (ce.at h₀ 2) (pt.at h₀ 2)
  have uniform_bound_self_adjoint_integral_matrix := h₀.stable_lift_family_succ 2 fun _ h => p.coefficient_valuation_data p.sizes p.valuation_polynomial_data_2 p.fraction p.relation_of_nonmembership p.descend
    p.integral_submodule_valuation_data un p.integral_submodule_polynomial _ _ h (exists_bihomogeneous_coordinates 2) (ge.at h₀ 2)
  have st := h₀.stable_lift_family_succ 3 fun _ h => p.der_100 p.valuation_polynomial_data_2 p.integral_submodule_data _ _ h (exists_bihomogeneous_coordinates 3) (re.at h₀ 3) (uniform_bound_self_adjoint_integral_matrix.at h₀ 3)
  have prime_condition_of_exponent_one := h₀.stable_lift_family_succ 4 fun _ h => p.evaluation_valuation_data p.integral_submodule_data _ _ h (exists_bihomogeneous_coordinates 4) (re.at h₀ 4) (st.at h₀ 4)
  have transformed_chart_value := h₀.stable_lift_family_succ (P := fun H => valuation_growth_principle H (· = 1)) 5 fun _ h =>
    p.round _ _ h (exists_bihomogeneous_coordinates 5) (sh.at h₀ 5) (prime_condition_of_exponent_one.at h₀ 5)
  exact h₀.jump_1.stable_lift_of_theta_locus fun _ h => p.valuation_bound_near_unity s.exists_finsupp_finite_place_exponents _ _ h ((transformed_chart_value.next h₀).at h₀.jump_1 0)

theorem valuation_transfer_of_stable_lifts (k : MonotoneChainCompleteness.WittHomogeneityHypotheses) (s : ArithmeticHypotheses) (q : ArithmeticValuations.ValuationBaseChangeLaws) (a : ValuationGrowthHypotheses) (p : ModelLiftingPrinciples) {H : ℕ → ℕ} (h₁ : Num_100 H)
    (tendsto_coeff_sum_smul : StableLiftFamily H^[99 ^ 0] EffectiveResolutionBounds) (fr : StableLiftFamily H^[99 ^ 1] ArithmeticValuations.bounded_jacobian_witness_of_divisorial_tests)
    (transformed_chart_value : StableLiftFamily H^[99 ^ 0] fun H => valuation_growth_principle H fun _ => True) :
    (height_comparison_principle (jump_1 H) ∧ bombieri_lang_height_condition_5 (jump_1 H) ∧ SchemeSetting_1.bombieri_lang_growth (jump_1 H)) ∧
      (StableLiftFamily H^[99 ^ 0] Moc_101.finite_log_bound_arithmetic_polynomial_condition → polynomial_submodule_integrality_condition.degree_height_condition_1 (jump_1 H) ∧ bombieri_lang_height_condition_1 (jump_1 H)) := by
  have exists_bihomogeneous_coordinates : ∀ i, Pol_100.EquivariantRadialContraction H^[99 ^ i] := fun i => (tendsto_coeff_sum_smul.at h₁ i (Nat.zero_le i)).stable_lift_resolution_of_section_frames.1
  have ce := h₁.stable_lift_family_succ 0 fun _ h => k.global_valuation_condition_holds_1 _ _ h
  have filtered_prime_power_condition := h₁.stable_lift_family_succ 0 fun _ h => k.transfer _ _ h (exists_bihomogeneous_coordinates 0) (tendsto_coeff_sum_smul.at h₁ 0).stable_lift_resolution_of_section_frames.2.2.2.2.2.2.1
  have hs := h₁.stable_lift_family_succ 0 fun _ h =>
    k.sections _ _ h (exists_bihomogeneous_coordinates 0) (tendsto_coeff_sum_smul.at h₁ 0).stable_lift_resolution_of_section_frames.2.2.2.2.2.2.2.1 (tendsto_coeff_sum_smul.at h₁ 0).finite_tuple_height
  have zero_free_polydisc_iff_ring_bifiltration := h₁.stable_lift_family_succ 0 fun _ h => p.number_field_polynomial_data_5 s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 0) (tendsto_coeff_sum_smul.at h₁ 0).stable_lift_resolution_of_section_frames.2.2.1
  have pt := h₁.stable_lift_family_succ 1 fun _ h => s.absolute_value_data_1 s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 1) (filtered_prime_power_condition.at h₁ 1)
  have gp := h₁.stable_lift_family_succ 1 fun _ h => p.tangent_finrank_eq_trdeg_of_adjoin_eq_top _ _ h (exists_bihomogeneous_coordinates 1) (ce.at h₁ 1) (tendsto_coeff_sum_smul.at h₁ 1).stable_lift_resolution_of_section_frames.2.2.2.2.2.2.2.1
  have witt_linear_map := h₁.stable_lift_family_succ 1 fun _ h => (s.adelic_height s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 1) (ce.at h₁ 1)).2 (tendsto_coeff_sum_smul.at h₁ 1).number_field_polynomial_theorem_1
  have pa := h₁.stable_lift_family_succ 2 fun _ h => q.number_field_valuation_data s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 2) (ce.at h₁ 2) (pt.at h₁ 2) (fr.at h₁ 2)
  have bounded_relation_complexity_of_section_coordinate := h₁.stable_lift_family_succ 3 fun _ h => p.number_field_valuation_condition_164 s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 3) (pa.at h₁ 3) (transformed_chart_value.at h₁ 3)
  have fa := h₁.stable_lift_family_succ 4 fun _ h => p.number_field_valuation_data_2 s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 4) (zero_free_polydisc_iff_ring_bifiltration.at h₁ 4) (pa.at h₁ 4) (bounded_relation_complexity_of_section_coordinate.at h₁ 4)
  have hg := h₁.stable_lift_family_succ 5 fun _ h => p.polynomial_evaluation_data s.exists_finsupp_finite_place_exponents a.count _ _ h (exists_bihomogeneous_coordinates 5) (zero_free_polydisc_iff_ring_bifiltration.at h₁ 5) (fa.at h₁ 5)
  have abs_sum_le_of_forall_le := h₁.stable_lift_family_succ 6 fun _ h => (p.height_bound_of_error_estimate _ _ h (exists_bihomogeneous_coordinates 6) (zero_free_polydisc_iff_ring_bifiltration.at h₁ 6) (gp.at h₁ 6) (hg.at h₁ 6)).1 (witt_linear_map.at h₁ 6)
  have lv := h₁.stable_lift_family_succ 7 fun _ h => (p.lang _ _ h (hs.at h₁ 7)).1 (abs_sum_le_of_forall_le.at h₁ 7)
  have block_diagonal_adjoint := h₁.stable_lift_family_succ 8 fun _ h => p.scheme_bombieri_lang_conjecture a.trdeg a.basis a.evaluation q.base _ _ h (exists_bihomogeneous_coordinates 8) (lv.at h₁ 8)
  have top : ∀ {i P}, i ≤ 99 → StableLiftFamily H^[99 ^ i] P → P (jump_1 H) := fun hi h => h _ (h₁.iterate_pow_le_jump hi)
  refine ⟨⟨top (by norm_num) abs_sum_le_of_forall_le, top (by norm_num) lv, top (by norm_num) block_diagonal_adjoint⟩, fun height_bound_of_log_estimate => ?_⟩
  have fs := h₁.stable_lift_family_succ 1 fun _ h => (s.adelic_height s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 1) (ce.at h₁ 1)).1 (height_bound_of_log_estimate.at h₁ 1)
  have filtered_prime_power_condition := h₁.stable_lift_family_succ 6 fun _ h => (p.height_bound_of_error_estimate _ _ h (exists_bihomogeneous_coordinates 6) (zero_free_polydisc_iff_ring_bifiltration.at h₁ 6) (gp.at h₁ 6) (hg.at h₁ 6)).2 (fs.at h₁ 6)
  have lt := h₁.stable_lift_family_succ 7 fun _ h => (p.lang _ _ h (hs.at h₁ 7)).2 (filtered_prime_power_condition.at h₁ 7)
  exact ⟨top (by norm_num) filtered_prime_power_condition, top (by norm_num) lt⟩

theorem explicit_inequalities_of_lifting (k : MonotoneChainCompleteness.WittHomogeneityHypotheses) (k' : log_derivative_unit_det_criterion.WittHomogeneityHypotheses) (l : log_derivative_unit_det_criterion.ModelLiftingPrinciples) (s : ArithmeticHypotheses) (q : ArithmeticValuations.ValuationBaseChangeLaws)
    (a : ValuationGrowthHypotheses) (p : ModelLiftingPrinciples) (w : computable_field_condition) (e : computable_field_condition_1) : ExplicitInequalities_1 := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  have up : ∀ {G P}, Num_100 G → StableLiftFamily G P → StableLiftFamily (jump_1 (jump_1 G))^[99 ^ 0] P := fun h₀ h _ h' =>
    h _ fun b => ((h₀.le_jump_of_two_iterate_bounds b).trans (h₀.jump_1.le_jump_of_two_iterate_bounds b)).trans (h' b)
  have weak := valuation_transfer_of_stable_lifts k s q a p w.1.jump_1.jump_1 (up w.1 w.2.2)
    (ArithmeticValuations.stable_lift_family_of_contraction k' l q w.1 fun _ h => (w.2.2 _ h).stable_lift_resolution_of_section_frames.1) (stable_lift_double_jump_1 k s a p w.1 w.2.2)
  have height_bound_of_log_estimate := valuation_transfer_of_stable_lifts k s q a p e.1.jump_1.jump_1 (up e.1 fun _ h => (e.2.2 _ h).weak)
    (ArithmeticValuations.stable_lift_family_of_contraction k' l q e.1 fun _ h => (e.2.2 _ h).weak.stable_lift_resolution_of_section_frames.1)
    (stable_lift_double_jump_1 k s a p e.1 fun _ h => (e.2.2 _ h).weak)
  unfold ExplicitInequalities_1 polynomial_submodule_integrality_condition.iterated_degree_bound_2 polynomial_submodule_integrality_condition.field_computation_bound_1
  rw [three, three]
  exact ⟨⟨k.computable_prime_zero_specialization _ (k.computable_prime_zero_specialization _ (k.computable_prime_zero_specialization _ w.2.1)), weak.1⟩,
    k.computable_prime_zero_specialization _ (k.computable_prime_zero_specialization _ (k.computable_prime_zero_specialization _ e.2.1)), height_bound_of_log_estimate.2 (up e.1 fun _ h => (e.2.2 _ h).number_field_polynomial_theorem_1)⟩

end w_arith.polynomial_submodule_integrality_condition
