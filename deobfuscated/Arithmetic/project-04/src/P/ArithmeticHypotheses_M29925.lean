module
public import P.NumberFieldValuationHypothesis_M79652
public import P.StableLiftFamilySucc_M78429

@[expose] public section

namespace w_arith.MonotoneChainCompleteness
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.SchemeSetting_1

structure WittHomogeneityHypotheses : Prop where
  wedge : intermediate_field_arithmetic_condition
  evaluation : number_field_extension_condition_11
  basis : derivation_basis_of_differential_rank
  exists_relation_nonzero_mod_residue : exists_nonzero_integral_primitive_element
  dual : FieldExtensionData.valuation_compatibility_with_absolute_values
  global_valuation_condition_holds_1 : HeightTransfer_1.arithmetic_field_condition_3
  transfer : HeightTransfer_1.field_absolute_bound
  sections : Lang_1.number_field_extension_condition_10
  computable_prime_zero_specialization : bombieri_lang_height_conjecture

structure ArithmeticHypotheses : Prop where
  ideal_valuation_data : has_local_bound
  integer_ideal_data : formally_smooth_derivation_extension
  ideal_submodule_data : adic_derivation_extension
  ideal_valuation_relation : has_good_reduction
  ideal_linear_independence : local_valuation_condition_25
  localFrame : local_degree_bound_1
  centre : exists_valuation_center_1
  exists_affine_denominator : function_field_fraction_of_stalk
  exists_derivation_test_family : affine_generators_exist
  geometric_valuation_condition_7 : valuation_bound_5
  scheme_data : finite_place_bound_1
  parameters : ramification_condition_6
  rank : number_field_valuation_approximation
  arithmetic_valuation_data : is_locally_integral
  number_field_valuation_relation : finite_place_condition_1
  exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws
  absolute_value_data_1 : height_bound_of_extension
  adelic_height : valuation_product_condition_2
  arithmetic_polynomials : log_height_of_extension_laws
  arithmetic_finset_data : local_height_condition_28
  arithmetic_polynomial_data : adapted_basis_valuation_height_bound
  genericPoint : valuation_bound
  field_matrix : is_integral_at_place
  dualBasis : valuation_support_bound_1
  arithmetic_polynomial_principle_1 : valuation_growth_reduction
  vojta_bounds_diagonal : local_valuation_condition_7
  polynomial_valuation_5 : common_multiplier_for_bounded_degree
  intermediate_polynomial_condition_51 : trace_polynomial_representation
  intermediate_natural_condition : valuative_independence_criterion
  atlas : arithmetic_valuation_condition_1
  intermediate_number_field_condition_5 : finite_set_bound_reduction
  number_field_valuation_condition_holds_11 : place_compatibility_2
  scheme_data_1 : local_denominator_clearing
  local_valuation_condition_holds_3 : local_valuation_of_absolute_value_extension
  number_field_integrality_8 : local_norm_bound
  geometric_field_data : local_number_field_condition
  placesOver : local_degree_condition_2
  number_field_finset_data : number_field_valuation_product_condition
  number_field_finset_conditions : valuation_criterion_reduction

theorem valuation_transfer_of_stable_lifts (k : WittHomogeneityHypotheses) (s : ArithmeticHypotheses) {G : ℕ → ℕ} (h₀ : Num_100 G) (growth_duality_hypotheses_of_size_bounds : StableLiftFamily G EffectiveResolutionBounds) :
    vojta_conjecture (jump_1 (jump_1 G)) ∧ vojta_height_condition (jump_1 (jump_1 G)) ∧
      (StableLiftFamily G Moc_101.finite_log_bound_arithmetic_polynomial_condition → vojta_bound_condition_2 (jump_1 (jump_1 G))) := by
  have basis := s.scheme_data s.exists_affine_denominator
  have frame := s.arithmetic_valuation_data (s.localFrame s.ideal_valuation_data s.integer_ideal_data s.ideal_submodule_data
    s.ideal_valuation_relation s.ideal_linear_independence) s.geometric_valuation_condition_7 basis s.parameters s.rank k.wedge
  have cr : StableLiftFamily (jump_1 G)^[99 ^ 0] number_field_valuation_bound_7 := h₀.stable_lift_of_theta_locus fun _ h =>
    s.field_matrix frame s.rank k.evaluation _ _ h (growth_duality_hypotheses_of_size_bounds _ fun _ => le_rfl).stable_lift_resolution_of_section_frames.1
  have up : ∀ {P}, StableLiftFamily G P → StableLiftFamily (jump_1 G)^[99 ^ 0] P := fun h _ h' => h _ fun b => (h₀.le_jump_of_two_iterate_bounds b).trans (h' b)
  have tendsto_coeff_sum_smul := up growth_duality_hypotheses_of_size_bounds
  have h₁ := h₀.jump_1
  generalize jump_1 G = H at cr up tendsto_coeff_sum_smul h₁
  have exists_bihomogeneous_coordinates : ∀ i, Pol_100.EquivariantRadialContraction H^[99 ^ i] := fun i => (tendsto_coeff_sum_smul.at h₁ i (Nat.zero_le i)).stable_lift_resolution_of_section_frames.1
  have ce := h₁.stable_lift_family_succ 0 fun _ h => k.global_valuation_condition_holds_1 _ _ h
  have filtered_prime_power_condition := h₁.stable_lift_family_succ 0 fun _ h => k.transfer _ _ h (exists_bihomogeneous_coordinates 0) (tendsto_coeff_sum_smul.at h₁ 0).stable_lift_resolution_of_section_frames.2.2.2.2.2.2.1
  have hs := h₁.stable_lift_family_succ 0 fun _ h =>
    k.sections _ _ h (exists_bihomogeneous_coordinates 0) (tendsto_coeff_sum_smul.at h₁ 0).stable_lift_resolution_of_section_frames.2.2.2.2.2.2.2.1 (tendsto_coeff_sum_smul.at h₁ 0).finite_tuple_height
  have gp := h₁.stable_lift_family_succ 0 fun _ h => s.genericPoint _ _ h (exists_bihomogeneous_coordinates 0)
  have pt := h₁.stable_lift_family_succ 1 fun _ h => s.absolute_value_data_1 s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 1) (filtered_prime_power_condition.at h₁ 1)
  have witt_linear_map := h₁.stable_lift_family_succ 1 fun _ h => (s.adelic_height s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 1) (ce.at h₁ 1)).2 (tendsto_coeff_sum_smul.at h₁ 1).number_field_polynomial_theorem_1
  have fa := h₁.stable_lift_family_succ 2 fun _ h => s.arithmetic_polynomials s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 2) (ce.at h₁ 2) (pt.at h₁ 2)
  have transform_germ_index := h₁.stable_lift_family_succ 2 fun _ h => s.arithmetic_finset_data s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 2) (pt.at h₁ 2)
  have hb := h₁.stable_lift_family_succ 2 fun _ h => s.arithmetic_polynomial_data s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 2) (pt.at h₁ 2) (hs.at h₁ 2)
  have eval_eq_zero_of_aeval_eq_zero_of_indep := h₁.stable_lift_family_succ 2 fun _ h => s.arithmetic_polynomial_principle_1 s.exists_finsupp_finite_place_exponents s.centre _ _ h (exists_bihomogeneous_coordinates 2) (pt.at h₁ 2) (gp.at h₁ 2)
  have top := s.vojta_bounds_diagonal s.exists_finsupp_finite_place_exponents (s.dualBasis s.rank k.basis k.dual) s.rank k.evaluation
    (s.number_field_valuation_relation s.geometric_valuation_condition_7 basis k.wedge) _ _ (h₁.lift_iterate_of_prime_power_window 3 (h₁.iterate_pow_le_jump (by norm_num))) (exists_bihomogeneous_coordinates 3)
    (gp.at h₁ 3) (eval_eq_zero_of_aeval_eq_zero_of_indep.at h₁ 3) (cr.at h₁ 3) (fa.at h₁ 3) (transform_germ_index.at h₁ 3) (hb.at h₁ 3)
  refine ⟨eval_eq_zero_of_aeval_eq_zero_of_indep _ (h₁.iterate_pow_le_jump (by norm_num)), top.2 (witt_linear_map.at h₁ 3), fun height_bound_of_log_estimate => top.1 ?_⟩
  exact (h₁.stable_lift_family_succ 1 fun _ h => (s.adelic_height s.exists_finsupp_finite_place_exponents _ _ h (exists_bihomogeneous_coordinates 1) (ce.at h₁ 1)).1 ((up height_bound_of_log_estimate).at h₁ 1)).at h₁ 3

theorem explicit_inequalities_of_lifting (k : WittHomogeneityHypotheses) (s : ArithmeticHypotheses) (w : computable_field_condition) (e : computable_field_condition_1) : ExplicitInequalities_1 := by
  have two : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[2] G = f (f G) := fun _ _ => rfl
  have a := valuation_transfer_of_stable_lifts k s w.1 w.2.2
  have b := valuation_transfer_of_stable_lifts k s e.1 fun _ h => (e.2.2 _ h).weak
  unfold ExplicitInequalities_1 iterated_degree_bound_2 field_computation_bound_1
  rw [two, two]
  exact ⟨⟨k.computable_prime_zero_specialization _ (k.computable_prime_zero_specialization _ e.2.1), b.2.2 fun _ h => (e.2.2 _ h).number_field_polynomial_theorem_1⟩,
    k.computable_prime_zero_specialization _ (k.computable_prime_zero_specialization _ w.2.1), a.2.1, a.1⟩

theorem combined_number_field_bounds (k : WittHomogeneityHypotheses) (s : ArithmeticHypotheses) (h : ExplicitInequalities_1) :
    finite_arithmetic_condition_2 ∧ finite_number_field_condition_8 ∧ finite_arithmetic_family_condition ∧ finite_arithmetic_bound ∧ number_field_finite_set_condition_2 := by
  have atlas := s.atlas k.exists_relation_nonzero_mod_residue s.exists_derivation_test_family s.exists_affine_denominator (s.scheme_data s.exists_affine_denominator)
  have dual := s.dualBasis s.rank k.basis k.dual
  have poly := s.number_field_valuation_condition_holds_11 s.exists_finsupp_finite_place_exponents
  have of := s.number_field_finset_data s.exists_finsupp_finite_place_exponents atlas
    (s.intermediate_number_field_condition_5 (s.intermediate_natural_condition s.polynomial_valuation_5 s.intermediate_polynomial_condition_51) atlas dual s.centre) dual s.rank k.evaluation poly
    (s.local_valuation_condition_holds_3 s.exists_finsupp_finite_place_exponents poly s.scheme_data_1) s.geometric_field_data _ h.2.2.2
  have pr := s.number_field_finset_conditions s.exists_finsupp_finite_place_exponents (s.number_field_integrality_8 s.exists_finsupp_finite_place_exponents) s.geometric_field_data (s.placesOver s.exists_finsupp_finite_place_exponents)
  have height_bound_of_log_estimate := (of _).1 h.1.2
  have weak := (of _).2 h.2.2.1
  exact ⟨height_bound_of_log_estimate, weak, (pr.1 height_bound_of_log_estimate).1, (pr.1 height_bound_of_log_estimate).2, pr.2 weak⟩

end w_arith.MonotoneChainCompleteness
