module

public import P.AdmissibleMultiIndex_M34581
public import P.PolynomialSizeBounds_M51912
public import P.HeightApproximationConditionHolds_M64442
public import P.NumberFieldPolynomialConditionHolds_M47933
public import P.LogHeightEqSumOfUnitsOutside_M17116
public import P.ProjectiveHeightFormulaAndNonneg_M27166
public import P.FiniteTypeFieldCondition_M09392
public import P.IntegralExtensionPrinciple_M51805

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.GeometricAuxiliaryHypotheses
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses w_arith.V.EffectiveForm_1.Field

theorem bounded_representation_of_field_transfer (exists_bihomogeneous_coordinates : iterate_and_jump_growth_laws) (h_arg_565 : effective_coset_bound_of_lift) (h_arg_11083 : effective_coset_transfer)
    (h_arg_9737 : bounded_polynomial_representation_3) (number_field_absolute_value_condition_holds_4 : lift_radial_finite_bound_1) (frames : size_function_condition)
    (explicit_genus_bound : polynomial_condition_of_lift_and_coset_bounds) (exists_finsupp_finite_place_exponents : minor_log_height_bound_of_lift) (selected_monomial_transform : exceptional_of_lift_independent_triples)
    (number_field_polynomial_condition_220 : local_solution_of_lift_and_polynomial_data) (the_104 : scalar_integrality_of_leading_height_bounds) (pow_dvd_of_mem_sup_span : degree_coeff_bounds_of_lift_local_solution) (valuation_monomial_lt_comparison : exponent_growth_of_polynomial_lift)
    (h_arg_10894 : height_bound_or_relation_of_lift) (polynomial_system_1 : arithmetic_bound_of_lift_radial_contraction) (absolute_value_data : polynomial_integrality_of_lift_bound)
    (exists_quotient_derivation_of_etale : lift_absolute_value_bounds) (number_field_polynomial_theorem_1 : lift_radial_polynomial_bound) (cover : algebraic_point_of_lift_radial_contraction)
    (number_field_polynomial_condition_33 : lift_equivariant_estimates) (height_bound_of_error_estimate : faltings_coset_height_reduction) : uniform_faltings_coset_bound := by
  intro G G' blo_104 h_loc_2020 h_loc_19944
  obtain ⟨good, hG'⟩ := blo_104
  have hL := exists_bihomogeneous_coordinates G good
  have lift : ∀ i j, i < j → Lift G^[99 ^ i] G^[99 ^ j] := hL.2.2.2.2.2.2.2.1
  have h_le_5367 : ∀ i ≤ 99, ∀ b, G^[99 ^ i] b ≤ jump_1 G b := hL.2.2.2.2.2.2.2.2.1
  have top : ∀ i < 99, Lift G^[99 ^ i] G' := fun i hi =>
    ⟨(lift i (i + 1) (by omega)).1, fun b =>
      ((lift i (i + 1) (by omega)).2 b).trans ((h_le_5367 (i + 1) (by omega) b).trans (by simpa using hG' b))⟩
  have above : ∀ i b, G b ≤ G^[99 ^ i] b := fun i b => by
    simpa using hL.2.2.2.1 1 (99 ^ i) b b (Nat.one_le_pow _ _ (by norm_num)) le_rfl
  have sz : ∀ i, Pol_100.EquivariantRadialContraction G^[99 ^ i] := fun i => h_loc_2020 _ (above i)
  have integral_field_realization_norm_of_coords : ∀ i, exceptional_of_large_coset_height_sum G^[99 ^ i] := fun i => h_loc_19944 _ (above i)
  have rat_norm_inv_two_le_one := h_arg_565 _ _ (lift 1 2 (by norm_num))
  have height_pair_one := h_arg_11083 _ _ (lift 1 2 (by norm_num))
  have h_loc_17662 := frames has_negligible_height.height_approximation_condition_holds _ _ (lift 2 3 (by norm_num)) rat_norm_inv_two_le_one height_pair_one (integral_field_realization_norm_of_coords 2)
  have hq3 := h_arg_565 _ _ (lift 1 3 (by norm_num))
  have h_loc_20255 := explicit_genus_bound _ _ (lift 3 4 (by norm_num)) hq3 h_loc_17662
  have h_loc_18914 := number_field_polynomial_condition_220 ValuationIntegralityCriterion.number_field_polynomial_condition_holds_11 _ _ (lift 4 5 (by norm_num)) h_loc_20255
    (exists_finsupp_finite_place_exponents _ _ (lift 1 4 (by norm_num))) (selected_monomial_transform _ _ (lift 1 4 (by norm_num)))
  have h_le_3966 := pow_dvd_of_mem_sup_span the_104 _ _ (lift 5 6 (by norm_num)) h_loc_18914
  have h_loc_7447 := absolute_value_data _ _ (lift 5 6 (by norm_num)) (polynomial_system_1 _ _ (lift 4 5 (by norm_num)) (sz 4))
  have hlo_128 := number_field_absolute_value_condition_holds_4 _ _ (lift 2 3 (by norm_num)) (sz 2) rat_norm_inv_two_le_one
  have h_loc_20859 := number_field_polynomial_theorem_1 _ _ (lift 3 4 (by norm_num)) (sz 3) hlo_128 h_loc_17662
  have h_loc_15804 := number_field_polynomial_condition_33 AffineRatioCover.arithmetic_degree_estimate_1 AffineRatioCover.projective_height_formula_and_nonneg _ _ (top 4 (by norm_num)) (sz 4)
    (h_arg_9737 _ _ (lift 3 4 (by norm_num)) (sz 3)) (cover _ _ (lift 3 4 (by norm_num)) (sz 3)) h_loc_20859
  exact ⟨frames has_negligible_height.height_approximation_condition_holds _ _ (top 2 (by norm_num)) rat_norm_inv_two_le_one height_pair_one (integral_field_realization_norm_of_coords 2), pow_dvd_of_mem_sup_span the_104 _ _ (top 5 (by norm_num)) h_loc_18914,
    valuation_monomial_lt_comparison _ _ (top 4 (by norm_num)) h_loc_20255, h_arg_10894 _ _ (top 5 (by norm_num)) (valuation_monomial_lt_comparison _ _ (lift 4 5 (by norm_num)) h_loc_20255),
    exists_quotient_derivation_of_etale _ _ (top 6 (by norm_num)) h_loc_7447 h_le_3966, height_bound_of_error_estimate FieldExtensionData.finite_type_field_condition FieldExtensionData.integral_extension_principle G' h_loc_15804⟩

end w_arith.Variants_1.residue_model_polynomial_vector_condition.GeometricAuxiliaryHypotheses
