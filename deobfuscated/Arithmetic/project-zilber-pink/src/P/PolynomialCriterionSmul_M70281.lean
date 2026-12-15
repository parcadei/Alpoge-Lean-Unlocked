import P.SharpPairingEstimates_M04220
import P.NumberFieldPrimeConditionHolds_M32153

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform w_arith.AllDegreesForm_1.EquivariantRadialContraction

namespace exists_local_square_majorant
variable {A : MaskedCoefficientBounds}

private theorem integral_matrix_average_bound {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {π : A.IntegralFieldRealization} {E' : weighted_atlas_transform.Data_1 (A.exists_residue_specialization π).M k} (h : E.IsValuationRingSpecialization π E')
    (s q : A.Pol_101) (e : ℕ) :
    Con_101.rel ((E'.map_111 e).map (binary_monomial_row (π.exists_residue_specialization s, π.exists_residue_specialization q) e) : (A.exists_residue_specialization π).M.Sub Unit)
      (A.dist_le_of_rare_residue_error π ((E.map_111 e).map (binary_monomial_row ((s : A.F), (q : A.F)) e))) ≤ Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e) := by
  have low := A.B.prime_family_compatibility π (binary_monomial_row (s, q) e) (E.map_111 e)
  rw [weighted_atlas_transform.map_binary_monomial_row, integer_matrix_to_field, weighted_atlas_transform.map_binary_monomial_row] at low
  refine (Con_101.rel_antitone_right_1 _ low).trans ?_
  rw [← Fin_101.rel_to_real_eq_sub, ← A.B.eventually_exists_bounded_ratio_multiplier_1 π (E.map_111 e),
    ← Fin_101.relative_rank_eq_sub (NumberFieldPrimeMeasures.is_totally_split.reduction_filtration_le E h e)]
  exact ENNReal.toReal_mono (Fin_101.rel_ne_top_of_generic_fiberwise _ _) (RelativeSubmoduleMeasure.rel_map_le _ _ _ _)


private theorem residue_polynomial_criterion {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {π : A.IntegralFieldRealization} {E' : weighted_atlas_transform.Data_1 (A.exists_residue_specialization π).M k} (h : E.IsValuationRingSpecialization π E')
    {s q : A.Pol_101} (hs : E'.uniform_polynomial_criterion (π.exists_residue_specialization s, π.exists_residue_specialization q)) : E.uniform_polynomial_criterion ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.exists_factorial_unit_threshold_of_std v 0 0 : A.Pol_101) * s + (E.exists_factorial_unit_threshold_of_std v 0 1 : A.Pol_101) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, E.cast v, cast_int_matrix] using h₀
  simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, h.1 v, cast_int_matrix] using congrArg π.exists_residue_specialization int

private theorem residue_map_distance_bound {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (π : A.IntegralFieldRealization) (E' : weighted_atlas_transform.Data_1 (A.exists_residue_specialization π).M k) (s q : A.Pol_101)
    (h : E.IsValuationRingSpecialization π E') (hs' : E'.uniform_polynomial_criterion (π.exists_residue_specialization s, π.exists_residue_specialization q)) :
    dist (A.map_105 π (E.exi_113 ((s : A.F), (q : A.F)))) (E'.exi_113 (π.exists_residue_specialization s, π.exists_residue_specialization q)) ^ 2 ≤
      4 * E.arithmetic_compatibility_of_three_comparisons * ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (E'.map_111 (j + 1)) - Fin_101.eta_100 (E.map_111 (j + 1))) := by
  have hp := residue_polynomial_criterion E h hs'
  have h_loc_4634 : E'.arithmetic_compatibility_of_three_comparisons = E.arithmetic_compatibility_of_three_comparisons := by rw [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, h.2.2, weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons]
  have hx : scale_radius_condition_1 (E'.exi_113 (π.exists_residue_specialization s, π.exists_residue_specialization q)) 1 E.arithmetic_compatibility_of_three_comparisons :=
    scale_radius_one_iff.2 (h_loc_4634 ▸ E'.fiber_value_eq_of_criterion hs' ▸ E'.integral_filtration_at_infty hs'.1)
  have hy : scale_radius_condition_1 (A.map_105 π (E.exi_113 ((s : A.F), (q : A.F)))) 1 E.arithmetic_compatibility_of_three_comparisons :=
    scale_radius_one_iff.2 (MaskedCoefficientBounds.bounded_filtration_map_residue π (E.fiber_value_eq_of_criterion hp ▸ E.integral_filtration_at_infty hp.1))
  have mean : (E'.exi_113 (π.exists_residue_specialization s, π.exists_residue_specialization q)).mul_volume_ball_le_lintegral_of_circle_average = (A.map_105 π (E.exi_113 ((s : A.F), (q : A.F)))).mul_volume_ball_le_lintegral_of_circle_average := by
    rw [MaskedCoefficientBounds.residue_map_preserves_invariants, ← E.fiber_value_eq_of_criterion hp, ← E'.fiber_value_eq_of_criterion hs', E.projection_weight_eq_sum_1 hp.1, E'.projection_weight_eq_sum_1 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact MaskedCoefficientBounds.residue_map_preserves_invariants π (E.z v)
  have l1 : ∫ a, Con_101.rel ((E'.exi_113 (π.exists_residue_specialization s, π.exists_residue_specialization q)).step a)
      ((A.map_105 π (E.exi_113 ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (E'.map_111 (j + 1)) - Fin_101.eta_100 (E.map_111 (j + 1))) := by
    rw [integral_step_eq_sum one_pos (r := E.arithmetic_compatibility_of_three_comparisons) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => Con_101.ree_100 (by rw [hy.exists_computable_growth_exponent.low a (mul_one (E.arithmetic_compatibility_of_three_comparisons : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => Con_101.ree_100 (by rw [hx.2.2 a (mul_one (E.arithmetic_compatibility_of_three_comparisons : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [PrimeMatrixMethods.sum_int_ioc_eq_sum_range_reverse _ fun a => Con_101.rel ((E'.exi_113 (π.exists_residue_specialization s, π.exists_residue_specialization q)).step a)
      ((A.map_105 π (E.exi_113 ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [MaskedCoefficientBounds.map_to_residue_field_step, PrimeMatrixMethods.filtration_map_binary_row E.toData_1 hp, ← h_loc_4634, PrimeMatrixMethods.filtration_map_binary_row E' hs']
    exact integral_matrix_average_bound E h s q _
  have law := (Mri_100.second_moment_sub_le_integral_dist hx.exists_computable_growth_exponent hy.exists_computable_growth_exponent).1
  rw [Mri_100.integral_abs_sub_eq_twice_rel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.arithmetic_compatibility_of_three_comparisons.cast_nonneg (α := ℝ))]

private theorem polynomial_criterion_smul {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) (p : K × K) {c : K}
    (hc : c ≠ 0) (hp : D.uniform_polynomial_criterion p) : D.uniform_polynomial_criterion (c • p) ∧ D.exi_113 (c • p) = D.exi_113 p := by
  have off : D.uniform_polynomial_criterion (c • p) := by
    refine ⟨smul_ne_zero hc hp.1, fun v h' => hp.2 v ?_⟩
    simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
    have : c * (D.g v 0 0 * p.1 + D.g v 0 1 * p.2) = 0 := by rw [← h']; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  refine ⟨off, ?_⟩
  rw [← D.fiber_value_eq_of_criterion off, ← D.fiber_value_eq_of_criterion hp]
  exact Mri_100.ext (funext fun a => (D.model_at_level (D.exists_common_coordinate_indexing a)).polynomial_criterion_smul p hc)

end exists_local_square_majorant
open exists_local_square_majorant

theorem exists_square_majorant : exists_local_square_majorant := by
  intro A k R H N z C
  have rr : (C.E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by exact_mod_cast prime_condition_over_number_fields_1.fixed_pair_count C
  refine ⟨prime_condition_over_number_fields_1.exists_large_parameter_threshold C.E, prime_condition_over_number_fields_1.finite_number_field_estimate_1 C.E,
    ⟨prime_condition_over_number_fields_1.parameter_threshold_nonneg NumberFieldPrimeMeasures.local_degree_error_estimate C.E, prime_condition_over_number_fields_1.sum_threshold_le NumberFieldPrimeMeasures.local_degree_error_estimate C.E⟩,
    ⟨prime_condition_over_number_fields_1.finite_place_estimate_nonneg C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (prime_condition_over_number_fields_1.height_log_estimate NumberFieldPrimeMeasures.number_field_prime_condition_holds_7 C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.scaled_pair_sum
    simp only [hz, C.bounded_weight_decomposition, rr, prime_counting_scale]
    have exists_bounded_integer_kernel_generators : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  obtain ⟨hex, inj⟩ := NumberFieldPrimeMeasures.exists_injective_reduction_1 A C P hP
  have hE := hex.choose_spec
  have h_loc_21886 : P.exists_residue_specialization (Q : A.Pol_101) = (Q : prime_field_alg_closure P.1) := by simp [Pair.exists_residue_specialization]
  have hc : (Q : prime_field_alg_closure P.1) ≠ 0 := by
    have := (hQ.map (WittVector.constantCoeff (p := P.1))).ne_zero
    simpa using this
  have h_loc_21025 : P.exists_residue_specialization s = (Q : prime_field_alg_closure P.1) * σ.coeff 0 := by
    show WittVector.constantCoeff (P.2 s) = _
    rw [← hσ, map_mul, map_natCast]
    rfl
  have h_loc_16976 : (Q : prime_field_alg_closure P.1) ^ ((P.1 : ℕ) - 2) * (Q : prime_field_alg_closure P.1) = 1 := by
    have := Fact.mk P.1.2
    have hz : (Q : ZMod P.1) ≠ 0 := by
      intro h
      apply hc
      rw [← map_natCast (algebraMap (ZMod P.1) (prime_field_alg_closure P.1)), h, map_zero]
    have two := P.1.2.two_le
    rw [← pow_succ, show (P.1 : ℕ) - 2 + 1 = (P.1 : ℕ) - 1 by omega,
      ← map_natCast (algebraMap (ZMod P.1) (prime_field_alg_closure P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz, map_one]
  set s' : A.Pol_101 := ((Q ^ ((P.1 : ℕ) - 2) : ℕ) : A.Pol_101) * s with h_arg_12700
  have h_loc_5177 : P.exists_residue_specialization s' = σ.coeff 0 := by
    rw [h_arg_12700, map_mul, map_natCast, h_loc_21025, Nat.cast_pow, ← mul_assoc, h_loc_16976, one_mul]
  have h_loc_23154 : hex.choose.uniform_polynomial_criterion (P.exists_residue_specialization s', 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
    have hu := ((unit v).map (WittVector.constantCoeff (p := P.1))).ne_zero
    rw [map_sub, map_intCast] at hu
    change σ.coeff 0 - _ ≠ 0 at hu
    simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hE.1 v, C.exists_factorial_unit_threshold_of_std v, PrimeResidues_4.prime_ideal_extension_step, h_loc_5177, sub_eq_add_neg] using hu
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (P.exists_residue_specialization s, P.exists_residue_specialization (Q : A.Pol_101)) = (Q : prime_field_alg_closure P.1) • (P.exists_residue_specialization s', (1 : prime_field_alg_closure P.1)) := by
    rw [h_loc_5177, h_loc_21025, h_loc_21886]
    simp [Prod.smul_mk]
  obtain ⟨h_arg_4393, canonical_height_condition_of_parabolic⟩ := polynomial_criterion_smul hex.choose (P.exists_residue_specialization s', 1) hc h_loc_23154
  rw [← exists_ad_nilpotent_eigenvector_of_row_pairings] at h_arg_4393 canonical_height_condition_of_parabolic
  have d := residue_map_distance_bound C.E P hex.choose s (Q : A.Pol_101) hE h_arg_4393
  have hres : witt_to_projective_point σ = witt_to_projective_point (P.2 s') := by
    simp only [witt_to_projective_point]
    rw [← h_loc_5177]
    rfl
  have growth_sub_sq_le_sub_dist_sq := NumberFieldPrimeMeasures.reduction_evaluation_identity A C P hex.choose s' hE inj h_loc_23154
  rw [hres, growth_sub_sq_le_sub_dist_sq, ← canonical_height_condition_of_parabolic, prime_condition_over_number_fields_1.integral_tuple_rank_bound C.E hex, ← rr]
  simpa [projective_interpolant] using d

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
