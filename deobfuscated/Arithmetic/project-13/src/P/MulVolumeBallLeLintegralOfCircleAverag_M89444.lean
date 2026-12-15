import P.SharpPairingEstimates_M18619
import P.NumberFieldPrimeConditionHolds_M46914
import P.OnePointFactorNeZero_M86677
import P.ResidueCongrMul_M85138
import P.LinearFormMatrixEntry_M89775

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform
  w_arith.AllDegreesForm_1.EquivariantRadialContraction

namespace exists_local_square_majorant
variable {A : MaskedCoefficientBounds}

private theorem integral_matrix_average_bound {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {π : A.IntegralFieldRealization} {E' : weighted_atlas_transform.Data_1 (A.exists_residue_specialization π).M k}
    (h : E.IsValuationRingSpecialization π E')
    (s q : A.Pol_101) (e : ℕ) :
    Con_101.rel ((E'.map_111 e).map (binary_monomial_row (π.exists_residue_specialization s, π.exists_residue_specialization q) e) : (A.exists_residue_specialization π).M.Sub Unit)
      (A.dist_le_of_rare_residue_error π ((E.map_111 e).map (binary_monomial_row ((s : A.F), (q : A.F)) e))) ≤
          Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e) := by
  have low := A.B.prime_family_compatibility π (binary_monomial_row (s, q) e) (E.map_111 e)
  rw [weighted_atlas_transform.map_binary_monomial_row, integer_matrix_to_field, weighted_atlas_transform.map_binary_monomial_row] at low
  refine (Con_101.rel_antitone_right_1 _ low).trans ?_
  rw [← Fin_101.rel_to_real_eq_sub, ← A.B.eventually_exists_bounded_ratio_multiplier_1 π (E.map_111 e),
    ← Fin_101.relative_rank_eq_sub (NumberFieldPrimeMeasures.is_totally_split.reduction_filtration_le E h e)]
  exact ENNReal.toReal_mono (Fin_101.rel_ne_top_of_generic_fiberwise _ _) (RelativeSubmoduleMeasure.rel_map_le _ _ _ _)

private theorem residue_polynomial_criterion {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {π : A.IntegralFieldRealization} {E' : weighted_atlas_transform.Data_1 (A.exists_residue_specialization π).M k}
    (h : E.IsValuationRingSpecialization π E')
    {s q : A.Pol_101} (hs : E'.uniform_polynomial_criterion (π.exists_residue_specialization s, π.exists_residue_specialization q)) : E.uniform_polynomial_criterion ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.exists_factorial_unit_threshold_of_std v 0 0 : A.Pol_101) * s + (E.exists_factorial_unit_threshold_of_std v 0 1 : A.Pol_101) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, E.cast v, cast_int_matrix] using h₀
  simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, h.1 v, cast_int_matrix] using congrArg π.exists_residue_specialization int

private theorem residue_map_distance_bound {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (π : A.IntegralFieldRealization) (E' : weighted_atlas_transform.Data_1 (A.exists_residue_specialization π).M k)
    (s q : A.Pol_101)
    (h : E.IsValuationRingSpecialization π E') (hs' : E'.uniform_polynomial_criterion (π.exists_residue_specialization s, π.exists_residue_specialization q)) :
    dist (A.map_105 π (E.exi_113 ((s : A.F), (q : A.F)))) (E'.exi_113 (π.exists_residue_specialization s, π.exists_residue_specialization q)) ^ 2 ≤
      4 * E.arithmetic_compatibility_of_three_comparisons * ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
          (Fin_101.eta_100 (E'.map_111 (j + 1)) - Fin_101.eta_100 (E.map_111 (j + 1))) := by
  have hp := residue_polynomial_criterion E h hs'
  have h_loc_4634 : E'.arithmetic_compatibility_of_three_comparisons = E.arithmetic_compatibility_of_three_comparisons := by rw [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, h.2.2, weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons]
  have hx : scale_radius_condition_1 (E'.exi_113 (π.exists_residue_specialization s, π.exists_residue_specialization q)) 1 E.arithmetic_compatibility_of_three_comparisons :=
    scale_radius_one_iff.2 (h_loc_4634 ▸ E'.fiber_value_eq_of_criterion hs' ▸ E'.integral_filtration_at_infty hs'.1)
  have hy : scale_radius_condition_1 (A.map_105 π (E.exi_113 ((s : A.F), (q : A.F)))) 1 E.arithmetic_compatibility_of_three_comparisons :=
    scale_radius_one_iff.2 (MaskedCoefficientBounds.bounded_filtration_map_residue π (E.fiber_value_eq_of_criterion hp ▸ E.integral_filtration_at_infty hp.1))
  have mean : (E'.exi_113 (π.exists_residue_specialization s, π.exists_residue_specialization q)).mul_volume_ball_le_lintegral_of_circle_average =
      (A.map_105 π (E.exi_113 ((s : A.F), (q : A.F)))).mul_volume_ball_le_lintegral_of_circle_average := by
    rw [MaskedCoefficientBounds.residue_map_preserves_invariants, ← E.fiber_value_eq_of_criterion hp, ← E'.fiber_value_eq_of_criterion hs', E.projection_weight_eq_sum_1 hp.1, E'.projection_weight_eq_sum_1 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact MaskedCoefficientBounds.residue_map_preserves_invariants π (E.z v)
  have l1 : ∫ a, Con_101.rel ((E'.exi_113 (π.exists_residue_specialization s, π.exists_residue_specialization q)).step a)
      ((A.map_105 π (E.exi_113 ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (E'.map_111 (j + 1)) - Fin_101.eta_100 (E.map_111 (j + 1))) := by
    rw [integral_step_eq_sum one_pos (r := E.arithmetic_compatibility_of_three_comparisons) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => Con_101.ree_100 (by rw [hy.exists_computable_growth_exponent.low a (mul_one (E.arithmetic_compatibility_of_three_comparisons : ℝ) ▸ ha)]; exact
                                          le_top))
      (fun a ha => Con_101.ree_100 (by rw [hx.2.2 a (mul_one (E.arithmetic_compatibility_of_three_comparisons : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [PrimeMatrixMethods.sum_int_ioc_eq_sum_range_reverse _ fun a => Con_101.rel ((E'.exi_113 (π.exists_residue_specialization s, π.exists_residue_specialization q)).step a)
      ((A.map_105 π (E.exi_113 ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [MaskedCoefficientBounds.map_to_residue_field_step, PrimeMatrixMethods.filtration_map_binary_row E.toData_1 hp, ← h_loc_4634,
        PrimeMatrixMethods.filtration_map_binary_row E' hs']
    exact integral_matrix_average_bound E h s q _
  have law := (Mri_100.second_moment_sub_le_integral_dist hx.exists_computable_growth_exponent hy.exists_computable_growth_exponent).1
  rw [Mri_100.integral_abs_sub_eq_twice_rel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.arithmetic_compatibility_of_three_comparisons.cast_nonneg (α := ℝ))]

private theorem polynomial_criterion_smul {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {k : ℕ}
    (D : weighted_atlas_transform.Data_1 M k) (p : K × K) {c : K}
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
    ⟨prime_condition_over_number_fields_1.parameter_threshold_nonneg NumberFieldPrimeMeasures.local_degree_error_estimate C.E,
        prime_condition_over_number_fields_1.sum_threshold_le NumberFieldPrimeMeasures.local_degree_error_estimate C.E⟩,
    ⟨prime_condition_over_number_fields_1.finite_place_estimate_nonneg C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (prime_condition_over_number_fields_1.height_log_estimate NumberFieldPrimeMeasures.number_field_prime_condition_holds_7 C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.scaled_pair_sum
    simp only [hz, C.bounded_weight_decomposition, rr, prime_counting_scale]
    have exists_bounded_integer_kernel_generators : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by
      exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤
        2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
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
      ← map_natCast (algebraMap (ZMod P.1) (prime_field_alg_closure P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz,
          map_one]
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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm

namespace pairing_ideal_condition
variable {A : MaskedCoefficientBounds} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem expand_linear_polynomial_difference (C : A.FixedPairDecomposition k R H N z) (v : Fin k) (a b : A.F) : C.E.polynomial_expression_bound_map_of_monomials v (a, b) =
    a - (N v : A.F) * b := by
  simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, C.E.cast v, C.exists_factorial_unit_threshold_of_std v, cast_int_matrix, PrimeResidues_4.prime_ideal_extension_step]
  ring

theorem exists_common_exceptional_integer (C : A.FixedPairDecomposition k R H N z) {s : A.Pol_101} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.uniform_polynomial_criterion ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [expand_linear_polynomial_difference, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem criterion_neg_pair (C : A.FixedPairDecomposition k R H N z) {a b : A.F} (hp : C.E.uniform_polynomial_criterion (a, b)) : C.E.uniform_polynomial_criterion (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [expand_linear_polynomial_difference] at h ⊢
    linear_combination -h

theorem valuation_bound_eq_mul (C : A.FixedPairDecomposition k R H N z) : C.E.arithmetic_compatibility_of_three_comparisons = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, C.range]

theorem integer_matrix_to_field_binary_monomial_row (s : A.Pol_101) (Q e : ℕ) :
    integer_matrix_to_field (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) e) = weighted_atlas_transform.binary_monomial_row ((s : A.F), (Q : A.F)) e := by
  rw [integer_matrix_to_field, weighted_atlas_transform.map_binary_monomial_row]
  simp

theorem map_linear_form_neg (s : A.Pol_101) (Q e : ℕ) :
    integer_matrix_to_field (weighted_atlas_transform.linear_form_mul_matrix (Q : A.Pol_101) (-s) e) = weighted_atlas_transform.linear_form_mul_matrix (Q : A.F) (-(s : A.F)) e := by
  rw [integer_matrix_to_field, weighted_atlas_transform.linear_form_map]
  simp

theorem fin (C : A.FixedPairDecomposition k R H N z) {p : A.F × A.F} (hp : C.E.uniform_polynomial_criterion p) : A.type_a_weight_parity_condition (C.E.exi_113 p) := by
  rw [← C.E.fiber_value_eq_of_criterion hp]
  refine ⟨(C.E.finite_range_level_models.image (·.exi_113 p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [weighted_atlas_transform.Data_1.binary_monomial_pushforward, C.E.fiber_eq_map_binary_monomial_1 _ hp.1]
  exact int_102.GeneratedSublattice.map _ (C.E.generated_polynomial_filtrations (fun v => (C.E.fin v).2) _ _).1

theorem integral_filtration_double_weight (C : A.FixedPairDecomposition k R H N z) {p : A.F × A.F} (hp : C.E.uniform_polynomial_criterion p) :
    weighted_atlas_transform.is_bounded_integral_filtration (C.E.exi_113 p) (k * R) := by
  rw [← C.E.fiber_value_eq_of_criterion hp, ← valuation_bound_eq_mul C]
  exact C.E.integral_filtration_at_infty hp.1

theorem mul_volume_ball_le_lintegral_of_circle_average (C : A.FixedPairDecomposition k R H N z) {p : A.F × A.F} (hp : C.E.uniform_polynomial_criterion p) : (C.E.exi_113 p).mul_volume_ball_le_lintegral_of_circle_average = ∑ v,
    (z v).mul_volume_ball_le_lintegral_of_circle_average := by
  rw [← C.E.fiber_value_eq_of_criterion hp, C.E.projection_weight_eq_sum_1 hp.1]
  simp [C.scaled_pair_sum]

theorem inf_binary_row_kernel (C : A.FixedPairDecomposition k R H N z) {s : A.Pol_101} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    C.E.map_111 (j + 1) ⊓ int_102.Sub.exi_108 (integer_matrix_to_field (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.map_111 j).map (integer_matrix_to_field (weighted_atlas_transform.linear_form_mul_matrix (Q : A.Pol_101) (-s) j)) := by
  have hp := exists_common_exceptional_integer C hs hQ
  rw [integer_matrix_to_field_binary_monomial_row, map_linear_form_neg, weighted_atlas_transform.binary_monomial_bound_of_ne_zero hp.1, ← C.E.pullback_degree_filtration_eq (criterion_neg_pair C hp) j,
      int_102.Sub.map_inf_preimage_eq,
    inf_comm]

theorem binary_monomial_row_succ (C : A.FixedPairDecomposition k R H N z) {s : A.Pol_101} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    (C.E.map_111 (j + 1)).map (integer_matrix_to_field (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1))) =
      (projective_interpolant C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := exists_common_exceptional_integer C hs hQ
  have idx : C.E.exists_common_coordinate_indexing ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [weighted_atlas_transform.Data_1.exists_common_coordinate_indexing, valuation_bound_eq_mul, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [projective_interpolant, C.E.step_eq_map_binary_monomial hp, integer_matrix_to_field_binary_monomial_row]
  exact congrArg (fun e => (C.E.map_111 e).map (weighted_atlas_transform.binary_monomial_row ((s : A.F), (Q : A.F)) e)) idx.symm

private theorem sum_triangular_eq_weighted_sum_1 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem integral_test_step_identity (C : A.FixedPairDecomposition k R H N z) {p : A.F × A.F} (hp : C.E.uniform_polynomial_criterion p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (Fin_101.eta_100 (C.E.map_111 j) - j * Fin_101.eta_100
        ((C.E.exi_113 p).step ((k * R : ℕ) - (j : ℝ)))) =
      isi_100 (C.E.exi_113 p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.finite_fiber_of_ne_zero hp.1, C.E.fiber_value_eq_of_criterion hp, valuation_bound_eq_mul C]
  rw [(integral_filtration_double_weight C hp).norm_sq_eq_step_sum, A.paired_integrals_eq_diagonal, mul_one, Finset.sum_sub_distrib, sum_triangular_eq_weighted_sum_1,
      ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end pairing_ideal_condition

theorem ideal_arithmetic_criterion : pairing_ideal_condition := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := pairing_ideal_condition.exists_common_exceptional_integer C hs hQ
  ⟨pairing_ideal_condition.fin C hp, pairing_ideal_condition.integral_filtration_double_weight C hp, pairing_ideal_condition.mul_volume_ball_le_lintegral_of_circle_average C hp,
    fun j => ⟨pairing_ideal_condition.inf_binary_row_kernel C hs hQ j, pairing_ideal_condition.binary_monomial_row_succ C hs hQ j⟩, pairing_ideal_condition.integral_test_step_identity C hp⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open Polynomial Matrix

namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

open Ari_102.weighted_atlas_transform

private theorem symmetric_power_mul_linear_form {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R)
    (α β : R) (e : ℕ) :
    symmetric_power_matrix g (e + 1) * linear_form_mul_matrix α β e =
      linear_form_mul_matrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symmetric_power_matrix g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) =
      C α * matrix_row_polynomial g 0 + C β * matrix_row_polynomial g 1 := by
    simp only [matrix_row_polynomial, map_add, map_mul]
    ring
  ext i j
  have hc : (rectangular_polynomial_matrix (C α * matrix_row_polynomial g 0 + C β * matrix_row_polynomial g 1) e (e + 1) * symmetric_power_matrix g e) i j =
      (rectangular_polynomial_matrix (C α * matrix_row_polynomial g 0 + C β * matrix_row_polynomial g 1) e (e + 1) *ᵥ
        PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients e (matrix_row_polynomial g 0 ^ (j : ℕ) * matrix_row_polynomial g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [affine_matrix_eq_coeff_matrix (α * g 0 0 + β * g 1 0), hl, hc,
    PolynomialMatrices_1.dimension_mul_polynomial _ (PolynomialMatrices_1.row_polynomial_product_degree_lt g j), linear_form_matrix_entry]
  simp only [symmetric_power_matrix, PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients, Fin.val_succ, Fin.val_castSucc, h₁, h₂,
      ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem arithmetic_ideal_condition_holds_1 : coprime_linear_form_matrix_transform := by
  intro R _ s Q h_le_313
  obtain ⟨u, v, huv⟩ := h_le_313
  refine ⟨fun e => symmetric_power_matrix !![v, s; -u, Q] e, fun e => symmetric_power_matrix !![Q, -s; u, v] e, fun e =>
      ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← symmetric_power_matrix_mul, hg, symmetric_power_matrix_one]
  · rw [binary_monomial_row_mul_symmetric_power]
    simp
  · rw [symmetric_power_mul_linear_form]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 MetricCone w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace sharp_pairing_number_field_ideal_condition

theorem masked_coefficient_bot (A : MaskedCoefficientBounds) (q : Nat.Primes) (n : A.X q) : A.B.local_subspace_mass q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [PrimeLocalModels.local_subspace_mass, A.B.pointwise_eq, (A.exi_101 q).local_image_bot, Closed_1.measure_bot_eq_zero n.pt.2]

theorem top_coeff_eq_zero_of_density_eq_zero (A : MaskedCoefficientBounds) (q : Nat.Primes) {n : A.X q} (hn : (A.exi_101 q).compact_chart_density_gluing n = 0) :
    A.B.local_subspace_mass q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed_1.measure_pow_eq_card_mul (ι := Unit) n.pt.2
  rw [Closed_1.pow_unit_1] at top
  rw [PrimeLocalModels.local_subspace_mass, A.B.pointwise_eq, (A.exi_101 q).image_top_eq_power, top]
  exact mul_eq_zero_of_right _ hn

theorem masked_weight_bot (A : MaskedCoefficientBounds) (q : Nat.Primes) (n : A.X q) :
    masked_submodule_weight A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [masked_submodule_weight, masked_coefficient_bot A q n, mul_zero, add_zero]
  exact A.degree_bound_of_coordinates_mem

theorem masked_weight_top_of_density_zero (A : MaskedCoefficientBounds) (q : Nat.Primes) {n : A.X q} (hn : (A.exi_101 q).compact_chart_density_gluing n = 0) :
    masked_submodule_weight A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [masked_submodule_weight, top_coeff_eq_zero_of_density_eq_zero A q hn, mul_zero, add_zero]
  exact A.degree_top_1

theorem local_weight_eq_neg_integral (A : MaskedCoefficientBounds) (q : Nat.Primes) {n : A.X q} {y : A.M.F}
    (hn : (A.exi_101 q).compact_chart_density_gluing n = 0)
    (hy : A.type_a_weight_parity_condition y) : A.prime_local_weight_1 q n y = -∫ a, masked_submodule_weight A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.local_subspace_mass q (y.step a) n :=
    (Mri_100.integrable_comp_step_1 hy.1 (fun S => A.B.local_subspace_mass q S n) (masked_coefficient_bot A q n)
        (top_coeff_eq_zero_of_density_eq_zero A q hn)).const_mul _
  have h_loc_18740 : (A.exi_101 q).b y n = ∫ a, A.B.local_subspace_mass q (y.step a) n := by
    simp only [(A.exi_101 q).coefficient_eq_step_integral y hy.1 n hn, PrimeLocalModels.local_subspace_mass, A.B.pointwise_eq]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.integrable_step_of_parity hy
  simp only [MaskedCoefficientBounds.prime_local_weight_1, MaskedCoefficientBounds.D, masked_submodule_weight, h_loc_18740]
  rw [integral_add hd hb, integral_const_mul]
  simp only [MaskedCoefficientBounds.finrank_adjoin_le_card_of_galois_labels]
  ring

theorem sum_integer_interval_eq_range (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]

end sharp_pairing_number_field_ideal_condition

open sharp_pairing_number_field_ideal_condition in
theorem number_field_ideal_condition_holds_3 : sharp_pairing_number_field_ideal_condition := by
  intro A q n y R hn hy hR
  rw [local_weight_eq_neg_integral A q hn hy,
    hR.integral_step_eq_sum_1 (masked_submodule_weight A q n) (masked_weight_bot A q n) (masked_weight_top_of_density_zero A q hn),
    sum_integer_interval_eq_range R fun a => masked_submodule_weight A q n (y.step a)]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
