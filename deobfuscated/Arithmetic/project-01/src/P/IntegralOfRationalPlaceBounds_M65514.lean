import P.NumberFieldPrimeSplittingCondition_M98263
import P.ExistsCommonExceptionalInteger_M45260
import P.ExistsIterateStablePrimeSubset_M55892
import P.LocalizedIndicatorWeightSubEq_M07097
import P.DistNormalizeLeOfZero_M88122

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace NumberFieldLattice_2

theorem integral_of_rational_place_bounds (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {p : A.F × A.F} (hp : E.uniform_polynomial_criterion p) :
    isi_100 (E.exi_113 p).exists_maximal_ideal_of_valuation ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), Fin_101.eta_100 (E.map_111 (e + 1)) -
        (2 * E.arithmetic_compatibility_of_three_comparisons + 1) * ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average - E.arithmetic_compatibility_of_three_comparisons * (E.arithmetic_compatibility_of_three_comparisons + 1) * A.M.paired_integrals_eq_diagonal - (∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average) ^ 2 := by
  have a := weighted_atlas_transform.Data_1.sum_bound_of_nonzero_pair E.toData_1 hp.1
  have b := weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 E.toData_1 hp.1
  rw [weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E.toData_1 hp] at a b
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
  rw [Mri_100.centered_norm_sq hm, b]
  linarith

theorem integral_of_nonzero_pairs (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {p p' : A.F × A.F} (hp : E.uniform_polynomial_criterion p) (hp' : E.uniform_polynomial_criterion p') :
    isi_100 (E.exi_113 p).exists_maximal_ideal_of_valuation = isi_100 (E.exi_113 p').exists_maximal_ideal_of_valuation := by
  rw [← Real.sqrt_sq (matrix_norm_nonneg (E.exi_113 p).exists_maximal_ideal_of_valuation), ← Real.sqrt_sq (matrix_norm_nonneg (E.exi_113 p').exists_maximal_ideal_of_valuation),
    integral_of_rational_place_bounds A E hp, integral_of_rational_place_bounds A E hp']

end NumberFieldLattice_2

open NumberFieldLattice_2 in
theorem prime_distribution_of_log_bound (h_loc_2605 : PrimeDistributions.prime_log_weight_bound) (h_loc_10714 : PrimeDistributions.padic_tuple_weight_lower_bound) : prime_distribution_hypothesis_1 := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_loc_4634 : C.E.arithmetic_compatibility_of_three_comparisons = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, C.range]
  have hs0 : ∀ v, (0 : A.Pol_101) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_loc_8574 : C.E.uniform_polynomial_criterion (0, 1) := by simpa using NumberFieldPrimeMeasures.finite_arithmetic_condition.exists_common_exceptional_integer C hs0
  have exists_uniform_representation_parameters : A.type_a_weight_parity_condition (C.E.exi_113 (0, 1)) := by simpa [MaskedCoefficientBounds.FixedPairDecomposition.exi_113] using NumberFieldPrimeMeasures.finite_arithmetic_condition.fin C hs0
  have polynomial_ideal_complexity_bound : weighted_atlas_transform.is_bounded_integral_filtration (C.E.exi_113 (0, 1)) (k * R) := by simpa [MaskedCoefficientBounds.FixedPairDecomposition.exi_113] using NumberFieldPrimeMeasures.finite_arithmetic_condition.integral_filtration_double_weight C hs0
  refine ⟨PrimeDistributions.local_tuple_weight A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (h_loc_2605 A C.E h_loc_8574 s).trans ?_
    have hD := A.degree_nonneg_of_rank_zero exists_uniform_representation_parameters
    have exh_100 : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [prime_counting_scale, C.scaled_pair_sum, h_loc_4634, C.bounded_weight_decomposition]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) exh_100]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have mem_sup_of_positive_height : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have finite_family_of_valuation_bound : ∀ v, (((q : ℕ) ^ m : ℕ) : A.Pol_101) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_loc_4530 : C.E.uniform_polynomial_criterion ((u : A.F), 1) := by simpa [hu] using NumberFieldPrimeMeasures.finite_arithmetic_condition.exists_common_exceptional_integer C finite_family_of_valuation_bound
  have e0 : C.exi_113 0 = C.E.exi_113 (0, 1) := by simp [MaskedCoefficientBounds.FixedPairDecomposition.exi_113]
  have e1 : C.exi_113 ((q : ℕ) ^ m) = C.E.exi_113 ((u : A.F), 1) := by simp [MaskedCoefficientBounds.FixedPairDecomposition.exi_113, hu]
  obtain ⟨z', finite_of_separating_valuations, polynomial_index_of_pair, -, derivation_eq_on_transcendence_basis⟩ := A.exists_scaled_filtration_approximation_1 exists_uniform_representation_parameters (weighted_atlas_transform.is_bounded_integral_filtration.exists_computable_growth_exponent polynomial_ideal_complexity_bound) ((k : ℝ≥0)⁻¹)
  have h_loc_15687 : weighted_atlas_transform.is_bounded_integral_filtration z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at polynomial_index_of_pair
  have G := h_loc_10714 A C.E q h_loc_8574 mem_sup_of_positive_height.ne' h_loc_4530 finite_of_separating_valuations h_loc_15687
  rw [hvu] at G
  push_cast at G
  have matrix_reduction_of_auxiliary_bounds := weighted_atlas_transform.matrix_reduction_of_auxiliary_bounds A.paired_integrals_eq_diagonal C.E.toData_1 hk 1 (by simp) (by simpa using h_loc_8574) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) h_loc_15687
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at matrix_reduction_of_auxiliary_bounds
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
  have short := Mri_100.dist_normalize_le_of_zero hm z' ((k : ℝ≥0)⁻¹ • C.E.exi_113 (0, 1))
  rw [Mri_100.filtration_value_smul] at short
  have pol_105 : 0 ≤ isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation := matrix_norm_nonneg _
  have hQ : isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation ^ 2 / k - 2 * isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation ≤
      (C.E.h A.paired_integrals_eq_diagonal).matrix_action_weight 1 z' (R + 1) - z'.mul_volume_ball_le_lintegral_of_circle_average * ∑ v, (C.E.z v).mul_volume_ball_le_lintegral_of_circle_average := by
    nlinarith [matrix_reduction_of_auxiliary_bounds, mul_le_mul_of_nonneg_right (short.trans derivation_eq_on_transcendence_basis) pol_105]
  have hb : ((m : ℝ≥0) : ℝ) * ((isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k) ^ 2 - 2 * (isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k)) -
      2 * ((R : ℝ) + 1) * PrimeDistributions.local_tuple_weight A C.E q / k ≤
      (A.exi_101 q).b ((k : ℝ≥0)⁻¹ • C.E.exi_113 ((u : A.F), 1)) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • z')) := by
    have h := (A.exi_101 q).bound_smul (k : ℝ≥0)⁻¹ 0 (C.E.exi_113 ((u : A.F), 1)) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • z'))
    rw [Mri_100.scalar_action_zero, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * PrimeDistributions.local_tuple_weight A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h_loc_24386 : isi_100 ((k : ℝ≥0)⁻¹ • C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation = isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k := by
    rw [Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : isi_100 ((k : ℝ≥0)⁻¹ • C.E.exi_113 ((u : A.F), 1)).exists_maximal_ideal_of_valuation = isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k := by
    rw [Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul, integral_of_nonzero_pairs A C.E h_loc_4530 h_loc_8574, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := coprime_power_twist_height_bound.norm_le_of_filtration hm (Nat.cast_nonneg _) (scale_radius_one_iff.2 polynomial_ideal_complexity_bound)
    push_cast at h
    linarith
  have step := w_arith.E.ResidueIndices.InseparableResidueComparison.prime_weighted_distance_estimate.exists_iterate_stable_prime_subset (A.exi_101 q) _ _ z' (m : ℝ≥0) _ _ h_loc_24386 hX1 derivation_eq_on_transcendence_basis hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have combine_arithmetic_bounds : (m : ℝ) ^ 2 * (8 * (isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * PrimeDistributions.local_tuple_weight A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * PrimeDistributions.local_tuple_weight A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k) + 4) ≤ (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * PrimeDistributions.local_tuple_weight A C.E q / k) =
        4 * m * (R + 1) * PrimeDistributions.local_tuple_weight A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt combine_arithmetic_bounds]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
