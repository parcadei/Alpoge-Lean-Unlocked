module

public import P.DisjointAverageNormDistBounds_M85473
public import P.ExtendedAuxiliaryPolynomialBounds_M14356
public import P.EvaluationConditionSmul_M42866
public import P.LeSqrtMulRpowOfSqLe_M22799
public import P.PowerSeriesParameterComparison_M94472
public import P.TwiceInvPowSuccLe_M17759
public import P.ExistsIterateCloseToConstant_M99065
public import P.DifferentProjectionEqZero_M20456
public import P.ResidueErrorProjectionEq_M58109
public import P.ConePairingEq_M89077
public import P.ResidueAlgebraMapMul_M37888
public import P.ResidueDistanceBilinearForm_M36043
public import P.GaloisFieldMeasureCondition_M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArithmeticMeasure_10.cast_scale_eq_beta_mul (E : BlowupSequenceOpenCover L) : (E.A : ℝ) = E.g.β * E.Z := by
  unfold BlowupSequenceOpenCover.A
  exact Real.coe_toNNReal _ (mul_nonneg E.g.beta_condition.le (le_trans (by norm_num) E.number_field_measure_eq))

theorem ArithmeticMeasure_10.valuation_derivation_change_le (E : BlowupSequenceOpenCover L) (k : ℕ) :
    (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.beta_condition
  have he : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos h_diff k)
  set sum_imaginary_smul_eq : ℝ := E.Z⁻¹ with hzi
  have h_loc_4238 : 0 < sum_imaginary_smul_eq := inv_pos.mpr h_diff
  have h_le_4090 : sum_imaginary_smul_eq ≤ 1 / 100 := by
    rw [hzi]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have h_loc_19466 : E.Z * sum_imaginary_smul_eq = 1 := mul_inv_cancel₀ h_diff.ne'
  have hw : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * sum_imaginary_smul_eq * sum_imaginary_smul_eq := by
    rw [hzi, pow_add, mul_inv, pow_two, mul_inv]; ring
  rw [ArithmeticMeasure_10.cast_scale_eq_beta_mul, hw]
  have eval2_smul_of_is_homogeneous : sum_imaginary_smul_eq + 2 * (sum_imaginary_smul_eq * sum_imaginary_smul_eq) ≤ 1 := by nlinarith
  have hbe : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  have h1 : E.g.β * E.Z * ((E.Z ^ k)⁻¹ * sum_imaginary_smul_eq * sum_imaginary_smul_eq) = E.g.β * (E.Z ^ k)⁻¹ * sum_imaginary_smul_eq := by
    linear_combination (E.g.β * (E.Z ^ k)⁻¹ * sum_imaginary_smul_eq) * h_loc_19466
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left eval2_smul_of_is_homogeneous hbe]

theorem ArithmeticMeasure_10.bilinear_variation_estimate {K : Type} [Field K] {N : Fin_101.{0} K} {ξ α k ζ : N.F} {t : ℝ≥0} (ht : 1 ≤ t)
    {e R : ℝ} (he : 0 ≤ e) (hR : 0 ≤ R) (hd : dist ξ α ≤ isi_100 k) (hk : isi_100 k ^ 2 - e ≤ matrix_family_bilinear_form ξ k)
    (hα : matrix_family_bilinear_form α (ζ ⊞₂ t • k) ≤ (1 + t) * e + R * e) :
    matrix_family_bilinear_form ξ ζ ≤ matrix_family_bilinear_form k ζ + isi_100 ζ ^ 2 / (2 * t) + 2 * t * ((2 + R) * e) := by
  have exc_101 : (0 : ℝ≥0) < t := lt_of_lt_of_le one_pos ht
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine ExtendedRiemannHypothesis_1.EquivariantResidueModel.cone_pairing_eq exc_101 hd ?_ ?_
  · nlinarith [mul_nonneg hR he]
  · have h := mul_nonneg (sub_nonneg.2 mem_base_of_mem_dvr_localizations) (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + R) he)
    nlinarith

theorem ArithmeticMeasure_10.error_sum_le_eight_div {D W : ℝ} (hD : 1 ≤ D) (hW : 1 ≤ W) :
    (D ^ 3 * W ^ 2)⁻¹ + D ^ 2 / (2 * (D ^ 2 * W)) + 2 * (D ^ 2 * W) * ((2 + D) * (D ^ 3 * W ^ 2)⁻¹) ≤
      8 * W⁻¹ := by
  have hD0 : 0 < D := by linarith
  have h_ne_zero_699 : 0 < W := by linarith
  have matrix_geometry_eq : (1 : ℝ) ≤ D ^ 3 := one_le_pow₀ hD
  have h1 : (D ^ 3 * W ^ 2)⁻¹ ≤ W⁻¹ := by
    apply inv_anti₀ h_ne_zero_699
    nlinarith
  have h2 : D ^ 2 / (2 * (D ^ 2 * W)) = W⁻¹ / 2 := by
    field_simp
  have h3 : 2 * (D ^ 2 * W) * ((2 + D) * (D ^ 3 * W ^ 2)⁻¹) = (4 / D + 2) * W⁻¹ := by
    field_simp
    ring
  have h4 : 4 / D ≤ 4 := div_le_self (by norm_num) hD
  have h_integrable_60 : 0 ≤ W⁻¹ := by positivity
  rw [h2, h3]
  nlinarith

theorem ArithmeticMeasure_10.linear_independent_powers_of_le_minpoly_degree {Z : ℝ} (int_109 : 100 ≤ Z) (N k : ℕ) :
    Z ^ (2 * N + k + 6) = (Z ^ N) ^ 2 * Z ^ (k + 6) ∧ Z ^ (3 * N + 2 * k + 12) = (Z ^ N) ^ 3 * (Z ^ (k + 6)) ^ 2 ∧
      8 * (Z ^ (k + 6))⁻¹ ≤ (Z ^ (k + 2))⁻¹ ∧ Z * (Z ^ (k + 6))⁻¹ ≤ (Z ^ (k + 2))⁻¹ := by
  have h_diff : 0 < Z := by linarith
  have hW : Z ^ (k + 6) = Z ^ (k + 2) * Z ^ 4 := by rw [← pow_add]
  have hP : 0 < Z ^ (k + 2) := pow_pos h_diff _
  have h_loc_478 : 8 ≤ Z ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) int_109 4]
  have h_le_4002 : Z ≤ Z ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) int_109 3]
  refine ⟨by rw [← pow_mul, ← pow_add]; congr 1; ring, by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring, ?_, ?_⟩
  · have hi : 0 < (Z ^ (k + 2))⁻¹ := inv_pos.mpr hP
    have h_loc_9582 : 8 * (Z ^ 4)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h_loc_478
    rw [hW, mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left h_loc_9582 hi.le]
  · have hi : 0 < (Z ^ (k + 2))⁻¹ := inv_pos.mpr hP
    have h4 : Z * (Z ^ 4)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h_le_4002
    rw [hW, mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left h4 hi.le]

set_option maxHeartbeats 800000 in
theorem frame_coordinate_error (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, (E.A : ℝ) * F.measure_scale_1 - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (F.arithmetic_analytic_parametrization_base_change j) (F.exp_ad_of_small_fixed_vector j) - E.S.b F.FilteredCoefficientConditions (F.exp_ad_of_small_fixed_vector j) := by
  intro κ k
  obtain ⟨κ', cN, h_arg_700⟩ := ArithmeticMeasure_10.distinguished_height_bounds (L := L) κ
  obtain ⟨h_arg_13084, h_loc_13343⟩ := exists_auxiliary_polynomial_with_height_bound (L := L) κ
  obtain ⟨h_arg_13343, h_loc_15795⟩ := integral_base_change_identity (L := L)
  obtain ⟨h_arg_14459, h_loc_9256⟩ := exists_uniform_differential_point_bound_1 (L := L)
  obtain ⟨coordinate_field_const, hP⟩ := ArithmeticMeasure_10.filtered_matrix_lower_bound hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_arg_2815, h_loc_24806⟩ := weight_sequence_dist_bound hH (2 * (κ' + κ + 1) + k + 6) (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_arg_10705, h_mem_2304⟩ := matrix_error_le_square_add_inv hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_arg_8212, hSt⟩ := power_series_parameter_comparison hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_loc_11205, hU⟩ := residue_error_triangle_bound (L := L) (κ + 1) (k + 2)
  refine ⟨cN + h_arg_13084 + h_arg_13343 + h_arg_14459 + coordinate_field_const + h_arg_2815 + h_arg_10705 + h_arg_8212 + h_loc_11205, fun E hE F hM j => ?_⟩
  have h_loc_852 : ∀ c', c' ≤ cN + h_arg_13084 + h_arg_13343 + h_arg_14459 + coordinate_field_const + h_arg_2815 + h_arg_10705 + h_arg_8212 + h_loc_11205 → E.AffineRelationSystem c' := fun _ h => hE.mono h
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have h_diff : (0 : ℝ) < E.Z := by linarith
  set N := κ' + κ + 1 with hN
  obtain ⟨h_loc_4964, hpow2, h_le_3724, matrix_field_condition⟩ := ArithmeticMeasure_10.linear_independent_powers_of_le_minpoly_degree int_109 N k
  set a := 2 * N + k + 6 with ha
  obtain ⟨hp0, -, hnp, -⟩ := h_arg_700 E (h_loc_852 cN (by omega)) F hM
  obtain ⟨h_loc_8809, -, -, -⟩ := h_loc_9256 E (h_loc_852 h_arg_14459 (by omega)) F
  have h_loc_4669 : E.EncodingSizeBounds F.m F.exists_rational_intertwiner_of_weight_vanishing F.q := h_loc_8809 F.exists_rational_intertwiner_of_weight_vanishing (by simp) F.q (by simp)
  have bracket_cartan_lowering : E.EncodingSizeBounds F.m F.s F.q := h_loc_8809 F.s (by simp) F.q (by simp)
  obtain ⟨-, -, -, h_arg_8923, -⟩ := h_loc_4669
  obtain ⟨-, -, -, h_arg_10325, -⟩ := bracket_cartan_lowering
  have hC := h_loc_13343 E (h_loc_852 h_arg_13084 (by omega)) F hM 1 le_rfl
  rw [F.auxiliary_bound_one] at hC
  obtain ⟨-, analytic_geometry, twice_const_le⟩ := hC
  have hs1 : (Pi.single j (1 : ℝ≥0) : Fin F.M → ℝ≥0) ≤ 1 := by
    intro i; simp only [Pi.one_apply, Pi.single_apply]; split_ifs <;> simp
  have h_loc_24255 := h_loc_13343 E (h_loc_852 h_arg_13084 (by omega)) F hM (Pi.single j 1) hs1
  rw [F.auxiliary_bounds_single j] at h_loc_24255
  obtain ⟨-, h_loc_1789, -⟩ := h_loc_24255
  have h_loc_1172 : isi_100 (F.arithmetic_analytic_parametrization_base_change j) = F.common_zero_iff_of_span_eq := h_loc_15795 E (h_loc_852 h_arg_13343 (by omega)) F j
  obtain ⟨h_arg_4152, -⟩ := hP E (h_loc_852 coordinate_field_const (by omega)) F hM
  have h_loc_20670 := h_arg_4152 j
  have hu0 : (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, hp0, h_loc_1789, add_zero]
  have hpi := h_mem_2304 E (h_loc_852 h_arg_10705 (by omega)) F hM j
  obtain ⟨tt, h_loc_16547⟩ : ∃ tt : ℝ≥0, (tt : ℝ) = E.Z ^ a := ⟨⟨E.Z ^ a, by positivity⟩, rfl⟩
  have h_le_7689 : 1 ≤ tt := by rw [← NNReal.coe_le_coe, NNReal.coe_one, h_loc_16547]; exact one_le_pow₀ map_zeta_ratio
  have h_lt_686 : (F.M : ℝ) ≤ E.Z ^ a := hM.trans (pow_le_pow_right₀ map_zeta_ratio (by omega))
  have hpb := h_loc_24806 E (h_loc_852 h_arg_2815 (by omega)) F h_lt_686 j tt h_le_7689 h_loc_16547.le
  have hwt : (fun i : Fin F.M => if i = j then (1 : ℝ≥0) else (1 + tt)⁻¹) ≤ 1 := by
    intro i
    simp only [Pi.one_apply]
    split_ifs
    · exact le_rfl
    · exact inv_le_one_of_one_le₀ le_self_add
  have hst := hSt E (h_loc_852 h_arg_8212 (by omega)) F hM F.exists_rational_intertwiner_of_weight_vanishing F.s _ h_arg_8923 h_arg_10325 (residue_factorization_eq_sum F).2.1 (fun _ _ _ => le_rfl) hwt
  have hst' : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error F.p) (E.S.dist_le_of_rare_residue_error (F.ExtendedAuxiliaryPolynomialBounds fun i => if i = j then 1 else (1 + tt)⁻¹)) ≤
      (E.Z ^ (3 * N + 2 * k + 12))⁻¹ := hst
  have hx : F.exp_ad_of_small_fixed_vector j = E.S.exists_fixed_tripotent_of_idempotent (E.A • (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j)) := rfl
  have h2 := hU E (h_loc_852 h_loc_11205 (by omega)) F.C (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j) analytic_geometry hu0 twice_const_le
  rw [← hx] at h2
  have hb : matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change j).exists_maximal_ideal_of_valuation (E.A • (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j)).exists_maximal_ideal_of_valuation ≤ E.S.b (F.arithmetic_analytic_parametrization_base_change j) (F.exp_ad_of_small_fixed_vector j) :=
    (E.S.exists_alg_closed_valuation_extension.pairing_le_and_dist_sq_le _ _).1
  rw [com_125.normalize_eq_self_of_zero h_loc_1789, Mri_100.filtration_value_smul, com_125.normalize_eq_self_of_zero hu0, matrix_family_bilinear_form_smul_right] at hb
  have height_bound_scaled_monomial := pairing_box_add_of_opposite (F.arithmetic_analytic_parametrization_base_change j) F.p (F.arithmetic_analytic_parametrization_base_change j)
  rw [pairing_self_eq_norm_sq, h_loc_1172] at height_bound_scaled_monomial
  have h_loc_18677 : E.S.b F.FilteredCoefficientConditions (F.exp_ad_of_small_fixed_vector j) = (F.M : ℝ)⁻¹ * E.S.b F.C (F.exp_ad_of_small_fixed_vector j) := by
    have h := E.S.exists_alg_closed_valuation_extension.bound_smul ((F.M : ℝ≥0)⁻¹) 0 F.C (F.exp_ad_of_small_fixed_vector j)
    rw [Mri_100.scalar_action_zero] at h
    simpa [ArithmeticMeasureIndices.FilteredCoefficientConditions] using h
  have hd : dist (E.S.dist_le_of_rare_residue_error (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j)) (E.S.dist_le_of_rare_residue_error F.p) ≤ isi_100 (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) := by
    calc _ ≤ dist (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j) F.p := ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.residue_distance_le E.S _ _
      _ = isi_100 (F.arithmetic_analytic_parametrization_base_change j) := by rw [dist_comm, dist_add_right_1]
      _ = _ := (ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S _).symm
  have h_le_515 := ArithmeticOrbit.residue_error_pairing_add E.S (F.arithmetic_analytic_parametrization_base_change j) F.p
  rw [binary_sum_comm (F.arithmetic_analytic_parametrization_base_change j) F.p] at h_le_515
  have h_le_6025 : isi_100 F.C ≤ E.Z ^ N := twice_const_le.trans (pow_le_pow_right₀ map_zeta_ratio (by omega))
  have h_le_7217 : isi_100 F.p ≤ E.Z ^ N := hnp.trans (pow_le_pow_right₀ map_zeta_ratio (by omega))
  set e := (E.Z ^ (3 * N + 2 * k + 12))⁻¹ with he
  set D := E.Z ^ N with hD
  set W := E.Z ^ (k + 6) with hW
  have he0 : 0 ≤ e := by positivity
  have hD1 : (1 : ℝ) ≤ D := one_le_pow₀ map_zeta_ratio
  have polynomial_condition_6 : (1 : ℝ) ≤ W := one_le_pow₀ map_zeta_ratio
  have matrix_geometry_eq : (1 : ℝ) ≤ D ^ 3 := one_le_pow₀ hD1
  have heq : e = (D ^ 3 * W ^ 2)⁻¹ := by rw [he, hpow2]
  have h_le_6316 : e ≤ W⁻¹ := by
    rw [heq]
    exact inv_anti₀ (by positivity)
      ((le_self_pow₀ polynomial_condition_6 (by norm_num : (2 : ℕ) ≠ 0)).trans (le_mul_of_one_le_left (by positivity) matrix_geometry_eq))
  have ha0 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have h_ne_zero_1056 : 0 ≤ E.g.β := E.g.beta_condition.le
  have hk : isi_100 (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) ^ 2 - e ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j)) (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) := by
    rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S]
    linarith
  have hα : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error F.p) (E.S.dist_le_of_rare_residue_error F.C ⊞₂ tt • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) ≤ (1 + tt) * e + D * e := by
    have h1 := Ari_102.MetricCone.pairing_sub_le_dist_mul_norm (E.S.dist_le_of_rare_residue_error F.p) (E.S.dist_le_of_rare_residue_error F.C ⊞₂ tt • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j))
      ((1 + tt) • E.S.dist_le_of_rare_residue_error (F.ExtendedAuxiliaryPolynomialBounds fun i => if i = j then 1 else (1 + tt)⁻¹))
    rw [matrix_family_bilinear_form_smul_right] at h1
    have h_le_4005 : isi_100 (E.S.dist_le_of_rare_residue_error F.p) ≤ D := by rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S]; exact h_le_7217
    have h3 := mul_le_mul h_le_4005 hpb dist_nonneg (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hst' (show (0 : ℝ) ≤ ((1 + tt : ℝ≥0) : ℝ) by positivity)
    push_cast at h1 h4 ⊢
    linarith
  have hcone := ArithmeticMeasure_10.bilinear_variation_estimate (ξ := E.S.dist_le_of_rare_residue_error (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j)) (α := E.S.dist_le_of_rare_residue_error F.p)
    (k := E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) (ζ := E.S.dist_le_of_rare_residue_error F.C) h_le_7689 he0 (by positivity : (0 : ℝ) ≤ D) hd hk hα
  rw [h_loc_16547, h_loc_4964] at hcone
  have h_le_6058 : isi_100 (E.S.dist_le_of_rare_residue_error F.C) ^ 2 ≤ D ^ 2 := by
    rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S]
    exact pow_le_pow_left₀ (matrix_norm_nonneg _) h_le_6025 2
  have hq : isi_100 (E.S.dist_le_of_rare_residue_error F.C) ^ 2 / (2 * (D ^ 2 * W)) ≤ D ^ 2 / (2 * (D ^ 2 * W)) :=
    div_le_div_of_nonneg_right h_le_6058 (by positivity)
  have h_loc_2604 := ArithmeticMeasure_10.error_sum_le_eight_div hD1 polynomial_condition_6
  rw [← heq] at h_loc_2604
  have h_loc_19862 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) (E.S.dist_le_of_rare_residue_error F.C) ≤ F.common_zero_iff_of_span_eq ^ 2 + e := by rw [matrix_family_pairing_comm]; exact hpi
  have hI : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error F.C) (E.S.dist_le_of_rare_residue_error (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j)) ≤ F.common_zero_iff_of_span_eq ^ 2 + (E.Z ^ (k + 2))⁻¹ := by
    rw [matrix_family_pairing_comm]
    linarith
  have h_loc_4851 : (E.A : ℝ) * e ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    rw [ArithmeticMeasure_10.cast_scale_eq_beta_mul]
    have h1 : E.Z * e ≤ E.Z * W⁻¹ := mul_le_mul_of_nonneg_left h_le_6316 h_diff.le
    have := mul_le_mul_of_nonneg_left (h1.trans matrix_field_condition) h_ne_zero_1056
    linarith
  have hei_109 : (E.A : ℝ) * F.common_zero_iff_of_span_eq ^ 2 - E.g.β * (E.Z ^ (k + 2))⁻¹ ≤ E.S.b (F.arithmetic_analytic_parametrization_base_change j) (F.exp_ad_of_small_fixed_vector j) := by
    have := mul_le_mul_of_nonneg_left (show F.common_zero_iff_of_span_eq ^ 2 - e ≤ matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change j) (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j) by linarith) ha0
    linarith
  have hlo_101 := ArithmeticMeasure_10.valuation_derivation_change_le E k
  rw [h_loc_18677]
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.one_le_cast_add_one
  have h_lt_770 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
  have h_le_3925 : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hw0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have h_loc_9694 : E.S.b F.C (F.exp_ad_of_small_fixed_vector j) ≤ (E.A : ℝ) * F.common_zero_iff_of_span_eq ^ 2 + ((E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + E.g.β * (E.Z ^ (k + 2))⁻¹) := by
    have := mul_le_mul_of_nonneg_left hI ha0
    linarith
  have hMb := mul_le_mul_of_nonneg_left h_loc_9694 h_lt_770
  have hM2 := mul_le_mul_of_nonneg_right h_le_3925
    (show 0 ≤ (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + E.g.β * (E.Z ^ (k + 2))⁻¹ by positivity)
  have hρ : (E.A : ℝ) * F.measure_scale_1 = (E.A : ℝ) * F.common_zero_iff_of_span_eq ^ 2 - (F.M : ℝ)⁻¹ * ((E.A : ℝ) * F.common_zero_iff_of_span_eq ^ 2) := by
    simp only [ArithmeticMeasureIndices.measure_scale_1]; ring
  rw [hρ]
  linarith

set_option maxHeartbeats 800000 in
theorem filtration_pairing_error_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.distinguished_filtration F.x' ≤ (E.A : ℝ) * isi_100 F.distinguished_filtration ^ 2 + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨κ', cN, h_arg_700⟩ := ArithmeticMeasure_10.distinguished_height_bounds (L := L) κ
  obtain ⟨h_arg_13084, h_loc_13343⟩ := exists_auxiliary_polynomial_with_height_bound (L := L) κ
  obtain ⟨h_arg_14459, h_loc_9256⟩ := exists_uniform_differential_point_bound_1 (L := L)
  obtain ⟨coordinate_field_const, hP⟩ := ArithmeticMeasure_10.filtered_matrix_lower_bound hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_arg_11118, h_le_69⟩ := scaled_residue_distance hH (2 * (κ' + κ + 1) + k + 6) (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_arg_8212, hSt⟩ := power_series_parameter_comparison hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_arg_226, h_loc_19448⟩ := distinguished_square_approximation hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_loc_11205, hU⟩ := residue_error_triangle_bound (L := L) κ' (k + 2)
  refine ⟨cN + h_arg_13084 + h_arg_14459 + coordinate_field_const + h_arg_11118 + h_arg_8212 + h_arg_226 + h_loc_11205, fun E hE F hM => ?_⟩
  have h_loc_852 : ∀ c', c' ≤ cN + h_arg_13084 + h_arg_14459 + coordinate_field_const + h_arg_11118 + h_arg_8212 + h_arg_226 + h_loc_11205 → E.AffineRelationSystem c' := fun _ h => hE.mono h
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have h_diff : (0 : ℝ) < E.Z := by linarith
  set N := κ' + κ + 1 with hN
  obtain ⟨h_loc_4964, hpow2, h_le_3724, matrix_field_condition⟩ := ArithmeticMeasure_10.linear_independent_powers_of_le_minpoly_degree int_109 N k
  set a := 2 * N + k + 6 with ha
  obtain ⟨hp0, h_loc_7007, hnp, h_loc_20757⟩ := h_arg_700 E (h_loc_852 cN (by omega)) F hM
  obtain ⟨h_loc_8809, -, -, -⟩ := h_loc_9256 E (h_loc_852 h_arg_14459 (by omega)) F
  have h_loc_4669 : E.EncodingSizeBounds F.m F.exists_rational_intertwiner_of_weight_vanishing F.q := h_loc_8809 F.exists_rational_intertwiner_of_weight_vanishing (by simp) F.q (by simp)
  obtain ⟨-, -, -, h_arg_8923, -⟩ := h_loc_4669
  have h_lt_729 : (fun _ : Fin F.M => (F.M : ℝ≥0)⁻¹) ≤ 1 := fun _ =>
    inv_le_one_of_one_le₀ (by exact_mod_cast F.one_le_cast_add_one)
  have mem_of_coeff_mem := h_loc_13343 E (h_loc_852 h_arg_13084 (by omega)) F hM _ h_lt_729
  rw [F.auxiliary_bounds_const_inv] at mem_of_coeff_mem
  obtain ⟨-, h_loc_14170, h_arg_9905⟩ := mem_of_coeff_mem
  obtain ⟨-, h_arg_5084⟩ := hP E (h_loc_852 coordinate_field_const (by omega)) F hM
  have hu0 : (F.p ⊞₂ F.FilteredCoefficientConditions).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, hp0, h_loc_14170, add_zero]
  have hpy := (h_loc_19448 E (h_loc_852 h_arg_226 (by omega)) F hM).1
  obtain ⟨tt, h_loc_16547⟩ : ∃ tt : ℝ≥0, (tt : ℝ) = E.Z ^ a := ⟨⟨E.Z ^ a, by positivity⟩, rfl⟩
  have h_le_7689 : 1 ≤ tt := by rw [← NNReal.coe_le_coe, NNReal.coe_one, h_loc_16547]; exact one_le_pow₀ map_zeta_ratio
  have h_lt_686 : (F.M : ℝ) ≤ E.Z ^ a := hM.trans (pow_le_pow_right₀ map_zeta_ratio (by omega))
  obtain ⟨h_le_8669, h_arg_861, h_arg_7914⟩ := h_le_69 E (h_loc_852 h_arg_11118 (by omega)) F h_lt_686 tt h_le_7689 h_loc_16547.le
  have hu1 : tt / (1 + tt) ≤ 1 := by rw [div_le_one (by positivity)]; exact le_add_self
  have h_loc_17170 : galois_weight_type.power_series_evaluation_condition E.g F.m ((tt / (1 + tt)) • F.exists_rational_intertwiner_of_weight_vanishing) := evaluation_condition_smul h_arg_8923 hu1
  have hUS : ∀ τ j μ, ((tt / (1 + tt)) • F.exists_rational_intertwiner_of_weight_vanishing) τ j μ ≤ F.s τ j μ := by
    intro τ j μ
    have h1 := (residue_factorization_eq_sum F).2.1 τ j μ
    calc ((tt / (1 + tt)) • F.exists_rational_intertwiner_of_weight_vanishing) τ j μ = (tt / (1 + tt)) * F.exists_rational_intertwiner_of_weight_vanishing τ j μ := rfl
      _ ≤ 1 * F.exists_rational_intertwiner_of_weight_vanishing τ j μ := mul_le_mul_of_nonneg_right hu1 zero_le
      _ = F.exists_rational_intertwiner_of_weight_vanishing τ j μ := one_mul _
      _ ≤ F.s τ j μ := h1
  have hst := hSt E (h_loc_852 h_arg_8212 (by omega)) F hM _ _ _ h_loc_17170 h_arg_861 hUS h_arg_7914 h_lt_729
  rw [F.auxiliary_bounds_const_inv] at hst
  have hx : F.x' = E.S.exists_fixed_tripotent_of_idempotent (E.A • (F.p ⊞₂ F.FilteredCoefficientConditions)) := rfl
  have h2 := hU E (h_loc_852 h_loc_11205 (by omega)) F.distinguished_filtration (F.p ⊞₂ F.FilteredCoefficientConditions) h_loc_7007 hu0 h_loc_20757
  rw [← hx] at h2
  have hd : dist (E.S.dist_le_of_rare_residue_error (F.p ⊞₂ F.FilteredCoefficientConditions)) (E.S.dist_le_of_rare_residue_error F.FilteredCoefficientConditions) ≤ isi_100 (E.S.dist_le_of_rare_residue_error F.p) := by
    calc _ ≤ dist (F.p ⊞₂ F.FilteredCoefficientConditions) F.FilteredCoefficientConditions := ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.residue_distance_le E.S _ _
      _ = isi_100 F.p := by rw [binary_sum_comm, dist_comm, dist_add_right_1]
      _ = _ := (ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S _).symm
  have h_le_515 := ArithmeticOrbit.residue_error_pairing_add E.S F.p F.FilteredCoefficientConditions
  have h_le_5784 : isi_100 F.FilteredCoefficientConditions ≤ E.Z ^ N := h_arg_9905.trans (pow_le_pow_right₀ map_zeta_ratio (by omega))
  have h_le_6594 : isi_100 F.distinguished_filtration ≤ E.Z ^ N := h_loc_20757.trans (pow_le_pow_right₀ map_zeta_ratio (by omega))
  set MX := E.ℛ.pow_100 ((tt / (1 + tt)) • F.exists_rational_intertwiner_of_weight_vanishing) F.q F.X ⊞₂
    prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 (F.exists_iterate_close_to_constant (tt / (1 + tt))) F.q₁ (F.sequence_index_bound k) with analytic_differentiability_14
  set e := (E.Z ^ (3 * N + 2 * k + 12))⁻¹ with he
  set D := E.Z ^ N with hD
  set W := E.Z ^ (k + 6) with hW
  have he0 : 0 ≤ e := by positivity
  have hD1 : (1 : ℝ) ≤ D := one_le_pow₀ map_zeta_ratio
  have polynomial_condition_6 : (1 : ℝ) ≤ W := one_le_pow₀ map_zeta_ratio
  have heq : e = (D ^ 3 * W ^ 2)⁻¹ := by rw [he, hpow2]
  have ha0 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have h_ne_zero_1056 : 0 ≤ E.g.β := E.g.beta_condition.le
  have hk : isi_100 (E.S.dist_le_of_rare_residue_error F.p) ^ 2 - e ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (F.p ⊞₂ F.FilteredCoefficientConditions)) (E.S.dist_le_of_rare_residue_error F.p) := by
    rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S]
    linarith
  have hα : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error F.FilteredCoefficientConditions) (E.S.dist_le_of_rare_residue_error F.distinguished_filtration ⊞₂ tt • E.S.dist_le_of_rare_residue_error F.p) ≤ (1 + tt) * e + D * e := by
    have h1 := Ari_102.MetricCone.pairing_sub_le_dist_mul_norm (E.S.dist_le_of_rare_residue_error F.FilteredCoefficientConditions) (E.S.dist_le_of_rare_residue_error F.distinguished_filtration ⊞₂ tt • E.S.dist_le_of_rare_residue_error F.p) ((1 + tt) • E.S.dist_le_of_rare_residue_error MX)
    rw [matrix_family_bilinear_form_smul_right] at h1
    have h_loc_5992 : isi_100 (E.S.dist_le_of_rare_residue_error F.FilteredCoefficientConditions) ≤ D := by rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S]; exact h_le_5784
    have h3 := mul_le_mul h_loc_5992 h_le_8669 dist_nonneg (by positivity)
    have hst' : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error F.FilteredCoefficientConditions) (E.S.dist_le_of_rare_residue_error MX) ≤ e := by rw [matrix_family_pairing_comm]; exact hst
    have h4 := mul_le_mul_of_nonneg_left hst' (show (0 : ℝ) ≤ ((1 + tt : ℝ≥0) : ℝ) by positivity)
    push_cast at h1 h4 ⊢
    linarith
  have hcone := ArithmeticMeasure_10.bilinear_variation_estimate (ξ := E.S.dist_le_of_rare_residue_error (F.p ⊞₂ F.FilteredCoefficientConditions)) (α := E.S.dist_le_of_rare_residue_error F.FilteredCoefficientConditions)
    (k := E.S.dist_le_of_rare_residue_error F.p) (ζ := E.S.dist_le_of_rare_residue_error F.distinguished_filtration) h_le_7689 he0 (by positivity : (0 : ℝ) ≤ D) hd hk hα
  rw [h_loc_16547, h_loc_4964] at hcone
  have h_le_8775 : isi_100 (E.S.dist_le_of_rare_residue_error F.distinguished_filtration) ^ 2 ≤ D ^ 2 := by
    rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S]
    exact pow_le_pow_left₀ (matrix_norm_nonneg _) h_le_6594 2
  have hq : isi_100 (E.S.dist_le_of_rare_residue_error F.distinguished_filtration) ^ 2 / (2 * (D ^ 2 * W)) ≤ D ^ 2 / (2 * (D ^ 2 * W)) :=
    div_le_div_of_nonneg_right h_le_8775 (by positivity)
  have h_loc_2604 := ArithmeticMeasure_10.error_sum_le_eight_div hD1 polynomial_condition_6
  rw [← heq] at h_loc_2604
  have hI : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error F.distinguished_filtration) (E.S.dist_le_of_rare_residue_error (F.p ⊞₂ F.FilteredCoefficientConditions)) ≤ isi_100 F.distinguished_filtration ^ 2 + (E.Z ^ (k + 2))⁻¹ := by
    rw [matrix_family_pairing_comm]
    linarith
  have hlo_101 := ArithmeticMeasure_10.valuation_derivation_change_le E k
  have hw0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have hAI := mul_le_mul_of_nonneg_left hI ha0
  have h_loc_2200 : 0 ≤ (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ := by positivity
  have h_mem_1424 : 0 ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by positivity
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
