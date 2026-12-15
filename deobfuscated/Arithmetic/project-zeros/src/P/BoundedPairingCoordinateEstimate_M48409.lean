module

public import P.ExistsResidueSpecialization_M80458
public import P.ConePairingEq_M89077
public import P.NormalizeEqSelfOfZero_M27767
public import P.MapToResidueFieldSmul_M56492

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_8
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bounded_pairing_coordinate_estimate (E : BlowupSequenceOpenCover L) (k : ℕ) {w u v u' : E.w.W.M.F} (hw : w.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu : u.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (wed_100 : v.mul_volume_ball_le_lintegral_of_circle_average = 0) (hu' : u'.mul_volume_ball_le_lintegral_of_circle_average = 0) {ε : ℝ} (hwn : isi_100 w ≤ E.Z) (h_loc_21870 : isi_100 v ≤ E.Z)
    (h_loc_10644 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error u) (E.S.dist_le_of_rare_residue_error v) ≤ (E.Z ^ (2 * k + 6))⁻¹) (huv : -ε ≤ matrix_family_bilinear_form u v) (hwv : -ε ≤ matrix_family_bilinear_form w v)
    (hdist : dist (u ⊞₂ v) u' ≤ ε) (hε : ε ≤ (E.Z ^ (2 * k + 6))⁻¹) (hβ : E.Z ^ (2 * k + 6) ≤ E.g.β) :
    E.S.b w (E.S.exists_fixed_tripotent_of_idempotent (E.A • u)) ≤ E.S.b w (E.S.exists_fixed_tripotent_of_idempotent (E.A • u')) + E.g.β * (E.Z ^ k)⁻¹ := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := by
    unfold BlowupSequenceOpenCover.A
    rw [Real.coe_toNNReal _ (by positivity)]
  have h_loc_12911 : (E.A • u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hu, mul_zero]
  have h_le_8158 : (E.A • v).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, wed_100, mul_zero]
  have h_loc_11663 : (E.A • u').mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hu', mul_zero]
  have h_loc_1662 : (E.A • u ⊞₂ E.A • v).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, h_loc_12911, h_le_8158, add_zero]
  have h1 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.residue_pairing_formula E.S.res hw h_loc_12911 h_le_8158
  have h2 := com_125.abs_pairing_sub_le E.S.exists_alg_closed_valuation_extension hw hw h_loc_1662 h_loc_11663
  rw [dist_self, zero_mul, add_zero, ← MetricCone.smul_metric_cone_box, MetricCone.dist_smul_smul] at h2
  have h_loc_16199 : (E.S.res.map_105 (E.A • u)).exists_maximal_ideal_of_valuation = E.A • E.S.dist_le_of_rare_residue_error u := by
    rw [com_125.Field.GradedCoefficientSystem.map_to_residue_field_smul_2, com_125.normalize_eq_self_of_zero]
    rw [Mri_100.residue_weight_eq_succ, (com_125.Field.GradedCoefficientSystem.residue_map_preserves_invariants _ u).1, hu, mul_zero]
  have hrv : (E.S.res.map_105 (E.A • v)).exists_maximal_ideal_of_valuation = E.A • E.S.dist_le_of_rare_residue_error v := by
    rw [com_125.Field.GradedCoefficientSystem.map_to_residue_field_smul_2, com_125.normalize_eq_self_of_zero]
    rw [Mri_100.residue_weight_eq_succ, (com_125.Field.GradedCoefficientSystem.residue_map_preserves_invariants _ v).1, wed_100, mul_zero]
  rw [h_loc_16199, hrv, MetricCone.bilinear_form_smul_invariant, MetricCone.bilinear_form_smul_invariant, MetricCone.matrix_family_bilinear_form_smul_right, MetricCone.gauss_valuation_smul, hA] at h1
  rw [hA] at h2
  set a : ℝ := E.g.β * E.Z with ha
  set rational_box_approximation_of_definable_1 : ℝ := E.Z ^ k with h_arg_4239
  set zp : ℝ := E.Z ^ (2 * k + 6) with h_arg_1159
  have h_le_6810 : 1 ≤ rational_box_approximation_of_definable_1 := one_le_pow₀ (by linarith)
  have h_lt_49 : zp = rational_box_approximation_of_definable_1 ^ 2 * E.Z ^ 6 := by
    rw [h_arg_1159, h_arg_4239, ← pow_mul, ← pow_add]; ring_nf
  have hZ2 : (32 : ℝ) ≤ E.Z ^ 2 := by
    calc (32 : ℝ) ≤ 100 ^ 2 := by norm_num
      _ ≤ E.Z ^ 2 := pow_le_pow_left₀ (by norm_num) int_109 2
  have h_le_4002 : (4 : ℝ) ≤ E.Z ^ 4 := by
    calc (4 : ℝ) ≤ 100 ^ 4 := by norm_num
      _ ≤ E.Z ^ 4 := pow_le_pow_left₀ (by norm_num) int_109 4
  have h_loc_3415 : (4 : ℝ) ≤ E.Z ^ 5 := by
    calc (4 : ℝ) ≤ 100 ^ 5 := by norm_num
      _ ≤ E.Z ^ 5 := pow_le_pow_left₀ (by norm_num) int_109 5
  have h_lt_1105 : 32 * E.Z ^ 4 ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left hZ2 (pow_pos h_diff 4).le
    calc 32 * E.Z ^ 4 = E.Z ^ 4 * 32 := by ring
      _ ≤ E.Z ^ 4 * E.Z ^ 2 := this
      _ = E.Z ^ 6 := by ring
  have h_loc_478 : 4 * E.Z ^ 2 ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left h_le_4002 (pow_pos h_diff 2).le
    calc 4 * E.Z ^ 2 = E.Z ^ 2 * 4 := by ring
      _ ≤ E.Z ^ 2 * E.Z ^ 4 := this
      _ = E.Z ^ 6 := by ring
  have map_zeta_ratio : 4 * E.Z ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left h_loc_3415 h_diff.le
    calc 4 * E.Z = E.Z * 4 := by ring
      _ ≤ E.Z * E.Z ^ 5 := this
      _ = E.Z ^ 6 := by ring
  have h_loc_2281 := mul_le_mul_of_nonneg_right h_le_6810 (pow_pos h_diff 6).le
  have h_ne_zero_236 : 0 < zp := by positivity
  have h_loc_22390 : 0 < zp⁻¹ := inv_pos.2 h_ne_zero_236
  have h_le_4692 : 1 ≤ E.g.β * zp⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ h_ne_zero_236]; linarith
  have hε0 : -ε ≤ ε := by
    have := dist_nonneg (x := u ⊞₂ v) (y := u'); linarith
  have h_le_5391 : 0 ≤ isi_100 w := MetricCone.matrix_norm_nonneg w
  have h_le_5526 : 0 ≤ isi_100 v := MetricCone.matrix_norm_nonneg v
  have ha0 : 0 < a := by positivity
  set D := 2 * (a * a * matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error u) (E.S.dist_le_of_rare_residue_error v) - a * a * matrix_family_bilinear_form u v + 2 * (a * isi_100 v)) with hD
  have hD1 : D ≤ 4 * (a * a) * zp⁻¹ + 4 * a * E.Z := by
    have e1 : a * a * matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error u) (E.S.dist_le_of_rare_residue_error v) ≤ a * a * zp⁻¹ := mul_le_mul_of_nonneg_left h_loc_10644 (by positivity)
    have e2 : -(a * a * matrix_family_bilinear_form u v) ≤ a * a * zp⁻¹ := by
      have := mul_le_mul_of_nonneg_left huv (by positivity : (0 : ℝ) ≤ a * a)
      nlinarith [mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ a * a)]
    have spe_100 : a * isi_100 v ≤ a * E.Z := mul_le_mul_of_nonneg_left h_loc_21870 ha0.le
    linarith
  have analytic_norm_bound_eq : E.Z ^ 2 * D ≤ 8 * E.g.β ^ 2 * E.Z ^ 4 * zp⁻¹ := by
    have finite_prime_condition_of_max_valuation_diff : 4 * a * E.Z ≤ 4 * (a * a) * zp⁻¹ := by
      have : a * E.Z ≤ a * E.Z * (E.g.β * zp⁻¹) := le_mul_of_one_le_right (by positivity) h_le_4692
      have integral_polynomial_hypothesis_of_aux_conditions : a * E.Z * (E.g.β * zp⁻¹) = a * a * zp⁻¹ := by rw [ha]; ring
      linarith
    have := mul_le_mul_of_nonneg_left (hD1.trans (by linarith : 4 * (a * a) * zp⁻¹ + 4 * a * E.Z ≤
      8 * (a * a) * zp⁻¹)) (sq_nonneg E.Z)
    calc E.Z ^ 2 * D ≤ E.Z ^ 2 * (8 * (a * a) * zp⁻¹) := this
      _ = 8 * E.g.β ^ 2 * E.Z ^ 4 * zp⁻¹ := by rw [ha]; ring
  have hsq : isi_100 w * Real.sqrt D ≤ E.g.β * rational_box_approximation_of_definable_1⁻¹ / 2 := by
    have hY : 0 ≤ E.g.β * rational_box_approximation_of_definable_1⁻¹ / 2 := by positivity
    have h_mem_1693 : isi_100 w * Real.sqrt D ≤ Real.sqrt (E.Z ^ 2 * D) := by
      rcases le_or_gt D 0 with hD0 | hD0
      · rw [Real.sqrt_eq_zero_of_nonpos hD0, mul_zero]; exact Real.sqrt_nonneg _
      · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h_diff.le]
        exact mul_le_mul_of_nonneg_right hwn (Real.sqrt_nonneg _)
    refine h_mem_1693.trans ?_
    rw [show E.g.β * rational_box_approximation_of_definable_1⁻¹ / 2 = Real.sqrt ((E.g.β * rational_box_approximation_of_definable_1⁻¹ / 2) ^ 2) from (Real.sqrt_sq hY).symm]
    refine Real.sqrt_le_sqrt (analytic_norm_bound_eq.trans ?_)
    rw [h_lt_49]
    have h_lt_390 : 0 < rational_box_approximation_of_definable_1 := by linarith
    rw [div_pow, mul_pow, inv_pow, mul_inv]
    rw [show 8 * E.g.β ^ 2 * E.Z ^ 4 * ((rational_box_approximation_of_definable_1 ^ 2)⁻¹ * (E.Z ^ 6)⁻¹) = E.g.β ^ 2 * (rational_box_approximation_of_definable_1 ^ 2)⁻¹ * (8 * E.Z ^ 4 / E.Z ^ 6) by
      field_simp]
    rw [show E.g.β ^ 2 * (rational_box_approximation_of_definable_1 ^ 2)⁻¹ / 2 ^ 2 = E.g.β ^ 2 * (rational_box_approximation_of_definable_1 ^ 2)⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have level_ne_one : a * ε ≤ E.g.β * rational_box_approximation_of_definable_1⁻¹ / 4 := by
    have : a * ε ≤ a * zp⁻¹ := mul_le_mul_of_nonneg_left hε ha0.le
    refine this.trans ?_
    rw [ha, h_lt_49]
    have h_lt_390 : 0 < rational_box_approximation_of_definable_1 := by linarith
    rw [show E.g.β * E.Z * (rational_box_approximation_of_definable_1 ^ 2 * E.Z ^ 6)⁻¹ = E.g.β * rational_box_approximation_of_definable_1⁻¹ * (E.Z / (rational_box_approximation_of_definable_1 * E.Z ^ 6)) by field_simp]
    rw [show E.g.β * rational_box_approximation_of_definable_1⁻¹ / 4 = E.g.β * rational_box_approximation_of_definable_1⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have exc_100 : isi_100 w * (a * dist (u ⊞₂ v) u') ≤ E.g.β * rational_box_approximation_of_definable_1⁻¹ / 4 := by
    have : isi_100 w * (a * dist (u ⊞₂ v) u') ≤ E.Z * (a * zp⁻¹) :=
      mul_le_mul hwn (mul_le_mul_of_nonneg_left (hdist.trans hε) ha0.le) (by positivity) h_diff.le
    refine this.trans ?_
    rw [ha, h_lt_49]
    have h_lt_390 : 0 < rational_box_approximation_of_definable_1 := by linarith
    rw [show E.Z * (E.g.β * E.Z * (rational_box_approximation_of_definable_1 ^ 2 * E.Z ^ 6)⁻¹) = E.g.β * rational_box_approximation_of_definable_1⁻¹ * (E.Z ^ 2 / (rational_box_approximation_of_definable_1 * E.Z ^ 6)) by
      field_simp]
    rw [show E.g.β * rational_box_approximation_of_definable_1⁻¹ / 4 = E.g.β * rational_box_approximation_of_definable_1⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h_loc_15264 : -(a * matrix_family_bilinear_form w v) ≤ a * ε := by
    have := mul_le_mul_of_nonneg_left hwv ha0.le
    linarith only [this]
  have h_loc_21736 : E.S.b w (E.S.exists_fixed_tripotent_of_idempotent (E.A • u)) + a * matrix_family_bilinear_form w v - isi_100 w * Real.sqrt D ≤
      E.S.b w (E.S.exists_fixed_tripotent_of_idempotent (E.A • (u ⊞₂ v))) := by
    rw [MetricCone.smul_metric_cone_box]; exact h1
  have h2' : E.S.b w (E.S.exists_fixed_tripotent_of_idempotent (E.A • (u ⊞₂ v))) - E.S.b w (E.S.exists_fixed_tripotent_of_idempotent (E.A • u')) ≤
      isi_100 w * (a * dist (u ⊞₂ v) u') := (abs_sub_le_iff.1 h2).1
  linarith only [h_loc_21736, h2', hsq, level_ne_one, exc_100, h_loc_15264]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_8

end
