module

public import P.DistLeOfRareResidueError_M97387
public import P.NormalizeEqSelfOfZero_M27767
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem EquivariantResidueModel.residue_pairing_estimate {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L} (S : EquivariantResidueModel h c p) {F z p₂ y₂ : h.W.M.F}
    (t ρ : ℝ≥0) (hρ : 0 < ρ) (hF : F.mul_volume_ball_le_lintegral_of_circle_average = 0) (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0) (hp₂ : p₂.mul_volume_ball_le_lintegral_of_circle_average = 0) (hy₂ : y₂.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    S.b p₂ (S.exists_fixed_tripotent_of_idempotent (t • F)) - S.b y₂ (S.exists_fixed_tripotent_of_idempotent (t • F)) ≤
      t * (matrix_family_bilinear_form z F + isi_100 z ^ 2 / (2 * ρ)) + t * isi_100 F * (dist p₂ (z ⊞₂ ρ • F) + dist y₂ (ρ • F)) := by
  have hn : S.compact_chart_density_gluing (S.exists_fixed_tripotent_of_idempotent (t • F)) = 0 := (S.exists_alg_closed_valuation_extension.filtration_projection_properties (t • F) (t • F)).2.1
  have htF : (t • F).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Ari_102.Mri_100.residue_weight_eq_succ, hF, mul_zero]
  have h_ne_zero_583 : (ρ • F).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Ari_102.Mri_100.residue_weight_eq_succ, hF, mul_zero]
  have h_loc_4881 : (z ⊞₂ ρ • F).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Ari_102.Mri_100.filtration_sum_projection, hz, h_ne_zero_583, add_zero]
  have hdn : dist (S.exists_fixed_tripotent_of_idempotent (t • F)) ProjectiveKobayashiChain.o = t * isi_100 F := by
    have h0 := S.exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value (t • F)
    rw [com_125.normalize_eq_self_of_zero htF, gauss_valuation_smul] at h0
    exact h0
  have e1 : |S.b p₂ (S.exists_fixed_tripotent_of_idempotent (t • F)) - S.b (z ⊞₂ ρ • F) (S.exists_fixed_tripotent_of_idempotent (t • F))| ≤
      dist p₂ (z ⊞₂ ρ • F) * (t * isi_100 F) := by
    rw [← hdn]; exact com_125.coordinate_dist_bound S.exists_alg_closed_valuation_extension hp₂ h_loc_4881 hn
  have e2 : |S.b y₂ (S.exists_fixed_tripotent_of_idempotent (t • F)) - S.b (ρ • F) (S.exists_fixed_tripotent_of_idempotent (t • F))| ≤ dist y₂ (ρ • F) * (t * isi_100 F) := by
    rw [← hdn]; exact com_125.coordinate_dist_bound S.exists_alg_closed_valuation_extension hy₂ h_ne_zero_583 hn
  have spe_100 : S.b (z ⊞₂ ρ • F) (S.exists_fixed_tripotent_of_idempotent (t • F)) ≤ isi_100 (z ⊞₂ ρ • F) * (t * isi_100 F) := by
    have h0 := S.exists_alg_closed_valuation_extension.abs_coordinate_le_mul_dist (z ⊞₂ ρ • F) (S.exists_fixed_tripotent_of_idempotent (t • F))
    rw [com_125.normalize_eq_self_of_zero h_loc_4881] at h0
    rw [← hdn]
    exact (le_abs_self _).trans h0
  have finite_prime_condition_of_max_valuation_diff : (ρ : ℝ) * (t * isi_100 F ^ 2) ≤ S.b (ρ • F) (S.exists_fixed_tripotent_of_idempotent (t • F)) := by
    have h0 := (S.exists_alg_closed_valuation_extension.pairing_le_and_dist_sq_le (ρ • F) (t • F)).1
    rw [com_125.normalize_eq_self_of_zero h_ne_zero_583, com_125.normalize_eq_self_of_zero htF, bilinear_form_smul_left, matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq] at h0
    exact h0
  have integral_polynomial_hypothesis_of_aux_conditions : isi_100 (z ⊞₂ ρ • F) ^ 2 = isi_100 z ^ 2 + (ρ : ℝ) ^ 2 * isi_100 F ^ 2 + 2 * ρ * matrix_family_bilinear_form z F := by
    rw [norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right]
    ring
  have h_loc_17569 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have eval_zero_combination_eq_sq : isi_100 F * isi_100 (z ⊞₂ ρ • F) ≤ ρ * isi_100 F ^ 2 + matrix_family_bilinear_form z F + isi_100 z ^ 2 / (2 * ρ) := by
    have hsq := sq_nonneg ((ρ : ℝ) * isi_100 F - isi_100 (z ⊞₂ ρ • F))
    have hr : (ρ : ℝ) * (ρ * isi_100 F ^ 2 + matrix_family_bilinear_form z F + isi_100 z ^ 2 / (2 * ρ)) =
        ρ ^ 2 * isi_100 F ^ 2 + ρ * matrix_family_bilinear_form z F + isi_100 z ^ 2 / 2 := by
      field_simp
    have key : (ρ : ℝ) * (isi_100 F * isi_100 (z ⊞₂ ρ • F)) ≤
        (ρ : ℝ) * (ρ * isi_100 F ^ 2 + matrix_family_bilinear_form z F + isi_100 z ^ 2 / (2 * ρ)) := by
      rw [hr]
      nlinarith [hsq, integral_polynomial_hypothesis_of_aux_conditions]
    exact le_of_mul_le_mul_left key h_loc_17569
  have h_loc_14860 := mul_le_mul_of_nonneg_left eval_zero_combination_eq_sq t.2
  rw [abs_le] at e1 e2
  nlinarith [e1.1, e1.2, e2.1, e2.2, spe_100, finite_prime_condition_of_max_valuation_diff, h_loc_14860]

end ExtendedRiemannHypothesis_1
