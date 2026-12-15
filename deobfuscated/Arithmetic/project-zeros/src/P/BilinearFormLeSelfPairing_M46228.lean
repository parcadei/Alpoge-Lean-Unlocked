module
public import P.Place_M18843
public import P.ExistsThresholdForLogBound_M45441
import P.NormKroneckerEqMul_M07387

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.ScaleStepHypotheses
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)

theorem bilinear_quadratic_bound {x F : Mri_100 𝔏} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hF : F.mul_volume_ball_le_lintegral_of_circle_average = 0) {ρ : ℝ≥0} (hρ : 0 < ρ) (a : ℝ≥0) :
    v.b (x ⊞₂ ρ • F) (v.exists_fixed_tripotent_of_idempotent (a • F)) ≤
      a * (ρ * isi_100 F ^ 2 + matrix_family_bilinear_form x F + isi_100 x ^ 2 / (2 * ρ)) := by
  have hm := v.pairing_singleton_eq_integral
  have h_loc_17569 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have h_mem_436 : (x ⊞₂ ρ • F).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, hx, hF]; simp
  have haM : (a • F).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hF]; simp
  have hb := (le_abs_self _).trans (v.abs_coordinate_le_mul_dist (x ⊞₂ ρ • F) (v.exists_fixed_tripotent_of_idempotent (a • F)))
  rw [v.dist_basepoint_eq_filtration_value] at hb
  set Y := isi_100 (x ⊞₂ ρ • F).exists_maximal_ideal_of_valuation with h_loc_21456
  set N := isi_100 (a • F).exists_maximal_ideal_of_valuation with h_loc_22791
  have h_mem_1528 : 0 ≤ Y := matrix_norm_nonneg _
  have lie_103 : 0 ≤ N := matrix_norm_nonneg _
  have hF0 : 0 ≤ isi_100 F := matrix_norm_nonneg _
  have h_le_5311 : Y ^ 2 = isi_100 x ^ 2 + (ρ : ℝ) ^ 2 * isi_100 F ^ 2 + 2 * ρ * matrix_family_bilinear_form x F := by
    rw [h_loc_21456, Mri_100.centered_norm_sq hm, h_mem_436, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right]; ring
  have hN2 : N ^ 2 = ((a : ℝ) * isi_100 F) ^ 2 := by
    rw [h_loc_22791, Mri_100.centered_norm_sq hm, haM, gauss_valuation_smul]; ring
  have haF : 0 ≤ (a : ℝ) * isi_100 F := mul_nonneg a.2 hF0
  have hN : N = a * isi_100 F := by
    nlinarith [sq_nonneg (N - a * isi_100 F), sq_nonneg (N + a * isi_100 F)]
  have key : Y * isi_100 F ≤ Y ^ 2 / (2 * ρ) + ρ * isi_100 F ^ 2 / 2 := by
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Y - ρ * isi_100 F), h_loc_17569]
  have heq : Y ^ 2 / (2 * ρ) + ρ * isi_100 F ^ 2 / 2 = ρ * isi_100 F ^ 2 + matrix_family_bilinear_form x F + isi_100 x ^ 2 / (2 * ρ) := by
    rw [h_le_5311]; field_simp; ring
  calc v.b (x ⊞₂ ρ • F) (v.exists_fixed_tripotent_of_idempotent (a • F)) ≤ Y * N := hb
    _ = a * (Y * isi_100 F) := by rw [hN]; ring
    _ ≤ a * (Y ^ 2 / (2 * ρ) + ρ * isi_100 F ^ 2 / 2) := mul_le_mul_of_nonneg_left key a.2
    _ = _ := by rw [heq]

theorem bilinear_form_le_self_pairing {F : Mri_100 𝔏} (hF : F.mul_volume_ball_le_lintegral_of_circle_average = 0) (ρ a : ℝ≥0) :
    a * ρ * isi_100 F ^ 2 ≤ v.b (ρ • F) (v.exists_fixed_tripotent_of_idempotent (a • F)) := by
  have hm := v.pairing_singleton_eq_integral
  have h := (v.pairing_le_and_dist_sq_le (ρ • F) (a • F)).1
  rw [Mri_100.bilinear_form_centered hm, bilinear_form_smul_invariant, pairing_self_eq_norm_sq, Mri_100.residue_weight_eq_succ, Mri_100.residue_weight_eq_succ, hF] at h
  nlinarith [h]

end com_125.Field.Quantitative_1.ScaleStepHypotheses
