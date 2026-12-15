module

public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1

open Ari_102 MetricCone

variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem pairing_sum_estimate_1 {x₁ x₂ Φ R : X} {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (h₁ : isi_100 x₁ ≤ s + ε)
    (h₂ : isi_100 x₂ ≤ s + ε) (hΦ : dist Φ R ≤ s + ε) (h₁' : s ^ 2 - ε ≤ matrix_family_bilinear_form Φ x₁) (h₂' : s ^ 2 - ε ≤ matrix_family_bilinear_form Φ x₂)
    (hR : matrix_family_bilinear_form R (x₁ ⊞₂ x₂) ≤ isi_100 (x₁ ⊞₂ x₂) * ε) : dist x₁ x₂ ^ 2 ≤ 8 * ε * (3 * s + 2 * ε + 1) := by
  have hb := pairing_box_add_of_opposite Φ x₁ x₂
  have hl : matrix_family_bilinear_form (x₁ ⊞₂ x₂) Φ - matrix_family_bilinear_form (x₁ ⊞₂ x₂) R ≤ isi_100 (x₁ ⊞₂ x₂) * dist Φ R := pairing_sub_le_dist_mul_norm _ _ _
  rw [matrix_family_pairing_comm (x₁ ⊞₂ x₂) Φ, matrix_family_pairing_comm (x₁ ⊞₂ x₂) R] at hl
  have hn := matrix_norm_nonneg (x₁ ⊞₂ x₂)
  have hn₁ := matrix_norm_nonneg x₁
  have hn₂ := matrix_norm_nonneg x₂
  have key : 2 * (s ^ 2 - ε) ≤ isi_100 (x₁ ⊞₂ x₂) * (s + 2 * ε) := by nlinarith
  have hd : dist x₁ x₂ ^ 2 = 2 * (isi_100 x₁ ^ 2 + isi_100 x₂ ^ 2) - isi_100 (x₁ ⊞₂ x₂) ^ 2 := by
    rw [dist_sq_eq_symm_integral, norm_add_sq_1]; ring
  have hsq : isi_100 x₁ ^ 2 + isi_100 x₂ ^ 2 ≤ 2 * (s + ε) ^ 2 := by nlinarith
  rw [hd]
  rcases le_or_gt (s ^ 2) ε with lie_weight_generator | lie_weight_generator
  · nlinarith
  · have hpos : 0 < s + 2 * ε := by nlinarith
    have valuation_condition_of_analytic_hypotheses : (2 * (s ^ 2 - ε)) ^ 2 ≤ (isi_100 (x₁ ⊞₂ x₂) * (s + 2 * ε)) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) key 2
    have exists_mvpolynomial_of_bivariate : (4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1)) * (s + 2 * ε) ^ 2 ≤
        (2 * (s ^ 2 - ε)) ^ 2 := by
      nlinarith [mul_nonneg hε hs, mul_nonneg (mul_nonneg hε hs) hs, mul_nonneg (mul_nonneg hε hε) hs,
        mul_nonneg hε (mul_nonneg hε hε)]
    have hq : 4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1) ≤ isi_100 (x₁ ⊞₂ x₂) ^ 2 := by
      have h3 : (4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1)) * (s + 2 * ε) ^ 2 ≤
          isi_100 (x₁ ⊞₂ x₂) ^ 2 * (s + 2 * ε) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    nlinarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1

end
