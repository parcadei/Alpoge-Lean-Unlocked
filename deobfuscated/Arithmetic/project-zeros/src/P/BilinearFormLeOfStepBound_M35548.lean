module

public import P.ResidueWeightEqSucc_M71103
public import P.IntegralZeroSetBounds_M47483

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.GaloisMeasure_8

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis

theorem bilinear_form_le_of_step_bound {𝔏 : Type*} [CompleteValuedLattice 𝔏] {x y : Mri_100 𝔏} {ρ c : ℝ} (hρ : 0 ≤ ρ)
    (hx : filtration_level_condition x ρ) (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hc : ∀ a, matrix_family_bilinear_form y (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)).exists_maximal_ideal_of_valuation ≤ c) :
    matrix_family_bilinear_form y x ≤ 2 * ρ * c := by
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)) y ≤ c := by
    intro a
    have h1 := hc a
    rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.pairing_translate_right, hy, mul_zero, add_zero] at h1
    rwa [matrix_family_pairing_comm]
  rw [matrix_family_pairing_comm, Mri_100.pairing_eq_integral_add_boundary hρ hx.1 hx.2 y, hy, mul_zero, zero_add]
  have hle : (-ρ) ≤ ρ := by linarith
  calc ∫ a in -ρ..ρ, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)) y ≤ ∫ _a in -ρ..ρ, c :=
        intervalIntegral.integral_mono_on hle (Mri_100.interval_integrable_step_pairing x y (-ρ) ρ)
          intervalIntegrable_const fun a _ => exists_ad_nilpotent_eigenvector_of_row_pairings a
    _ = 2 * ρ * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

end ExtendedRiemannHypothesis_1.Sub_100.GaloisMeasure_8
