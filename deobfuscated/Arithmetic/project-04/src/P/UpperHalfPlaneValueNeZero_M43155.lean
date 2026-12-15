module
public import P.HasModularExpansion_M72242
public import P.ScaledPeriodGTwoEqEisenstein_M84541

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Complex Real

theorem period_pair_eq_scale_one (τ : ℍ) : period_pair_of_tau τ = period_pair_of_scale τ 1 one_ne_zero := by
  simp [period_pair_of_tau, period_pair_of_scale]

theorem upper_half_plane_function_eq_scaled_eisenstein (τ : ℍ) : upper_half_plane_function τ = (2 * (π : ℂ)) ^ 4 * ModularForm.E₄ τ := by
  rw [upper_half_plane_function, period_pair_eq_scale_one, scaled_period_g_two_eq_eisenstein]
  ring

theorem eisenstein_six_normalization (τ : ℍ) : upper_half_plane_function_1 τ = (2 * (π : ℂ)) ^ 6 * ModularForm.E₆ τ := by
  rw [upper_half_plane_function_1, period_pair_eq_scale_one, scaled_period_g_three_eq_eisenstein]
  ring

theorem upper_half_plane_value_eq_discriminant (τ : ℍ) :
    upper_half_plane_value τ = (2 * (π : ℂ)) ^ 12 * ModularForm.discriminant τ := by
  rw [upper_half_plane_value, upper_half_plane_function_eq_scaled_eisenstein, eisenstein_six_normalization, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem upper_half_plane_value_ne_zero_1 (τ : ℍ) : upper_half_plane_value τ ≠ 0 := by
  rw [upper_half_plane_value_eq_discriminant]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pi_ne_zero)))
    (ModularForm.discriminant_ne_zero τ)

end Corollaries_1
