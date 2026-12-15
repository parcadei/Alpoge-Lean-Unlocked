module
public import P.ScaledPeriodGTwoEqEisenstein_M84541

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private theorem period_pair_scale_one (τ : ℍ) : period_pair_of_scale τ 1 one_ne_zero = period_pair_of_tau τ := by
  unfold period_pair_of_scale period_pair_of_tau
  congr 1
  exact one_mul _

private theorem upper_half_plane_function_eq_scaled_eisenstein_1 (τ : ℍ) :
    upper_half_plane_function τ = (2 * (π : ℂ)) ^ 4 * ModularForm.E₄ τ := by
  rw [upper_half_plane_function, ← period_pair_scale_one, scaled_period_g_two_eq_eisenstein]
  field_simp

private theorem period_form_eq_scaled_eisenstein_six (τ : ℍ) :
    upper_half_plane_function_1 τ = (2 * (π : ℂ)) ^ 6 * ModularForm.E₆ τ := by
  rw [upper_half_plane_function_1, ← period_pair_scale_one, scaled_period_g_three_eq_eisenstein]
  field_simp

private theorem period_value_eq_scaled_discriminant (τ : ℍ) :
    upper_half_plane_value τ = (2 * (π : ℂ)) ^ 12 * ModularForm.discriminant τ := by
  rw [upper_half_plane_value, upper_half_plane_function_eq_scaled_eisenstein_1, period_form_eq_scaled_eisenstein_six,
    ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem modular_polynomial_condition_holds : modular_value_eq_discriminant := by
  intro τ
  have hπ : (2 * (π : ℂ)) ^ 12 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pi_ne_zero))
  rw [modular_value_1, period_value_eq_scaled_discriminant, upper_half_plane_function_eq_scaled_eisenstein_1, modular_discriminant, mul_pow, ← pow_mul]
  exact mul_div_mul_left _ _ hπ

end Corollaries_1
