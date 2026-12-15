module
public import P.PrimePowerFiberScaling_M78551
public import P.UpperHalfPlaneValueNeZero_M43155
public import P.TorsionCoordinateFourierExpansion_M29212

@[expose] public section

namespace Corollaries_1.IterateUpperBound

open UpperHalfPlane

theorem valuation_condition_of_modular_polynomial (hL : modular_value_eq_discriminant) : modular_torsion_square_and_cube := by
  intro p _ v τ
  rw [← hL τ]
  have hd := upper_half_plane_value_ne_zero_1 τ
  have hD : 1728 * upper_half_plane_value τ = upper_half_plane_function τ ^ 3 - upper_half_plane_function_1 τ ^ 2 := by
    rw [upper_half_plane_value]
    ring
  simp only [modular_torsion_coordinate, modular_value_1]
  constructor
  · field_simp
    linear_combination (upper_half_plane_function τ ^ 2 * modular_torsion_value p v τ ^ 2) * hD
  · field_simp
    linear_combination (upper_half_plane_function τ ^ 3 * upper_half_plane_function_1 τ * modular_torsion_value p v τ ^ 3) * hD

end Corollaries_1.IterateUpperBound
