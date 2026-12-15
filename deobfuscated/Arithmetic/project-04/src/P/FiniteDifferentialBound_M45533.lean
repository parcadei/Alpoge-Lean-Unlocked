module
public import P.TruncatedSeriesSeminorm_M63913
public import P.EquivariantModularFamilyGrowthBound_M42288

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane

theorem truncated_seminorm_eq_upper_half_plane :
    Corollaries_1.truncated_series_seminorm = UpperHalfPlane.truncated_series_seminorm :=
  rfl

theorem base_point_eq_upper_half_plane :
    Corollaries_1.upper_half_plane_point_1 = UpperHalfPlane.upper_half_plane_point_1 :=
  rfl

theorem logarithmic_factor_eq_upper_half_plane :
    Corollaries_1.coefficient_growth_factor = UpperHalfPlane.coefficient_growth_factor :=
  rfl

theorem finite_differential_bound : truncated_series_prime_ideal_condition := by
  intro G _ _ red F k T M hF hbdd hk hT hM hequiv h_loc_18314
  rw [truncated_seminorm_eq_upper_half_plane, base_point_eq_upper_half_plane,
    logarithmic_factor_eq_upper_half_plane] at *
  exact equivariant_modular_family_growth_bound red F hF hbdd hk hT hM hequiv h_loc_18314

end Corollaries_1
