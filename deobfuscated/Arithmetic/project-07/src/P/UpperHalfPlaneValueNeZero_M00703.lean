module
public import P.ModularTorsionCoordinate_M25666
public import P.HalfPeriodCubicEqZero_M83996

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

theorem upper_half_plane_value_ne_zero (hF : sharp_szpiro_conjecture_3) (τ : ℍ) : upper_half_plane_value τ ≠ 0 := by
  have h : upper_half_plane_value τ = period_invariant (period_pair_of_tau τ) := by
    simp only [upper_half_plane_value, upper_half_plane_function, upper_half_plane_function_1, period_invariant]
    ring
  rw [h]
  exact (weierstrass_meromorphic_bound_holds hF (period_pair_of_tau τ)).1

end Corollaries_1
