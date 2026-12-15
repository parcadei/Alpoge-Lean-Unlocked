import P.PolynomialSizeBounds_M82975
import P.ExistsExponentialCountingParameters_M93441
set_option autoImplicit false

namespace SmoothHypersurfaces_1

theorem pole_bound_data_1 : PoleBoundData := by
  refine fun n r => ⟨(2 ^ r) ^ n + n, fun K _ _ h S g hg => ?_⟩
  obtain ⟨γ, b, exi_122, evr_100, hb⟩ := ValuationIdeal_1.flat_bound_of_surjective_tests (ValuationIdeal_1.invariant_subspace_isometry K) S g hg
  rw [h] at evr_100
  exact ⟨γ, b, exi_122, evr_100.trans (ValuationIdeal_1.bound n r (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K))), hb⟩

end SmoothHypersurfaces_1
