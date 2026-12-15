import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.DedekindNormBound_M61691
import P.DirichletEstimateThreeHalves_M20001
import P.LinearCombinationVanishesOnBall_M50899

namespace Deduction_1

open NumberField IsDedekindDomain

theorem quadratic_galois_of_cubic_splitting (H : CubicSplittingHeightData) : frobenius_prime_count_error_bound 2 := by
  have h := ComplexLogIntegrals.galois_bound_add_half (le_refl (3 / 2 : ℝ))
    (ComplexLogIntegrals.dirichlet_estimate_three_halves H.erh_dirichlet_series_condition_1 H.is_dedekind_domain H.exists_pullback_evaluation H.order H.galois_condition)
  norm_num at h
  exact h

end Deduction_1
