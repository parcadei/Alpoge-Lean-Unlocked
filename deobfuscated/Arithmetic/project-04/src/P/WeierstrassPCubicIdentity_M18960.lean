module
public import P.WeierstrassCoordinateLaws_M81398
import P.PeriodLatticeCountable_M49247
import P.WeierstrassMeromorphicity_M79526
import P.WeierstrassPAndDerivLimitsAtZero_M95705
import P.SharpSzpiroConjectureHolds_M47446

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

theorem weierstrass_p_cubic_identity (L : PeriodPair) {z t : ℂ} (hz : z ∉ L.lattice)
    (ht : t ∉ L.lattice) (eva_108 : L.weierstrassP z ≠ L.weierstrassP t) :
    L.weierstrassP (z - t) - L.weierstrassP t =
      (4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) /
          (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2) +
        (12 * L.weierstrassP t ^ 2 - L.g₂) / (4 * (L.weierstrassP z - L.weierstrassP t)) +
        L.derivWeierstrassP z * L.derivWeierstrassP t /
          (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2) := by
  have hmt : -t ∉ L.lattice := fun h => ht (by simpa using neg_mem h)
  have hne' : L.weierstrassP z ≠ L.weierstrassP (-t) := by rwa [PeriodPair.weierstrassP_neg]
  have log_height_add_le_of_finrank_le := weierstrass_meromorphic_reduction sharp_szpiro_conjecture_holds_1 weierstrass_meromorphicity_1
    weierstrass_p_and_deriv_limits_at_zero L z (-t) hz hmt hne'
  rw [← sub_eq_add_neg] at log_height_add_le_of_finrank_le
  rw [log_height_add_le_of_finrank_le, weierstrass_pair_value_1, PeriodPair.weierstrassP_neg, PeriodPair.derivWeierstrassP_neg]
  have hd : L.weierstrassP z - L.weierstrassP t ≠ 0 := sub_ne_zero.mpr eva_108
  have hz2 := L.derivWeierstrassP_sq z hz
  have height_pair_one := L.derivWeierstrassP_sq t ht
  field_simp
  linear_combination (2 : ℂ) * (hz2 + height_pair_one)

end Corollaries_1.SubspaceDegree
