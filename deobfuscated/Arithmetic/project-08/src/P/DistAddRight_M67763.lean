module

public import P.DistTranslateScaledSum_M19375

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102

namespace MetricCone
variable {X Y : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] [MetricSpace Y] [MetricCone Y] [Had_100 Y]
open Had_100

theorem pairing_midpoint_right (z x y : X) : matrix_family_bilinear_form z (mid x y) = matrix_family_bilinear_form z (x ⊞₂ y) / 2 := by
  rw [midpoint_eq_half_smul_sum, matrix_family_bilinear_form_smul_right]; push_cast; ring

theorem midpoint_norm_sq (x y : X) : isi_100 (mid x y) ^ 2 = (isi_100 x ^ 2 + isi_100 y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [midpoint_eq_half_smul_sum, gauss_valuation_smul, mul_pow, norm_add_sq_1, dist_sq_eq_symm_integral]; push_cast; ring

theorem dist_add_right_2 {z x y : X} (e : matrix_family_bilinear_form z (x ⊞₂ y) = matrix_family_bilinear_form z x + matrix_family_bilinear_form z y) : dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have mat_110 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have cn : dist z (exists_iterate_stable_prime_subset x y (1 / 2)) ^ 2 =
      (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2 - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    rw [← mid, dist_sq_eq_symm_integral z, pairing_midpoint_right, midpoint_norm_sq, e, dist_sq_eq_symm_integral z x, dist_sq_eq_symm_integral z y]; ring
  have flat := geodesic_distance_estimate (by norm_num) cn mat_110 mat_110
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [binary_sum_comm x, binary_sum_comm y, box, box, dist_smul_smul, mul_pow, mid, mid, flat]
  push_cast; ring

end MetricCone

end Ari_102
