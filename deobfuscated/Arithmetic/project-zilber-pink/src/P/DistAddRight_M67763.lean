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

theorem midpoint_norm_sq (x y : X) :
    isi_100 (mid x y) ^ 2 = (isi_100 x ^ 2 + isi_100 y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [midpoint_eq_half_smul_sum, gauss_valuation_smul, mul_pow, norm_add_sq_1, dist_sq_eq_symm_integral]; push_cast; ring

theorem dist_add_right_2 {z x y : X} (e : matrix_family_bilinear_form z (x ⊞₂ y) = matrix_family_bilinear_form z x + matrix_family_bilinear_form z y) :
    dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have uniform_point_valuation_bound : dist z (exists_iterate_stable_prime_subset x y (1 / 2)) ^ 2 = (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    have h1 := pairing_midpoint_right z x y
    rw [e] at h1
    have h2 := midpoint_norm_sq x y
    simp only [matrix_family_bilinear_form] at h1
    change dist z (mid x y) ^ 2 = _
    linarith
  have hf := geodesic_distance_estimate (x := x) (y := y) (z := z) ⟨by norm_num, by norm_num⟩ uniform_point_valuation_bound
    (s := 1 / 2) (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hm : dist (mid z x) (mid z y) ^ 2 = (dist x y / 2) ^ 2 := by
    change dist (exists_iterate_stable_prime_subset z x (1 / 2)) (exists_iterate_stable_prime_subset z y (1 / 2)) ^ 2 = _
    rw [hf]; ring
  have hm' := (sq_eq_sq₀ dist_nonneg (by positivity)).1 hm
  change dist ((2 : ℝ≥0) • mid x z) ((2 : ℝ≥0) • mid y z) = _
  rw [MetricCone.dist_smul_smul, mid_comm x z, mid_comm y z, hm']; push_cast; ring

end MetricCone

end Ari_102
