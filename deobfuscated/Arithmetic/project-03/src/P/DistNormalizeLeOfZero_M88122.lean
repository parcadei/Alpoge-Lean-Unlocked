module

public import P.ResidueWeightEqSucc_M71103

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100
open MetricCone Had_100
variable {L : Type*} [CompleteValuedLattice L] (hm : paired_integrals_eq_diagonal L = 1)
include hm

theorem filtration_invariant_eq_zero (x : Mri_100 L) : x.exists_maximal_ideal_of_valuation.mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [exists_maximal_ideal_of_valuation, first_moment_translate, hm]; ring

theorem scalar_action_preserves_valuation (x : Mri_100 L) (c : ℝ) : (x.represents_ultralimit_scalar_action c).exists_maximal_ideal_of_valuation = x.exists_maximal_ideal_of_valuation := by
  rw [exists_maximal_ideal_of_valuation, exists_maximal_ideal_of_valuation, shift_shift_1, first_moment_translate, hm]; congr 1; ring

theorem valuation_projection_idem (x : Mri_100 L) : x.exists_maximal_ideal_of_valuation.exists_maximal_ideal_of_valuation = x.exists_maximal_ideal_of_valuation := scalar_action_preserves_valuation hm x _

theorem filtration_valuation_eq_zero (c : ℝ) : (const c : Mri_100 L).exists_maximal_ideal_of_valuation = 0 := by
  rw [← scalar_action_preserves_constants, scalar_action_preserves_valuation hm, exists_maximal_ideal_of_valuation, projection_eq_zero_of_galois, neg_zero, scalar_action_zero]

theorem bilinear_form_centered (x y : Mri_100 L) : matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation = matrix_family_bilinear_form x y - x.mul_volume_ball_le_lintegral_of_circle_average * y.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [show y.exists_maximal_ideal_of_valuation = y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average) from rfl, pairing_translate_right, filtration_invariant_eq_zero hm, exists_maximal_ideal_of_valuation, pairing_translate_left]; ring

theorem centered_norm_sq (x : Mri_100 L) : isi_100 x.exists_maximal_ideal_of_valuation ^ 2 = isi_100 x ^ 2 - x.mul_volume_ball_le_lintegral_of_circle_average ^ 2 := by
  rw [← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, bilinear_form_centered hm, sq]

theorem dist_sq_eq_base_add_coord_sq (x y : Mri_100 L) : dist x y ^ 2 = dist x.exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation ^ 2 + (x.mul_volume_ball_le_lintegral_of_circle_average - y.mul_volume_ball_le_lintegral_of_circle_average) ^ 2 := by
  rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, centered_norm_sq hm, centered_norm_sq hm, bilinear_form_centered hm]; ring

theorem dist_normalize_le_of_zero (x y : Mri_100 L) : dist x.exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_sq_eq_base_add_coord_sq hm x y]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem valuation_bound_le_dist_const (x : Mri_100 L) (c : ℝ) : isi_100 x.exists_maximal_ideal_of_valuation ≤ dist x (const c) := by
  have := dist_normalize_le_of_zero hm x (const c)
  rwa [filtration_valuation_eq_zero hm] at this

theorem size_le_of_bounded_filtration (x : Mri_100 L) : isi_100 x.exists_maximal_ideal_of_valuation ≤ isi_100 x := valuation_bound_le_dist_const hm x 0

theorem squared_distance_expansion (x : Mri_100 L) (c : ℝ) : dist x (const c) ^ 2 = isi_100 x.exists_maximal_ideal_of_valuation ^ 2 + (x.mul_volume_ball_le_lintegral_of_circle_average - c) ^ 2 := by
  rw [dist_sq_eq_base_add_coord_sq hm, filtration_valuation_eq_zero hm, average_const_1, hm, mul_one, isi_100]

theorem midpoint_squared_distance_bound (x y : Mri_100 L) :
    isi_100 (mid x y).exists_maximal_ideal_of_valuation ^ 2 ≤ (isi_100 x.exists_maximal_ideal_of_valuation ^ 2 + isi_100 y.exists_maximal_ideal_of_valuation ^ 2) / 2 - dist x.exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation ^ 2 / 4 := by
  have cn := dist_sq_geodesic_le x y (const ((x.mul_volume_ball_le_lintegral_of_circle_average + y.mul_volume_ball_le_lintegral_of_circle_average) / 2)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm _ x, dist_comm _ y, dist_comm, squared_distance_expansion hm, squared_distance_expansion hm, squared_distance_expansion hm,
    dist_sq_eq_base_add_coord_sq hm x y] at cn
  rw [mid]
  nlinarith [sq_nonneg ((exists_iterate_stable_prime_subset x y (1 / 2)).mul_volume_ball_le_lintegral_of_circle_average - (x.mul_volume_ball_le_lintegral_of_circle_average + y.mul_volume_ball_le_lintegral_of_circle_average) / 2)]

end Mri_100
end Ari_102
