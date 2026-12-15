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

theorem filtration_invariant_eq_zero (x : Mri_100 L) : x.exists_maximal_ideal_of_valuation.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, first_moment_translate, hm]; ring

theorem scalar_action_preserves_valuation (x : Mri_100 L) (c : ℝ) : (x.represents_ultralimit_scalar_action c).exists_maximal_ideal_of_valuation = x.exists_maximal_ideal_of_valuation := by
  simp only [Mri_100.exists_maximal_ideal_of_valuation, shift_shift_1, first_moment_translate, hm]
  congr 1; ring

theorem valuation_projection_idem (x : Mri_100 L) : x.exists_maximal_ideal_of_valuation.exists_maximal_ideal_of_valuation = x.exists_maximal_ideal_of_valuation := by
  show x.exists_maximal_ideal_of_valuation.represents_ultralimit_scalar_action (-x.exists_maximal_ideal_of_valuation.mul_volume_ball_le_lintegral_of_circle_average) = x.exists_maximal_ideal_of_valuation
  rw [filtration_invariant_eq_zero hm, neg_zero, scalar_action_zero]

theorem filtration_valuation_eq_zero (c : ℝ) : (const c : Mri_100 L).exists_maximal_ideal_of_valuation = 0 := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, average_const_1, hm, ← scalar_action_preserves_constants, shift_shift_1,
    show c + -(c * 1) = 0 by ring, scalar_action_zero]

theorem bilinear_form_centered (x y : Mri_100 L) : matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation = matrix_family_bilinear_form x y - x.mul_volume_ball_le_lintegral_of_circle_average * y.mul_volume_ball_le_lintegral_of_circle_average := by
  simp only [Mri_100.exists_maximal_ideal_of_valuation, pairing_translate_left, pairing_translate_right, first_moment_translate, hm]
  ring

theorem centered_norm_sq (x : Mri_100 L) : isi_100 x.exists_maximal_ideal_of_valuation ^ 2 = isi_100 x ^ 2 - x.mul_volume_ball_le_lintegral_of_circle_average ^ 2 := by
  rw [← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, bilinear_form_centered hm]; ring

theorem dist_sq_eq_base_add_coord_sq (x y : Mri_100 L) :
    dist x y ^ 2 = dist x.exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation ^ 2 + (x.mul_volume_ball_le_lintegral_of_circle_average - y.mul_volume_ball_le_lintegral_of_circle_average) ^ 2 := by
  rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, centered_norm_sq hm, centered_norm_sq hm, bilinear_form_centered hm]; ring

theorem dist_normalize_le_of_zero (x y : Mri_100 L) : dist x.exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation ≤ dist x y := by
  have := dist_sq_eq_base_add_coord_sq hm x y
  nlinarith [dist_nonneg (x := x.exists_maximal_ideal_of_valuation) (y := y.exists_maximal_ideal_of_valuation), dist_nonneg (x := x) (y := y),
    sq_nonneg (x.mul_volume_ball_le_lintegral_of_circle_average - y.mul_volume_ball_le_lintegral_of_circle_average)]

theorem valuation_bound_le_dist_const (x : Mri_100 L) (c : ℝ) : isi_100 x.exists_maximal_ideal_of_valuation ≤ dist x (const c) := by
  have h := dist_normalize_le_of_zero hm x (const c)
  rw [filtration_valuation_eq_zero hm] at h
  exact h

theorem size_le_of_bounded_filtration (x : Mri_100 L) : isi_100 x.exists_maximal_ideal_of_valuation ≤ isi_100 x := by
  have h := valuation_bound_le_dist_const hm x 0
  rw [← scalar_action_preserves_constants, scalar_action_zero] at h
  exact h

theorem squared_distance_expansion (x : Mri_100 L) (c : ℝ) :
    dist x (const c) ^ 2 = isi_100 x.exists_maximal_ideal_of_valuation ^ 2 + (x.mul_volume_ball_le_lintegral_of_circle_average - c) ^ 2 := by
  rw [dist_sq_eq_base_add_coord_sq hm, filtration_valuation_eq_zero hm, average_const_1, hm, mul_one]
  rfl

theorem midpoint_squared_distance_bound (x y : Mri_100 L) :
    isi_100 (mid x y).exists_maximal_ideal_of_valuation ^ 2 ≤ (isi_100 x.exists_maximal_ideal_of_valuation ^ 2 + isi_100 y.exists_maximal_ideal_of_valuation ^ 2) / 2 - dist x.exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation ^ 2 / 4 := by
  have h := dist_midpoint_sq_le x y (const ((x.mul_volume_ball_le_lintegral_of_circle_average + y.mul_volume_ball_le_lintegral_of_circle_average) / 2))
  rw [dist_comm _ x, dist_comm _ y, dist_comm _ (mid x y), squared_distance_expansion hm, squared_distance_expansion hm,
    squared_distance_expansion hm, dist_sq_eq_base_add_coord_sq hm x y] at h
  nlinarith [sq_nonneg ((mid x y).mul_volume_ball_le_lintegral_of_circle_average - (x.mul_volume_ball_le_lintegral_of_circle_average + y.mul_volume_ball_le_lintegral_of_circle_average) / 2)]

end Mri_100
end Ari_102
