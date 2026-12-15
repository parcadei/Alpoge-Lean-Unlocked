import P.AdmissibleScale_M54950

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 MetricCone

namespace scale_residue_class_condition

variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem four_mul_dist_half_sq (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 = 2 * isi_100 x ^ 2 - isi_100 y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [dist_sq_eq_symm_integral, gauss_valuation_smul, bilinear_form_smul_left, hc, matrix_family_bilinear_form]
  ring

theorem dist_half_le (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ isi_100 x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ isi_100 x - isi_100 y / 2 + e ^ 2 / c := by
  have h4 := four_mul_dist_half_sq x y
  have hr : isi_100 y ≤ isi_100 x + dist y x := by
    have := dist_triangle y x 0
    unfold isi_100
    linarith
  have has_matrix_derivative_at_ratio : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have tan_101 : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * isi_100 x - isi_100 y := by linarith
  have h_diff_20 : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ has_matrix_derivative_at_ratio hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (isi_100 x - isi_100 y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * isi_100 x - isi_100 y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA tan_101]
    nlinarith [sq_nonneg (isi_100 x - isi_100 y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end scale_residue_class_condition

theorem residue_class_condition_holds_1 : scale_residue_class_condition := fun x y e c hd hc hx => by
  have := scale_residue_class_condition.dist_half_le x y e c hd hc hx
  linarith

end w_arith.E.PrimeResidueEstimates
