import P.ResidueDistLeSqrt_M44601

open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 MetricCone

namespace residue_dist_le_sqrt

variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem dist_translated_sum_nonpos {h z V : X} {c : ℝ≥0} {κ : ℝ} (h_loc_20866 : (c + 2) * isi_100 z ^ 2 - κ ≤ matrix_family_bilinear_form h z)
    (h_loc_5717 : dist h V ≤ c * isi_100 z) (hzV : matrix_family_bilinear_form z V = 2 * isi_100 z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := pairing_box_add_of_opposite h (c • z) V
  rw [matrix_family_bilinear_form_smul_right] at hy
  have hn := norm_add_sq_1 (c • z) V
  rw [gauss_valuation_smul, bilinear_form_smul_left] at hn
  have hsq : dist h V ^ 2 ≤ (c * isi_100 z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h_loc_5717 2
  rw [dist_sq_eq_symm_integral] at hsq
  have hd := dist_sq_eq_symm_integral h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem dist_double_eq_sqrt {z V : X} {κ : ℝ} (h_le_4700 : matrix_family_bilinear_form V V + 4 * isi_100 z ^ 2 - 4 * matrix_family_bilinear_form z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := dist_sq_eq_symm_integral V ((2 : ℝ≥0) • z)
  rw [gauss_valuation_smul, matrix_family_bilinear_form_smul_right, ← pairing_self_eq_norm_sq, matrix_family_pairing_comm V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← h_le_4700]
  ring_nf

theorem dist_sum_double_le (z V : X) (c : ℝ≥0) : dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← smul_add_smul_same c 2 z]
  simpa using dist_translate_scaled_sum (c • z) V (c • z) ((2 : ℝ≥0) • z)

end residue_dist_le_sqrt

theorem residue_distance_bound_1 : residue_dist_le_sqrt := by
  intro p _ _ W h z V c κ h_loc_20866 h_loc_5717 hzV h_le_4700
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) := dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (residue_dist_le_sqrt.dist_translated_sum_nonpos h_loc_20866 h_loc_5717 hzV) (residue_dist_le_sqrt.dist_sum_double_le z V c)
    _ = √(2 * κ) := by rw [zero_add, residue_dist_le_sqrt.dist_double_eq_sqrt h_le_4700]

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
