module
public import P.TruncatedSeriesSeminorm_M47859
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private lemma base_point_re_eq_zero : upper_half_plane_point_1.re = 0 := by simp [upper_half_plane_point_1, UpperHalfPlane.re]

private lemma base_point_im_eq_three_halves : upper_half_plane_point_1.im = 3 / 2 := by simp [upper_half_plane_point_1, UpperHalfPlane.im]

private lemma restrict_scalars_det_eq_norm_sq (γ : SL(2, ℤ)) :
    (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

private lemma weighted_bottom_row_sq_pos (γ : SL(2, ℤ)) : 0 < 4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2 := by
  have dif_105 := restrict_scalars_det_eq_norm_sq γ
  by_contra h
  have hc : (γ 1 0 : ℝ) = 0 := by nlinarith [sq_nonneg (γ 1 1 : ℝ), sq_nonneg (γ 1 0 : ℝ)]
  have hd : (γ 1 1 : ℝ) = 0 := by nlinarith [sq_nonneg (γ 1 1 : ℝ), sq_nonneg (γ 1 0 : ℝ)]
  rw [hc, hd] at dif_105
  simp at dif_105

private lemma smul_base_point_formula (γ : SL(2, ℤ)) :
    ((γ • upper_half_plane_point_1 : ℍ) : ℂ) =
      ((γ 0 0 : ℝ) * (3 / 2 * I) + (γ 0 1 : ℝ)) / ((γ 1 0 : ℝ) * (3 / 2 * I) + (γ 1 1 : ℝ)) := by
  rw [coe_specialLinearGroup_apply]
  simp [upper_half_plane_point_1]

private lemma re_smul_base_point (γ : SL(2, ℤ)) :
    (γ • upper_half_plane_point_1).re =
      (9 * (γ 0 0 : ℝ) * γ 1 0 + 4 * γ 0 1 * γ 1 1)
          / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2) := by
  have hN := weighted_bottom_row_sq_pos γ
  rw [UpperHalfPlane.re, smul_base_point_formula, Complex.div_re]
  simp [Complex.normSq_apply]
  field_simp
  ring

private lemma im_smul_base_point (γ : SL(2, ℤ)) :
    (γ • upper_half_plane_point_1).im = 6 / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2) := by
  have hN := weighted_bottom_row_sq_pos γ
  have dif_105 := restrict_scalars_det_eq_norm_sq γ
  rw [UpperHalfPlane.im, smul_base_point_formula, Complex.div_im]
  simp [Complex.normSq_apply]
  field_simp
  linear_combination (6 / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2)) * dif_105

theorem cosh_base_point_distance (γ : SL(2, ℤ)) :
    Real.cosh (dist upper_half_plane_point_1 (γ • upper_half_plane_point_1)) =
      ((γ 0 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2
          + 4 * (γ 0 1 : ℝ) ^ 2 / 9 + 9 * (γ 1 0 : ℝ) ^ 2 / 4) / 2 := by
  have hN := weighted_bottom_row_sq_pos γ
  have dif_105 := restrict_scalars_det_eq_norm_sq γ
  rw [cosh_dist', re_smul_base_point, im_smul_base_point, base_point_re_eq_zero, base_point_im_eq_three_halves]
  field_simp
  linear_combination (-5184 * ((γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 + 1)) * dif_105

private lemma scaled_cosh_distance_integral (γ : SL(2, ℤ)) :
    72 * Real.cosh (dist upper_half_plane_point_1 (γ • upper_half_plane_point_1)) =
      ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) := by
  rw [cosh_base_point_distance]
  push_cast
  ring

private lemma int_eq_zero_of_sq_lt_one {n : ℤ} (h : n ^ 2 < 1) : n = 0 :=
  Int.abs_lt_one_iff.mp ((sq_lt_one_iff_abs_lt_one n).mp h)

private lemma small_matrix_eq_sign_identity (γ : SL(2, ℤ))
    (h : 36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 < 88)
        : γ = 1 ∨ γ = -1 := by
  have dif_105 : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h' := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at h'
  have hc : γ 1 0 = 0 := by
    by_contra hc
    have h1 : 1 ≤ γ 1 0 ^ 2 := by
      have := sq_pos_of_ne_zero hc
      omega
    have ha : γ 0 0 = 0 := int_eq_zero_of_sq_lt_one
        (by nlinarith [sq_nonneg (γ 1 1), sq_nonneg (γ 0 1)])
    have hb : γ 0 1 = 0 := int_eq_zero_of_sq_lt_one
        (by nlinarith [sq_nonneg (γ 1 1), sq_nonneg (γ 0 0)])
    rw [ha, hb] at dif_105
    simp at dif_105
  rw [hc, mul_zero, sub_zero] at dif_105
  have hb : γ 0 1 = 0 := by
    apply int_eq_zero_of_sq_lt_one
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' dif_105 with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
    · rw [ha, hd, hc] at h
      nlinarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' dif_105 with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

theorem base_point_stabilizer_iff (γ : SL(2, ℤ)) :
    γ • upper_half_plane_point_1 = upper_half_plane_point_1 ↔ γ = 1 ∨ γ = -1 := by
  constructor
  · intro h
    apply small_matrix_eq_sign_identity
    have h_loc_14054 := scaled_cosh_distance_integral γ
    rw [h, dist_self, Real.cosh_zero] at h_loc_14054
    have : ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) < 88 := by
      rw [← h_loc_14054]; norm_num
    exact_mod_cast this
  · rintro (rfl | rfl) <;> simp

private lemma cosh_two_fifths_lt : Real.cosh (2 / 5) < 9 / 8 := by
  calc Real.cosh (2 / 5) ≤ Real.exp ((2 / 5) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
    _ < 1 / (1 - (2 / 5) ^ 2 / 2) :=
        Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
    _ < 9 / 8 := by norm_num

theorem dist_smul_self_lower_bound {γ : SL(2, ℤ)} (hγ : γ • upper_half_plane_point_1 ≠ upper_half_plane_point_1) :
    2 / 5 ≤ dist upper_half_plane_point_1 (γ • upper_half_plane_point_1) := by
  by_contra hlt
  push Not at hlt
  apply hγ
  rw [base_point_stabilizer_iff]
  apply small_matrix_eq_sign_identity
  have h_le_7268 : Real.cosh (dist upper_half_plane_point_1 (γ • upper_half_plane_point_1)) < Real.cosh (2 / 5) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    exact hlt
  have h_loc_14054 := scaled_cosh_distance_integral γ
  have : ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) < 88 := by
    rw [← h_loc_14054]; linarith [cosh_two_fifths_lt]
  exact_mod_cast this

theorem dist_smul_le_log_entry_bound {γ : SL(2, ℤ)} {T : ℝ} (hT : 1 ≤ T)
    (hγ : ∀ i j, |(γ i j : ℝ)| ≤ T) :
        dist upper_half_plane_point_1 (γ • upper_half_plane_point_1) ≤ 2 * Real.log T + 2 := by
  have hsq : ∀ i j, (γ i j : ℝ) ^ 2 ≤ T ^ 2 := fun i j => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hγ i j) 2
  set d := dist upper_half_plane_point_1 (γ • upper_half_plane_point_1)
  have h_le_7268 : Real.cosh d ≤ 169 * T ^ 2 / 72 := by
    rw [cosh_base_point_distance]
    linarith [hsq 0 0, hsq 0 1, hsq 1 0, hsq 1 1]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp d ≤ 2 * Real.cosh d := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-d)]
  have he : 25 / 4 ≤ Real.exp 2 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (zero_le_one' ℝ)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith
  have adj_101 : 0 < T := by linarith
  have hrhs : Real.exp (2 * Real.log T + 2) = T ^ 2 * Real.exp 2 := by
    rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log adj_101]
    ring
  rw [← Real.exp_le_exp, hrhs]
  nlinarith [sq_nonneg T]

end UpperHalfPlane
