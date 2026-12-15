module
public import P.LeSizeParameter_M94570

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.ArithmeticExtensions_2

private lemma weighted_error_le {m R d x z t : ℝ} (hm : 1 ≤ m) (hR : 0 ≤ R)
    (hd : 0 ≤ d) (hx : 0 ≤ x + 2 * d) (hz : z ≤ m * (R + 1) * (x + 2 * d))
    (ht : t ≤ 2 * (m + 1) * d) :
    1 / (8 * (m + 1) ^ 3 * (R + 1) + 1) * (5 * m * z + t + m ^ 2 * d) ≤ (x + 2 * d) / 8 + d := by
  have hpos : 0 < 8 * (m + 1) ^ 3 * (R + 1) + 1 := by positivity
  rw [one_div_mul_eq_div, div_le_iff₀ hpos]
  have h5 : 5 * m * z ≤ 5 * m * (m * (R + 1) * (x + 2 * d)) :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  have abv_100 : 5 * m ^ 2 ≤ (m + 1) ^ 3 := by nlinarith [sq_nonneg (m - 1)]
  have h7 : 0 ≤ (x + 2 * d) * (R + 1) * ((m + 1) ^ 3 - 5 * m ^ 2) :=
    mul_nonneg (mul_nonneg hx (by linarith)) (by linarith)
  have h_loc_9582 : 2 * (m + 1) + m ^ 2 ≤ 8 * (m + 1) ^ 3 * (R + 1) := by
    have : 2 * (m + 1) + m ^ 2 ≤ 8 * (m + 1) ^ 3 := by nlinarith
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * (m + 1) ^ 3) hR]
  have h_loc_102 := mul_le_mul_of_nonneg_right h_loc_9582 hd
  have hlo_156 : 0 ≤ (x + 2 * d) / 8 := by positivity
  nlinarith

private lemma cubic_error_bound_1 {m R C d D : ℝ} (hm : 1 ≤ m) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hd : 0 ≤ d) (hD : 1 ≤ D) :
    m * (R + 1) * (2 * C * D + 10 * (m + 1) ^ 3 * d) ≤
      4 * (m + 1) ^ 3 * (R + 1) * (C + (R + m + 2) ^ 2 * (d + 1)) * D := by
  have thr_100 : 2 * m ≤ 4 * (m + 1) ^ 3 := by nlinarith [sq_nonneg (m + 1)]
  have hsq : 10 * m ≤ 4 * (R + m + 2) ^ 2 := by nlinarith
  have h_le_6673 : 0 ≤ (R + 1) * C * D := by positivity
  have e1 : 2 * m * ((R + 1) * C * D) ≤ 4 * (m + 1) ^ 3 * ((R + 1) * C * D) :=
    mul_le_mul_of_nonneg_right thr_100 h_le_6673
  have h_loc_23855 : 0 ≤ (m + 1) ^ 3 * (R + 1) := by positivity
  have h_loc_20489 : d ≤ (d + 1) * D := by nlinarith
  have e2 : 10 * m * d ≤ 4 * (R + m + 2) ^ 2 * ((d + 1) * D) := by
    have := mul_le_mul hsq h_loc_20489 hd (by positivity)
    linarith
  have spe_100 := mul_le_mul_of_nonneg_left e2 h_loc_23855
  nlinarith

theorem height_bound_of_auxiliary_estimates {m R C d : ℕ} (hm : 1 ≤ m) {hf Z₁ hθ hz D B : ℝ} (hD : 1 ≤ D) (hhf : 0 ≤ hf)
    (hB : 0 ≤ B) (h1 : hz ≤ Z₁) (h2 : Z₁ ≤ m * (R + 1) * (hf + 2 * d)) (h3 : hθ ≤ 2 * (m + 1) * d)
    (h4 : hf ≤ 1 / (((8 * (m + 1) ^ 3 * (R + 1) : ℕ) : ℝ) + 1) * (5 * m * Z₁ + hθ + m ^ 2 * d) +
      C * D + 2 * (m + 1) ^ 2 * (d + hθ) + B) :
    hz ≤ ((4 * (m + 1) ^ 3 * (R + 1) : ℕ) : ℝ) * B +
      ((4 * (m + 1) ^ 3 * (R + 1) * (C + (R + m + 2) ^ 2 * (d + 1)) : ℕ) : ℝ) * D := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hcast : (((8 * (m + 1) ^ 3 * (R + 1) : ℕ) : ℝ) + 1) =
      8 * ((m : ℝ) + 1) ^ 3 * ((R : ℝ) + 1) + 1 := by
    push_cast; ring
  rw [hcast] at h4
  have hx : 0 ≤ hf + 2 * d := by positivity
  have h_loc_19293 := weighted_error_le hm₁ hR hd hx h2 h3
  have h_loc_12172 :
      2 * ((m : ℝ) + 1) ^ 2 * (d + hθ) ≤ 2 * ((m : ℝ) + 1) ^ 2 * (d + 2 * (m + 1) * d) := by
    gcongr
  have hf_le : hf + 2 * d ≤ 2 * C * D + 10 * ((m : ℝ) + 1) ^ 3 * d + 2 * B := by
    have hCD : 0 ≤ (C : ℝ) * D := by positivity
    have e1 : 2 * ((m : ℝ) + 1) ^ 2 * (d + 2 * (m + 1) * d) ≤ 5 * ((m : ℝ) + 1) ^ 3 * d := by
      have : 2 * ((m : ℝ) + 1) ^ 2 * (1 + 2 * (m + 1)) ≤ 5 * ((m : ℝ) + 1) ^ 3 := by
        nlinarith [sq_nonneg ((m : ℝ) + 1)]
      nlinarith [mul_le_mul_of_nonneg_right this hd]
    have e2 : (4 : ℝ) * d ≤ ((m : ℝ) + 1) ^ 3 * d := by
      have : (4 : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hd
    have hP : 0 ≤ ((m : ℝ) + 1) ^ 3 * d := by positivity
    linear_combination (8 / 7 : ℝ) * h4 + (8 / 7 : ℝ) * h_loc_19293 + (8 / 7 : ℝ) * h_loc_12172 + (8 / 7 : ℝ) * e1 +
      (6 / 7 : ℝ) * e2 + (6 / 7 : ℝ) * hCD + (6 / 7 : ℝ) * hB + (24 / 7 : ℝ) * hP
  have coordinate_height_le_2 : hz ≤ m * (R + 1) * (2 * C * D + 10 * ((m : ℝ) + 1) ^ 3 * d) +
      2 * m * (R + 1) * B := by
    have : (m : ℝ) * (R + 1) * (hf + 2 * d) ≤
        m * (R + 1) * (2 * C * D + 10 * ((m : ℝ) + 1) ^ 3 * d + 2 * B) :=
      mul_le_mul_of_nonneg_left hf_le (by positivity)
    linarith
  have h_loc_3471 := cubic_error_bound_1 hm₁ hR hC hd hD
  have thr_100 : 2 * (m : ℝ) ≤ 4 * ((m : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg ((m : ℝ) + 1)]
  have h_loc_13832 : 0 ≤ ((R : ℝ) + 1) * B := by positivity
  have h_loc_22652 := mul_le_mul_of_nonneg_right thr_100 h_loc_13832
  push_cast
  linear_combination coordinate_height_le_2 + h_loc_3471 + h_loc_22652

end Corollaries_1.LogCotangent_1.ArithmeticExtensions_2
