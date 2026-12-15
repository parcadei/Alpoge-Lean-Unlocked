import P.SpecializedRootHeightBound_M67267

namespace w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition

private theorem log_right_coordinate_count_le (r n : ℕ) : Real.log (right_coordinate_count r n) ≤ r * ((bivariate_degree r n : ℝ) + 1) := by
  have h0 : (0 : ℝ) < (bivariate_degree r n : ℝ) + 1 := by positivity
  have h1 := Real.log_le_sub_one_of_pos h0
  unfold right_coordinate_count
  push_cast
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)

private theorem log_scaled_count_le_quadratic (r n : ℕ) (hn : 1 ≤ n) (hr : r + 1 ≤ n) :
    Real.log (((n + 1) ^ r * arithmetic_polynomial_degree_bound_1 n : ℕ) : ℝ) ≤ 2 * n * (n + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (r : ℝ) + 1 ≤ n := by exact_mod_cast hr
  have ha := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
  have hb := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by positivity)
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  unfold arithmetic_polynomial_degree_bound_1
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem real_log_estimate_1 : global_absolute_value_condition_2 := by
  intro r n hn hr
  have hR : (1 : ℝ) ≤ right_coordinate_count r n := by
    exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hK : (1 : ℝ) ≤ (((n + 1) ^ r * arithmetic_polynomial_degree_bound_1 n : ℕ) : ℝ) := by
    have : 1 ≤ (n + 1) ^ r * arithmetic_polynomial_degree_bound_1 n :=
      Nat.one_le_iff_ne_zero.mpr (by unfold arithmetic_polynomial_degree_bound_1; positivity)
    exact_mod_cast this
  have h_loc_16046 := log_right_coordinate_count_le r n
  have h_loc_4966 := log_scaled_count_le_quadratic r n hn hr
  have h_loc_15062 : 0 ≤ Real.log (right_coordinate_count r n) := Real.log_nonneg hR
  unfold absolute_value_count_bound
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  set K : ℝ := (((n + 1) ^ r * arithmetic_polynomial_degree_bound_1 n : ℕ) : ℝ)
  have h1 : (right_coordinate_count r n : ℝ) * Real.log (right_coordinate_count r n) ≤ right_coordinate_count r n * (r * ((bivariate_degree r n : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left h_loc_16046 (by positivity)
  have h2 : ((r * succ_mul_pow_self r n * right_coordinate_count r n : ℕ) : ℝ) * Real.log K ≤
      ((r * succ_mul_pow_self r n * right_coordinate_count r n : ℕ) : ℝ) * (2 * n * (n + 1)) :=
    mul_le_mul_of_nonneg_left h_loc_4966 (by positivity)
  push_cast at h1 h2 ⊢
  linarith

end w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
