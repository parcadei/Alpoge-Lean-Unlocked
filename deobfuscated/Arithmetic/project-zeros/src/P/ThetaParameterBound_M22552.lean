module

public import P.UltrascaleModularBounds_M00699

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.WeightCutoffBounds

theorem theta_parameter_bound {N h D Θ K n eval_product_coeff_relation exists_square_decomposition_of_quartic ε η S A b T q : ℝ} (hN1 : 1 ≤ N) (hh : 0 < h) (h_le_3096 : D ≤ h * Θ)
    (h_le_5806 : 1 ≤ Θ) (hK0 : 0 ≤ K) (hK : 2 * K ≤ Θ) (form_nonneg_of_mem : 0 ≤ n) (h_loc_1916 : n ≤ Θ) (hS0 : 0 ≤ S)
    (hE : 100 ≤ eval_product_coeff_relation * exists_square_decomposition_of_quartic) (h_loc_15010 : eval_product_coeff_relation * exists_square_decomposition_of_quartic ≤ Θ) (hε0 : 0 ≤ ε) (congruent_one_pow : ε ≤ 1 / 2) (hlt_103 : 0 ≤ η) (h_le_3447 : η ≤ 1 / 10000)
    (hQ : N * h * (S * (A + b)) ≤ N * h * ((K * n) * (5 * n))) (h_loc_21562 : N * Θ ^ 4 ≤ q ^ 51)
    (hT : 10 ^ 11 * q ^ 51 ≤ T ^ 2) :
    (N * D + h) - N * (h * S * (eval_product_coeff_relation * exists_square_decomposition_of_quartic - A - b)) +
        (K + K) * N * h * (20 * (ε + η) * n * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ^ 2 + 10 / (eval_product_coeff_relation * exists_square_decomposition_of_quartic)) ≤ h * T ^ 2 / 10 ^ 9 := by
  have lie_103 : 0 ≤ N := by linarith
  have h_le_3767 : 0 ≤ Θ := by linarith
  have h_loc_1940 : 0 ≤ eval_product_coeff_relation * exists_square_decomposition_of_quartic := by linarith
  have hlo_162 : 0 ≤ N * h := mul_nonneg lie_103 hh.le
  have combine_arithmetic_bounds : 20 * (ε + η) * n * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ^ 2 + 10 / (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ≤ 41 * Θ ^ 3 := by
    have h_loc_10796 : n * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul h_loc_1916 (pow_le_pow_left₀ h_loc_1940 h_loc_15010 2) (sq_nonneg _) h_le_3767
    have h_le_6054 : (ε + η) * (n * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ^ 2) ≤ n * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ^ 2 :=
      mul_le_of_le_one_left (mul_nonneg form_nonneg_of_mem (sq_nonneg _)) (by linarith)
    have hlo_156 : 10 / (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : Θ ≤ Θ ^ 3 := by simpa using pow_le_pow_right₀ h_le_5806 (show 1 ≤ 3 by norm_num)
    linarith
  have h_loc_2407 : 0 ≤ 20 * (ε + η) * n * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ^ 2 + 10 / (eval_product_coeff_relation * exists_square_decomposition_of_quartic) :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith) form_nonneg_of_mem) (sq_nonneg _)) (div_nonneg (by norm_num) h_loc_1940)
  have hm : (K + K) * N * h * (20 * (ε + η) * n * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ^ 2 + 10 / (eval_product_coeff_relation * exists_square_decomposition_of_quartic)) ≤ (Θ * N * h) * (41 * Θ ^ 3) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) lie_103) hh.le) combine_arithmetic_bounds h_loc_2407
      (mul_nonneg (mul_nonneg h_le_3767 lie_103) hh.le)
  have f1 : N * D ≤ N * h * Θ := by have := mul_le_mul_of_nonneg_left h_le_3096 lie_103; linarith
  have h_le_5822 : K * n * n ≤ Θ * Θ * Θ :=
    mul_le_mul (mul_le_mul (by linarith) h_loc_1916 form_nonneg_of_mem h_le_3767) h_loc_1916 form_nonneg_of_mem (mul_nonneg h_le_3767 h_le_3767)
  have bracket_map_of_fixed_vector : N * h * (K * n * n) ≤ N * h * (Θ * Θ * Θ) := mul_le_mul_of_nonneg_left h_le_5822 hlo_162
  have bracket_eq_zero_of_fixed : N * h * Θ ≤ N * h * Θ ^ 4 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ h_le_5806 (show 1 ≤ 4 by norm_num)) hlo_162
  have h_le_2684 : N * h * Θ ^ 3 ≤ N * h * Θ ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_5806 (by norm_num)) hlo_162
  have measure_bound_at_eight : h ≤ N * h * Θ ^ 4 := by
    have : (1 : ℝ) ≤ N * Θ ^ 4 := one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ h_le_5806)
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  have measure_condition_nine : h * (N * Θ ^ 4) ≤ h * q ^ 51 := mul_le_mul_of_nonneg_left h_loc_21562 hh.le
  have joint_observable_some_none : h * (10 ^ 11 * q ^ 51) ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left hT hh.le
  have h_loc_14114 : 0 ≤ h * q ^ 51 := le_trans (mul_nonneg hh.le (mul_nonneg lie_103 (pow_nonneg h_le_3767 _))) measure_condition_nine
  have hSE : 0 ≤ N * h * S * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) := mul_nonneg (mul_nonneg hlo_162 hS0) h_loc_1940
  linarith

theorem small_product_error_bound {N h D K n eval_product_coeff_relation exists_square_decomposition_of_quartic ε η S A b T RationalMatrixFamilyBounds : ℝ} (hN1 : 1 ≤ N) (hh : 0 < h) (hK1 : 1 ≤ K) (hn1 : 1 ≤ n)
    (hε0 : 0 ≤ ε) (hE : 100 ≤ eval_product_coeff_relation * exists_square_decomposition_of_quartic) (h_loc_16734 : η * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ^ 2 ≤ 1)
    (hQ : N * h * (S * (A + b)) ≤ N * h * ((K * n) * (5 * n))) (h_iff_20 : T ^ 6 * RationalMatrixFamilyBounds ≤ h) :
    (N * D + h) - N * (h * S * (eval_product_coeff_relation * exists_square_decomposition_of_quartic - A - b)) +
        (K + K) * N * h * (20 * (ε + η) * n * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ^ 2 + 10 / (eval_product_coeff_relation * exists_square_decomposition_of_quartic)) + T ^ 6 * RationalMatrixFamilyBounds ≤
      N * (D - h * S * eval_product_coeff_relation * exists_square_decomposition_of_quartic) + 1000 * h * K * N * (n ^ 2 + ε * n * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ^ 2) := by
  have lie_103 : 0 ≤ N := by linarith
  have form_nonneg_of_mem : 0 ≤ n := by linarith
  have h_le_1923 : 0 ≤ K * N * h := mul_nonneg (mul_nonneg (by linarith) lie_103) hh.le
  have combine_arithmetic_bounds : 20 * (ε + η) * n * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ^ 2 + 10 / (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ≤ 20 * ε * n * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ^ 2 + 20 * n + 1 / 10 := by
    have h1 : η * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ^ 2 * n ≤ n := mul_le_of_le_one_left form_nonneg_of_mem h_loc_16734
    have hlo_156 : 10 / (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hm : (K + K) * N * h * (20 * (ε + η) * n * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ^ 2 + 10 / (eval_product_coeff_relation * exists_square_decomposition_of_quartic)) ≤
      (K + K) * N * h * (20 * ε * n * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ^ 2 + 20 * n + 1 / 10) :=
    mul_le_mul_of_nonneg_left combine_arithmetic_bounds (mul_nonneg (mul_nonneg (by linarith) lie_103) hh.le)
  have lift_compatibility_of_intertwining : 0 ≤ K * N * h * (ε * n * (eval_product_coeff_relation * exists_square_decomposition_of_quartic) ^ 2) := mul_nonneg h_le_1923 (mul_nonneg (mul_nonneg hε0 form_nonneg_of_mem) (sq_nonneg _))
  have hn2 : n ≤ n ^ 2 := le_self_pow₀ hn1 (by norm_num)
  have h_le_2848 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have level_subgroup_of_matrix_and_polynomial : K * N * h * n ≤ K * N * h * n ^ 2 := mul_le_mul_of_nonneg_left hn2 h_le_1923
  have polynomial_bound_of_joint_filtration : K * N * h ≤ K * N * h * n ^ 2 := le_mul_of_one_le_right h_le_1923 h_le_2848
  have determinant_bounds_of_local_subgroups : h ≤ K * N * h * n ^ 2 := by
    have : (1 : ℝ) ≤ K * N * n ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK1 hN1) h_le_2848
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  have h_le_5822 : N * h * ((K * n) * (5 * n)) = 5 * (K * N * h * n ^ 2) := by ring
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.WeightCutoffBounds
