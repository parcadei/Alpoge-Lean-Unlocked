module
public import P.ExistsRightInverseMinorBound_M08549

@[expose] public section

open scoped BigOperators
noncomputable section
namespace com_125.Field.Quantitative_1.GaloisFamily

theorem logarithmic_extension_bound_1 {T β Y d extension_set_of_finset : ℝ} {n R a cH aH exists_continuous_polynomial_divided_difference has_scaled_derivative_denominators c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β)
    (exists_normalized_moment_derivative : 1 ≤ d) (hd : d ≤ T) (h_ne_85 : 1 ≤ extension_set_of_finset) (extension_size_le : extension_set_of_finset ≤ T) (hR1 : 1 ≤ R) (hR : (R : ℝ) ≤ T + 1)
    (hY : 1 ≤ Y) (h_le_4983 : (β * T) ^ c ≤ Y) (hn : 1 ≤ n) (h_loc_24771 : (n : ℝ) * Real.log Y ≤ T)
    (ha : a = 20 * has_scaled_derivative_denominators + 5) (h_mem_2390 : aH = a * cH) (h_diff_20 : exists_continuous_polynomial_divided_difference = aH + a + 200) (h_loc_4856 : 2 ≤ has_scaled_derivative_denominators)
    (hc : 20 * (aH + 2 * a) ≤ c) :
    ((R : ℝ) + 2) * d ≤ T ^ 20 ∧
    ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * has_scaled_derivative_denominators))⁻¹ / 2 ≤ 1 / 10 ∧
    60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * has_scaled_derivative_denominators))⁻¹ ∧
    3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * has_scaled_derivative_denominators))⁻¹ ∧
    Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 ∧
    50 * extension_set_of_finset * (((R : ℝ) + 1) * d) ^ 2 * T ^ 20 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ exists_continuous_polynomial_divided_difference ∧
    (50 * extension_set_of_finset * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ exists_continuous_polynomial_divided_difference ∧
    16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 ∧
    100 * d ^ 2 * (T ^ (20 * has_scaled_derivative_denominators))⁻¹ * √(T ^ 20) ≤ 1 / (4 * T) ∧
    (T ^ (20 * has_scaled_derivative_denominators))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have h_mem_894 : ∀ k : ℕ, 0 < T ^ k := fun k => pow_pos adj_101 k
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := by linarith
  have polynomial_relation_iff : (10000 : ℝ) ≤ T ^ 2 := by nlinarith [mul_le_mul hT hT (by norm_num) adj_101.le]
  have ha0 : a ≠ 0 := by omega
  have h_le_4924 : T ^ a = T ^ (20 * has_scaled_derivative_denominators) * T ^ 5 := by rw [ha, pow_add]
  have number_field_polynomial_4 : (100 : ℝ) ≤ T ^ (20 * has_scaled_derivative_denominators) := hT.trans (le_self_pow₀ pol_110 (by omega))
  have hP : ((R : ℝ) + 1) * d ≤ 2 * T ^ 2 := by
    calc ((R : ℝ) + 1) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd has_matrix_derivative_at_ratio (by linarith)
      _ = 2 * T ^ 2 := by ring
  have hP0 : (0 : ℝ) ≤ ((R : ℝ) + 1) * d := mul_nonneg (by positivity) has_matrix_derivative_at_ratio
  have h_loc_11658 : 3600 * ((R : ℝ) + 1) * d ≤ T ^ 5 := by
    have h3 : (1000000 : ℝ) ≤ T ^ 3 := by nlinarith [mul_le_mul hT polynomial_relation_iff (by norm_num) adj_101.le]
    calc 3600 * ((R : ℝ) + 1) * d = 3600 * (((R : ℝ) + 1) * d) := by ring
      _ ≤ 3600 * (2 * T ^ 2) := mul_le_mul_of_nonneg_left hP (by norm_num)
      _ = T ^ 2 * 7200 := by ring
      _ ≤ T ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_left (by linarith) (h_mem_894 2).le
      _ = T ^ 5 := by ring
  have h1 : ((R : ℝ) + 2) * d ≤ T ^ 20 := by
    calc ((R : ℝ) + 2) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd has_matrix_derivative_at_ratio (by linarith)
      _ ≤ T * T * T := by
          nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ T by linarith) (mul_self_nonneg T)]
      _ = T ^ 3 := by ring
      _ ≤ T ^ 20 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h4 : 3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * has_scaled_derivative_denominators))⁻¹ := by
    rw [h_le_4924, mul_inv]
    calc 3600 * ((R : ℝ) + 1) * d * ((T ^ (20 * has_scaled_derivative_denominators))⁻¹ * (T ^ 5)⁻¹)
        = 3600 * ((R : ℝ) + 1) * d / T ^ 5 * (T ^ (20 * has_scaled_derivative_denominators))⁻¹ := by ring
      _ ≤ 1 * (T ^ (20 * has_scaled_derivative_denominators))⁻¹ :=
          mul_le_mul_of_nonneg_right ((div_le_one (h_mem_894 5)).2 h_loc_11658) (inv_nonneg.2 (h_mem_894 _).le)
      _ = (T ^ (20 * has_scaled_derivative_denominators))⁻¹ := one_mul _
  have hX : 0 ≤ ((R : ℝ) + 1) * d * (T ^ a)⁻¹ := mul_nonneg hP0 (inv_nonneg.2 (h_mem_894 a).le)
  have h3 : 60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * has_scaled_derivative_denominators))⁻¹ := by linarith [h4, hX]
  have h2 : ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * has_scaled_derivative_denominators))⁻¹ / 2 ≤ 1 / 10 := by
    have hE : (T ^ (20 * has_scaled_derivative_denominators))⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) number_field_polynomial_4
    linarith [h4, hX, hE]
  have h_ne_zero_1056 : 0 < β := by linarith
  have h_mem_2083 : 1 ≤ β * T := one_le_mul_of_one_le_of_one_le hβ pol_110
  have h_loc_7584 : 0 < β * T := by linarith
  have h_le_2001 : T ≤ β * T := le_mul_of_one_le_left adj_101.le hβ
  have h_le_131 : β * T ^ a ≤ (β * T) ^ a := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ ha0) (h_mem_894 a).le
  have hG : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) :=
          pow_le_pow_left₀ (mul_nonneg h_ne_zero_1056.le (h_mem_894 a).le) h_le_131 _
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, h_mem_2390]; congr 1
  have hne_106 : 0 < (β * T ^ a) ^ (cH + 1) := pow_pos (mul_pos h_ne_zero_1056 (h_mem_894 a)) _
  have h5 : Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 := by
    rw [div_inv_eq_mul]
    have hXY : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ Y := by
      calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a :=
            mul_le_mul hG (pow_le_pow_left₀ adj_101.le h_le_2001 a) (h_mem_894 a).le (pow_pos h_loc_7584 _).le
        _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; congr 1; ring
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ h_mem_2083 (by omega)
        _ ≤ Y := h_le_4983
    calc Real.log ((β * T ^ a) ^ (cH + 1) * T ^ a) ≤ Real.log Y :=
          Real.log_le_log (mul_pos hne_106 (h_mem_894 a)) hXY
      _ ≤ (n : ℝ) * Real.log Y := le_mul_of_one_le_left (Real.log_nonneg hY) (by exact_mod_cast hn)
      _ ≤ T := h_loc_24771
      _ ≤ T ^ 20 := le_self_pow₀ pol_110 (by norm_num)
  have hQ : ∀ Q : ℝ, 0 ≤ Q → Q ≤ T ^ 200 → Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ exists_continuous_polynomial_divided_difference := by
    intro Q h_ne_zero_368 hQ
    calc Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ 200 * (β * T) ^ (aH + a) :=
          mul_le_mul (hQ.trans (pow_le_pow_left₀ adj_101.le h_le_2001 200)) hG hne_106.le (pow_pos h_loc_7584 _).le
      _ = (β * T) ^ exists_continuous_polynomial_divided_difference := by rw [← pow_add, h_diff_20]; congr 1; omega
  have hS : ∀ x : ℝ, 0 ≤ x → x ≤ 3 * T ^ 2 → 50 * extension_set_of_finset * x ^ 2 * T ^ 20 ≤ T ^ 27 := by
    intro x hx0 hx
    have hx2 : x ^ 2 ≤ (3 * T ^ 2) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    calc 50 * extension_set_of_finset * x ^ 2 * T ^ 20 ≤ 50 * T * (3 * T ^ 2) ^ 2 * T ^ 20 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left extension_size_le (by norm_num)) hx2 (sq_nonneg x) (by linarith))
            (h_mem_894 20).le
      _ = 450 * T ^ 25 := by ring
      _ ≤ T ^ 2 * T ^ 25 := mul_le_mul_of_nonneg_right (by linarith) (h_mem_894 25).le
      _ = T ^ 27 := by ring
  have hB0 : ∀ x : ℝ, 0 ≤ 50 * extension_set_of_finset * x ^ 2 * T ^ 20 := fun x =>
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg x)) (h_mem_894 20).le
  have abv_100 : 50 * extension_set_of_finset * (((R : ℝ) + 1) * d) ^ 2 * T ^ 20 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ exists_continuous_polynomial_divided_difference :=
    hQ _ (hB0 _) ((hS _ hP0 (by linarith)).trans (pow_le_pow_right₀ pol_110 (by norm_num)))
  have h7 : (50 * extension_set_of_finset * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 * (β * T ^ a) ^ (cH + 1) ≤
      (β * T) ^ exists_continuous_polynomial_divided_difference := by
    refine hQ _ (sq_nonneg _) ?_
    calc (50 * extension_set_of_finset * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 ≤ (T ^ 27) ^ 2 :=
          pow_le_pow_left₀ (hB0 _) (hS _ (by linarith) (by linarith)) 2
      _ = T ^ 54 := by ring
      _ ≤ T ^ 200 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h_loc_9582 : 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 := by
    have h_loc_13445 : (R : ℝ) * d ≤ 2 * T ^ 2 := by
      calc (R : ℝ) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd has_matrix_derivative_at_ratio (by linarith)
        _ = 2 * T ^ 2 := by ring
    have hnum : 1600 * ((R : ℝ) * d) * T ^ 2 ≤ T ^ a := by
      calc 1600 * ((R : ℝ) * d) * T ^ 2 ≤ 1600 * (2 * T ^ 2) * T ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_13445 (by norm_num)) (h_mem_894 2).le
        _ = 3200 * T ^ 4 := by ring
        _ ≤ T ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (h_mem_894 4).le
        _ = T ^ 6 := by ring
        _ ≤ T ^ a := pow_le_pow_right₀ pol_110 (by omega)
    calc 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T = 1600 * ((R : ℝ) * d) * T ^ 2 / T ^ a := by
          ring
      _ ≤ 1 := (div_le_one (h_mem_894 a)).2 hnum
  have h_loc_102 : 100 * d ^ 2 * (T ^ (20 * has_scaled_derivative_denominators))⁻¹ * √(T ^ 20) ≤ 1 / (4 * T) := by
    have hs : √(T ^ 20) = T ^ 10 := by
      rw [show T ^ 20 = (T ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (h_mem_894 10).le
    have has_deriv_at_linear_mul_difference : d ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ has_matrix_derivative_at_ratio hd 2
    have h_loc_8657 : T ^ 15 ≤ T ^ (20 * has_scaled_derivative_denominators) := pow_le_pow_right₀ pol_110 (by omega)
    rw [hs]
    calc 100 * d ^ 2 * (T ^ (20 * has_scaled_derivative_denominators))⁻¹ * T ^ 10 = 100 * d ^ 2 * T ^ 10 / T ^ (20 * has_scaled_derivative_denominators) := by ring
      _ ≤ 1 / (4 * T) := by
        rw [div_le_div_iff₀ (h_mem_894 _) (by linarith)]
        calc 100 * d ^ 2 * T ^ 10 * (4 * T) = 400 * (d ^ 2 * T ^ 11) := by ring
          _ ≤ 400 * (T ^ 2 * T ^ 11) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right has_deriv_at_linear_mul_difference (h_mem_894 11).le) (by norm_num)
          _ = 400 * T ^ 13 := by ring
          _ ≤ T ^ 2 * T ^ 13 := mul_le_mul_of_nonneg_right (by linarith) (h_mem_894 13).le
          _ = T ^ 15 := by ring
          _ ≤ 1 * T ^ (20 * has_scaled_derivative_denominators) := by rw [one_mul]; exact h_loc_8657
  have hlo_156 : (T ^ (20 * has_scaled_derivative_denominators))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
    rw [← pow_mul]; exact inv_anti₀ (h_mem_894 _) (pow_le_pow_right₀ pol_110 (by omega))
  exact ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hlo_156⟩

end com_125.Field.Quantitative_1.GaloisFamily
