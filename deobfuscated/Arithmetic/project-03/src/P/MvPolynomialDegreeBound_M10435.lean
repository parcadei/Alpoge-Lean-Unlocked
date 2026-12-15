module
public import P.PolynomialEstimateOfPrimeIdeal_M04309

@[expose] public section

namespace w_arith.Roth_1

theorem mv_polynomial_degree_bound : polynomial_elimination_condition_16 := by
  intro d K e t₀ k κ β η s L M root_system_element G polynomial_height_condition_holds_8 hs h_arg_2428 h_le_2958 h_loc_22427 hL h_arg_11077 hM ht₀ h_arg_9723 hlu hG hκ
  have h_loc_522 : (0 : ℝ) < (K : ℝ) + e := by exact_mod_cast polynomial_height_condition_holds_8
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have ht : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have adj_101 : (0 : ℝ) ≤ (t₀ : ℝ) - 2 := by linarith
  have h_loc_1240 : ((K : ℝ) + e) * s = 1 := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have h_loc_12435 : (K : ℝ) * η ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h_loc_22427 hK0, mul_nonneg he0 hs0]
  have weight_difference_bound : 0 ≤ -((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
      ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k := by
    nlinarith [mul_nonneg adj_101 (mul_nonneg hs0 has_matrix_derivative_at_ratio), sub_nonneg.2 hM, mul_nonneg adj_101 (sub_nonneg.2 h_le_2958)]
  have h_loc_2213 : (1 + s) * ((K : ℝ) + e) * L = ((K : ℝ) + e + 1) * L := by linear_combination L * h_loc_1240
  have h_le_8718 : (K : ℝ) * ((1 - η) * L) ≤ K * root_system_element := mul_le_mul_of_nonneg_left hlu hK0
  have hG' : ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L) ≤ ((t₀ : ℝ) - 2) * G :=
    mul_le_mul_of_nonneg_left hG adj_101
  have key : (K : ℝ) * root_system_element + ((t₀ : ℝ) - 2) * G - ((1 + s) * ((K : ℝ) + e) * L -
      ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k) =
      L * (-((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
        ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k) +
      ((K : ℝ) * root_system_element - K * ((1 - η) * L)) + (((t₀ : ℝ) - 2) * G - ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L)) +
      (((K : ℝ) + e + 1) * L - (1 + s) * ((K : ℝ) + e) * L) := by
    ring
  nlinarith [mul_nonneg hL weight_difference_bound]

end w_arith.Roth_1
