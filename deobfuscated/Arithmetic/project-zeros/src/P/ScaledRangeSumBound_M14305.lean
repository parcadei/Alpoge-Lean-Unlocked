module
public import Mathlib

@[expose] public section

namespace com_125.Field.Quantitative_1.GaloisMeasures_2

theorem scaled_range_sum_bound {T β bounded_range_condition extension_set_of_finset R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ bounded_range_condition) (h_loc_17465 : bounded_range_condition ≤ T)
    (hc0 : 0 ≤ extension_set_of_finset) (h_loc_6340 : extension_set_of_finset ≤ T) (hR : 1 ≤ R) :
    0 ≤ bounded_range_condition * (β * R) + extension_set_of_finset * bounded_range_condition * (bounded_range_condition * (R + 2)) * Real.log (2 * (bounded_range_condition * (R + 2)) / (T ^ 200)⁻¹) ∧
    bounded_range_condition * (β * R) + extension_set_of_finset * bounded_range_condition * (bounded_range_condition * (R + 2)) * Real.log (2 * (bounded_range_condition * (R + 2)) / (T ^ 200)⁻¹) ≤
      β * (19 * T ^ 204 * R ^ 2) := by
  have adj_101 : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos adj_101 200
  have hA : bounded_range_condition * (R + 2) ≤ 3 * T * R := by nlinarith
  have hA1 : 1 ≤ bounded_range_condition * (R + 2) := by nlinarith
  have hle_124 : 0 ≤ Real.log (2 * (bounded_range_condition * (R + 2)) / (T ^ 200)⁻¹) := by
    rw [div_inv_eq_mul]
    apply Real.log_nonneg
    have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have exh_100 : Real.log (2 * (bounded_range_condition * (R + 2)) / (T ^ 200)⁻¹) ≤ 6 * T ^ 201 * R := by
    rw [div_inv_eq_mul]
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : T ^ 201 = T * T ^ 200 := by ring
    rw [h1]
    have := mul_le_mul_of_nonneg_right hA hS.le
    nlinarith
  set RationalMatrixFamilyBounds := Real.log (2 * (bounded_range_condition * (R + 2)) / (T ^ 200)⁻¹) with h_loc_21703
  have hle_103 : extension_set_of_finset * bounded_range_condition ≤ T * T := mul_le_mul h_loc_6340 h_loc_17465 (by linarith) adj_101.le
  have h_loc_5104 : 0 ≤ extension_set_of_finset * bounded_range_condition := mul_nonneg hc0 (by linarith)
  have h_le_1281 : extension_set_of_finset * bounded_range_condition * (bounded_range_condition * (R + 2)) ≤ T * T * (3 * T * R) :=
    mul_le_mul hle_103 hA (by linarith) (by positivity)
  have h_le_1195 : 0 ≤ extension_set_of_finset * bounded_range_condition * (bounded_range_condition * (R + 2)) := mul_nonneg h_loc_5104 (by linarith)
  have h2 : extension_set_of_finset * bounded_range_condition * (bounded_range_condition * (R + 2)) * RationalMatrixFamilyBounds ≤ T * T * (3 * T * R) * (6 * T ^ 201 * R) :=
    mul_le_mul h_le_1281 exh_100 hle_124 (by positivity)
  have h_le_6587 : 0 ≤ extension_set_of_finset * bounded_range_condition * (bounded_range_condition * (R + 2)) * RationalMatrixFamilyBounds := mul_nonneg h_le_1195 hle_124
  have h3 : bounded_range_condition * (β * R) ≤ T * (β * R) := mul_le_mul_of_nonneg_right h_loc_17465 (by positivity)
  have h_le_6153 : 0 ≤ bounded_range_condition * (β * R) := by positivity
  have e : T * T * (3 * T * R) * (6 * T ^ 201 * R) = 18 * (T ^ 204 * R ^ 2) := by ring
  have h_loc_10516 : T ≤ T ^ 204 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 204 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_loc_4634 : R ≤ R ^ 2 := by nlinarith
  have h4 : T * R ≤ T ^ 204 * R ^ 2 := mul_le_mul h_loc_10516 h_loc_4634 (by linarith) (by positivity)
  have h_loc_24386 : 0 ≤ T ^ 204 * R ^ 2 := by positivity
  have h5 : 18 * (T ^ 204 * R ^ 2) ≤ 18 * (β * (T ^ 204 * R ^ 2)) := by
    have := mul_le_mul_of_nonneg_right hβ h_loc_24386
    linarith
  have abv_100 : T * (β * R) = β * (T * R) := by ring
  have h7 : β * (T * R) ≤ β * (T ^ 204 * R ^ 2) := mul_le_mul_of_nonneg_left h4 (by linarith)
  refine ⟨by linarith, ?_⟩
  have e2 : β * (19 * T ^ 204 * R ^ 2) = β * (T ^ 204 * R ^ 2) + 18 * (β * (T ^ 204 * R ^ 2)) := by ring
  rw [e2]
  linarith

theorem log_bound_of_extension_range {T β bounded_range_condition cartan_type_d_apply extension_set_of_finset R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ bounded_range_condition) (h_loc_17465 : bounded_range_condition ≤ T)
    (has_matrix_derivative_at_ratio : 0 ≤ cartan_type_d_apply) (h_loc_24193 : cartan_type_d_apply ≤ T) (hc0 : 0 ≤ extension_set_of_finset) (h_loc_6340 : extension_set_of_finset ≤ T) (hR : 1 ≤ R) :
    cartan_type_d_apply * (8 * (bounded_range_condition * (R + 2)) * bounded_range_condition ^ 3 * (bounded_range_condition * (β * R) + extension_set_of_finset * bounded_range_condition * (bounded_range_condition * (R + 2)) *
      Real.log (2 * (bounded_range_condition * (R + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ β * (T ^ 1000 * R ^ 3) := by
  obtain ⟨hI0, hI⟩ := scaled_range_sum_bound hT hβ hN1 h_loc_17465 hc0 h_loc_6340 hR
  have adj_101 : 0 < T := by linarith
  have hA : bounded_range_condition * (R + 2) ≤ 3 * T * R := by nlinarith
  have h_ne_zero_861 : 0 ≤ bounded_range_condition * (R + 2) := by nlinarith
  have size_le_theta_pow : bounded_range_condition ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) h_loc_17465 3
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  set I := bounded_range_condition * (β * R) + extension_set_of_finset * bounded_range_condition * (bounded_range_condition * (R + 2)) * Real.log (2 * (bounded_range_condition * (R + 2)) / (T ^ 200)⁻¹) with h_arg_6165
  have h1 : 8 * (bounded_range_condition * (R + 2)) * bounded_range_condition ^ 3 ≤ 8 * (3 * T * R) * T ^ 3 :=
    mul_le_mul (by linarith) size_le_theta_pow (by positivity) (by positivity)
  have hlo_156 : 0 ≤ 8 * (bounded_range_condition * (R + 2)) * bounded_range_condition ^ 3 := mul_nonneg (by linarith) (by positivity)
  have h2 : 8 * (bounded_range_condition * (R + 2)) * bounded_range_condition ^ 3 * I ≤ 8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2)) :=
    mul_le_mul h1 hI hI0 (by positivity)
  have h3 : cartan_type_d_apply * (8 * (bounded_range_condition * (R + 2)) * bounded_range_condition ^ 3 * I) ≤
      T * (8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2))) :=
    mul_le_mul h_loc_24193 h2 (mul_nonneg hlo_156 hI0) adj_101.le
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (T ^ 200) ^ 3)
  refine h4.trans ?_
  have e : T * (8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2))) * (T ^ 200) ^ 3 =
      456 * T ^ 809 * (β * R ^ 3) := by ring
  rw [e]
  have h_loc_24149 : (456 : ℝ) ≤ T ^ 191 := by
    have : T ^ 2 ≤ T ^ 191 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have h5 : 456 * T ^ 809 ≤ T ^ 1000 := by
    have e2 : T ^ 1000 = T ^ 809 * T ^ 191 := by ring
    rw [e2]
    have := mul_le_mul_of_nonneg_left h_loc_24149 (pow_pos adj_101 809).le
    linarith
  have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ β * R ^ 3)
  have spe_100 : β * (T ^ 1000 * R ^ 3) = T ^ 1000 * (β * R ^ 3) := by ring
  rw [spe_100]
  exact this

theorem log_bound_of_coefficient_range {T β bounded_range_condition extension_set_of_finset fin_100 R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ bounded_range_condition) (h_loc_17465 : bounded_range_condition ≤ T)
    (hc0 : 0 ≤ extension_set_of_finset) (h_loc_6340 : extension_set_of_finset ≤ T) (h_le_7560 : 0 ≤ fin_100) (h_measurable_7 : fin_100 ≤ β * T ^ 2) (hR : 1 ≤ R) :
    fin_100 * (bounded_range_condition * (β * R) + extension_set_of_finset * bounded_range_condition * (bounded_range_condition * (R + 2)) *
      Real.log (2 * (bounded_range_condition * (R + 2)) / (T ^ 200)⁻¹)) ≤ β ^ 2 * (T ^ 1000 * R ^ 3) := by
  obtain ⟨hI0, hI⟩ := scaled_range_sum_bound hT hβ hN1 h_loc_17465 hc0 h_loc_6340 hR
  have adj_101 : 0 < T := by linarith
  have h1 := mul_le_mul h_measurable_7 hI hI0 (by positivity)
  refine h1.trans ?_
  have e : β * T ^ 2 * (β * (19 * T ^ 204 * R ^ 2)) = β ^ 2 * (19 * T ^ 206 * R ^ 2) := by ring
  rw [e]
  have h_loc_4145 : 19 * T ^ 206 ≤ T ^ 1000 := by
    have e2 : T ^ 1000 = T ^ 206 * T ^ 794 := by ring
    have : T ^ 2 ≤ T ^ 794 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h' : (19 : ℝ) ≤ T ^ 794 := by nlinarith
    rw [e2]
    have := mul_le_mul_of_nonneg_left h' (pow_pos adj_101 206).le
    linarith
  have h_le_336 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have h2 : 19 * T ^ 206 * R ^ 2 ≤ T ^ 1000 * R ^ 3 :=
    mul_le_mul h_loc_4145 h_le_336 (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem log_scale_parameter_bound_1 {T β bounded_range_condition cartan_type_d_apply extension_set_of_finset Λ : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ bounded_range_condition) (h_loc_17465 : bounded_range_condition ≤ T)
    (has_matrix_derivative_at_ratio : 0 ≤ cartan_type_d_apply) (h_loc_24193 : cartan_type_d_apply ≤ T) (hc0 : 0 ≤ extension_set_of_finset) (h_loc_6340 : extension_set_of_finset ≤ T) (hΛ : (β * T) ^ (3 * cH + 1000) ≤ Λ) :
    cartan_type_d_apply * (8 * (bounded_range_condition * (T ^ cH + 2)) * bounded_range_condition ^ 3 * (bounded_range_condition * (β * T ^ cH) + extension_set_of_finset * bounded_range_condition * (bounded_range_condition * (T ^ cH + 2)) *
      Real.log (2 * (bounded_range_condition * (T ^ cH + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ Λ := by
  have hR : 1 ≤ T ^ cH := one_le_pow₀ (by linarith)
  refine (log_bound_of_extension_range hT hβ hN1 h_loc_17465 has_matrix_derivative_at_ratio h_loc_24193 hc0 h_loc_6340 hR).trans (le_trans ?_ hΛ)
  have adj_101 : 0 < T := by linarith
  have hb : β ≤ β ^ (3 * cH + 1000) := by
    have := pow_le_pow_right₀ hβ (show 1 ≤ 3 * cH + 1000 by omega)
    simpa using this
  have e : (β * T) ^ (3 * cH + 1000) = β ^ (3 * cH + 1000) * (T ^ 1000 * (T ^ cH) ^ 3) := by
    rw [mul_pow, ← pow_mul, pow_add T]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem coefficient_growth_estimate {T β bounded_range_condition extension_set_of_finset fin_100 : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ bounded_range_condition) (h_loc_17465 : bounded_range_condition ≤ T)
    (hc0 : 0 ≤ extension_set_of_finset) (h_loc_6340 : extension_set_of_finset ≤ T) (h_le_7560 : 0 ≤ fin_100) (h_measurable_7 : fin_100 ≤ β * T ^ 2) :
    fin_100 * (bounded_range_condition * (β * T ^ cH) + extension_set_of_finset * bounded_range_condition * (bounded_range_condition * (T ^ cH + 2)) *
      Real.log (2 * (bounded_range_condition * (T ^ cH + 2)) / (T ^ 200)⁻¹)) ≤ (β * T) ^ (3 * cH + 1000) := by
  have hR : 1 ≤ T ^ cH := one_le_pow₀ (by linarith)
  refine (log_bound_of_coefficient_range hT hβ hN1 h_loc_17465 hc0 h_loc_6340 h_le_7560 h_measurable_7 hR).trans ?_
  have adj_101 : 0 < T := by linarith
  have hb : β ^ 2 ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have e : (β * T) ^ (3 * cH + 1000) = β ^ (3 * cH + 1000) * (T ^ 1000 * (T ^ cH) ^ 3) := by
    rw [mul_pow, ← pow_mul, pow_add T]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

end com_125.Field.Quantitative_1.GaloisMeasures_2
