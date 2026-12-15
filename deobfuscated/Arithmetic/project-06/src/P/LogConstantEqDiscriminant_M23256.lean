import P.NumberFieldPolynomialCondition_M01500

open NumberField Module
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

namespace ArithmeticValuations

theorem log_constant_eq_discriminant (F : Type) [Field F] [NumberField F] :
    Real.log (twice_degree_sq_mul_exp_log_discriminant F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + log_discriminant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold twice_degree_sq_mul_exp_log_discriminant
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem number_field_constant_pos (F : Type) [Field F] [NumberField F] : 0 < twice_degree_sq_mul_exp_log_discriminant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold twice_degree_sq_mul_exp_log_discriminant
  positivity

end ArithmeticValuations

open ArithmeticValuations in
theorem number_field_log_bound_of_vojta (h : dedekind_factorial_bound_context_condition) : number_field_logarithmic_bounds := by
  intro F _ _ B k J hk blo_104
  obtain ⟨hb, hmono, -, hei_109, -⟩ := h F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (polynomial_complexity_step k) := Nat.cast_nonneg _
  have hq : (degree_bound_of_function B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (polynomial_complexity_step k) + 1) := by
    simp only [degree_bound_of_function, polynomial_complexity_step]
    push_cast
    ring
  have tangent_size_one_of_height_axioms : 100 * ((B (polynomial_complexity_step k) : ℝ) + 1) ≤ degree_bound_of_function B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (polynomial_complexity_step k) : ℝ) + 1) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have rat_norm_inv_two_le_one : 100 * (k : ℝ) ≤ degree_bound_of_function B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have h_loc_3705 : 1 ≤ degree_bound_of_function B k := by
    have : (1 : ℝ) ≤ degree_bound_of_function B k := by linarith
    exact_mod_cast this
  have h_loc_9989 := hei_109 (degree_bound_of_function B k) 1 h_loc_3705
  rw [pow_one] at h_loc_9989
  have hab : 0 ≤ Real.log (finrank ℚ F) * log_discriminant F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + log_discriminant F ≤ (1 + Real.log (finrank ℚ F) + log_discriminant F) := by
    nlinarith
  have h_loc_17231 : (degree_bound_of_function B k : ℝ) * (1 + Real.log (finrank ℚ F) + log_discriminant F) ≤ J := by
    linarith
  have h_loc_3991 : 100 * (1 + Real.log (finrank ℚ F) + log_discriminant F) ≤
      (degree_bound_of_function B k : ℝ) * (1 + Real.log (finrank ℚ F) + log_discriminant F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_loc_16021 : 0 < J := by linarith
  have hμ := number_field_constant_pos F
  have h_loc_5018 := log_constant_eq_discriminant F
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_le_2832 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) ≤ 10 * (1 + Real.log (finrank ℚ F) + log_discriminant F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have coefficient_norm_4 : Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) ≤ 9 * (1 + Real.log (finrank ℚ F) + log_discriminant F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, h_loc_16021, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (log_discriminant F) := Real.one_le_exp hb
    unfold twice_degree_sq_mul_exp_log_discriminant
    nlinarith
  · have hle : B (polynomial_complexity_step k) ≤ degree_bound_of_function B k := by
      have : (B (polynomial_complexity_step k) : ℝ) ≤ degree_bound_of_function B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (polynomial_complexity_step k) : ℝ) * (1 + Real.log (finrank ℚ F) + log_discriminant F) ≤
        (degree_bound_of_function B k : ℝ) * (1 + Real.log (finrank ℚ F) + log_discriminant F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + log_discriminant F) ≤
        (degree_bound_of_function B k : ℝ) * (1 + Real.log (finrank ℚ F) + log_discriminant F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
