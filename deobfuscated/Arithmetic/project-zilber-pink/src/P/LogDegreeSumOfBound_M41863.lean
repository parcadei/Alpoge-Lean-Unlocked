import P.ShiftedPolynomialRelations_M75211

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module w_arith.AllDegreesForm_1

namespace log_degree_sum_bound

private lemma log_succ_le_fifth_power (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have exh_100 : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

end log_degree_sum_bound

theorem log_degree_sum_of_bound (hC : shifted_polynomial_field_degree_condition) : log_degree_sum_bound := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, exh_100⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_diff_61 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := log_degree_sum_bound.log_succ_le_fifth_power q r hr
  have rational_function_derivation_identity : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      number_field_rank_parameter F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold number_field_rank_parameter
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have rat_func_derivation_identity : number_field_rank_parameter F * (2 + Real.log ((q : ℝ) + 1)) ≤ number_field_rank_parameter F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : number_field_rank_parameter F * (100 * ((q : ℝ) + r) ^ 5) ≤ number_field_height_bound_3 q r F H := by
    unfold number_field_height_bound_3
    rw [show (1 + Real.log (finrank ℚ F) + log_discriminant F) = number_field_rank_parameter F from rfl]
    nlinarith
  exact (exh_100 q).trans (rational_function_derivation_identity.trans (rat_func_derivation_identity.trans step3))

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
