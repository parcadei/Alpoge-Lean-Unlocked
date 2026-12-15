import P.ShiftedPolynomialRelations_M75211

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module w_arith.AllDegreesForm_1

private lemma six_lt_exp_two : (6 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

private lemma log_six_lt_two : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr six_lt_exp_two

private lemma log_four_lt_two : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [six_lt_exp_two])

private lemma degree_pos_of_tuple_ne_zero (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma log_discriminant_nonneg_3 (F : Type) [Field F] [NumberField F] : 0 ≤ log_discriminant F := by
  unfold log_discriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

private lemma field_height_constant_eq (F : Type) [Field F] [NumberField F] :
    number_field_height_constant_1 F = Real.log 6 + 2 * Real.log (finrank ℚ F) + log_discriminant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by linarith [degree_pos_of_tuple_ne_zero F]
  unfold number_field_height_constant_1 degree_exponential_bound
  have e : (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F) := by ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring

theorem number_field_degree_condition_holds_2 : shifted_polynomial_field_degree_condition := by
  intro F _ _
  have hd := degree_pos_of_tuple_ne_zero F
  have hL := log_discriminant_nonneg_3 F
  have h_le_6383 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have height_bound_prod : 0 ≤ Real.log (finrank ℚ F) * log_discriminant F := mul_nonneg h_le_6383 hL
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · unfold degree_exponential_bound
    have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp hL
    nlinarith
  · rw [field_height_constant_eq]
    unfold number_field_rank_parameter
    nlinarith [log_six_lt_two]
  · unfold number_field_rank_parameter
    nlinarith
  · intro q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have tangent_size_one_of_height_axioms : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hle : 2 * ((finrank ℚ F : ℝ) + q + 1) ≤ 4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1) := by nlinarith
    have hpos : (0 : ℝ) < 2 * ((finrank ℚ F : ℝ) + q + 1) := by linarith
    calc Real.log (2 * ((finrank ℚ F : ℝ) + q + 1))
        ≤ Real.log (4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (finrank ℚ F) + Real.log ((q : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) tangent_size_one_of_height_axioms.ne', Real.log_mul (by norm_num) (by linarith)]
      _ ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) := by
        nlinarith [log_four_lt_two, mul_nonneg h_le_6383 hlq]

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
