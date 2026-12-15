import P.LogNormLowerBound_M37230
import P.InfinitePlaceLeHouse_M50505
import P.PadicInvNormLeOfDvd_M01568

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField Module w_arith.translated_modular_norm w_arith.F

namespace log_norm_lower_bound

theorem eval_bivariate_zero_one {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : eval_bivariate G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [eval_bivariate, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm eva_108
    have exists_weighted_homogeneous_monic_relation : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply eva_108
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]

theorem log_abs_int_le (s : ℤ) : Real.log |(s : ℝ)| ≤ derivation_finset_prod s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [derivation_finset_prod]
  · have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
    rw [derivation_finset_prod, max_eq_right this]

theorem int_log_eq_log_abs {s : ℤ} (hs : s ≠ 0) : derivation_finset_prod s = Real.log |(s : ℝ)| := by
  have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
  rw [derivation_finset_prod, max_eq_right this]

theorem exists_log_norm_parameters (d q r : ℕ) : ∃ P M : ℝ,
    (combined_polynomial_bound_1 d q r : ℝ) = P + M + integral_degree_bound_5 d ∧
    2 * q * (d + q + 1) + q + 1 + 3 * (d + q + 1) + 1 ≤ P ∧
    (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) + 8 * q ^ 2 ≤ P ∧
    (d : ℝ) ≤ M ∧ (d : ℝ) * r ≤ M ∧ (d : ℝ) * r ^ 4 ≤ M := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have ha : (1 : ℝ) ≤ q + 1 := by linarith
  have hb : (1 : ℝ) ≤ d + q + 2 := by linarith
  have hab : (0 : ℝ) ≤ (q + 1) ^ 3 * (d + q + 2) := by positivity
  have abv_100 : (q + 1 : ℝ) ^ 2 ≤ (q + 1) ^ 3 := pow_le_pow_right₀ ha (by norm_num)
  have h5 : (q + 1 : ℝ) ^ 3 * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hb hab
    nlinarith
  have h1 : 8 * (q : ℝ) ^ 2 + 1 ≤ 8 * (q + 1) ^ 2 := by nlinarith
  have h2 : 2 * (q : ℝ) * (d + q + 1) + q + 1 ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
  have h3 : (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) ≤ 8 * (q + 1) ^ 2 * (2 * (q + 1) * (d + q + 2)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h7 : (q + 1 : ℝ) ^ 2 * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) :=
    mul_le_mul_of_nonneg_right abv_100 (by positivity)
  have h_loc_9582 : (q + 1 : ℝ) ^ 2 ≤ (q + 1) ^ 2 * (d + q + 2) := le_mul_of_one_le_right (by positivity) hb
  have h_loc_102 : (1 : ℝ) ≤ (q + 1) ^ 2 := one_le_pow₀ ha
  have hlo_156 : (d + q + 2 : ℝ) ≤ (q + 1) * (d + q + 2) := le_mul_of_one_le_left (by positivity) ha
  have h_loc_5274 : (q + 1 : ℝ) * (d + q + 2) ≤ (q + 1) ^ 2 * (d + q + 2) := by
    have : (q + 1 : ℝ) ≤ (q + 1) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h_loc_11658 : (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) + 8 * q ^ 2 ≤
      100 * ((q : ℝ) + 1) ^ 3 * ((d : ℝ) + q + 2) ^ 2 := by
    have : 8 * (q + 1 : ℝ) ^ 2 * (2 * (q + 1) * (d + q + 2)) = 16 * ((q + 1) ^ 3 * (d + q + 2)) := by ring
    nlinarith
  have h_loc_20398 : (r : ℝ) ≤ (r + 1) ^ 4 := by
    have h2 : (r + 1 : ℝ) ≤ (r + 1) ^ 4 := by
      calc (r + 1 : ℝ) = (r + 1) ^ 1 := (pow_one _).symm
        _ ≤ (r + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have h_le_1531 : (r : ℝ) ^ 4 ≤ (r + 1) ^ 4 := pow_le_pow_left₀ hr (by linarith) 4
  have hr1 : (1 : ℝ) ≤ (r + 1) ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨100 * ((q : ℝ) + 1) ^ 3 * ((d : ℝ) + q + 2) ^ 2, 100 * (d : ℝ) * ((r : ℝ) + 1) ^ 4, ?_, ?_, h_loc_11658, ?_, ?_,
    ?_⟩
  · unfold combined_polynomial_bound_1
    push_cast
    ring
  · nlinarith [mul_nonneg hq hd, mul_nonneg hq hq]
  · nlinarith [mul_le_mul_of_nonneg_left hr1 hd]
  · nlinarith [mul_le_mul_of_nonneg_left h_loc_20398 hd]
  · nlinarith [mul_le_mul_of_nonneg_left h_le_1531 hd]

end log_norm_lower_bound

open log_norm_lower_bound in
theorem log_norm_lower_bound_holds : log_norm_lower_bound := by
  intro F _ _ q r G B a b R hq hr hB hR hh
  obtain ⟨P, M, hc, hP1, h_loc_11658, first_period_eq, hM1, h_le_5598⟩ := exists_log_norm_parameters (finrank ℚ F) q r
  have hL : 1 ≤ number_field_log_bound F := one_le_number_field_log_bound
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have tan_101 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hbc : (0 : ℝ) ≤ integral_degree_bound_5 (finrank ℚ F) := Nat.cast_nonneg _
  have hn : (0 : ℝ) < finrank ℚ F + q + 1 := by linarith
  have module_condition_of_extension : (0 : ℝ) ≤ q * (finrank ℚ F + q + 1) := mul_nonneg tan_101 hn.le
  have h_loc_24433 : (0 : ℝ) ≤ q ^ 2 * B := mul_nonneg (sq_nonneg _) hB
  have h_le_6417 : (0 : ℝ) ≤ finrank ℚ F * number_field_log_bound F := mul_nonneg hd (by linarith)
  have hP0 : 0 ≤ P := by linarith
  have h_le_4503 : Real.log (2 * (finrank ℚ F + q + 1)) ≤ 2 * (finrank ℚ F + q + 1) :=
    Real.log_le_self (by linarith)
  have h_le_4945 : Real.log (finrank ℚ F + q + 1) ≤ finrank ℚ F + q + 1 := Real.log_le_self hn.le
  have h_loc_3603 : Real.log (q + 1) ≤ q + 1 := Real.log_le_self (by linarith)
  have hE : (q : ℝ) * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1) ≤
      2 * q * (finrank ℚ F + q + 1) + q + 1 := by
    have := mul_le_mul_of_nonneg_left h_le_4503 tan_101
    linarith
  have h_loc_13642 : (8 * (q : ℝ) ^ 2 + 1) * B ≤ (combined_polynomial_bound_1 (finrank ℚ F) q r : ℝ) * B := by
    refine mul_le_mul_of_nonneg_right ?_ hB
    rw [hc]
    have : (0 : ℝ) ≤ (8 * q ^ 2 + 1) * (2 * q * (finrank ℚ F + q + 1) + q) := by positivity
    linarith
  have ho : (combined_polynomial_bound_1 (finrank ℚ F) q r : ℝ) * (number_field_log_bound F + B) =
      P * number_field_log_bound F + M * number_field_log_bound F + integral_degree_bound_5 (finrank ℚ F) * number_field_log_bound F + (combined_polynomial_bound_1 (finrank ℚ F) q r : ℝ) * B := by
    rw [hc]; ring
  have hPL : P ≤ P * number_field_log_bound F := le_mul_of_one_le_right hP0 hL
  have hML : (finrank ℚ F : ℝ) * number_field_log_bound F ≤ M * number_field_log_bound F := mul_le_mul_of_nonneg_right first_period_eq (by linarith)
  have scalar_field_condition : (finrank ℚ F : ℝ) * r * number_field_log_bound F ≤ M * number_field_log_bound F := mul_le_mul_of_nonneg_right hM1 (by linarith)
  have analytic_matrix_condition_20 : (finrank ℚ F : ℝ) * r ^ 4 * number_field_log_bound F ≤ M * number_field_log_bound F := mul_le_mul_of_nonneg_right h_le_5598 (by linarith)
  have h_le_8479 : 0 ≤ (integral_degree_bound_5 (finrank ℚ F) : ℝ) * number_field_log_bound F := mul_nonneg hbc (by linarith)
  have four_mul_sq_le_size : (finrank ℚ F + q + 1 : ℝ) ≤ (finrank ℚ F + q + 1) * number_field_log_bound F := le_mul_of_one_le_right hn.le hL
  have h_loc_1398 : (finrank ℚ F + q + 1 + 1 : ℝ) * number_field_log_bound F ≤ P * number_field_log_bound F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hei_109 : (finrank ℚ F : ℝ) * number_field_log_bound F + Real.log (2 * (finrank ℚ F + q + 1)) <
      (combined_polynomial_bound_1 (finrank ℚ F) q r : ℝ) * (number_field_log_bound F + B) := by
    linarith
  have hnum : R.num ≠ 0 := by
    intro h0
    have hw := hR.height_bound_at_infinite_place (Classical.arbitrary (InfinitePlace F))
    rw [h0] at hw
    simp only [map_zero, Real.log_zero] at hw
    linarith
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, hnum, mul_ne_zero hR.coeff_top_second_var_ne_zero hR.parameters_ne_zero.2.2.2, ?_, ?_, ?_⟩
  ·
    have := hR.coeff i
    linarith
  ·
    rw [int_log_eq_log_abs hR.parameters_ne_zero.1]
    have := mul_le_mul_of_nonneg_left hR.square_corner_bounds_algebra_map hr0
    linarith
  ·
    have := hR.log_abs_le_quartic
    rw [int_log_eq_log_abs hR.parameters_ne_zero.2.1]
    linarith
  ·
    have h1 := hR.log_abs_coefficient_le
    have h2 := hR.log_norm_span_le
    rw [int_log_eq_log_abs hR.parameters_ne_zero.2.2.1]
    linarith
  ·
    have h1 := (integral_extension_condition_holds_2 F (eval_bivariate (R.gram_form_eq_quadratic_of_sum G) 0 1) R.three_pow_degree_threshold_sum).1
    have h2 : lie_hom_of_commutator (eval_bivariate (R.gram_form_eq_quadratic_of_sum G) 0 1) ≤ B + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1) := by
      rw [eval_bivariate_zero_one hR.exists_homogeneous_substitution]
      exact hR.coeff _
    have h3 := hR.finite_set_bound_4
    have h4 : (8 * (q : ℝ) ^ 2 + 1) * (q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)) ≤
        (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (finrank ℚ F + q + 1) + q + 1) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    unfold ShiftedFractionData.shifted_fraction_eval
    linarith
  ·
    have := hR.numerator_height_le
    linarith
  ·
    have := hR.denominator_height_le
    linarith
  ·
    have hsum := sum_log_eq_log_residue_norm R.num hnum
    have h_loc_2456 := sum_place_mult_eq_finrank (F := F)
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * (AbcStatement_1.ht ((a : F) / b) - finrank ℚ F * number_field_log_bound F -
        Real.log (2 * (finrank ℚ F + q + 1))) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (R.num : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hR.height_bound_at_infinite_place w) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, h_loc_2456, hsum] at hle
    have h2 := log_abs_int_le (Algebra.norm ℤ R.num)
    have h3 : (finrank ℚ F : ℝ) * (AbcStatement_1.ht ((a : F) / b) - combined_polynomial_bound_1 (finrank ℚ F) q r * (number_field_log_bound F + B)) ≤
        (finrank ℚ F : ℝ) * (AbcStatement_1.ht ((a : F) / b) - finrank ℚ F * number_field_log_bound F -
          Real.log (2 * (finrank ℚ F + q + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) hd
    unfold log_residue_norm at hle
    linarith

end w_arith.ridout_form_condition
