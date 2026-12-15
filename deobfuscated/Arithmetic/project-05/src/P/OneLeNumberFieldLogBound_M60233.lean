import P.LogNormLowerBound_M37230

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField Module w_arith.translated_modular_norm w_arith.F

namespace root_height_upper_bound

theorem one_le_number_field_log_bound_1 (F : Type) [Field F] [NumberField F] : 1 ≤ number_field_log_bound F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h
  unfold number_field_log_bound
  linarith

theorem le_combined_polynomial_bound (d q r : ℕ) (hd : 1 ≤ d) :
    3 * q * (d + q + 1) + 3 * q + r * d + 1 ≤ combined_polynomial_bound_1 d q r := by
  have h1 : 3 * q * (d + q + 1) + 3 * q + 1 ≤ 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have hq : q + 1 ≤ (q + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hn : d + q + 2 ≤ (d + q + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
    have : (q + 1) * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := Nat.mul_le_mul hq hn
    nlinarith
  have h2 : r * d ≤ 100 * d * (r + 1) ^ 4 := by
    have : r ≤ (r + 1) ^ 4 := le_trans (Nat.le_succ r) (Nat.le_self_pow (by norm_num) _)
    nlinarith
  unfold combined_polynomial_bound_1
  omega

theorem exists_discriminant_log_bound (d q r : ℕ) (hd : 1 ≤ d) (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) :
    B + q * Real.log (2 * (d + q + 1)) + 2 * Real.log (q + 1) + q * (L + Real.log (d + q + 1)) + r * d * L ≤
      combined_polynomial_bound_1 d q r * (L + B) := by
  have hn : (0 : ℝ) < d + q + 1 := by positivity
  have l1 : Real.log (2 * (d + q + 1)) ≤ 2 * (d + q + 1) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (d + q + 1)); linarith
  have exists_square_decomposition_of_quartic : Real.log (d + q + 1) ≤ d + q + 1 := by
    have := Real.log_le_sub_one_of_pos hn; linarith
  have exi_119 : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < q + 1); linarith
  have hN : ((3 * q * (d + q + 1) + 3 * q + r * d + 1 : ℕ) : ℝ) ≤ combined_polynomial_bound_1 d q r := by
    exact_mod_cast le_combined_polynomial_bound d q r hd
  push_cast at hN
  have hq : (0 : ℝ) ≤ q := by positivity
  have hr : (0 : ℝ) ≤ r := by positivity
  have h_diff_20 : (0 : ℝ) ≤ d := by positivity
  have e1 : q * Real.log (2 * (d + q + 1)) ≤ q * (2 * (d + q + 1)) := mul_le_mul_of_nonneg_left l1 hq
  have e2 : q * Real.log (d + q + 1) ≤ q * (d + q + 1) := mul_le_mul_of_nonneg_left exists_square_decomposition_of_quartic hq
  have spe_100 : (3 * q * (d + q + 1) + 3 * q : ℝ) ≤ (3 * q * (d + q + 1) + 3 * q) * L := by
    have : (0 : ℝ) ≤ 3 * q * (d + q + 1) + 3 * q := by positivity
    nlinarith
  have hP : (0 : ℝ) ≤ 3 * q * (d + q + 1) + 3 * q + r * d := by positivity
  have finite_prime_condition_of_max_valuation_diff : (1 : ℝ) * B ≤ combined_polynomial_bound_1 d q r * B := by
    apply mul_le_mul_of_nonneg_right _ hB; linarith
  have integral_polynomial_hypothesis_of_aux_conditions : (3 * q * (d + q + 1) + 3 * q + r * d : ℝ) * L ≤ combined_polynomial_bound_1 d q r * L := by
    apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
  nlinarith

end root_height_upper_bound

open root_height_upper_bound in
theorem root_height_estimate : root_height_upper_bound := by
  intro h_arg_3976 h_loc_23420 F _ _ q r G B a b R hq hr hB hR _
  have exists_normalized_moment_derivative : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast exists_normalized_moment_derivative
  have hL := one_le_number_field_log_bound_1 F
  have hy := hR.value_ne_zero_iff_is_unit_at
  obtain ⟨lie_103, h_le_6503⟩ := (h_loc_23420 F (R.value_1 G) 0).2.2.2.2.2.1 hy
  have h_loc_5194 : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have h_loc_3603 : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have h_le_4945 : 0 ≤ Real.log ((finrank ℚ F : ℝ) + q + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have hB' : 0 ≤ B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + Real.log (q + 1) := by positivity
  have com_102 := h_arg_3976 F q (R.gram_form_eq_quadratic_of_sum G) _ R.num R.den hR.exists_homogeneous_substitution hB' hR.coeff
  have hmax : max (lie_hom_of_commutator R.num) (lie_hom_of_commutator R.den) ≤
      AbcStatement_1.ht ((a : F) / b) + number_field_log_bound F + Real.log ((finrank ℚ F : ℝ) + q + 1) :=
    max_le hR.numerator_height_le (by linarith [hR.denominator_height_le])
  have hlo_172 : (0 : ℝ) ≤ q := by positivity
  have filter_le_at_top : lie_hom_of_commutator (R.value_1 G) ≤ q * AbcStatement_1.ht ((a : F) / b) +
      (B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + 2 * Real.log (q + 1) +
        q * (number_field_log_bound F + Real.log ((finrank ℚ F : ℝ) + q + 1))) := by
    have := mul_le_mul_of_nonneg_left hmax hlo_172
    have wed_100 : lie_hom_of_commutator (R.value_1 G) ≤ _ := com_102
    nlinarith
  have hlo_101 := exists_discriminant_log_bound (finrank ℚ F) q r exists_normalized_moment_derivative (number_field_log_bound F) B hL hB
  have hA : log_residue_norm (R.value_1 G) / finrank ℚ F ≤ lie_hom_of_commutator (R.value_1 G) := by
    rw [div_le_iff₀ hd]; linarith
  have h_loc_24420 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h_loc_22185 : (r : ℝ) * number_field_log_bound F ≤ r * finrank ℚ F * number_field_log_bound F := by
    have : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast exists_normalized_moment_derivative
    have : (0 : ℝ) ≤ r * number_field_log_bound F := by positivity
    nlinarith
  have hpos : 0 ≤ B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + 2 * Real.log (q + 1) +
      q * (number_field_log_bound F + Real.log ((finrank ℚ F : ℝ) + q + 1)) := by
    have : 0 ≤ number_field_log_bound F := by linarith
    positivity
  have h_loc_9446 : (0 : ℝ) ≤ r * finrank ℚ F * number_field_log_bound F := by
    have : 0 ≤ number_field_log_bound F := by linarith
    positivity
  refine ⟨div_nonneg lie_103 hd.le, by linarith, ?_, ?_⟩
  · calc lie_hom_of_commutator R.beta
        ≤ (lie_hom_of_commutator (R.value_1 G) - log_residue_norm (R.value_1 G) / finrank ℚ F) / r + finrank ℚ F * number_field_log_bound F := hR.beta_bound
      _ = (lie_hom_of_commutator (R.value_1 G) - log_residue_norm (R.value_1 G) / finrank ℚ F + r * (finrank ℚ F * number_field_log_bound F)) / r := by
        rw [add_div _ (r * _ : ℝ), mul_div_cancel_left₀ _ h_loc_24420.ne']
      _ ≤ _ := (div_le_div_iff_of_pos_right h_loc_24420).mpr (by linarith)
  · linarith [hR.zeta_twist_bound]

end w_arith.ridout_form_condition
