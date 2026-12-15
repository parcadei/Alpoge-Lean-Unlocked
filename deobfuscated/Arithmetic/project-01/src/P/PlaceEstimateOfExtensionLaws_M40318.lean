module
public import P.FiniteSupportAndLogSumBound_M60101

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition
open NumberField Module TopologicalSpace w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety

theorem place_estimate_of_extension_laws (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (N N'' : ℕ+) (h_loc_24946 legendre_parameter complex_function_space transformed_component number_field_log_bound specialize_bivariate_coeffs_2 : Place_1 F → ℝ)
    (T : Finset (Place_1 F)) (m g : ℕ) (ε E₀ : ℝ) (hm : 0 < m) (hε : 1 / ((g : ℝ) + 1) ≤ ε)
    (hfK : complex_function_space.support.Finite) (hfA : transformed_component.support.Finite) (hK : ∀ w, |h_loc_24946 w - complex_function_space w| ≤ Real.log (w.bound N))
    (hA : ∀ w, |legendre_parameter w - transformed_component w| ≤ Real.log (w.bound N)) (hD : ∀ w ∈ T, number_field_log_bound w ≤ specialize_bivariate_coeffs_2 w + Real.log (w.bound N))
    (hB : (∑ᶠ w, complex_function_space w) + ∑ w ∈ T, (specialize_bivariate_coeffs_2 w - w.log_residue_norm) ≤ 1 / ((g : ℝ) + 1) * ∑ᶠ w, transformed_component w + E₀)
    (h_le_2504 : -(2 * finrank ℚ F * Real.log (N'' : ℕ)) ≤ m * ∑ᶠ w, transformed_component w) :
    (∑ᶠ w, h_loc_24946 w) + ∑ w ∈ T, (number_field_log_bound w - w.log_residue_norm) ≤
      E₀ + ε * ∑ᶠ w, legendre_parameter w + 2 * finrank ℚ F * ((2 + ε) * Real.log (N : ℕ) + ε * Real.log (N'' : ℕ)) := by
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  set L : ℝ := Real.log (N : ℕ) with h_loc_21268
  set L'' : ℝ := Real.log (N'' : ℕ) with h_arg_8547
  set S : ℝ := ∑ᶠ w, transformed_component w with hS
  have h_lt_325 : 0 ≤ L := Real.log_natCast_nonneg _
  have h_le_4221 : 0 ≤ L'' := Real.log_natCast_nonneg _
  have has_matrix_derivative_at_ratio : 0 ≤ d := Nat.cast_nonneg _
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hKs := (finite_support_and_log_sum_bound hL N h_loc_24946 complex_function_space hfK hK).2
  have hAs := (finite_support_and_log_sum_bound hL N legendre_parameter transformed_component hfA hA).2
  rw [abs_le] at hKs hAs
  have hT : ∑ w ∈ T, (number_field_log_bound w - w.log_residue_norm) ≤ ∑ w ∈ T, (specialize_bivariate_coeffs_2 w - w.log_residue_norm) + 2 * d * L := by
    have h1 : ∑ w ∈ T, (number_field_log_bound w - w.log_residue_norm) ≤ ∑ w ∈ T, ((specialize_bivariate_coeffs_2 w - w.log_residue_norm) + Real.log (w.bound N)) :=
      Finset.sum_le_sum fun w hw => by linarith [hD w hw]
    rw [Finset.sum_add_distrib] at h1
    linarith [sum_log_place_bounds_le hL N T]
  have h_mem_2392 : 1 / ((g : ℝ) + 1) * S ≤ ε * S + 2 * ε * d * L'' := by
    rcases le_or_gt 0 S with h0 | h0
    · have : 0 ≤ 2 * ε * d * L'' := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hε h0]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h_loc_8925 : (m : ℝ) * S ≤ S := by nlinarith
      have hneg : 1 / ((g : ℝ) + 1) * S < 0 := mul_neg_of_pos_of_neg (by positivity) h0
      have : -(2 * d * L'') ≤ S := le_trans h_le_2504 h_loc_8925
      nlinarith [mul_le_mul_of_nonneg_left this hε0.le]
  have h_le_1032 : ε * S ≤ ε * ∑ᶠ w, legendre_parameter w + 2 * ε * d * L := by
    nlinarith [mul_le_mul_of_nonneg_left (show S ≤ ∑ᶠ w, legendre_parameter w + 2 * d * L by linarith) hε0.le]
  nlinarith

end w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition
