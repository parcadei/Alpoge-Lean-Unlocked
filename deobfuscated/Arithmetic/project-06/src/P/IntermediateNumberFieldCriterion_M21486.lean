import P.ProjectiveImageCriterion_M41258
import P.ExistsQuarticDuplicationMatrix_M89794
import P.LogDegreeBoundLeTwiceHeight_M31947
import P.OneLeLogarithmicFieldHeight_M39189
import P.HouseZero_M69078

namespace w_arith.IntegralPoints_1.AllDegrees_1
open NumberField AllDegreesForm_1 MvPolynomial

theorem intermediate_number_field_criterion : intermediate_number_field_condition_2 := by
  intro δ K _ _ i G H Ω _ _ x y hδ hH hgen
  classical
  obtain ⟨m, z, hm0, -, hz⟩ := finite_place_condition_holds_3 K _ G.support fun local_congruence_of_intertwining => G.coeff local_congruence_of_intertwining
  have h_ne_zero_173 : 0 ≤ H := (D.CommonModulusApproximation_1.abc_height_nonnegative _).trans (hH 0)
  have hf : 1 ≤ logarithmic_field_height K := one_le_logarithmic_field_height
  have h1 : (1 : ℝ) ≤ ((δ : ℝ) + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg δ))
  have hsum : ∑ local_congruence_of_intertwining ∈ G.support, AbcStatement_1.ht (G.coeff local_congruence_of_intertwining) ≤ ((δ : ℝ) + 1) ^ 2 * H := by
    refine (Finset.sum_le_card_nsmul _ _ H fun local_congruence_of_intertwining _ => hH local_congruence_of_intertwining).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast IntegralPoints_1.intermediate_number_field_condition_2.binary_support_card_le_sq G hδ) h_ne_zero_173
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ local_congruence_of_intertwining, (∑ n ∈ G.support, monomial n (z n)).coeff local_congruence_of_intertwining = if local_congruence_of_intertwining ∈ G.support then z local_congruence_of_intertwining else 0 := fun local_congruence_of_intertwining => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  refine IntegralPoints_1.intermediate_number_field_condition_2.exists_quartic_duplication_matrix δ K i G Ω x y 1 le_rfl (H + logarithmic_field_height K - 1) (by linarith) _ ?_ m hm0
    (∑ n ∈ G.support, monomial n (z n)) (MvPolynomial.ext _ _ fun local_congruence_of_intertwining => ?_) (fun local_congruence_of_intertwining => ?_) hδ hgen
  · rw [Nat.cast_one, mul_one, sub_add_cancel]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) δ]) (by norm_num))
      (by linarith)
  · rw [coeff_map, coeff_C_mul, co_mul_vec_eq_map_of_real_mul_vec]
    split_ifs with h
    · exact (hz local_congruence_of_intertwining h).1
    · rw [notMem_support_iff.1 h, map_zero, mul_zero]
  · rw [co_mul_vec_eq_map_of_real_mul_vec, Nat.cast_one, mul_one, sub_add_cancel]
    have h2 := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hf)
    have h3 := mul_nonneg (zero_le_one.trans h1) h_ne_zero_173
    split_ifs with h
    · exact (hz local_congruence_of_intertwining h).2.trans (by linarith)
    · simp only [map_zero, D.CommonModulusApproximation_1.house_zero, zero_le_one, max_eq_left, Real.log_one]
      linarith

end w_arith.IntegralPoints_1.AllDegrees_1
