import P.SlopeOneExplicit_M90145
import P.PolynomialHeightLePowTwo_M26741
import P.ModelLiftingPrinciples_M41414
import P.InequalityFixedDegree_M46991

namespace w_arith.Flat.One
open E.finite_set_log_bound w_arith.AllDegreesForm_1.LieFactorIsomorphism ridout_form_condition ridout_form_condition.ValuationOperatorBounds
open triple_place_condition (filtered_model_lift_absorb)
open Tow_100 (filtered_lift_pow)

def logarithmic_growth_bound (t : ℕ) : ℕ :=
  sequence_bound_3 (growth_sequence (order (t + 1)) (7 * count_1 (t + 1))) (residue_degree_eq_finrank_of_surjective (t + 1)) + weighted_norm_parameter_bound t

theorem filtered_lift_log_bound (coeff : has_bounded_discriminant) {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    polynomial_height_bound_2 (order (t + 1)) ≤ 2 ^ (3 * l + 83) ∧ rooted_direction_relation 0 (36 * l + 754) 10 (logarithmic_growth_bound t) := by
  have eval_sum_smul_basis : polynomial_size_bound_add_three 3 = 61 := rfl
  have el : six_mul_shifted_parameter_product 61 3 (t + 1) = l := by rw [six_mul_shifted_parameter_product, ← hl]; ring
  have hr₂ : 2 * marked_ideal_order 3 (t + 1) ≤ l := by rw [marked_ideal_order]; omega
  have hy : 20 ≤ l := by omega
  have D : rooted_direction_relation 0 (36 * l + 754) 0 (weighted_norm_parameter_bound t) :=
    filtered_model_lift_of_le_pow ((coeff t).trans (Nat.pow_le_pow_right two_pos (show _ ≤ 36 * l + 754 by omega)))
  rw [logarithmic_growth_bound, sequence_bound_3, count_1, residue_degree_eq_finrank_of_surjective, order, tuple_height, relation_term_weight, eval_sum_smul_basis, el]
  clear hl el
  generalize marked_ideal_order 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @nat_bound_of_large_parameter 0 l hy
  have n₁ := @nat_bound_of_large_parameter 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, rooted_direction_relation 0 l c x → c ≤ 60 → rooted_direction_relation 0 (2 * l + 60) 0 x := fun h hc => filtered_model_lift_absorb h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : rooted_direction_relation 0 l 0 l := filtered_model_lift_of_le_pow Nat.lt_two_pow_self.le
  have R : rooted_direction_relation 0 l 0 r := L.hei_100 hr
  have m0 : 2 * pow_four_half_size_sub_one 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [pow_four_half_size_sub_one, add_four, pow_succ]
    omega
  have M : rooted_direction_relation 0 l 11 (pow_four_half_size_sub_one 3 l + 1) := (filtered_model_lift_of_le_pow (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * pow_four_half_size_sub_one 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : rooted_direction_relation 0 (2 * l + 60) 0 (polynomial_complexity_bound_9 3 l) := filtered_model_lift_absorb (filtered_lift_pow
    ((((n₀ 2).mul (T.mul (L.add (n₀ (polynomial_size_bound_8 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30) (by decide)) S)
    (by omega)
  have C : rooted_direction_relation 0 l 22 (arithmetic_degree_bound_4 61 l (pow_four_half_size_sub_one 3 l)) := (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : rooted_direction_relation 0 (2 * l + 60) 20 (arithmetic_index_bound (20 * r ^ 2 * arithmetic_degree_bound_4 61 l (pow_four_half_size_sub_one 3 l) + polynomial_complexity_bound_9 3 l)) :=
    ((n₁ 1000).mul (((up (((n₀ 20).mul (R.pow 2)).mul C) (by decide)).add κ).pow 4)).mono (by decide)
  have depth : pow_four_half_size_sub_one 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : 7 * max (10 * r ^ 2) (pow_four_half_size_sub_one 3 l + 1) ≤ 2 ^ (2 * (l + 9) + 6) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    refine (Nat.mul_le_mul (show 7 ≤ 2 ^ 3 by norm_num) (max_le (by rw [pow_add]; omega) depth)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have B := filtered_model_lift_absorb (filtered_model_lift_of_growth (x := l + 9) (by omega) (Nat.succ_pos _) depth shape
    ((filtered_model_lift_absorb Z (by omega)).mono (by decide))) (show _ ≤ 36 * l + 754 by omega)
  have n₂ := @nat_bound_of_large_parameter 0 (36 * l + 754) (by omega)
  exact ⟨(polynomial_height_le_pow_two (Nat.succ_pos _) depth).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((((n₂ 100).mul (filtered_model_lift_absorb Z (by omega))).mul (B.add (n₂ 1))).pow 2).add D).mono (by decide)⟩

theorem explicit_slope_one_bound (coeff : has_bounded_discriminant)
    (h : SlopeOneWith_1 weighted_norm_parameter_bound logarithmic_growth_bound fun t => polynomial_height_bound_2 (order (t + 1))) : SlopeOneExplicit_1 := by
  intro t F _ _ x h₀ h₁
  obtain ⟨e, c⟩ := filtered_lift_log_bound coeff (t := t) rfl
  have one : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have scaled_ball_mean_le_integral : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F :=
    div_nonneg ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm) (Nat.cast_nonneg _)
  have c' : logarithmic_growth_bound t ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) := le_trans c (Nat.pow_le_pow_right two_pos
    (Nat.pow_le_pow_right two_pos (show 36 * (1488 * (t + 2)) + 754 + 10 ≤ _ by omega)))
  exact (h t F x h₀ h₁).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (coeff t)) scaled_ball_mean_le_integral))
    (mul_le_mul (Nat.cast_le.2 c') (pow_le_pow_right₀ one (e.trans (Nat.pow_le_pow_right two_pos (by omega))))
      (pow_nonneg (zero_le_one.trans one) _) (Nat.cast_nonneg _)))

theorem fixed_degree_inequality_of_slope_one (h : SlopeOneExplicit_1) : AllDegreesForm_1.Bounded_1.InequalityFixedDegree_1 := fun t F _ _ x h₀ h₁ => by
  have le : 2 ^ (2 ^ 13 * (t + 2)) ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (le_trans (by omega) Nat.lt_two_pow_self.le)
  refine (h t F x h₀ h₁).trans ?_
  rw [mul_add, ← add_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (div_nonneg
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm) (Nat.cast_nonneg _)))) le_rfl

end w_arith.Flat.One
