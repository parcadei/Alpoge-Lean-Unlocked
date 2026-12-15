module
public import P.PolynomialEstimateOfPrimeIdeal_M04309

@[expose] public section

namespace w_arith.Roth_1
open MvPolynomial

private theorem degree_growth_bound_spec_1 {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : degree_growth_condition_with_real_parameter (degree_growth_bound_3 d t) d (2 + 5 / (6 * ((t : ℝ) + 1))) := by
  unfold degree_growth_condition_with_real_parameter
  have pol_110 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have adj_101 : (t : ℝ) + 1 ≠ 0 := by linarith
  have prime_bound_le : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have h_loc_2128 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at prime_bound_le h_loc_2128 ⊢
  have h_loc_8506 : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have tan_101 : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have h_le_8669 : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have h_loc_10886 : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [h_loc_10886, le_div_iff₀ (by positivity)]
    nlinarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have intertwine_transformed_operator : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h_loc_23855 : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have projection_intertwines_matrix : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) := pow_le_pow_left₀ tan_101 parabolic_lie_automorphism_exp_of_nilpotent_ad _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [h_loc_23855]; linarith)
      _ ≤ 1 / 2 := intertwine_transformed_operator
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : degree_growth_bound_3 d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold degree_growth_bound_3
    ring
  have hpn : (1 - x) ^ degree_growth_bound_3 d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ degree_growth_bound_3 d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one tan_101 (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg tan_101 _) projection_intertwines_matrix _
  have exists_normalized_moment_derivative : (d : ℝ) * (1 - x) ^ degree_growth_bound_3 d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ degree_growth_bound_3 d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ degree_growth_bound_3 d t * (1 - x) ^ degree_growth_bound_3 d t)
      = ((2 + δ) ^ 2) ^ degree_growth_bound_3 d t * ((d : ℝ) * (1 - x) ^ degree_growth_bound_3 d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ degree_growth_bound_3 d t * 1 := mul_le_mul_of_nonneg_left exists_normalized_moment_derivative (by positivity)
    _ = ((2 + δ) ^ 2) ^ degree_growth_bound_3 d t := mul_one _

private theorem degree_correction_eq (d t : ℕ) :
    (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 2 * (1 / (((unary_polynomial_degree_bound t : ℕ) : ℝ) + 1)) =
      (d : ℝ) - 2 - 2 * (1 / (2 * ((t : ℝ) + 1))) := by
  unfold unary_polynomial_degree_bound
  push_cast
  have hT : (t : ℝ) + 1 ≠ 0 := by positivity
  have hT' : 12 * (t : ℝ) + 11 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem multivariate_polynomial_estimate : degree_growth_condition_7 := by
  intro C hT hS
  refine ⟨fun d t hd F hF => ?_, fun d t hd F hF => ?_⟩
  · unfold binary_form_size_condition
    intro x y hxy eva_108 hC
    have h := hT (degree_growth_bound_3 d t) d (unary_polynomial_degree_bound t) (by unfold degree_growth_bound_3; omega) hd _
      (Or.inl (degree_growth_bound_spec_1 (by omega) t)) F hF x y hxy eva_108 hC
    rw [← degree_correction_eq d t]
    exact h
  · unfold ridout_polynomial_bound
    intro S hSp x y hxy eva_108 hC
    have h := hS (degree_growth_bound_3 d t) d (unary_polynomial_degree_bound t) (by unfold degree_growth_bound_3; omega) hd _
      (Or.inl (degree_growth_bound_spec_1 (by omega) t)) F hF S hSp x y hxy eva_108 hC
    rw [← degree_correction_eq d t]
    exact h

end w_arith.Roth_1
