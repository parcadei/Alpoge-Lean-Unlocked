import P.FiniteSetLogBound_M62387
import P.FilteredLiftPow_M91305

namespace w_arith.Tow_100
open E translated_modular_norm E.finite_set_log_bound

theorem modular_index_le_two_pow (n : ℕ) : modular_index_bound 2000 n ≤ 2 ^ (12 * n + 48) := by
  have hP : n < 2 ^ n := Nat.lt_two_pow_self
  have hQ : 1755 ^ n ≤ 2 ^ (11 * n) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
  have hPQ : 2 ^ n ≤ 2 ^ (11 * n) := Nat.pow_le_pow_right two_pos (by omega)
  have hP1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have e : 2 ^ (12 * n + 48) = 2 ^ 48 * (2 ^ n * 2 ^ (11 * n)) := by ring
  have hm : max (max n 10) 2000 ≤ n + 2000 := by omega
  have hB : auxiliary_coefficient_bound 2000 n ≤ 2023 * 2 ^ (11 * n) := by unfold auxiliary_coefficient_bound mem_sup_multiples_iff; omega
  have hC : prime_level_bound 2000 n ≤ auxiliary_coefficient_bound 2000 n * bounded_projection_weight n + (100 * n + 610) := by unfold prime_level_bound; omega
  unfold modular_index_bound
  rw [e]
  have hc : bounded_projection_weight n = 1729 * 2 ^ n := rfl
  rw [hc] at hC ⊢
  generalize auxiliary_coefficient_bound 2000 n = B at *
  generalize 2 ^ n = P at *
  generalize 2 ^ (11 * n) = Q at *
  nlinarith

variable {y : ℕ} (hy : 20 ≤ y)
include hy

theorem filtered_lift_modular_index_sq {a : ℕ} (ha : a ≤ 2 ^ y) : rooted_direction_relation 0 y 6 (200 * modular_index_bound 2000 a ^ 2) := by
  have h1 : 200 * modular_index_bound 2000 a ^ 2 ≤ 2 ^ (24 * a + 104) := by
    calc 200 * modular_index_bound 2000 a ^ 2 ≤ 2 ^ 8 * (2 ^ (12 * a + 48)) ^ 2 := 
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (modular_index_le_two_pow a) 2)
      _ = 2 ^ (24 * a + 104) := by ring
  have h_le_6587 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
  have e : 2 ^ (y + 6) = 64 * 2 ^ y := by ring
  have h2 : 24 * a + 104 ≤ 2 ^ (y + 6) := by omega
  exact h1.trans (Nat.pow_le_pow_right two_pos h2)

theorem filtered_lift_three_pow {a : ℕ} (ha : a ^ 2 ≤ 2 ^ y) : rooted_direction_relation 0 y 3 (3 ^ (a ^ 2 + a + 8)) := by
  have h1 : 3 ^ (a ^ 2 + a + 8) ≤ 2 ^ (2 * (a ^ 2 + a + 8)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have h_le_6587 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
  have e : 2 ^ (y + 3) = 8 * 2 ^ y := by ring
  have idempotent_1 : a ≤ a ^ 2 := by nlinarith
  have h2 : 2 * (a ^ 2 + a + 8) ≤ 2 ^ (y + 3) := by omega
  exact h1.trans (Nat.pow_le_pow_right two_pos h2)

theorem filtered_lift_log_card_bound {a k : ℕ} (ha : a ^ 2 ≤ 2 ^ y) (hk : rooted_direction_relation 1 y 0 k) :
    rooted_direction_relation 1 y 6 (log_card_bound a k) := by
  have n := @nat_bound_of_large_parameter 1 y hy
  unfold log_card_bound
  exact ((((n 2).mul hk).add (n 2)).compare_scaled_points (filtered_lift_three_pow hy ha)).mono (c' := 6) (by decide)

theorem filtered_lift_comparison_constant {a K : ℕ} (ha : a ≤ 2 ^ y) (hK : rooted_direction_relation 1 y 0 K) : rooted_direction_relation 1 y 80 (ConstantFamily_1.comparisonConstant_1 (a ^ 2) a K) := by
  have n₀ := @nat_bound_of_large_parameter 0 y hy
  have n := @nat_bound_of_large_parameter 1 y hy
  have A : rooted_direction_relation 0 y 0 a := filtered_model_lift_of_le_pow ha
  have b₀ := A.pow 2
  have b := b₀.up
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).compare_scaled_points b₀)).mul hK).add (n 1)))).mono (c' := 20) (by decide)
  have Ab := (((n 4).mul A.up).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).compare_scaled_points ((n₀ 25).add b₀)).mul (E.compare_scaled_points (b₀.add (n₀ 2)))).compare_scaled_points ((n₀ 8).mul (A.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul A.up).mul H).mul b).mul (E.pow 3)).mul (Ab.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul A.up).mul (E.pow 3)).mul Ab).mul (Y.compare_scaled_points ((n₀ 2).mul b₀))).add (n 100)).mono
    (by decide)

theorem filtered_lift_exponential_bound {a m : ℕ} (ha : a ≤ 2 ^ y) (hm : rooted_direction_relation 1 y 0 m) : rooted_direction_relation 1 y 8 (RationalUltrascale.exponential_growth_index_2 a m) := by
  have n := @nat_bound_of_large_parameter 1 y hy
  unfold RationalUltrascale.exponential_growth_index_2
  exact (((n 100).mul (hm.pow 3)).compare_scaled_points (filtered_lift_modular_index_sq hy ha)).mono (c' := 8) (by decide)

theorem filtered_lift_polynomial_bound_1 {a k : ℕ} (ha : a ≤ 2 ^ y) (hk : rooted_direction_relation 1 y 0 k) : rooted_direction_relation 1 y 96 (RationalUltrascale.exponential_growth_index_of_comparison a k) := by
  have n := @nat_bound_of_large_parameter 1 y hy
  have K := ((n 20).mul (hk.pow 4)).mono (c' := 6) (by decide)
  have D := (filtered_lift_comparison_constant (le_add_right hy) (ha.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right y 6)))
    K.prime_condition_change_point).filtered_model_lift_add
  have m := (((n 2).mul hk).mul D).mono (c' := 88) (by decide)
  have P := (filtered_lift_exponential_bound (le_add_right hy) (ha.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right y 88)))
    m.prime_condition_change_point).filtered_model_lift_add
  unfold RationalUltrascale.exponential_growth_index_of_comparison
  exact P.mono (by decide)

theorem filtered_lift_prime_level_bound {a k : ℕ} (ha : a ^ 2 ≤ 2 ^ y) (hk : rooted_direction_relation 1 y 0 k) :
    rooted_direction_relation 1 y 106 (prime_level_bound_of_quaternary_bound RationalUltrascale.exponential_growth_index_of_comparison a k) := by
  have n := @nat_bound_of_large_parameter 1 y hy
  have T := filtered_lift_log_card_bound hy ha hk
  have h5 : 5 * a ^ 2 ≤ 2 ^ (y + 6) := by
    have e : 2 ^ (y + 6) = 64 * 2 ^ y := by ring
    omega
  have M := (filtered_lift_polynomial_bound_1 (le_add_right hy) h5 T.prime_condition_change_point).filtered_model_lift_add
  unfold prime_level_bound_of_quaternary_bound
  exact ((M.add (n 1)).mul T).mono (by decide)

theorem filtered_model_lift_prime_residue {a k : ℕ} (ha : a ^ 4 ≤ 2 ^ y) (hk : rooted_direction_relation 1 y 0 k) : rooted_direction_relation 1 y 122 (prime_residue_bound_of_binary_bound a k) := by
  have n := @nat_bound_of_large_parameter 1 y hy
  have K := ((n 1000).mul (hk.pow 8)).mono (c' := 10) (by decide)
  have abv_100 : (6 * a ^ 2) ^ 2 ≤ 2 ^ (y + 10) := by
    have e : (6 * a ^ 2) ^ 2 = 36 * (a ^ 2 * a ^ 2) := by ring
    have finite_prime_condition_of_max_valuation_diff : a ^ 4 = a ^ 2 * a ^ 2 := by ring
    have h_le_6587 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
    have e' : 2 ^ (y + 10) = 1024 * 2 ^ y := by ring
    rw [e, e']
    rw [finite_prime_condition_of_max_valuation_diff] at ha
    linarith
  have L := (filtered_lift_prime_level_bound (le_add_right hy) abv_100 K.prime_condition_change_point).filtered_model_lift_add
  have A := ((n (10 ^ 4)).mul (hk.pow 8)).mono (c' := 10) (by decide)
  have B := ((A.mul (L.add (n 1))).pow 2).mono (c' := 122) (by decide)
  exact B

omit hy in
theorem finite_log_bound_iterate_jump (h : level_growth_condition_1) : finite_set_log_bound := by
  intro d t
  obtain ⟨-, hs, -, int_109⟩ := h d t
  obtain ⟨y, specialize_coefficients⟩ : ∃ y, y = 4 * height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t + 32 := ⟨_, rfl⟩
  have el : height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t = 8800 * (2 ^ d * (t + 2)) := by rw [height_one_prime_weight, ValuationOperatorBounds.analytic_membership_constant_eq]; ring
  have eval_append_rename_right : height_degree_bound_3 d t = 88 * (2 ^ d * (t + 2)) := by rw [height_degree_bound_3]; ring
  have hP : 2 ^ d ≤ 2 ^ d * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdP : d < 2 ^ d := Nat.lt_two_pow_self
  have hy : 20 ≤ y := by omega
  have h_loc_8379 : 2 ^ (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t + 11) ≤ 2 ^ y := Nat.pow_le_pow_right two_pos (by omega)
  have hll : height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t < 2 ^ (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t + 11) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have h_le_1065 : affine_chart_of_stalk_condition d t ^ 4 ≤ 2 ^ y := by
    calc affine_chart_of_stalk_condition d t ^ 4 ≤ (2 ^ (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t + 8)) ^ 4 := Nat.pow_le_pow_left hs 4
      _ = 2 ^ (4 * height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t + 32) := by ring
      _ = 2 ^ y := by rw [specialize_coefficients]
  have h_loc_9582 : 8 * affine_chart_of_stalk_condition d t ≤ 2 ^ y := by
    have e : 2 ^ (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t + 11) = 8 * 2 ^ (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t + 8) := by ring
    omega
  have Z : rooted_direction_relation 1 y 0 (size d t) :=
    int_109.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h_loc_9582))
  have B := filtered_model_lift_prime_residue hy h_le_1065 Z
  have R : rooted_direction_relation 0 y 0 (height_degree_bound_3 d t) := filtered_model_lift_of_le_pow (by rw [Nat.add_zero]; omega)
  have D : rooted_direction_relation 0 y 0 d := filtered_model_lift_of_le_pow (by rw [Nat.add_zero]; omega)
  have n₀ := @nat_bound_of_large_parameter 0 y hy
  have one := @nat_bound_of_large_parameter 1 y hy 1
  have C : rooted_direction_relation 0 y 20 (height_degree_bound_3 d t * F.ideal_complexity_bound d (height_degree_bound_3 d t)) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono
      (by decide)
  have X : degree_step_bound d t + 1 ≤ AbcStatement_1.tower_1 3 (y + 132) :=
    ((((C.up.add B).add ((B.add one).mul Z)).add one).add one).mono (c' := 132) (by decide)
  have integral_polynomial_hypothesis_of_aux_conditions : 10 ^ 5 * 2 ^ d * (t + 2) = 100000 * (2 ^ d * (t + 2)) := by ring
  calc degree_step_bound d t < degree_step_bound d t + 1 := Nat.lt_succ_self _
    _ ≤ AbcStatement_1.tower_1 3 (y + 132) := X
    _ ≤ AbcStatement_1.tower_1 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1) := tower_monotone 3 (by rw [integral_polynomial_hypothesis_of_aux_conditions]; omega)

end w_arith.Tow_100
