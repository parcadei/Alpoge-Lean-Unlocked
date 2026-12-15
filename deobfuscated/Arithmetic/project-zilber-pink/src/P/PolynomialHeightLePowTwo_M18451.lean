import P.PolynomialCostLeIterate_M27592
import P.FilteredModelLiftAbsorb_M71358
import P.LogExpPolynomialBound_M74499

namespace w_arith.AllDegreesForm_1.LieFactorIsomorphism
open E E.finite_set_log_bound translated_modular_norm ridout_form_condition ridout_form_condition.ValuationOperatorBounds NumberField
open AbcStatement_1 (tower_1)

open triple_place_condition (filtered_model_lift_absorb filtered_model_lift_of_le_pow_1)
open Tow_100 (filtered_lift_pow)

theorem polynomial_height_le_pow_two {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : polynomial_height_bound_2 n ≤ 2 ^ (3 * x + 56) :=
  calc polynomial_height_bound_2 n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((PrimeSumEstimates.residue_index_mul_le h₀).trans (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem model_lift_of_degree_bound {x n a k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x) (ha : a ≤ 2 ^ x)
    (hk : rooted_direction_relation 0 (2 * x + 100) 0 k) : rooted_direction_relation 0 (36 * x + 460) 0 (polynomial_degree_bound_sequence n a k) := by
  have c := @nat_bound_of_large_parameter 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  have a₁ : 6 * (3 * a) ^ 2 ≤ 2 ^ (2 * x + 6) :=
    calc _ = 54 * a ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ x) ^ 2 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ha 2)
      _ = _ := by ring
  unfold polynomial_degree_bound_sequence degree_bound_of_function Tow_100.recursive_index_bound local_polynomial_weight polynomial_degree_bound_22 scaled_cube_pow_height_bound
  generalize 6 * (3 * a) ^ 2 = b at a₁
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have k' : rooted_direction_relation 0 (2 * x + 100) 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : rooted_direction_relation 0 (9 * x + 145) 0 (weighted_order_bound.log_card_bound b b n (1000 * (8 * k ^ 2) ^ 8)) :=
    filtered_model_lift_absorb (filtered_lift_pow
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize weighted_order_bound.log_card_bound b b n (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @nat_bound_of_large_parameter 0 (9 * x + 145) (by omega)
  have h2 : rooted_direction_relation 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega) (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := triple_place_condition.filtered_lift_comparison_constant (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (filtered_model_lift_absorb (filtered_lift_pow h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).prime_condition_change_point
  have m := ((filtered_model_lift_absorb (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((filtered_model_lift_absorb (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := filtered_model_lift_absorb (filtered_lift_pow Q (polynomial_height_le_pow_two h₀ hn)) (show _ ≤ 36 * x + 420 by omega)
  have u := @nat_bound_of_large_parameter 0 (36 * x + 420) (by omega) 1
  have A := filtered_model_lift_absorb (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide)) (show _ ≤ 36 * x + 420 by omega)
  have A' := filtered_model_lift_absorb (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide)) (show _ ≤ 36 * x + 420 by omega)
  exact filtered_model_lift_absorb ((A'.mul (((A.mul (((M.add u).mul (filtered_model_lift_absorb T (by omega))).add u)).pow 2).add u)).mono
    (c' := 20) (by decide)) (by omega)

theorem exists_bounded_filtered_model_lift {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    trace_congruence_degree_bound t ≤ 2 ^ (3 * l + 83) ∧ rooted_direction_relation 0 (36 * l + 784) 10 (trace_congruence_polynomial_degree_bound t) := by
  have eval_sum_smul_basis : polynomial_size_bound_add_three 3 = 61 := rfl
  have el : six_mul_shifted_parameter_product 61 3 (t + 1) = l := by rw [six_mul_shifted_parameter_product, ← hl]; ring
  have hr₂ : 2 * marked_ideal_order 3 (t + 1) ≤ l := by rw [marked_ideal_order]; omega
  have hy : 20 ≤ l := by omega
  rw [trace_congruence_degree_bound, trace_congruence_polynomial_degree_bound, theta_fourier_term, degree_parameter_bound, trace_congruence_successor_bound, CommonFormallyEtaleHypersurfaceChart.computable_iteration_bound_1, CommonFormallyEtaleHypersurfaceChart.matrix_degree_bound_1, CommonFormallyEtaleHypersurfaceChart.polynomial_complexity_bound_of_functions, combined_polynomial_complexity_bound, eval_sum_smul_basis, el]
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
  have P : rooted_direction_relation 0 l 13 (arithmetic_growth_bound 3 (pow_four_half_size_sub_one 3 l)) := (n₀ (4 * 3)).mul M
  have A : rooted_direction_relation 0 l 20 (lifting_degree_bound 3 61 l (pow_four_half_size_sub_one 3 l)) := (P.mul (T.mul (L.hei_100 (Nat.sub_le _ _)))).mono (by decide)
  have C : rooted_direction_relation 0 l 22 (arithmetic_degree_bound_4 61 l (pow_four_half_size_sub_one 3 l)) := (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : rooted_direction_relation 0 (2 * l + 60) 20 (theta_table_size 1 3 r 61 l (pow_four_half_size_sub_one 3 l) (polynomial_complexity_bound_9 3 l)) :=
    ((up ((n₀ (100 * 1 * 3)).mul (R.pow 4)) (by decide)).mul ((up ((P.add C).add A) (by decide)).add
      ((n₁ ((8 * 1) ^ (1 + 1))).mul (((up A (by decide)).add κ).add (n₁ 1))))).mono (by decide)
  have order : pow_four_half_size_sub_one 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : max (r ^ 2 + 11) (pow_four_half_size_sub_one 3 l + 1) ≤ 2 ^ (l + 9) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    exact max_le (by rw [pow_add]; omega) order
  have lift : ∀ {c x : ℕ}, rooted_direction_relation 0 l c x → c ≤ 60 → rooted_direction_relation 0 (36 * l + 784) 0 x := fun h hc => filtered_model_lift_absorb h (by omega)
  have B := filtered_model_lift_absorb (model_lift_of_degree_bound (x := l + 9) (by omega) (Nat.succ_pos _) order shape
    (filtered_model_lift_absorb Z (by omega))) (show _ ≤ 36 * l + 784 by omega)
  exact ⟨(polynomial_height_le_pow_two (Nat.succ_pos _) order).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((lift ((n₀ 100).mul (((n₀ 3).add R).pow 5)) (by decide)).mul
      ((lift (((n₀ 3).mul A).add (n₀ 9)) (by decide)).add B)).add B).mono (by decide)⟩

theorem polynomial_complexity_exponential_bound (t : ℕ) : trace_congruence_degree_bound t ≤ 2 ^ (2 ^ 13 * (t + 2)) :=
  le_trans (exists_bounded_filtered_model_lift rfl).1 (Nat.pow_le_pow_right two_pos (by omega))

theorem auxiliary_complexity_tower_bound (t : ℕ) : trace_congruence_polynomial_degree_bound t ≤ tower_1 2 (2 ^ 16 * (t + 2)) :=
  le_trans (exists_bounded_filtered_model_lift rfl).2 (tower_monotone 2 (by omega))

theorem polynomial_complexity_tower_bound (t : ℕ) : combined_growth_factorial_bound t ≤ tower_1 2 (2 ^ 16 * (t + 2)) := by
  obtain ⟨E, C⟩ := exists_bounded_filtered_model_lift (t := t) rfl
  have E' : rooted_direction_relation 0 (36 * (1488 * (t + 2)) + 784) 0 (trace_congruence_degree_bound t).factorial := filtered_model_lift_absorb
    ((filtered_lift_pow (filtered_model_lift_of_le_pow_1 E le_rfl) E).hei_100 (Nat.factorial_le_pow _)) (by omega)
  exact le_trans ((((nat_bound_of_large_parameter (by omega) 9).mul C).mul E').mono (c' := 20) (by decide)) (tower_monotone 2 (by omega))

theorem explicit_arithmetic_approximation_bound (slope : AlmostSuperadditiveObservable) (t : ℕ) :
    arithmetic_approximation_bound (1 / (t + 1)) (2 ^ (2 ^ 13 * (t + 2))) (tower_1 2 (2 ^ 16 * (t + 2))) := by
  intro F _ _ x h0 h1
  refine (reciprocal_parameter_bound slope t F x h0 h1).trans (add_le_add le_rfl
    (((discriminant_and_growth_bounds _ F).2.1 _ _ (auxiliary_complexity_tower_bound t)).trans ?_))
  exact (discriminant_and_growth_bounds _ F).2.2.2.1 _ _ (polynomial_complexity_exponential_bound t)

theorem vojta_bound_tower_of_almost_superadditive (slope : AlmostSuperadditiveObservable) :
    vojta_bound_condition fun t => tower_1 2 (2 ^ 16 * (t + 2)) := fun t d F _ _ hd x h0 h1 =>
  (vojta_bound_for_iterated_growth slope t d F hd x h0 h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (polynomial_complexity_tower_bound t)) (add_nonneg zero_le_one (Real.log_nonneg (by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))))))

end w_arith.AllDegreesForm_1.LieFactorIsomorphism
