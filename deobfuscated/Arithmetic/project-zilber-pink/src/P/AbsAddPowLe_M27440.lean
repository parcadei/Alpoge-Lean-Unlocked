import P.ArithmeticPolynomialConditionOfParts_M50774

namespace w_arith.RelativeForm_1
open w_arith.V.CoprimeSumHypotheses

section valuation_extension_condition_2
variable {M x y i j : ℕ}

private theorem abs_add_pow_le (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem pow_finrank_mul_le_place_prod (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

private theorem pow_le_pow_mul_2 (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j

end valuation_extension_condition_2

section FiltrationBreakpoints
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem lem_100 (hG : is_monotone_majorant a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have h_loc_18083 : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans h_loc_18083)
    _ ≤ G b := hG.2 b

private theorem le_iterate_succ_of_le_pow (hG : is_monotone_majorant a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact lem_100 hG hE hx

private theorem iterate_upper_bound_mono (hG : is_monotone_majorant a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => le_iterate_succ_of_le_pow hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem majorant_le_iterate_succ_1 (hG : is_monotone_majorant a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem auxiliary_power_bounds {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem succ_le_iterate_bound {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem le_iterate_sum_pow_one {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem small_le_iterate_square {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega

private theorem eight_le_shifted_iterate_cube {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this

end FiltrationBreakpoints

theorem polynomial_height_condition_holds_5 : polynomial_height_condition_64 := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : is_monotone_majorant a G := hS.1
  have mono := iterate_upper_bound_mono (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have matrix_comparison_of_local_data : k ≤ G^[0] s := hk
  have h_le_5219 : s + a ≤ G^[1] s :=
    le_iterate_succ_of_le_pow hG 0 (by norm_num) (abs_add_pow_le (by omega) (auxiliary_power_bounds hs0) (le_iterate_sum_pow_one le_rfl))
  have h_le_1476 : s + n * k ≤ G^[1] s :=
    le_iterate_succ_of_le_pow hG 0 (by norm_num) (abs_add_pow_le (by omega) (auxiliary_power_bounds hs0)
      (pow_finrank_mul_le_place_prod (le_iterate_sum_pow_one hn) (auxiliary_power_bounds matrix_comparison_of_local_data)))
  have h_le_2844 : G (s + a) ≤ G^[2] s := majorant_le_iterate_succ_1 hG h_le_5219
  have h_le_1867 : G (s + n * k) ≤ G^[2] s := majorant_le_iterate_succ_1 hG h_le_1476
  have h_le_6427 : s + a ≤ G^[2] s := h_le_5219.trans (mono (by norm_num))
  have valuation_condition_of_analytic_hypotheses : k ≤ G^[2] s := matrix_comparison_of_local_data.trans (mono (by norm_num))
  have differential_field_condition_11 : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := auxiliary_power_bounds (a := a) h_le_6427
  have h_loc_12086 := succ_le_iterate_bound (a := a) h_le_6427
  have coordinate_field_condition_reindex := auxiliary_power_bounds (a := a) h_le_2844
  have ta := pow_finrank_mul_le_place_prod coordinate_field_condition_reindex (pow_le_pow_mul_2 h_loc_12086 2)
  have scaled_matrix_product_expansion := abs_add_pow_le differential_field_condition_11 (abs_add_pow_le differential_field_condition_11 p1 ta) (pow_finrank_mul_le_place_prod pS h_loc_12086)
  have cartan_sum_bracket_generators := abs_add_pow_le differential_field_condition_11 (pow_finrank_mul_le_place_prod h_loc_12086 scaled_matrix_product_expansion) ta
  have hq3 : V.EffectiveForm_1.FiniteIndexData.polynomial_specialization_condition_4.polynomial_complexity_bound_3 G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    le_iterate_succ_of_le_pow hG 2 (by norm_num) (abs_add_pow_le differential_field_condition_11 (abs_add_pow_le differential_field_condition_11 cartan_sum_bracket_generators pS)
      (pow_finrank_mul_le_place_prod (le_iterate_sum_pow_one hn) (auxiliary_power_bounds valuation_condition_of_analytic_hypotheses)))
  have h_le_5295 : G (s + n * k) + (s + a) ≤ G^[3] s :=
    le_iterate_succ_of_le_pow hG 2 (by norm_num) (abs_add_pow_le differential_field_condition_11 (auxiliary_power_bounds h_le_1867) pS)
  have polynomial_relations : N ≤ G^[4] s := hN.trans (majorant_le_iterate_succ_1 hG hq3)
  have h_le_4458 : G (G (s + n * k) + (s + a)) ≤ G^[4] s := majorant_le_iterate_succ_1 hG h_le_5295
  have h_le_176 : s + a ≤ G^[4] s := h_le_5219.trans (mono (by norm_num))
  have h_le_4000 : G (s + n * k) ≤ G^[4] s := h_le_1867.trans (mono (by norm_num))
  have h_le_1065 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have hlo_110 : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have coordinate_norm_bound_1 : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have h_loc_23472 := succ_le_iterate_bound (a := a) h_le_176
  have height_degree_bound_3 := auxiliary_power_bounds (a := a) polynomial_relations
  have h_loc_12322 : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    le_iterate_succ_of_le_pow hG 4 (by norm_num) (abs_add_pow_le coordinate_norm_bound_1 (abs_add_pow_le coordinate_norm_bound_1 (abs_add_pow_le coordinate_norm_bound_1
      (abs_add_pow_le coordinate_norm_bound_1 (auxiliary_power_bounds h_le_4458) height_degree_bound_3) (pow_le_pow_mul_2 h_loc_23472 4)) (auxiliary_power_bounds h_le_4000))
      (pow_finrank_mul_le_place_prod eight_le_shifted_iterate_cube (pow_le_pow_mul_2 h_loc_23472 2)))
  have h_le_5209 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    le_iterate_succ_of_le_pow hG 4 (by norm_num) (abs_add_pow_le coordinate_norm_bound_1 (abs_add_pow_le coordinate_norm_bound_1 (abs_add_pow_le coordinate_norm_bound_1 (auxiliary_power_bounds hlo_110)
      (small_le_iterate_square (by norm_num))) (pow_finrank_mul_le_place_prod (abs_add_pow_le coordinate_norm_bound_1
        (pow_finrank_mul_le_place_prod (small_le_iterate_square (by norm_num)) height_degree_bound_3) r1) (auxiliary_power_bounds h_le_1065))) r1)
  have h_loc_20498 := majorant_le_iterate_succ_1 hG h_loc_12322
  have h_le_4966 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := h_le_5209.trans (mono (by norm_num))
  have h7 := le_iterate_succ_of_le_pow hG 6 (by norm_num) (abs_add_pow_le (by omega) (auxiliary_power_bounds h_loc_20498) (auxiliary_power_bounds h_le_4966))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)

end w_arith.RelativeForm_1
