module

public import P.TwoPowQuarticCoordinateLe_M97598

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.local_sum_add_base_le_bound

open ExtendedRiemannHypothesis_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

theorem rpow_mul_seventh_le {x a c : ℝ} (hx : 1 ≤ x) (h : a + 7 ≤ c) : x ^ a * x ^ 7 ≤ x ^ c := by
  have hx0 : 0 < x := by linarith
  have e : x ^ a * x ^ 7 = x ^ (a + 7) := by
    rw [Real.rpow_add hx0]
    congr 1
    exact_mod_cast (Real.rpow_natCast x 7).symm
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le hx h

theorem rpow_hundred_mul {x c : ℝ} (hx : 0 ≤ x) : x ^ (100 * c) = (x ^ c) ^ 100 := by
  rw [mul_comm, Real.rpow_mul hx]
  exact_mod_cast Real.rpow_natCast (x ^ c) 100

theorem mul_sq_le_sq_of_growth {x B n : ℝ} (hx : 1 ≤ x) (hB : 0 ≤ B) (form_nonneg_of_mem : 0 ≤ n) (hn : n ≤ x ^ (9 / 10 : ℝ))
    (hxB : (B + 1) ^ 5 ≤ x) : B * n ^ 2 ≤ x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have h1 : n ^ 2 ≤ x ^ (9 / 5 : ℝ) := by
    have h := pow_le_pow_left₀ form_nonneg_of_mem hn 2
    rw [← Real.rpow_mul_natCast hx0.le] at h
    norm_num at h
    exact h
  have h2 : B + 1 ≤ x ^ (1 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hxB (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast_mul (by positivity)] at h
    norm_num at h
    exact h
  have h3 : x ^ (1 / 5 : ℝ) * x ^ (9 / 5 : ℝ) = x ^ 2 := by
    rw [← Real.rpow_add hx0]
    norm_num
  have h4 : 0 ≤ x ^ (9 / 5 : ℝ) := by positivity
  rw [← h3]
  calc B * n ^ 2 ≤ B * x ^ (9 / 5 : ℝ) := mul_le_mul_of_nonneg_left h1 hB
    _ ≤ x ^ (1 / 5 : ℝ) * x ^ (9 / 5 : ℝ) := mul_le_mul_of_nonneg_right (by linarith) h4

theorem quadratic_error_scale_bound {K h W lq x n c₁ β₀ C δ' : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (hn : 1 ≤ n)
    (hx : 1 ≤ x) (hβ₀ : 0 < β₀) (h_loc_4690 : β₀ ≤ 1 / 100) (hW : K * (c₁ ^ 2 * n / (4 * β₀)) ≤ W)
    (hlq : x ^ 2 ≤ lq) (prime_measure_eq_3 : 0 ≤ δ') (key : |C| * n ^ 2 ≤ 25 * c₁ ^ 2 * x ^ 2) :
    0 ≤ h * W * lq + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) := by
  have h_lt_1079 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_le_7356 : 0 ≤ Real.log n := Real.log_nonneg hn
  have h_le_4945 : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)]
  have h_loc_10886 : 25 * (c₁ ^ 2 * n) ≤ c₁ ^ 2 * n / (4 * β₀) := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ c₁ ^ 2 * n := by positivity
    nlinarith
  have a1 : K * (25 * (c₁ ^ 2 * n)) ≤ W := le_trans (mul_le_mul_of_nonneg_left h_loc_10886 hK) hW
  have a2 : 0 ≤ K * (25 * (c₁ ^ 2 * n)) := by positivity
  have t1 : h * (K * (25 * (c₁ ^ 2 * n))) * x ^ 2 ≤ h * W * lq := by
    have h_ne_zero_699 : 0 ≤ W := le_trans a2 a1
    calc h * (K * (25 * (c₁ ^ 2 * n))) * x ^ 2 ≤ h * W * x ^ 2 := by gcongr
      _ ≤ h * W * lq := by gcongr
  have hb : -(|C| * Real.log n) ≤ C * Real.log n + δ' * Real.log x := by
    have e1 := neg_abs_le C
    have e2 : -|C| * Real.log n ≤ C * Real.log n := mul_le_mul_of_nonneg_right e1 h_le_7356
    have spe_100 := mul_nonneg prime_measure_eq_3 h_lt_1079
    linarith
  have hc : |C| * n * Real.log n ≤ 25 * c₁ ^ 2 * x ^ 2 := by
    have : |C| * n * Real.log n ≤ |C| * n * n := by
      apply mul_le_mul_of_nonneg_left h_le_4945
      have := abs_nonneg C
      positivity
    have e : |C| * n * n = |C| * n ^ 2 := by ring
    linarith
  have bracket_quadratic_form_le : K * h * n ^ 2 * (-(|C| * Real.log n)) ≤ K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have definable_formula_exists_arrays : K * h * n * (|C| * n * Real.log n) ≤ K * h * n * (25 * c₁ ^ 2 * x ^ 2) :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have e1 : K * h * n ^ 2 * (-(|C| * Real.log n)) = -(K * h * n * (|C| * n * Real.log n)) := by ring
  have e2 : h * (K * (25 * (c₁ ^ 2 * n))) * x ^ 2 = K * h * n * (25 * c₁ ^ 2 * x ^ 2) := by ring
  linarith

theorem log_modulus_upper_estimate {K P h W lq x n valuation_comap_is_equiv C δ δ' : ℝ} (hK : 0 ≤ K) (hKP : K ≤ P) (hh : 0 ≤ h)
    (hn : 1 ≤ n) (hnx : n ≤ x) (h_ne_zero_699 : 0 ≤ W) (hW : W ≤ K * n) (h_lt_1202 : 0 ≤ lq)
    (hlq : lq ≤ 2 * x ^ 2 + valuation_comap_is_equiv * n + Real.log x ^ 3) (commute_adjoin_of_commute_pow : 0 ≤ valuation_comap_is_equiv) (parameter_le : 0 ≤ δ') (prime_measure_eq_3 : δ' ≤ δ) :
    h * W * lq + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) ≤
      h * (P * x ^ 4) * (3 + valuation_comap_is_equiv + |C| + δ) := by
  have hx1 : 1 ≤ x := le_trans hn hnx
  have hx0 : 0 < x := by linarith
  have h_lt_1079 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_loc_23286 : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have h_le_7356 : 0 ≤ Real.log n := Real.log_nonneg hn
  have h_le_4945 : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)]
  have h_loc_5769 : lq ≤ (3 + valuation_comap_is_equiv) * x ^ 3 := by
    have a1 : Real.log x ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ h_lt_1079 h_loc_23286 3
    have a2 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
    have a3 : x ≤ x ^ 3 := le_self_pow₀ hx1 (by norm_num)
    have le_one_sub_inv_mul : valuation_comap_is_equiv * n ≤ valuation_comap_is_equiv * x ^ 3 := mul_le_mul_of_nonneg_left (le_trans hnx a3) commute_adjoin_of_commute_pow
    have e : (3 + valuation_comap_is_equiv) * x ^ 3 = 3 * x ^ 3 + valuation_comap_is_equiv * x ^ 3 := by ring
    linarith
  have h_inj_58 : W ≤ P * x := le_trans hW (mul_le_mul hKP hnx (by linarith) (by linarith))
  have t1 : h * W * lq ≤ h * (P * x) * ((3 + valuation_comap_is_equiv) * x ^ 3) := by
    have : W * lq ≤ (P * x) * ((3 + valuation_comap_is_equiv) * x ^ 3) := mul_le_mul h_inj_58 h_loc_5769 h_lt_1202 (by nlinarith)
    have e1 : h * W * lq = h * (W * lq) := by ring
    have e2 : h * (P * x) * ((3 + valuation_comap_is_equiv) * x ^ 3) = h * ((P * x) * ((3 + valuation_comap_is_equiv) * x ^ 3)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left this hh
  have hb : C * Real.log n + δ' * Real.log x ≤ (|C| + δ) * x := by
    have a1 : C * Real.log n ≤ |C| * x := by
      have evr_100 : C * Real.log n ≤ |C| * Real.log n := mul_le_mul_of_nonneg_right (le_abs_self C) h_le_7356
      have blm_100 : |C| * Real.log n ≤ |C| * x :=
        mul_le_mul_of_nonneg_left (le_trans h_le_4945 hnx) (abs_nonneg C)
      linarith
    have a2 : δ' * Real.log x ≤ δ * x := mul_le_mul prime_measure_eq_3 h_loc_23286 h_lt_1079 (le_trans parameter_le prime_measure_eq_3)
    have e : (|C| + δ) * x = |C| * x + δ * x := by ring
    linarith
  have h_ne_zero_472 : K * n ^ 2 ≤ P * x ^ 2 :=
    mul_le_mul hKP (pow_le_pow_left₀ (by linarith) hnx 2) (by positivity) (by linarith)
  have h_loc_16694 : 0 ≤ (|C| + δ) * x := by
    have := abs_nonneg C
    have := le_trans parameter_le prime_measure_eq_3
    positivity
  have t2 : K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) ≤ P * h * x ^ 2 * ((|C| + δ) * x) := by
    have a1 : K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) ≤ K * h * n ^ 2 * ((|C| + δ) * x) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have a2 : K * n ^ 2 * ((|C| + δ) * x) ≤ P * x ^ 2 * ((|C| + δ) * x) :=
      mul_le_mul_of_nonneg_right h_ne_zero_472 h_loc_16694
    have a3 : h * (K * n ^ 2 * ((|C| + δ) * x)) ≤ h * (P * x ^ 2 * ((|C| + δ) * x)) :=
      mul_le_mul_of_nonneg_left a2 hh
    have e1 : K * h * n ^ 2 * ((|C| + δ) * x) = h * (K * n ^ 2 * ((|C| + δ) * x)) := by ring
    have e2 : P * h * x ^ 2 * ((|C| + δ) * x) = h * (P * x ^ 2 * ((|C| + δ) * x)) := by ring
    linarith
  have matrix_submodule_bound_combined : P * h * x ^ 2 * ((|C| + δ) * x) ≤ P * h * x ^ 4 * (|C| + δ) := by
    have h_le_5300 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have hP0 : 0 ≤ P := le_trans hK hKP
    have h_loc_18780 : 0 ≤ |C| + δ := by
      have := abs_nonneg C
      have := le_trans parameter_le prime_measure_eq_3
      positivity
    have e1 : P * h * x ^ 2 * ((|C| + δ) * x) = (P * h * (|C| + δ)) * x ^ 3 := by ring
    have e2 : P * h * x ^ 4 * (|C| + δ) = (P * h * (|C| + δ)) * x ^ 4 := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h_le_5300 (by positivity)
  have e : h * (P * x ^ 4) * (3 + valuation_comap_is_equiv + |C| + δ) =
      h * (P * x) * ((3 + valuation_comap_is_equiv) * x ^ 3) + P * h * x ^ 4 * (|C| + δ) := by ring
  linarith

theorem branched_fiber_reciprocal_bounds {N n M : ℕ} (hK : 1 ≤ ((N * n * M : ℕ) : ℝ)) :
    0 < (eventual_branched_fiber_bound N n M : ℝ) ∧ (eventual_branched_fiber_bound N n M : ℝ) ≤ 1 ∧ 1 / (eventual_branched_fiber_bound N n M : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
  have ha : (eventual_branched_fiber_bound N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold eventual_branched_fiber_bound
    exact Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [ha]
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num), ?_⟩
  rw [Real.rpow_neg (by linarith), one_div, inv_inv]
  have h := Real.rpow_le_rpow_of_exponent_le hK (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rwa [Real.rpow_one] at h

theorem intermediate_field_bound_le (d n : ℕ) : (extension_degree_bound_in_two_parameters d n : ℝ) ≤ 3000 * d * n ^ 2 := by
  have h1 : commute_or_bounded_common_multiple n * (commute_or_bounded_common_multiple n + 1) / 2 + (commute_or_bounded_common_multiple n + 1) * n ≤ 3000 * n ^ 2 := by
    unfold commute_or_bounded_common_multiple
    have := Nat.div_le_self (50 * n * (50 * n + 1)) 2
    have := Nat.le_self_pow (two_ne_zero) n
    nlinarith
  have h2 : extension_degree_bound_in_two_parameters d n ≤ d * (3000 * n ^ 2) := Nat.mul_le_mul_left d h1
  have h3 : (extension_degree_bound_in_two_parameters d n : ℝ) ≤ ((d * (3000 * n ^ 2) : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h3
  exact h3.trans (le_of_eq (by ring))

theorem quartic_coordinate_le_linear {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) : (quartic_coordinate A x : ℝ) ≤ (4 * A + 25) * x := by
  have g1 := quartic_coordinate_le_log hA hx
  have g2 : Real.logb 2 x ≤ 2 * x := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)
    nlinarith
  have lift_compatibility_of_intertwining : (2 * A + 7) * Real.logb 2 x ≤ (2 * A + 7) * (2 * x) :=
    mul_le_mul_of_nonneg_left g2 (by linarith)
  nlinarith

theorem pow_quartic_div_le_sq {A x S : ℝ} {n : ℕ} (hA : 0 ≤ A) (hx : 1 ≤ x) (hS : x ^ (2 * A + 7) ≤ S)
    (h_arg_8789 : 32 ≤ S) (hn : 1 ≤ (n : ℝ)) : (2 : ℝ) ^ quartic_coordinate A x / (64 * n) ≤ S ^ 2 := by
  have g1 := two_pow_quartic_coordinate_le hA hx
  rw [div_le_iff₀ (by positivity)]
  have h1 : (2 : ℝ) ^ quartic_coordinate A x ≤ 2 ^ 11 * S := by linarith
  have h2 : 2 ^ 11 * S ≤ 64 * S ^ 2 := by nlinarith
  have h3 : 64 * S ^ 2 ≤ S ^ 2 * (64 * n) := by nlinarith [sq_nonneg S]
  linarith

theorem seventh_power_scale_bound {d n : ℕ} {a valuation_extension_condition_22 S h ν has_scaled_derivative_denominators eL x P decode_assignment A : ℝ} (hd : 1 ≤ (d : ℝ))
    (hn : 1 ≤ (n : ℝ)) (hnx : (n : ℝ) ≤ x) (hx : 1 ≤ x) (hxS : x ≤ S) (hPx : P * x ^ 7 ≤ S)
    (hP : 1 ≤ P) (ha0 : 0 < a) (harnack_imaginary_part : a ≤ 1) (h_le_4089 : 1 / a ≤ P) (h_loc_23481 : 0 ≤ valuation_extension_condition_22)
    (h_loc_16574 : valuation_extension_condition_22 ≤ h * (P * x ^ 4) * decode_assignment) (number_field_polynomial_4 : 0 ≤ decode_assignment) (hh : 1 ≤ h) (h_loc_5653 : 0 ≤ ν)
    (hν : ν ^ 2 ≤ 2000 * d * n ^ 4) (h_le_261 : 0 ≤ eL) (h_le_4183 : eL ≤ 1) (hA : 0 ≤ A)
    (hE : 3000 * d * decode_assignment + |has_scaled_derivative_denominators| * (4000 * d + 50) + 2 * |has_scaled_derivative_denominators| + 3 + (4 * A + 25) ≤ x) :
    auxiliary_error_bound d n a valuation_extension_condition_22 S h ν has_scaled_derivative_denominators eL + quartic_coordinate A x * S ^ 46 ≤ h * S ^ 48 := by
  have hS1 : 1 ≤ S := le_trans hx hxS
  have hS0 : 0 ≤ S := by linarith
  have log_height_linear_family : 0 ≤ h := by linarith
  have hP0 : 0 ≤ P := by linarith
  have h_le_1209 : P * x ^ 6 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by norm_num)) hP0) hPx
  have h_le_2687 : P * x ^ 4 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by norm_num)) hP0) hPx
  have h_loc_14536 : P ≤ S := le_trans (le_mul_of_one_le_right hP0 (one_le_pow₀ hx)) hPx
  have h_le_7256 : 0 ≤ S ^ 47 := by positivity
  have p1 : (extension_degree_bound_in_two_parameters d n : ℝ) * (a * valuation_extension_condition_22) ≤ 3000 * d * decode_assignment * h * S ^ 47 := by
    have a1 : a * valuation_extension_condition_22 ≤ valuation_extension_condition_22 := mul_le_of_le_one_left h_loc_23481 harnack_imaginary_part
    have a2 : 0 ≤ a * valuation_extension_condition_22 := mul_nonneg ha0.le h_loc_23481
    have a0 : (extension_degree_bound_in_two_parameters d n : ℝ) ≤ 3000 * d * x ^ 2 := by
      have evr_100 := intermediate_field_bound_le d n
      have blm_100 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hnx 2
      have def_100 : 3000 * (d : ℝ) * n ^ 2 ≤ 3000 * d * x ^ 2 :=
        mul_le_mul_of_nonneg_left blm_100 (by positivity)
      linarith
    have a3 : (extension_degree_bound_in_two_parameters d n : ℝ) * (a * valuation_extension_condition_22) ≤ 3000 * d * x ^ 2 * (h * (P * x ^ 4) * decode_assignment) :=
      mul_le_mul a0 (le_trans a1 h_loc_16574) a2 (by positivity)
    have le_one_sub_inv_mul : P * x ^ 6 ≤ S ^ 47 := le_trans h_le_1209 (le_self_pow₀ hS1 (by norm_num))
    have iterate_two_pow_le_ack : 3000 * d * x ^ 2 * (h * (P * x ^ 4) * decode_assignment) = (3000 * d * decode_assignment * h) * (P * x ^ 6) := by ring
    have iterate_ack_le_higher_ack : (3000 * d * decode_assignment * h) * (P * x ^ 6) ≤ (3000 * d * decode_assignment * h) * S ^ 47 :=
      mul_le_mul_of_nonneg_left le_one_sub_inv_mul (by positivity)
    linarith
  have p2 : S ^ 30 + S ^ 31 + S ^ 40 ≤ 3 * (h * S ^ 47) := by
    have evr_100 : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have blm_100 : S ^ 31 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have def_100 : S ^ 40 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have par_102 : S ^ 47 ≤ h * S ^ 47 := le_mul_of_one_le_left h_le_7256 hh
    linarith
  have hq : (ν + 3 * eL + 2) ^ 2 ≤ (4000 * d + 50) * x ^ 4 := by
    have c1 : (n : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by linarith) hnx 4
    have c2 : 1 ≤ x ^ 4 := one_le_pow₀ hx
    have curve_point_vanishing_of_fiber_hypotheses : (ν + 3 * eL + 2) ^ 2 ≤ (ν + 5) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have integer_ring_criterion_of_saturation : (ν + 5) ^ 2 ≤ 2 * ν ^ 2 + 50 := by nlinarith [sq_nonneg (ν - 5)]
    have curve_point_bound_of_auxiliary_bounds : 2000 * (d : ℝ) * n ^ 4 ≤ 2000 * d * x ^ 4 := mul_le_mul_of_nonneg_left c1 (by positivity)
    have e : (4000 * (d : ℝ) + 50) * x ^ 4 = 2 * (2000 * d * x ^ 4) + 50 * x ^ 4 := by ring
    linarith
  have hy1 : 1 ≤ 2 * h * S ^ 5 / a := by
    rw [le_div_iff₀ ha0]
    have : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have : 1 ≤ h * S ^ 5 := one_le_mul_of_one_le_of_one_le hh this
    linarith
  have h_lt_888 : 0 ≤ h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a) := by
    have := Real.log_nonneg hy1
    positivity
  have h_loc_20700 : h / a ≤ h * P := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h_le_4089 log_height_linear_family
  have h_loc_19016 : h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a) ≤
      (4000 * d + 50) * (h * S ^ 47) + 2 * (h * S ^ 47) := by
    have c2 : h / a * (ν + 3 * eL + 2) ^ 2 ≤ h * P * ((4000 * d + 50) * x ^ 4) :=
      mul_le_mul h_loc_20700 hq (by positivity) (by positivity)
    have curve_point_vanishing_of_fiber_hypotheses : P * x ^ 4 ≤ S ^ 47 := le_trans h_le_2687 (le_self_pow₀ hS1 (by norm_num))
    have h_loc_17425 : h * P * ((4000 * d + 50) * x ^ 4) ≤ (4000 * d + 50) * (h * S ^ 47) := by
      have e : h * P * ((4000 * d + 50) * x ^ 4) = ((4000 * d + 50) * h) * (P * x ^ 4) := by ring
      have e' : (4000 * (d : ℝ) + 50) * (h * S ^ 47) = ((4000 * d + 50) * h) * S ^ 47 := by ring
      rw [e, e']
      exact mul_le_mul_of_nonneg_left curve_point_vanishing_of_fiber_hypotheses (by positivity)
    have integer_ring_criterion_of_saturation : Real.log (2 * h * S ^ 5 / a) ≤ 2 * h * S ^ 5 * P := by
      have l1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * h * S ^ 5 / a)
      have e : 2 * h * S ^ 5 / a = 2 * h * S ^ 5 * (1 / a) := by ring
      have exists_square_decomposition_of_quartic : 2 * h * S ^ 5 * (1 / a) ≤ 2 * h * S ^ 5 * P :=
        mul_le_mul_of_nonneg_left h_le_4089 (by positivity)
      linarith
    have curve_point_bound_of_auxiliary_bounds : S ^ 5 * Real.log (2 * h * S ^ 5 / a) ≤ S ^ 5 * (2 * h * S ^ 5 * P) :=
      mul_le_mul_of_nonneg_left integer_ring_criterion_of_saturation (by positivity)
    have valuation_extension_of_approximation : S ^ 10 * P ≤ S ^ 47 := by
      have l1 : S ^ 10 * P ≤ S ^ 10 * S := mul_le_mul_of_nonneg_left h_loc_14536 (by positivity)
      have e : S ^ 10 * S = S ^ 11 := by ring
      have exists_square_decomposition_of_quartic : S ^ 11 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
      linarith
    have polynomial_reduction_of_finite_count : S ^ 5 * (2 * h * S ^ 5 * P) = (2 * h) * (S ^ 10 * P) := by ring
    have polynomial_criterion_of_valuation_bounds : (2 * h) * (S ^ 10 * P) ≤ (2 * h) * S ^ 47 := mul_le_mul_of_nonneg_left valuation_extension_of_approximation (by positivity)
    have e2 : 2 * (h * S ^ 47) = (2 * h) * S ^ 47 := by ring
    linarith
  have projection_eq_of_bracket_eq_zero : has_scaled_derivative_denominators * (h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a)) ≤
      |has_scaled_derivative_denominators| * ((4000 * d + 50) * (h * S ^ 47) + 2 * (h * S ^ 47)) :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self has_scaled_derivative_denominators) h_lt_888)
      (mul_le_mul_of_nonneg_left h_loc_19016 (abs_nonneg _))
  have transpose_mul_form_eq_form_mul : (quartic_coordinate A x : ℝ) * S ^ 46 ≤ (4 * A + 25) * (h * S ^ 47) := by
    have lift_compatibility_of_intertwining := quartic_coordinate_le_linear hA hx
    have level_subgroup_of_matrix_and_polynomial : x * S ^ 46 ≤ h * S ^ 47 := by
      have l1 : x * S ^ 46 ≤ S * S ^ 46 := mul_le_mul_of_nonneg_right hxS (by positivity)
      have e : S * S ^ 46 = S ^ 47 := by ring
      have exists_square_decomposition_of_quartic : S ^ 47 ≤ h * S ^ 47 := le_mul_of_one_le_left h_le_7256 hh
      linarith
    have l1 : (quartic_coordinate A x : ℝ) * S ^ 46 ≤ (4 * A + 25) * x * S ^ 46 :=
      mul_le_mul_of_nonneg_right lift_compatibility_of_intertwining (by positivity)
    have e : (4 * A + 25) * x * S ^ 46 = (4 * A + 25) * (x * S ^ 46) := by ring
    have exists_square_decomposition_of_quartic : (4 * A + 25) * (x * S ^ 46) ≤ (4 * A + 25) * (h * S ^ 47) :=
      mul_le_mul_of_nonneg_left level_subgroup_of_matrix_and_polynomial (by linarith)
    linarith
  have split_variable_equiv : auxiliary_error_bound d n a valuation_extension_condition_22 S h ν has_scaled_derivative_denominators eL = extension_degree_bound_in_two_parameters d n * (a * valuation_extension_condition_22) + S ^ 30 + S ^ 31 +
      has_scaled_derivative_denominators * (h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a)) + S ^ 40 := rfl
  have logarithmic_error_bound_1 : 3000 * d * decode_assignment * h * S ^ 47 + 3 * (h * S ^ 47) +
      |has_scaled_derivative_denominators| * ((4000 * d + 50) * (h * S ^ 47) + 2 * (h * S ^ 47)) + (4 * A + 25) * (h * S ^ 47) =
      (3000 * d * decode_assignment + |has_scaled_derivative_denominators| * (4000 * d + 50) + 2 * |has_scaled_derivative_denominators| + 3 + (4 * A + 25)) * (h * S ^ 47) := by ring
  have l1 : (3000 * d * decode_assignment + |has_scaled_derivative_denominators| * (4000 * d + 50) + 2 * |has_scaled_derivative_denominators| + 3 + (4 * A + 25)) * (h * S ^ 47) ≤
      S * (h * S ^ 47) := mul_le_mul_of_nonneg_right (le_trans hE hxS) (by positivity)
  have e2 : S * (h * S ^ 47) = h * S ^ 48 := by ring
  rw [split_variable_equiv]
  linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.local_sum_add_base_le_bound
