module
public import P.PowerGrowthEstimateOfLePow_M84578
public import P.MatrixMeasureMulLe_M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.NonnegativeLogComparison

open ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1

theorem rpow_neg_le_of_scale {x T s k : ℝ} {bounded_weighted_family_estimate : ℕ} (hT : x ^ bounded_weighted_family_estimate ≤ T) (hx : 1 ≤ x) (hs : 0 < s)
    (hk : k ≤ bounded_weighted_family_estimate * s) : T ^ (-s) ≤ x ^ (-k) := by
  have hx0 : 0 < x := by linarith
  have adj_101 : 0 < T := lt_of_lt_of_le (pow_pos hx0 bounded_weighted_family_estimate) hT
  rw [Real.rpow_neg adj_101.le, Real.rpow_neg hx0.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx0 k) (rpow_le_of_exponent_bound hT hx hs hk)

theorem rpow_neg_antitone {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : 0 ≤ z) :
    y ^ (-z) ≤ x ^ (-z) := by
  rw [Real.rpow_neg (hx.le.trans hxy), Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx z) (Real.rpow_le_rpow hx.le hxy hz)

theorem rpow_mul_of_add_eq {x u v w : ℝ} (hx : 0 < x) (h : u + v = w) : x ^ u * x ^ v = x ^ w := by
  rw [← Real.rpow_add hx, h]

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.NonnegativeLogComparison

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1

open ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.NonnegativeLogComparison

set_option maxHeartbeats 800000 in
theorem exists_chain_matrix_threshold_1 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_arg_4870 : ℕ, ∀ bounded_weighted_family_estimate : ℕ, h_arg_4870 ≤ bounded_weighted_family_estimate → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogarithmicScaleHypotheses C cp ϑ A₁ a x η n m L side →
    ∀ (ChainMatrixConditions A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 : ℝ),
    ChainParameterIdentities C cp A₁ a x η n m side ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 →
    ∀ (T h Y E ρ o ε U δ : ℝ), PowerScaleSeparation bounded_weighted_family_estimate B x a n T h Y E ρ o ε U δ →
      (log_104 C A r N₀ κ h_arg_14000 T o ε ≤ 1 / 4) ∧
      (log_104 C A r N₀ κ h_arg_14000 T o ε * n * (eq' * Real.log 2) ^ 2 ≤ n ^ 2) ∧
      (logarithmic_error_bound_1 C A r N₀ κ h_arg_14000 T o ε ≤ 1) ∧
      (10 * logarithmic_error_bound_1 C A r N₀ κ h_arg_14000 T o ε + log_growth_scale T ≤ ChainMatrixConditions * ε + x ^ (-(A₁ / 3))) ∧
      (10 * weighted_characteristic_integral C A r N₀ κ h_arg_14000 T o δ + log_growth_scale T ≤ ChainMatrixConditions * δ + x ^ (-(A₁ / 3))) ∧
      (C * log_scale_error C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + log_growth_scale T ≤ x ^ (-(A₁ / 3))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈(3 : ℝ) ^ 9 * (|A₁| + 4) + 2 * (|relation_witness_weight C A₁ a| + |A₁| + 6)⌉₊, ?_⟩
  intro bounded_weighted_family_estimate h_loc_8932 B
  by_cases theta_pos_1 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.theta_pos_2 theta_pos_1⟩
  obtain ⟨h_arg_11614, h_arg_2559⟩ := eventually_log_scale_bound C cp ϑ A₁ a
  obtain ⟨h_arg_11956, h_arg_12005⟩ := eventually_log_power_bounds (8 * C ^ 2) ϑ theta_pos_1
  refine ⟨max (max h_arg_11614 h_arg_11956) (10 ^ 9 * |C| ^ 9 + 2), ?_⟩
  intro x hx η n m L side h0 ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 w
    T hh Y E ρ o ε U δ hw
  have hxa : h_arg_11614 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : h_arg_11956 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxc : 10 ^ 9 * |C| ^ 9 + 2 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨h_arg_8937, h_arg_274, h_arg_727, h_arg_10188, h_arg_4575, h_arg_13133, -, -, -, -, h_arg_14103, -, -, -, hnx, h_le_4404, -, -, -, -⟩ :=
    h_arg_2559 x hxa η n m L side h0 ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 w
  obtain ⟨h_loc_3459, h_loc_23058, -⟩ := h_arg_12005 x hxb
  have hC : 1 ≤ C := h0.one_le_constant
  have analytic_geometry : 0 ≤ C := by linarith
  have hA₁ : 20 ≤ A₁ := h0.twenty_le_scale
  have hx1 : 1 ≤ x := h0.one_le_x
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg analytic_geometry] at hxc
  have h_loc_291 : C ≤ C ^ 2 := by nlinarith [mul_nonneg analytic_geometry (sub_nonneg.2 hC)]
  have h_le_8853 : C ^ 2 ≤ C ^ 3 := by nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.2 hC)]
  have h_le_119 : C ^ 3 ≤ C ^ 4 := by nlinarith [mul_nonneg (pow_nonneg analytic_geometry 3) (sub_nonneg.2 hC)]
  have h_le_490 : C ^ 3 ≤ C ^ 9 := pow_le_pow_right₀ hC (by norm_num)
  have h_ne_zero_802 : 0 ≤ C ^ 2 := sq_nonneg C
  have h_loc_23541 : 0 ≤ C ^ 3 := pow_nonneg analytic_geometry 3
  have hxC : 10 ^ 9 * C ^ 3 ≤ x := by linarith
  have harnack_imaginary_part : 0 ≤ determinant_equations_of_local_bounds a := by unfold determinant_equations_of_local_bounds; have := le_max_right a 4; linarith
  have h_loc_18871 : 0 ≤ relation_witness_weight C A₁ a := by
    unfold relation_witness_weight
    have : 0 ≤ 200 * C * determinant_equations_of_local_bounds a * (transfer_of_algebraic_independent_images C A₁ : ℝ) ^ 3 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) analytic_geometry) harnack_imaginary_part) (by positivity)
    linarith
  have h_loc_22029 : (3 : ℝ) ^ 9 * (|A₁| + 4) + 2 * (|relation_witness_weight C A₁ a| + |A₁| + 6) ≤ bounded_weighted_family_estimate :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast h_loc_8932)
  rw [abs_of_nonneg h_loc_18871, abs_of_nonneg (by linarith : (0 : ℝ) ≤ A₁),
    show (3 : ℝ) ^ 9 = 19683 by norm_num] at h_loc_22029
  have hT : x ^ bounded_weighted_family_estimate ≤ T := hw.hundred_le_thirtieth_power
  have adj_101 : 0 < T := lt_of_lt_of_le (pow_pos hx0 bounded_weighted_family_estimate) hT
  have hε0 : 0 ≤ ε := hw.epsilon_nonneg
  have prime_bound_le : 0 ≤ δ := hw.delta_nonneg_1
  have h_le_1001 : 0 ≤ o := hw.offset_nonneg
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = x ^ (-(A₁ + 4)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = x ^ (-(A₁ / 3)) := ⟨_, rfl⟩
  rw [← hQ]
  have tan_101 : 0 ≤ q := by rw [hq]; exact (Real.rpow_pos_of_pos hx0 _).le
  have h_ne_zero_368 : 0 ≤ Q := by rw [hQ]; exact (Real.rpow_pos_of_pos hx0 _).le
  have h_loc_3705 : Q ≤ 1 := by rw [hQ]; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hq4 : q * x ^ 4 ≤ Q := by
    rw [hq, hQ, ← Real.rpow_natCast,
      rpow_mul_of_add_eq hx0 (show -(A₁ + 4) + ((4 : ℕ) : ℝ) = -A₁ by push_cast; ring)]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_le_6437 : q * x ^ 8 ≤ 1 := by
    rw [hq, ← Real.rpow_natCast,
      rpow_mul_of_add_eq hx0 (show -(A₁ + 4) + ((8 : ℕ) : ℝ) = 4 - A₁ by push_cast; ring)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have h_le_4468 : x ≤ x ^ 4 := le_self_pow₀ hx1 (by norm_num)
  have hxq : x * q ≤ Q := by linarith [mul_le_mul_of_nonneg_right h_le_4468 tan_101]
  have hK : 10 ^ 9 * C ^ 3 * q ≤ Q := by linarith [mul_le_mul_of_nonneg_right hxC tan_101]
  have number_field_polynomial_4 : log_growth_scale T ≤ q := by
    rw [hq]; unfold log_growth_scale
    exact rpow_neg_le_of_scale hT hx1 (by norm_num) (by norm_num; linarith)
  have h_le_768 : 0 ≤ log_growth_scale T := by unfold log_growth_scale; exact (Real.rpow_pos_of_pos adj_101 _).le
  have ho : o ≤ x ^ (-(relation_witness_weight C A₁ a + A₁ + 6)) :=
    le_trans hw.valuation_le_one_of_integral_model (rpow_neg_le_of_scale hT hx1 (by norm_num) (by linarith))
  have h_le_889 : T ^ (-(9 / 10 : ℝ)) ≤ x ^ (-(A₁ + 6)) :=
    rpow_neg_le_of_scale hT hx1 (by norm_num) (by linarith)
  have h_loc_21124 : T⁻¹ ≤ x ^ (-(relation_witness_weight C A₁ a + A₁ + 4)) := by
    have := rpow_neg_le_of_scale (s := 1) (k := relation_witness_weight C A₁ a + A₁ + 4) hT hx1 (by norm_num)
      (by linarith)
    rwa [Real.rpow_neg_one] at this
  have h_le_6751 : h_arg_14000 ≤ x ^ relation_witness_weight C A₁ a := h_arg_727.trans (h_arg_10188.trans h_arg_4575)
  have hP1 : 1 ≤ x ^ relation_witness_weight C A₁ a := Real.one_le_rpow hx1 h_loc_18871
  have h_loc_3772 : (N₀ : ℝ) * κ ≤ x ^ relation_witness_weight C A₁ a := by push_cast at h_arg_13133; linarith
  have hsq : Real.sqrt ((N₀ : ℝ) * κ) ≤ x ^ relation_witness_weight C A₁ a := by
    calc Real.sqrt ((N₀ : ℝ) * κ) ≤ Real.sqrt ((x ^ relation_witness_weight C A₁ a) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = x ^ relation_witness_weight C A₁ a := Real.sqrt_sq (by linarith)
  have hN' : (N' : ℝ) ≤ x ^ relation_witness_weight C A₁ a := h_arg_14103.trans h_arg_4575
  have h_le_2705 : 0 ≤ log_scale_bound N₀ κ T o := by
    unfold log_scale_bound
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) h_le_1001) (Real.rpow_pos_of_pos adj_101 _).le
  have h_le_1358 : log_scale_bound N₀ κ T o ≤ 2 * x ^ (-(A₁ + 6)) := by
    unfold log_scale_bound
    have h1 : Real.sqrt ((N₀ : ℝ) * κ) * o ≤ x ^ relation_witness_weight C A₁ a * x ^ (-(relation_witness_weight C A₁ a + A₁ + 6)) :=
      mul_le_mul hsq ho h_le_1001 (by linarith)
    rw [rpow_mul_of_add_eq hx0 (show relation_witness_weight C A₁ a + -(relation_witness_weight C A₁ a + A₁ + 6) = -(A₁ + 6) by ring)] at h1
    linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_loc_13088 : (2 : ℝ) * r ≤ n := by exact_mod_cast h_le_4404
  have hr : (r : ℝ) ≤ x := by linarith
  have rea_104 : (r : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have hx2 : x ^ 2 * x ^ (-(A₁ + 6)) = q := by
    rw [hq, ← Real.rpow_natCast,
      rpow_mul_of_add_eq hx0 (show ((2 : ℕ) : ℝ) + -(A₁ + 6) = -(A₁ + 4) by push_cast; ring)]
  have h_loc_3051 : 0 ≤ (r : ℝ) ^ 2 * log_scale_bound N₀ κ T o := mul_nonneg (sq_nonneg _) h_le_2705
  have hO : (r : ℝ) ^ 2 * log_scale_bound N₀ κ T o ≤ 2 * q := by
    have := mul_le_mul rea_104 h_le_1358 h_le_2705 (sq_nonneg x)
    linarith
  have hA : A = A₁ + 4 := w.map_eq_sum_single
  have h_le_671 : x ≤ h_arg_14000 := h_arg_8937.trans h_arg_274
  have hne_106 : 0 ≤ h_arg_14000 ^ (-A) := (Real.rpow_pos_of_pos (by linarith) _).le
  have hG : h_arg_14000 ^ (-A) ≤ q := by rw [hA, hq]; exact rpow_neg_antitone hx0 h_le_671 (by linarith)
  have h_loc_2425 : T⁻¹ ≤ q :=
    h_loc_21124.trans (by rw [hq]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have h_loc_17465 : (N' : ℝ) * T⁻¹ ≤ q := by
    have := mul_le_mul hN' h_loc_21124 (inv_nonneg.2 adj_101.le) (by linarith)
    rw [rpow_mul_of_add_eq hx0 (show relation_witness_weight C A₁ a + -(relation_witness_weight C A₁ a + A₁ + 4) = -(A₁ + 4) by ring)] at this
    rw [hq]; exact this
  have h_le_4945 : 8 * C ^ 2 * Real.log x ^ 6 ≤ n := h_loc_3459.trans h0.measure_eq_of_bound
  have hle_124 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_le_757 : 1 ≤ Real.log x ^ 6 := one_le_pow₀ (by linarith)
  have h_le_5419 : 0 ≤ Real.log x ^ 6 := pow_nonneg hle_124 6
  have h_le_6519 : 8 * C ^ 2 ≤ n := by linarith [mul_le_mul_of_nonneg_left h_le_757 (by positivity : (0 : ℝ) ≤ 8 * C ^ 2)]
  have hnpos : (0 : ℝ) < n := by linarith
  have h_loc_7038 : ε * (n : ℝ) ^ 2 ≤ 1 := by
    have h_le_5723 := hw.epsilon_le_one_div_hundred
    rw [Real.rpow_neg form_nonneg_of_mem, Real.rpow_two] at h_le_5723
    calc ε * (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h_le_5723 (sq_nonneg _)
      _ = 1 := inv_mul_cancel₀ (pow_pos hnpos 2).ne'
  have h_lt_236 : 64 * (C ^ 4 * ε) ≤ 1 := by
    have h_le_83 : 64 * C ^ 4 ≤ (n : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h_le_6519 2
      have e : (8 * C ^ 2) ^ 2 = 64 * C ^ 4 := by ring
      linarith
    linarith [mul_le_mul_of_nonneg_right h_le_83 hε0]
  have hCf : 10 * C ^ 3 ≤ ChainMatrixConditions := by
    rw [w.chain_conditions_eq]; unfold eval_two_relation_of_algebraic_coefficients
    have h1 : 0 ≤ 100 * C ^ 4 * (1 / cp) := mul_nonneg (by positivity) (one_div_pos.2 h0.coefficient_pos).le
    have h2 : (0 : ℝ) ≤ (integer_ring_criterion_of_saturation C : ℝ) := Nat.cast_nonneg _
    have e : 100 * C ^ 4 * (1 + 1 / cp) = 100 * C ^ 4 + 100 * C ^ 4 * (1 / cp) := by ring
    linarith
  have heU : log_104 C A r N₀ κ h_arg_14000 T o ε
      = C ^ 2 * ε + C * log_growth_scale T + C * ((r : ℝ) ^ 2 * log_scale_bound N₀ κ T o) + h_arg_14000 ^ (-A) := by
    unfold log_104; ring
  have bra_100 : logarithmic_error_bound_1 C A r N₀ κ h_arg_14000 T o ε = C ^ 3 * ε + C ^ 2 * log_growth_scale T
      + C ^ 2 * ((r : ℝ) ^ 2 * log_scale_bound N₀ κ T o) + C * h_arg_14000 ^ (-A) + C * log_growth_scale T := by
    unfold logarithmic_error_bound_1 log_104; ring
  have h_mem_842 : weighted_characteristic_integral C A r N₀ κ h_arg_14000 T o δ = C ^ 3 * δ + C ^ 2 * log_growth_scale T
      + C ^ 2 * ((r : ℝ) ^ 2 * log_scale_bound N₀ κ T o) + C * h_arg_14000 ^ (-A) + C * log_growth_scale T := by
    unfold weighted_characteristic_integral; ring
  have p1 := mul_le_mul_of_nonneg_left number_field_polynomial_4 analytic_geometry
  have p2 := mul_le_mul_of_nonneg_left hO analytic_geometry
  have projection_eq_of_bracket_eq_zero := mul_le_mul_of_nonneg_left number_field_polynomial_4 h_ne_zero_802
  have transpose_mul_form_eq_form_mul := mul_le_mul_of_nonneg_left hO h_ne_zero_802
  have closed_pair_orbit_bound := mul_le_mul_of_nonneg_left hG analytic_geometry
  have mul_vec_mem := mul_le_mul_of_nonneg_right h_loc_291 tan_101
  have meromorphic_data := mul_le_mul_of_nonneg_right h_le_8853 tan_101
  have eip_100 := mul_le_mul_of_nonneg_right hC tan_101
  have h_loc_6805 := mul_le_mul_of_nonneg_right h_le_119 hε0
  have h_loc_2733 := mul_le_mul_of_nonneg_right (h_le_8853.trans h_le_119) hε0
  have p11 := mul_le_mul_of_nonneg_right hCf hε0
  have inf_preserves_matrix_invariants := mul_le_mul_of_nonneg_right hCf prime_bound_le
  have h_loc_5370 := mul_le_mul_of_nonneg_right h_le_119 prime_bound_le
  have he0 : 0 ≤ log_104 C A r N₀ κ h_arg_14000 T o ε := by
    rw [heU]
    have := mul_nonneg h_ne_zero_802 hε0; have := mul_nonneg analytic_geometry h_le_768; have := mul_nonneg analytic_geometry h_loc_3051
    linarith
  have heB : log_104 C A r N₀ κ h_arg_14000 T o ε ≤ C ^ 2 * ε + 4 * (C * q) := by rw [heU]; linarith
  have h_le_2154 : Real.log x ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have h_le_4200 : Real.log x ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ hle_124 h_le_2154 6
  have h_loc_3945 : (n : ℝ) ≤ x := by linarith
  have heqs : (eq' : ℝ) ≤ side := by
    have : eq' ≤ side := by rw [w.eq_eq]; exact Nat.sub_le _ _
    exact_mod_cast this
  have exc_100 : 0 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 :=
    ⟨Real.log_nonneg (by norm_num), by have := Real.log_two_lt_d9; norm_num at this; linarith⟩
  have hS : ((eq' : ℝ) * Real.log 2) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
    have h1 : (eq' : ℝ) * Real.log 2 ≤ 2 * n * Real.log x ^ 3 := by
      have := h0.dist_le_four_of_shared_coordinate
      have : (eq' : ℝ) * Real.log 2 ≤ eq' := mul_le_of_le_one_right (Nat.cast_nonneg _) exc_100.2
      linarith
    have h2 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg eq') exc_100.1) h1 2
    calc _ ≤ (2 * n * Real.log x ^ 3) ^ 2 := h2
      _ = 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by ring
  have h32 : 32 * C ≤ x := by linarith
  have four_mul_sq_le_size : (n : ℝ) * Real.log x ^ 6 ≤ x ^ 7 := by
    have := mul_le_mul h_loc_3945 h_le_4200 h_le_5419 hx0.le
    calc _ ≤ x * x ^ 6 := this
      _ = x ^ 7 := by ring
  have h_loc_18716 : 32 * C * q * ((n : ℝ) * Real.log x ^ 6) ≤ 1 := by
    have k := mul_le_mul h32 (mul_le_mul_of_nonneg_left four_mul_sq_le_size tan_101)
      (mul_nonneg tan_101 (mul_nonneg form_nonneg_of_mem h_le_5419)) hx0.le
    have e : x * (q * x ^ 7) = q * x ^ 8 := by ring
    linarith
  have h_loc_19739 : log_104 C A r N₀ κ h_arg_14000 T o ε * n * ((eq' : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have shifted_commutator_sandwich_eq_zero : log_104 C A r N₀ κ h_arg_14000 T o ε * n * ((eq' : ℝ) * Real.log 2) ^ 2
        ≤ log_104 C A r N₀ κ h_arg_14000 T o ε * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg he0 form_nonneg_of_mem)
    have mul_106 : log_104 C A r N₀ κ h_arg_14000 T o ε * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)
        ≤ (C ^ 2 * ε + 4 * (C * q)) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right heB form_nonneg_of_mem)
      positivity
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (ε * (n : ℝ) ^ 2) * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6))
        ≤ 1 * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6)) :=
      mul_le_mul_of_nonneg_right h_loc_7038 (by positivity)
    have scaled_product_le_scaled_sq := mul_le_mul_of_nonneg_right h_le_4945 form_nonneg_of_mem
    have connected_invariant_open_comparison := mul_le_mul_of_nonneg_right h_loc_18716 (sq_nonneg (n : ℝ))
    have card_orthogonal_set_le : (C ^ 2 * ε + 4 * (C * q)) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)
        = (ε * (n : ℝ) ^ 2) * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6))
          + (32 * C * q * ((n : ℝ) * Real.log x ^ 6)) * (n : ℝ) ^ 2 / 2 := by ring
    linarith
  have exists_normalized_moment_derivative : C * log_scale_error C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + log_growth_scale T
      = C ^ 3 * ((r : ℝ) ^ 3 * Real.sqrt (x ^ (-A₁))) + C ^ 3 * ((r : ℝ) ^ 2 * log_scale_bound N₀ κ T o)
        + 2 * (C ^ 2 * log_growth_scale T) + C ^ 3 * T⁻¹ + C ^ 3 * ((N' : ℝ) * T⁻¹) + log_growth_scale T := by
    unfold log_scale_error; simp only [div_eq_mul_inv]; ring
  have hs : Real.sqrt (x ^ (-A₁)) = x ^ (-A₁ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hr' : (r : ℝ) ≤ x ^ (0.95 : ℝ) / 2 := by have := h0.scale_error_le_fourth_pow; linarith
  have hlo_128 : (r : ℝ) ^ 3 ≤ x ^ (2.85 : ℝ) / 8 := by
    have := pow_le_pow_left₀ hr0 hr' 3
    have e : (x ^ (0.95 : ℝ) / 2) ^ 3 = x ^ (2.85 : ℝ) / 8 := by
      rw [div_pow, ← Real.rpow_natCast (x ^ (0.95 : ℝ)) 3, ← Real.rpow_mul hx0.le]; norm_num
    linarith
  have h_le_503 : x ^ (2.85 : ℝ) * x ^ (-A₁ / 2) ≤ Q * x ^ (-(1 / 3 : ℝ)) := by
    rw [hQ, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith)
  have hu0 : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
  have hu3 : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h_loc_14487 : 1000 * C ^ 3 ≤ x ^ ((1 : ℝ) / 3) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hu0.le
    rw [hu3]
    have e : (1000 * C ^ 3) ^ 3 = 10 ^ 9 * C ^ 9 := by ring
    rw [e]; linarith
  have wed_100 : C ^ 3 * x ^ (-(1 / 3 : ℝ)) ≤ 1 / 1000 := by
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_iff₀ hu0]; linarith
  have hs0 : 0 ≤ x ^ (-A₁ / 2) := (Real.rpow_pos_of_pos hx0 _).le
  have m1 : C ^ 3 * ((r : ℝ) ^ 3 * x ^ (-A₁ / 2)) ≤ C ^ 3 * (x ^ (2.85 : ℝ) / 8 * x ^ (-A₁ / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo_128 hs0) h_loc_23541
  have dot_product_singleton_words := mul_le_mul_of_nonneg_left h_le_503 h_loc_23541
  have ad_cube_apply_eq_ad_apply := mul_le_mul_of_nonneg_left wed_100 h_ne_zero_368
  have bracket_quadratic_form_le := mul_le_mul_of_nonneg_left hO h_loc_23541
  have eva_104 := mul_le_mul_of_nonneg_left h_loc_2425 h_loc_23541
  have definable_exists_finite_coefficient_data := mul_le_mul_of_nonneg_left h_loc_17465 h_loc_23541
  refine ⟨?_, h_loc_19739, ?_, ?_, ?_, ?_⟩
  · rw [heU]; linarith
  · rw [bra_100]; linarith
  · rw [bra_100]; linarith
  · rw [h_mem_842]; linarith
  · rw [exists_normalized_moment_derivative, hs]; linarith

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1
