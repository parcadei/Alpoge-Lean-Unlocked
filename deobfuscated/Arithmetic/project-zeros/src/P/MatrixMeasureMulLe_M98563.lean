module
public import P.PowerGrowthEstimateOfLePow_M84578

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1

namespace LogarithmicWeights_2

theorem rpow_pow_eq_rpow_mul {x : ℝ} (hx : 0 ≤ x) (u : ℝ) (k : ℕ) : (x ^ u) ^ k = x ^ (u * k) := by
  rw [Real.rpow_mul hx, Real.rpow_natCast]

theorem mono {x : ℝ} (hx : 1 ≤ x) {p q : ℝ} (h : p ≤ q) : x ^ p ≤ x ^ q :=
  Real.rpow_le_rpow_of_exponent_le hx h

theorem mat_101 {x A B p q : ℝ} (hx : 1 ≤ x) (h_ne_zero_861 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : A ≤ x ^ p)
    (hB : B ≤ x ^ q) : A * B ≤ x ^ (p + q) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0]
  exact mul_le_mul hA hB hB0 (le_trans h_ne_zero_861 hA)

theorem coeff_mul_sub_extremes_mem {x c p : ℝ} (hx : 1 ≤ x) (hc : c ≤ x) : c * x ^ p ≤ x ^ (p + 1) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0, Real.rpow_one]
  have := Real.rpow_nonneg hx0.le p
  nlinarith

theorem ceil_le_twice {y : ℝ} (hy : 1 ≤ y) : ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ y by linarith)
  linarith

theorem one_le_ceil_of_pos {y : ℝ} (hy : 0 < y) : 1 ≤ ⌈y⌉₊ :=
  Nat.succ_le_of_lt (Nat.ceil_pos.mpr hy)

theorem ceil_rpow_le_rpow_succ {x p : ℝ} (hx : 2 ≤ x) (hp : 0 ≤ p) : ((⌈x ^ p⌉₊ : ℕ) : ℝ) ≤ x ^ (p + 1) :=
  le_trans (ceil_le_twice (Real.one_le_rpow (by linarith) hp)) (coeff_mul_sub_extremes_mem (by linarith) hx)

end LogarithmicWeights_2

open LogarithmicWeights_2

theorem eventually_log_power_bounds : ∀ K ϑ : ℝ, 0 < ϑ → ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    K * Real.log x ^ 6 ≤ x ^ ϑ ∧ K ≤ Real.log x ∧ K * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x := by
  intro K ϑ theta_pos_1
  have abv_100 := isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) theta_pos_1
  have h3 := isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (show (0 : ℝ) < 0.05 by norm_num)
  simp only [Real.rpow_natCast] at abv_100 h3
  have hc : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  have eval_zero_combination_eq_sq := abv_100.bound hc
  have spe_100 := h3.bound hc
  have eL := Real.tendsto_log_atTop.eventually_ge_atTop K
  have e1 := Filter.eventually_ge_atTop (1 : ℝ)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (((eval_zero_combination_eq_sq.and spe_100).and eL).and e1)
  refine ⟨x₁, fun x hx => ?_⟩
  obtain ⟨⟨⟨polynomial_matrix_data_1, def_100⟩, bL⟩, evr_100⟩ := hx₁ x hx
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg evr_100
  have hK : |K| / (|K| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 6),
    abs_of_nonneg (Real.rpow_nonneg hx0.le ϑ)] at polynomial_matrix_data_1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 3),
    abs_of_nonneg (Real.rpow_nonneg hx0.le (0.05 : ℝ))] at def_100
  have key : ∀ (v w : ℝ), 0 ≤ v → 0 ≤ w → v ≤ 1 / (|K| + 1) * w → K * v ≤ w := by
    intro v w wed_100 hw hvw
    calc K * v ≤ |K| * v := mul_le_mul_of_nonneg_right (le_abs_self K) wed_100
      _ ≤ |K| * (1 / (|K| + 1) * w) := mul_le_mul_of_nonneg_left hvw (abs_nonneg K)
      _ = |K| / (|K| + 1) * w := by ring
      _ ≤ 1 * w := mul_le_mul_of_nonneg_right hK hw
      _ = w := one_mul w
  refine ⟨key _ _ (pow_nonneg hl 6) (Real.rpow_nonneg hx0.le ϑ) polynomial_matrix_data_1, bL, ?_⟩
  have h5 := key _ _ (pow_nonneg hl 3) (Real.rpow_nonneg hx0.le _) def_100
  calc K * x ^ (0.95 : ℝ) * Real.log x ^ 3 = x ^ (0.95 : ℝ) * (K * Real.log x ^ 3) := by ring
    _ ≤ x ^ (0.95 : ℝ) * x ^ (0.05 : ℝ) := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [← Real.rpow_add hx0]; norm_num

theorem rpow_le_of_exponent_bound {x T s k : ℝ} {bounded_weighted_family_estimate : ℕ} (hT : x ^ bounded_weighted_family_estimate ≤ T) (hx : 1 ≤ x) (hs : 0 < s) (hk : k ≤ bounded_weighted_family_estimate * s) :
    x ^ k ≤ T ^ s := by
  have hx0 : 0 ≤ x := by linarith
  calc x ^ k ≤ x ^ ((bounded_weighted_family_estimate : ℝ) * s) := Real.rpow_le_rpow_of_exponent_le hx hk
    _ = (x ^ bounded_weighted_family_estimate) ^ s := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
    _ ≤ T ^ s := Real.rpow_le_rpow (pow_nonneg hx0 _) hT hs.le

namespace LogarithmicWeights_2

theorem exists_polynomial_gl_curve_of_nilpotent {C A₁ u k : ℝ} (integral_finset : 1 ≤ C) (hA : 20 ≤ A₁) (h_loc_23024 : 6 ≤ u) (det_ne_zero_1 : C + 2 * A₁ + 30 ≤ k) :
    1 ≤ u ∧ u ≤ u * k ∧ u * k ≤ u * k * k ∧ u * k * k ≤ u * k * k * (30 * k) ∧
    u * k * k * (30 * k) ≤ 200 * C * u * k ^ 3 + 2 * A₁ + 20 ∧
    u * 25 + 1 + (A₁ * 2 + 1) ≤ u * k ∧ u * k * k * C ≤ u * k * k * (30 * k) ∧
    u * k * k * (25 * C) + 1 ≤ u * k * k * (30 * k) ∧
    u * k * k * C + (u * k * k * (25 * C) + 1) ≤ u * k * k * (30 * k) * C ∧
    u * k * k * (30 * k) * C * 2 + 1 ≤ 200 * C * u * k ^ 3 + 2 * A₁ + 20 ∧
    u + 1 + (u * 25 + 1) + (A₁ * 2 + 1) + (u * k * k * (25 * C) + 1) + 1 ≤ u * k * k * (30 * k) ∧
    0 ≤ u * k * k ∧ 0 ≤ u * k * k * (25 * C) ∧ 0 ≤ u * k * k * (30 * k) * C * 2 := by
  have h_le_3071 : 71 ≤ k := by linarith
  have hu0 : 0 ≤ u := by linarith
  have matrix_comparison_of_local_data : 0 ≤ k := by linarith
  have valuation_condition_of_analytic_hypotheses : 71 * k ≤ k * k := mul_le_mul_of_nonneg_right h_le_3071 matrix_comparison_of_local_data
  have prime_measure_eq_4 : 71 * k ^ 2 ≤ k * k ^ 2 := mul_le_mul_of_nonneg_right h_le_3071 (sq_nonneg k)
  have h_loc_11924 : 0 ≤ k ^ 3 := pow_nonneg matrix_comparison_of_local_data 3
  have h1 : u * (C + 2 * A₁ + 30) ≤ u * k := mul_le_mul_of_nonneg_left det_ne_zero_1 hu0
  have h2 : 6 * A₁ ≤ u * A₁ := mul_le_mul_of_nonneg_right h_loc_23024 (by linarith)
  have h3 : 0 ≤ u * C := mul_nonneg hu0 (by linarith)
  have h_le_4326 : 0 ≤ u * k := mul_nonneg hu0 matrix_comparison_of_local_data
  have h4 : u * k * 1 ≤ u * k * k := mul_le_mul_of_nonneg_left (by linarith) h_le_4326
  have hP : 0 ≤ u * k * k := mul_nonneg h_le_4326 matrix_comparison_of_local_data
  have h5 : u * k * k * 1 ≤ u * k * k * (30 * k) := mul_le_mul_of_nonneg_left (by linarith) hP
  have h12 : 0 ≤ u * k ^ 3 := mul_nonneg hu0 h_loc_11924
  have abv_100 : 1 * (u * k ^ 3) ≤ C * (u * k ^ 3) := mul_le_mul_of_nonneg_right integral_finset h12
  have h7 : u * k * k * C ≤ u * k * k * k := mul_le_mul_of_nonneg_left (by linarith) hP
  have h_loc_9582 : u * 71 ≤ u * k ^ 3 := mul_le_mul_of_nonneg_left (by linarith) hu0
  have h_loc_102 : 6 * k ^ 3 ≤ u * k ^ 3 := mul_le_mul_of_nonneg_right h_loc_23024 h_loc_11924
  have hlo_156 : 1 * 1 ≤ u * k * k * C := by
    have := mul_le_mul (show 1 ≤ u * k * k by linarith) integral_finset zero_le_one hP
    linarith
  have h_loc_5274 : u * k * k * C * 27 ≤ u * k * k * C * (30 * k) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have analytic_geometry : 0 ≤ u * k * k * C := by linarith
  have h_le_3809 : 0 ≤ u * k * k * (25 * C) := mul_nonneg hP (by linarith)
  have hE : 0 ≤ u * k * k * (30 * k) * C := mul_nonneg (mul_nonneg hP (by linarith)) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, hP, h_le_3809, by linarith⟩

theorem small {C cp ϑ A₁ a x η : ℝ} {n m L side r : ℕ} (H : LogarithmicScaleHypotheses C cp ϑ A₁ a x η n m L side)
    (h_loc_18937 : r = ⌊cp * m / 2⌋₊) (h_le_3283 : 1000 ≤ x) (h_loc_23058 : 2 * ((integer_ring_criterion_of_saturation C : ℝ) + 7) + 2 ≤ Real.log x)
    (ten_101 : (2 * ((integer_ring_criterion_of_saturation C : ℝ) + 7) + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x) :
    (side : ℝ) ≤ x ∧ (n : ℝ) + 1 ≤ x ∧ 2 * r ≤ n ∧ ((integer_ring_criterion_of_saturation C : ℝ) + 7) * n ≤ side / 2 ∧
      ((m : ℝ) + 1) / (r + 1) ≤ 4 / cp := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlo_110 : (0 : ℝ) ≤ integer_ring_criterion_of_saturation C := Nat.cast_nonneg _
  have level_ne_one : 1 ≤ Real.log x := by linarith
  have exc_100 : 1 * 1 ≤ Real.log x * Real.log x := mul_le_mul level_ne_one level_ne_one zero_le_one (by linarith)
  have h_loc_12444 : Real.log x * 1 ≤ Real.log x * Real.log x ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_loc_24188 : 1 ≤ Real.log x ^ 3 := by linarith
  have tan_101 : 0 ≤ x ^ (0.95 : ℝ) := Real.rpow_nonneg hx0.le _
  have tangent_size_one_of_height_axioms : 1 ≤ x ^ (0.95 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hQ : 0 ≤ x ^ (0.95 : ℝ) * Real.log x ^ 3 := mul_nonneg tan_101 (by linarith)
  have h_loc_24483 : 2 * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x := by
    have h' : 2 * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤
        (2 * ((integer_ring_criterion_of_saturation C : ℝ) + 7) + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hQ
    linarith
  have rat_norm_inv_two_le_one : 2 * x ^ (0.95 : ℝ) ≤ x := by
    have h' := mul_le_mul_of_nonneg_left h_loc_24188 (show 0 ≤ 2 * x ^ (0.95 : ℝ) by linarith)
    linarith
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 ϑ) H.measure_eq_of_bound
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (mul_pos H.coefficient_pos hn_pos) H.m_ge
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos)
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast H.nat_abs_le_level_bound
  have h_le_4555 : cp ≤ 1 := by
    by_contra h
    push_neg at h
    have := mul_lt_mul_of_pos_right h hn_pos
    linarith [H.m_ge]
  have hr : (r : ℝ) ≤ cp * m / 2 := by
    rw [h_loc_18937]
    exact Nat.floor_le (div_nonneg (mul_nonneg H.coefficient_pos.le (Nat.cast_nonneg m)) (by norm_num))
  have hr' : cp * m / 2 < (r : ℝ) + 1 := by rw [h_loc_18937]; exact Nat.lt_floor_add_one _
  have h_le_1397 : cp * m ≤ 1 * m := mul_le_mul_of_nonneg_right h_le_4555 (Nat.cast_nonneg m)
  have h_le_4404 : (2 * r : ℝ) ≤ n := by linarith
  refine ⟨?_, by linarith [H.scale_error_le_fourth_pow], by exact_mod_cast h_le_4404, ?_, ?_⟩
  · have h' := mul_le_mul_of_nonneg_right
      (show 2 * (n : ℝ) ≤ 2 * x ^ (0.95 : ℝ) by linarith [H.scale_error_le_fourth_pow]) (show 0 ≤ Real.log x ^ 3 by linarith)
    linarith [H.dist_le_four_of_shared_coordinate]
  · have h' := mul_le_mul_of_nonneg_left
      (show 2 * ((integer_ring_criterion_of_saturation C : ℝ) + 7) ≤ Real.log x ^ 3 by linarith) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith [H.mul_log_cube_le]
  · rw [div_le_div_iff₀ (by positivity) H.coefficient_pos]
    linarith [mul_le_mul_of_nonneg_right hm1 H.coefficient_pos.le, hr']

set_option maxHeartbeats 800000 in
theorem large_degree_power_bounds {C A₁ a x : ℝ} {L r N₀ κ N' N'' : ℕ} {h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 : ℝ} (integral_finset : 1 ≤ C) (hA : 20 ≤ A₁)
    (h_le_3283 : 1000 ≤ x) (hL : (L : ℝ) ≤ x ^ a) (hrx : (r : ℝ) + 1 ≤ x) (hN₀ : N₀ = degree_sum_le_cubic_bound a x)
    (hκ : κ = exists_integral_lift_of_integer A₁ x) (hN' : N' = pow_le_pow_of_exponent_bound C A₁ a x) (h_loc_21775 : N'' = power_growth_estimate_of_le_pow C A₁ a x) (h_loc_22292 : h_arg_10458 = logarithmic_weight_2 a x)
    (h_le_4600 : h_arg_14000 = paired_theta_value C A₁ a x) (h_le_618 : h_arg_2544 = exists_scaled_theta_polynomials C A₁ a x) (h_arg_14191 : h_arg_11184 = logarithmic_error_1 C A₁ a x) :
    x ≤ h_arg_10458 ∧ h_arg_10458 ≤ h_arg_14000 ∧ h_arg_14000 ≤ h_arg_2544 ∧ h_arg_2544 ≤ h_arg_11184 ∧ h_arg_11184 ≤ x ^ relation_witness_weight C A₁ a ∧ ((N₀ * κ : ℕ) : ℝ) ≤ h_arg_14000 ∧
      h_arg_2544 ^ C ≤ h_arg_11184 ∧ 1 ≤ κ ∧ 1 ≤ N' ∧ 1 ≤ N'' ∧ (N' : ℝ) ≤ h_arg_11184 ∧ (N'' : ℝ) ≤ x ^ relation_witness_weight C A₁ a ∧
      ((L * (r + 1) * N₀ * κ * N' * (r + 1) : ℕ) : ℝ) ≤ h_arg_11184 := by
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨u, h_loc_24123⟩ : ∃ u, determinant_equations_of_local_bounds a = u := ⟨_, rfl⟩
  obtain ⟨k, h_arg_10114⟩ : ∃ k : ℝ, (transfer_of_algebraic_independent_images C A₁ : ℝ) = k := ⟨_, rfl⟩
  have h_loc_23024 : 6 ≤ u := by rw [← h_loc_24123]; unfold determinant_equations_of_local_bounds; linarith [le_max_right a 4]
  have hau : a ≤ u := by rw [← h_loc_24123]; unfold determinant_equations_of_local_bounds; linarith [le_max_left a 4]
  have det_ne_zero_1 : C + 2 * A₁ + 30 ≤ k := by
    rw [← h_arg_10114]; unfold transfer_of_algebraic_independent_images; push_cast; linarith [Nat.le_ceil C, Nat.le_ceil A₁]
  obtain ⟨decode_assignment, E2, indexed_polynomial_row, finitary_prime_condition, integral_polynomial_hypothesis, E6, E7, E8, type_a_root_number_field_polynomial_condition, h_loc_3422, h_arg_6822, hP0, h_le_3809, h_loc_1940⟩ := exists_polynomial_gl_curve_of_nilpotent integral_finset hA h_loc_23024 det_ne_zero_1
  have h_loc_18871 : relation_witness_weight C A₁ a = 200 * C * u * k ^ 3 + 2 * A₁ + 20 := by unfold relation_witness_weight; rw [h_loc_24123, h_arg_10114]
  have e1 : h_arg_10458 = x ^ u := by rw [h_loc_22292, ← h_loc_24123]; rfl
  have e2 : h_arg_14000 = x ^ (u * k) := by
    rw [h_le_4600]; unfold paired_theta_value logarithmic_weight_2; rw [rpow_pow_eq_rpow_mul hx0.le, h_loc_24123, h_arg_10114]
  have spe_100 : h_arg_2544 = x ^ (u * k * k) := by
    rw [h_le_618]; unfold exists_scaled_theta_polynomials paired_theta_value logarithmic_weight_2; rw [rpow_pow_eq_rpow_mul hx0.le, rpow_pow_eq_rpow_mul hx0.le, h_loc_24123, h_arg_10114]
  have finite_prime_condition_of_max_valuation_diff : h_arg_11184 = x ^ (u * k * k * (30 * k)) := by
    rw [h_arg_14191]; unfold logarithmic_error_1 exists_scaled_theta_polynomials paired_theta_value logarithmic_weight_2
    rw [rpow_pow_eq_rpow_mul hx0.le, rpow_pow_eq_rpow_mul hx0.le, rpow_pow_eq_rpow_mul hx0.le]
    simp only [Nat.cast_mul, Nat.cast_ofNat, h_loc_24123, h_arg_10114]
  have h_loc_15065 : N₀ = ⌈x ^ (u * 25)⌉₊ := by
    rw [hN₀]; unfold degree_sum_le_cubic_bound logarithmic_weight_2; rw [rpow_pow_eq_rpow_mul hx0.le]; simp only [Nat.cast_ofNat, h_loc_24123]
  have h_loc_24655 : κ = ⌈x ^ (A₁ * 2)⌉₊ := by
    rw [hκ]; unfold exists_integral_lift_of_integer; rw [Real.rpow_neg hx0.le, inv_inv, rpow_pow_eq_rpow_mul hx0.le]
    simp only [Nat.cast_ofNat]
  have h_loc_3941 : N' = ⌈x ^ (u * k * k * (25 * C))⌉₊ := by
    rw [hN']; unfold pow_le_pow_of_exponent_bound exists_scaled_theta_polynomials paired_theta_value logarithmic_weight_2
    rw [rpow_pow_eq_rpow_mul hx0.le, rpow_pow_eq_rpow_mul hx0.le, ← Real.rpow_mul hx0.le, h_loc_24123, h_arg_10114]
  have h_loc_22988 : N'' = ⌈(10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C)) ^ 2⌉₊ := by
    rw [h_loc_21775]; unfold power_growth_estimate_of_le_pow
    rw [← hN', ← h_le_618, ← h_arg_14191, spe_100, finite_prime_condition_of_max_valuation_diff, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
  have h_loc_1560 : (N₀ : ℝ) ≤ x ^ (u * 25 + 1) := by rw [h_loc_15065]; exact ceil_rpow_le_rpow_succ hx2 (by linarith)
  have h_loc_13547 : (κ : ℝ) ≤ x ^ (A₁ * 2 + 1) := by rw [h_loc_24655]; exact ceil_rpow_le_rpow_succ hx2 (by linarith)
  have h_loc_11258 : (N' : ℝ) ≤ x ^ (u * k * k * (25 * C) + 1) := by rw [h_loc_3941]; exact ceil_rpow_le_rpow_succ hx2 h_le_3809
  have h_ne_zero_861 := Real.rpow_pos_of_pos hx0 (u * k * k * C)
  have hB0 := Real.rpow_pos_of_pos hx0 (u * k * k * (30 * k) * C)
  have h_le_5288 : 0 ≤ x ^ (u * k * k * C) * N' := mul_nonneg h_ne_zero_861.le (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ u := mono hx1 decode_assignment
  · rw [e1, e2]; exact mono hx1 E2
  · rw [e2, spe_100]; exact mono hx1 indexed_polynomial_row
  · rw [spe_100, finite_prime_condition_of_max_valuation_diff]; exact mono hx1 finitary_prime_condition
  · rw [finite_prime_condition_of_max_valuation_diff, h_loc_18871]; exact mono hx1 integral_polynomial_hypothesis
  · push_cast; rw [e2]
    exact le_trans (mat_101 hx1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_loc_1560 h_loc_13547) (mono hx1 E6)
  · rw [spe_100, finite_prime_condition_of_max_valuation_diff, ← Real.rpow_mul hx0.le]; exact mono hx1 E7
  · rw [h_loc_24655]; exact one_le_ceil_of_pos (Real.rpow_pos_of_pos hx0 _)
  · rw [h_loc_3941]; exact one_le_ceil_of_pos (Real.rpow_pos_of_pos hx0 _)
  · rw [h_loc_22988]; exact one_le_ceil_of_pos (pow_pos (by linarith) 2)
  · rw [finite_prime_condition_of_max_valuation_diff]; exact le_trans h_loc_11258 (mono hx1 E8)
  · have hAN : x ^ (u * k * k * C) * N' ≤ x ^ (u * k * k * (30 * k) * C) :=
      le_trans (mat_101 hx1 h_ne_zero_861.le (Nat.cast_nonneg _) le_rfl h_loc_11258) (mono hx1 type_a_root_number_field_polynomial_condition)
    have hB : 10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C) ≤
        11 * x ^ (u * k * k * (30 * k) * C) := by linarith
    have hsq := pow_le_pow_left₀ (by linarith) hB 2
    have h_loc_13487 : (11 * x ^ (u * k * k * (30 * k) * C)) ^ 2 =
        121 * x ^ (u * k * k * (30 * k) * C * 2) := by
      rw [mul_pow, rpow_pow_eq_rpow_mul hx0.le]; norm_num
    have number_field_polynomial_4 : 1 ≤ x ^ (u * k * k * (30 * k) * C * 2) := Real.one_le_rpow hx1 h_loc_1940
    have hc := Nat.ceil_lt_add_one
      (sq_nonneg (10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C)))
    have h_loc_4888 := coeff_mul_sub_extremes_mem (c := 122) (p := u * k * k * (30 * k) * C * 2) hx1 (by linarith)
    rw [h_loc_22988, h_loc_18871]
    exact le_trans (by linarith) (le_trans h_loc_4888 (mono hx1 h_loc_3422))
  · push_cast
    rw [finite_prime_condition_of_max_valuation_diff]
    have h_loc_4062 : (L : ℝ) ≤ x ^ u := le_trans hL (mono hx1 hau)
    have hr1 : (r : ℝ) + 1 ≤ x ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hrx
    have s1 := mat_101 hx1 (Nat.cast_nonneg _) (by positivity) h_loc_4062 hr1
    have s2 := mat_101 hx1 (by positivity) (Nat.cast_nonneg _) s1 h_loc_1560
    have mul_vec_eq_zero_of_det_ne_zero := mat_101 hx1 (by positivity) (Nat.cast_nonneg _) s2 h_loc_13547
    have determinant_product_equations_of_pos := mat_101 hx1 (by positivity) (Nat.cast_nonneg _) mul_vec_eq_zero_of_det_ne_zero h_loc_11258
    have det_102 := mat_101 hx1 (by positivity) (by positivity) determinant_product_equations_of_pos hr1
    exact le_trans det_102 (mono hx1 h_arg_6822)

end LogarithmicWeights_2

theorem eventually_log_scale_bound : ∀ (C cp ϑ A₁ a : ℝ), ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogarithmicScaleHypotheses C cp ϑ A₁ a x η n m L side →
    ∀ (ChainMatrixConditions A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 : ℝ),
    ChainParameterIdentities C cp A₁ a x η n m side ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 →
      x ≤ h_arg_10458 ∧ h_arg_10458 ≤ h_arg_14000 ∧ h_arg_14000 ≤ h_arg_2544 ∧ h_arg_2544 ≤ h_arg_11184 ∧ h_arg_11184 ≤ x ^ relation_witness_weight C A₁ a ∧ ((N₀ * κ : ℕ) : ℝ) ≤ h_arg_14000 ∧
      h_arg_2544 ^ C ≤ h_arg_11184 ∧ 1 ≤ κ ∧ 1 ≤ N' ∧ 1 ≤ N'' ∧ (N' : ℝ) ≤ h_arg_11184 ∧ (N'' : ℝ) ≤ x ^ relation_witness_weight C A₁ a ∧
      ((L * (r + 1) * N₀ * κ * N' * (r + 1) : ℕ) : ℝ) ≤ h_arg_11184 ∧ (side : ℝ) ≤ x ∧ (n : ℝ) + 1 ≤ x ∧
      2 * r ≤ n ∧ ((integer_ring_criterion_of_saturation C : ℝ) + 7) * n ≤ side / 2 ∧ ((m : ℝ) + 1) / (r + 1) ≤ 4 / cp ∧ C ≤ x ∧
      4 * C / cp ≤ x := by
  intro C cp ϑ A₁ a
  obtain ⟨shifted_weierstrass_value, hxL⟩ := eventually_log_power_bounds (2 * ((integer_ring_criterion_of_saturation C : ℝ) + 7) + 2) 1 one_pos
  refine ⟨max (max 1000 C) (max (4 * C / cp) shifted_weierstrass_value), ?_⟩
  intro x hx η n m L side H ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 W
  have h_le_3283 : 1000 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have scaled_degree_difference_correction : C ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_le_704 : 4 * C / cp ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  obtain ⟨-, h_loc_23058, ten_101⟩ := hxL x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx)
  obtain ⟨h_arg_7218, polynomial_differentiation_property_holds, h_ne_zero_36, h_arg_12697, exists_congruent_lift_of_small_coordinates⟩ := LogarithmicWeights_2.small H W.r_eq h_le_3283 h_loc_23058 ten_101
  have hrx : (r : ℝ) + 1 ≤ x := by
    have h2 : ((2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast h_ne_zero_36
    push_cast at h2
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  obtain ⟨g1, cross_difference_mem, determinant_symmetry, h_arg_13090, h_arg_13960, h_arg_8848, h_arg_212, h_arg_3534, h_arg_13128, h_arg_4926, h_arg_6212, h_arg_9918, h_loc_22747⟩ :=
    LogarithmicWeights_2.large_degree_power_bounds H.one_le_constant H.twenty_le_scale h_le_3283 H.matrix_card_le hrx W.modulus_eq_prod W.kappa_eq_ceil_inv_sq W.auxiliary_index_eq W.count_eq_growth W.log_value_eq W.log_parameter_eq
      W.log_scale_eq W.log_parameter_eq_1
  exact ⟨g1, cross_difference_mem, determinant_symmetry, h_arg_13090, h_arg_13960, h_arg_8848, h_arg_212, h_arg_3534, h_arg_13128, h_arg_4926, h_arg_6212, h_arg_9918, h_loc_22747, h_arg_7218, polynomial_differentiation_property_holds, h_ne_zero_36, h_arg_12697,
    exists_congruent_lift_of_small_coordinates, scaled_degree_difference_correction, h_le_704⟩

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1
