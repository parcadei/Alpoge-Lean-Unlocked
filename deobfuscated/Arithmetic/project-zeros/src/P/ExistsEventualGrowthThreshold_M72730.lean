module
public import P.RpowNegLeOfScale_M73266

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteEntropy_1.ExponentialLog

theorem exists_eventual_growth_threshold (CP ϑ complex_structure_intertwine A' h₀ B : ℝ) (cG cS differential_coefficient_eval : ℕ) (theta_pos_1 : 0 < ϑ) (complex_structure_intertwine_map : 12 ≤ complex_structure_intertwine) (hh₀ : 2 * A' + 60 ≤ h₀)
    (h_loc_16318 : 1000 * (⌈A'⌉₊ + ⌈complex_structure_intertwine⌉₊ + cG + cS + 20) ≤ differential_coefficient_eval) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ T : ℝ, x ^ differential_coefficient_eval ≤ T →
      1 ≤ x ∧ 1 ≤ Real.log x ∧ 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ x ∧ 10 ^ 9 ≤ (n : ℝ) ^ 4 ∧
      2 * Real.log x ^ 3 / Real.log 2 ≤ n ∧ max CP 0 * Real.log x + 1 ≤ n ∧ |B| * Real.log x ≤ n ∧
      (cG : ℝ) + cS + 2 ≤ n ∧ 0 < T ∧ Real.log 5 ≤ Real.log T ∧
      T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) / 2 ∧ 2 * n * Real.log x ^ 3 ≤ T ^ (1 / 2000 : ℝ) ∧
      T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      2 * T ^ (1 / 2000 : ℝ) + ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 3 ∧
      12 * ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) ∧ T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T / 4 ∧
      x ^ complex_structure_intertwine * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ T ^ (1 / 1000 : ℝ) ∧ ((n : ℝ) ^ 4) ^ 3 ≤ x ^ complex_structure_intertwine ∧
      2 * T ^ (-(3 / 4 : ℝ)) + T⁻¹ ≤ T ^ (-(7 / 10 : ℝ)) ∧
      ∀ η : ℝ, 0 < η → η ≤ x ^ (-h₀) →
        2 * x ^ (-(A' + 1)) + ((n : ℝ) ^ 4) ^ 6 * (T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η) ≤
          x ^ (-A') := by
  obtain ⟨exists_local_siegel_curve_relations, h5⟩ := LogExpBounds.eventually_log_pow_le_rpow ϑ theta_pos_1 0 0 ((10 : ℝ) ^ 9)
  obtain ⟨HomogeneousPresentation, abv_100⟩ := LogExpBounds.eventually_log_pow_le_rpow ϑ theta_pos_1 3 (2 / Real.log 2) 0
  obtain ⟨local_section_continuity_condition, h7⟩ := LogExpBounds.eventually_log_pow_le_rpow ϑ theta_pos_1 1 (max CP 0) 1
  obtain ⟨MatrixSpan, h_loc_9582⟩ := LogExpBounds.eventually_log_pow_le_rpow ϑ theta_pos_1 1 |B| 0
  obtain ⟨PrimeCenteredValuations, h_loc_102⟩ := LogExpBounds.eventually_log_pow_le_rpow ϑ theta_pos_1 0 0 ((cG : ℝ) + cS + 2)
  obtain ⟨h_arg_7153, h13⟩ := LogExpBounds.eventually_log_pow_add_le 3 1 0
  obtain ⟨h_arg_11562, h_le_3817⟩ := LogExpBounds.eventually_log_pow_add_le 1 45000 0
  refine ⟨max (max (max 64 (Real.exp 1)) (max exists_local_siegel_curve_relations HomogeneousPresentation)) (max (max local_section_continuity_condition MatrixSpan) (max PrimeCenteredValuations (max h_arg_7153 h_arg_11562))), ?_⟩
  intro x hx n hxn hnx T hT
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨h_le_83, hex⟩, polynomial_valuation_data, h_le_5182⟩, ⟨polynomial_data_11, h_loc_9978⟩, h_le_461, h_arg_8538, h_loc_9887⟩ := hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h_le_2154 : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hex
  have hn1 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1 theta_pos_1.le).trans hxn
  have h_loc_18170 : (n : ℝ) ≤ x := hnx.trans (by
    calc x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x)
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := by linarith
  have iterate_five_apply : (10 : ℝ) ^ 9 ≤ (n : ℝ) ^ 4 := by
    have := h5 x polynomial_valuation_data
    simp only [zero_mul, zero_add] at this
    exact (this.trans hxn).trans (le_self_pow₀ hn1 (by norm_num))
  have iterate_six_apply : 2 * Real.log x ^ 3 / Real.log 2 ≤ n := by
    have := abv_100 x h_le_5182
    have e : 2 * Real.log x ^ 3 / Real.log 2 = 2 / Real.log 2 * Real.log x ^ 3 := by ring
    rw [e]; linarith
  have mul_le_two_pow : max CP 0 * Real.log x + 1 ≤ n := by
    have := h7 x polynomial_data_11; rw [pow_one] at this; linarith
  have parameter_product_le_degree_1 : |B| * Real.log x ≤ n := by
    have := h_loc_9582 x h_loc_9978; rw [pow_one] at this; linarith
  have one_le_gamma_right : (cG : ℝ) + cS + 2 ≤ n := by
    have := h_loc_102 x h_le_461
    simp only [zero_mul, zero_add] at this
    linarith
  have adj_101 : 0 < T := lt_of_lt_of_le (pow_pos hx0 _) hT
  have h_loc_17540 : (1000 : ℝ) * (⌈A'⌉₊ + ⌈complex_structure_intertwine⌉₊ + cG + cS + 20) ≤ differential_coefficient_eval := by exact_mod_cast h_loc_16318
  have hA : A' ≤ (⌈A'⌉₊ : ℝ) := Nat.le_ceil A'
  have hAC : complex_structure_intertwine ≤ (⌈complex_structure_intertwine⌉₊ : ℝ) := Nat.le_ceil complex_structure_intertwine
  have h_ne_zero_861 : (0 : ℝ) ≤ ⌈A'⌉₊ := Nat.cast_nonneg _
  have hne_106 : (0 : ℝ) ≤ cG := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have h_loc_19157 : (1000 : ℝ) * (⌈A'⌉₊ + 32) ≤ differential_coefficient_eval := by linarith
  have h_le_7210 : complex_structure_intertwine + 20 ≤ (differential_coefficient_eval : ℝ) * (1 / 1000) := by linarith
  have h_loc_6446 : x ≤ T := (le_self_pow₀ hx1 (by omega : differential_coefficient_eval ≠ 0)).trans hT
  have pol_110 : 1 ≤ T := by linarith
  have error_lt_two_pow : Real.log 5 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have one_le_secondary_scale : T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) / 2 := by
    have q : x ^ 1 ≤ T ^ (1 / 4 : ℝ) :=
      LogExpBounds.pow_le_rpow_of_exponent_bound (k := 1) hx1 hT (r := 1 / 4) (by norm_num) (by push_cast; linarith)
    rw [pow_one] at q
    have e : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 4 : ℝ) * T ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add adj_101]; norm_num
    rw [e]
    have h0 := Real.rpow_nonneg adj_101.le (-(3 / 4 : ℝ))
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ T ^ (1 / 4 : ℝ) by linarith) h0
    linarith
  have period_coordinates_2 : Real.log x ^ 3 ≤ x := by have := h13 x h_arg_8538; linarith
  have hx3 : x ^ 3 ≤ T ^ (1 / 2000 : ℝ) :=
    LogExpBounds.pow_le_rpow_of_exponent_bound (k := 3) hx1 hT (r := 1 / 2000) (by norm_num) (by push_cast; linarith)
  have card_le_y : 2 * n * Real.log x ^ 3 ≤ T ^ (1 / 2000 : ℝ) := by
    have hlo_200 : 0 ≤ Real.log x ^ 3 := pow_nonneg (by linarith) 3
    have a1 : 2 * (n : ℝ) * Real.log x ^ 3 ≤ 2 * x * x := mul_le_mul (by linarith) period_coordinates_2 hlo_200 (by linarith)
    have a2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ x by linarith) (sq_nonneg x)
    linarith
  have hz : x ≤ T ^ (1 / 2000 : ℝ) := by
    have h1 : x ^ 1 ≤ T ^ (1 / 2000 : ℝ) :=
      LogExpBounds.pow_le_rpow_of_exponent_bound (k := 1) hx1 hT (r := 1 / 2000) (by norm_num) (by push_cast; linarith)
    rwa [pow_one] at h1
  have hyx : x ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 : x ^ 1 ≤ T ^ (1 / 1000 : ℝ) :=
      LogExpBounds.pow_le_rpow_of_exponent_bound (k := 1) hx1 hT (r := 1 / 1000) (by norm_num) (by push_cast; linarith)
    rwa [pow_one] at h1
  have hyz : T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) = T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_add adj_101]; norm_num
  have h_le_3828 : x ^ 32 ≤ T ^ (1 / 1000 : ℝ) :=
    LogExpBounds.pow_le_rpow_of_exponent_bound (k := 32) hx1 hT (r := 1 / 1000) (by norm_num) (by push_cast; linarith)
  have shifted_sq_mul_le_two_pow : T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 := h_le_3817 (T ^ (1 / 1000 : ℝ)) (h_loc_9887.trans hyx)
    rw [pow_one, Real.log_rpow adj_101] at h1
    linarith
  have h_le_2848 : ((n : ℝ) ^ 4) ^ 3 ≤ x ^ 12 := by
    rw [← pow_mul]; exact pow_le_pow_left₀ form_nonneg_of_mem h_loc_18170 _
  have h_le_5742 : 18 * x ^ 12 ≤ T ^ (1 / 1000 : ℝ) := by
    have a1 : x ≤ x ^ 20 := le_self_pow₀ hx1 (by norm_num)
    have a2 := mul_le_mul_of_nonneg_left (show (18 : ℝ) ≤ x ^ 20 by linarith) (pow_nonneg hx0.le 12)
    have e : x ^ 12 * x ^ 20 = x ^ 32 := by ring
    linarith
  have h_loc_8439 : 0 ≤ T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg adj_101.le _
  have two_pow_mul_sigma_le : 2 * T ^ (1 / 2000 : ℝ) + ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 3 := by
    have := mul_le_mul_of_nonneg_right (show (36 : ℝ) ≤ T ^ (1 / 2000 : ℝ) by linarith) h_loc_8439
    linarith
  have scaled_sum_le_bound : 12 * ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by linarith
  have auxiliary_size_bounds : T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T / 4 := by
    have q : x ^ 1 ≤ T ^ (999 / 1000 : ℝ) :=
      LogExpBounds.pow_le_rpow_of_exponent_bound (k := 1) hx1 hT (r := 999 / 1000) (by norm_num) (by push_cast; linarith)
    rw [pow_one] at q
    have e : T ^ (1 / 1000 : ℝ) * T ^ (999 / 1000 : ℝ) = T := by
      rw [← Real.rpow_add adj_101]; norm_num
    have hy0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101.le _
    have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ T ^ (999 / 1000 : ℝ) by linarith) hy0
    linarith
  have hxa : 0 ≤ x ^ complex_structure_intertwine := Real.rpow_nonneg hx0.le _
  have weighted_card_sum_le : x ^ complex_structure_intertwine * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ T ^ (1 / 1000 : ℝ) := by
    have a1 : (n : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ form_nonneg_of_mem h_loc_18170 4
    have a2 : ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ (2 * x) * (4 * x ^ 4) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have a3 : x ≤ x ^ 10 := le_self_pow₀ hx1 (by norm_num)
    have le_one_sub_inv_mul := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ x ^ 10 by linarith) (pow_nonneg hx0.le 5)
    have iterate_two_pow_le_ack : ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ x ^ 15 := by linarith
    have h_loc_2938 : x ^ (15 : ℝ) = x ^ (15 : ℕ) := by exact_mod_cast Real.rpow_natCast x 15
    calc x ^ complex_structure_intertwine * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) = x ^ complex_structure_intertwine * (((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4)) := by ring
      _ ≤ x ^ complex_structure_intertwine * x ^ 15 := mul_le_mul_of_nonneg_left iterate_two_pow_le_ack hxa
      _ = x ^ (complex_structure_intertwine + 15) := by rw [Real.rpow_add hx0, h_loc_2938]
      _ ≤ T ^ (1 / 1000 : ℝ) := LogExpBounds.rpow_le_of_pow_le hx1 hT (by norm_num) (by linarith)
  have dyadic_index_product_le : ((n : ℝ) ^ 4) ^ 3 ≤ x ^ complex_structure_intertwine := by
    have h_loc_20796 : x ^ (12 : ℝ) = x ^ (12 : ℕ) := by exact_mod_cast Real.rpow_natCast x 12
    calc ((n : ℝ) ^ 4) ^ 3 ≤ x ^ 12 := h_le_2848
      _ = x ^ (12 : ℝ) := h_loc_20796.symm
      _ ≤ x ^ complex_structure_intertwine := Real.rpow_le_rpow_of_exponent_le hx1 complex_structure_intertwine_map
  have hxi : 8 * x⁻¹ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ x by linarith) (inv_nonneg.2 hx0.le)
    rwa [mul_inv_cancel₀ hx0.ne'] at this
  have h_loc_9412 : x ^ (-(1 : ℝ)) = x⁻¹ := Real.rpow_neg_one x
  have double_sum_le_two_pow : 2 * T ^ (-(3 / 4 : ℝ)) + T⁻¹ ≤ T ^ (-(7 / 10 : ℝ)) := by
    have hw := Real.rpow_nonneg adj_101.le (-(7 / 10 : ℝ))
    have e1 : T ^ (-(3 / 4 : ℝ)) = T ^ (-(7 / 10 : ℝ)) * T ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_add adj_101]; norm_num
    have e2 : T⁻¹ = T ^ (-(7 / 10 : ℝ)) * T ^ (-(3 / 10 : ℝ)) := by
      rw [← Real.rpow_add adj_101, ← Real.rpow_neg_one T]; norm_num
    have evr_100 : T ^ (-(1 / 20 : ℝ)) ≤ x ^ (-(1 : ℝ)) :=
      LogExpBounds.rpow_neg_le_of_scale hx1 hT (by norm_num) (by linarith)
    have blm_100 : T ^ (-(3 / 10 : ℝ)) ≤ x ^ (-(1 : ℝ)) :=
      LogExpBounds.rpow_neg_le_of_scale hx1 hT (by norm_num) (by linarith)
    rw [h_loc_9412] at evr_100 blm_100
    rw [e1, e2]
    have c1 := mul_le_mul_of_nonneg_left evr_100 hw
    have c2 := mul_le_mul_of_nonneg_left blm_100 hw
    have curve_point_vanishing_of_fiber_hypotheses := mul_le_mul_of_nonneg_left hxi hw
    linarith
  refine ⟨hx1, h_le_2154, hn1, h_loc_18170, iterate_five_apply, iterate_six_apply, mul_le_two_pow, parameter_product_le_degree_1, one_le_gamma_right, adj_101, error_lt_two_pow, one_le_secondary_scale, card_le_y, shifted_sq_mul_le_two_pow, two_pow_mul_sigma_le, scaled_sum_le_bound, auxiliary_size_bounds, weighted_card_sum_le, dyadic_index_product_le, double_sum_le_two_pow, ?_⟩
  intro η hη h_le_7752
  have hP := Real.rpow_nonneg hx0.le (-A')
  have f1 : x ^ (-(A' + 1)) = x ^ (-A') * x⁻¹ := by
    rw [show -(A' + 1) = -A' + -1 by ring, Real.rpow_add hx0, h_loc_9412]
  have hR := Real.rpow_nonneg hx0.le (-(A' + 30))
  have f2 : x ^ (24 : ℕ) * x ^ (-(A' + 30)) ≤ x ^ (-(A' + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have g1 : T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have g2 : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ x ^ (-(A' + 30)) :=
    LogExpBounds.rpow_neg_le_of_scale hx1 hT (by positivity) (by norm_num; linarith)
  have lift_compatibility_of_intertwining : Real.sqrt η ≤ x ^ (-(A' + 30)) := by
    have s1 : Real.sqrt (x ^ (-h₀)) = x ^ (-h₀ * (1 / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    calc Real.sqrt η ≤ Real.sqrt (x ^ (-h₀)) := Real.sqrt_le_sqrt h_le_7752
      _ = x ^ (-h₀ * (1 / 2)) := s1
      _ ≤ x ^ (-(A' + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_lt_888 : 0 ≤ T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η :=
    add_nonneg (add_nonneg (Real.rpow_nonneg adj_101.le _) (Real.rpow_nonneg adj_101.le _)) (Real.sqrt_nonneg _)
  have h_loc_18190 : ((n : ℝ) ^ 4) ^ 6 ≤ x ^ (24 : ℕ) := by
    rw [← pow_mul]; exact pow_le_pow_left₀ form_nonneg_of_mem h_loc_18170 _
  have h_le_2509 : ((n : ℝ) ^ 4) ^ 6 * (T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η) ≤
      x ^ (24 : ℕ) * (3 * x ^ (-(A' + 30))) :=
    mul_le_mul h_loc_18190 (by linarith) h_lt_888 (pow_nonneg hx0.le _)
  have curve_point_vanishing_of_fiber_hypotheses := mul_le_mul_of_nonneg_left hxi hP
  rw [f1] at f2 ⊢
  linarith

end ExtendedRiemannHypothesis_1.FiniteEntropy_1.ExponentialLog
