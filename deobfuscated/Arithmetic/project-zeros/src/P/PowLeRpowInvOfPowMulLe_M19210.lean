module
public import P.ExistsNonnegUniformBound_M14122
public import P.SeparatedScaleBounds_M23067

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteEntropy_1.SignedIntervalSums

theorem polynomial_scale_comparison {x a₄ ρ T B c c' L R : ℝ} (hx : 10000 ≤ x) (hB : 100 * |B| ≤ x) (pol_110 : 1 ≤ T)
    (hX1 : 1 ≤ x ^ a₄) (hρ : ρ ≤ x ^ a₄) (hc1 : 1 ≤ c) (hc : c ≤ x ^ a₄ * (2 * x)) (h_le_2307 : 1 ≤ c')
    (hc' : c' ≤ x ^ a₄ * x) (h_lt_325 : 0 ≤ L) (hL : L ≤ |B| * x) (hR : x ^ (3 * a₄ + 10) ≤ R) :
    ρ * Real.sqrt c + 1 / T + 100 * Real.sqrt (c' * x ^ 4) * L ≤ R := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have hB0 := abs_nonneg B
  have hsq : ∀ y : ℝ, 1 ≤ y → Real.sqrt y ≤ y := fun y hy =>
    (Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ y); linarith)).trans
      (Real.sqrt_sq (by linarith)).le
  have h_le_4943 : x ^ (3 * a₄ + 10) = (x ^ a₄) ^ 3 * x ^ 10 := by
    rw [Real.rpow_add hxpos, show (3 : ℝ) * a₄ = a₄ * ((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hxpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h_le_4943] at hR
  have h_lt_505 : 0 ≤ ρ ∨ ρ < 0 := le_or_gt 0 ρ
  have e1 : ρ * Real.sqrt c ≤ x ^ a₄ * (x ^ a₄ * (2 * x)) := by
    rcases h_lt_505 with h_lt_505 | h_lt_505
    · exact mul_le_mul hρ ((hsq _ hc1).trans hc) (Real.sqrt_nonneg _) (by positivity)
    · have : ρ * Real.sqrt c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h_lt_505.le (Real.sqrt_nonneg _)
      have : 0 ≤ x ^ a₄ * (x ^ a₄ * (2 * x)) := by positivity
      linarith
  have det_eq_weight_two_minor : (1 : ℝ) ≤ c' * x ^ 4 := one_le_mul_of_one_le_of_one_le h_le_2307 (one_le_pow₀ hx1)
  have e2 : Real.sqrt (c' * x ^ 4) ≤ x ^ a₄ * x * x ^ 4 :=
    (hsq _ det_eq_weight_two_minor).trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  have spe_100 : 100 * Real.sqrt (c' * x ^ 4) * L ≤ 100 * (x ^ a₄ * x * x ^ 4) * (|B| * x) :=
    mul_le_mul (by linarith) hL h_lt_325 (by positivity)
  have finite_prime_condition_of_max_valuation_diff : 100 * |B| * (x ^ a₄ * x ^ 6) ≤ x * (x ^ a₄ * x ^ 6) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  have integral_polynomial_hypothesis_of_aux_conditions : 1 / T ≤ 1 := (div_le_one adj_101).mpr pol_110
  have hX2 : (x ^ a₄) ^ 2 ≤ (x ^ a₄) ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_loc_12064 : x ^ a₄ ≤ (x ^ a₄) ^ 3 := by simpa using pow_le_pow_right₀ hX1 (by norm_num : 1 ≤ 3)
  have h13 : (1 : ℝ) ≤ (x ^ a₄) ^ 3 := one_le_pow₀ hX1
  have f1 := mul_le_mul_of_nonneg_right hX2 (by positivity : (0 : ℝ) ≤ 2 * x)
  have f2 := mul_le_mul_of_nonneg_right h_loc_12064 (by positivity : (0 : ℝ) ≤ x ^ 7)
  have map_ring_bifiltration_exp_mul_exp := mul_le_mul_of_nonneg_right h13 (by positivity : (0 : ℝ) ≤ x)
  have g1 : 3 * x ≤ x ^ 2 := by nlinarith
  have g2 : 2 * x ^ 9 ≤ x ^ 10 := by nlinarith [pow_nonneg hxpos.le 9]
  have hlo_156 : 3 * x + x ^ 7 ≤ x ^ 10 := by
    linarith [pow_le_pow_right₀ hx1 (show 2 ≤ 9 by norm_num), pow_le_pow_right₀ hx1 (show 7 ≤ 9 by norm_num)]
  have lie_bracket_matrix_intertwine := mul_le_mul_of_nonneg_left hlo_156 (by positivity : (0 : ℝ) ≤ (x ^ a₄) ^ 3)
  linarith

theorem weighted_error_absorption {x A ε o T Φ F c c' w def_101 : ℝ} (MultiplicativeBifiltration a : ℕ) (hx : 10000 ≤ x) (pol_110 : 1 ≤ T)
    (hw : x ^ (MultiplicativeBifiltration + a + 6) ≤ w) (h_mem_1890 : w ≤ T) (exists_norm_reduction : w ≤ Real.sqrt T) (hε0 : 0 ≤ ε) (congruent_one_pow : ε ≤ x ^ (-(A + 1)))
    (hA : A ≤ MultiplicativeBifiltration) (ho : o ≤ w⁻¹) (h_le_1058 : def_101 = w⁻¹) (h_le_1160 : 1 ≤ Φ) (h_mem_578 : Φ ≤ x ^ a * x) (hF : F ≤ Φ)
    (hc' : 0 < c') (hcc : c ≤ 4 * c') :
    o + 2 * (1 / T) + 5 * (1 / T) + (ε * Real.sqrt (c / c') + def_101 + def_101 + F / Real.sqrt T) * Real.sqrt Φ +
      2 * Φ / T ≤ x ^ (-A) * Real.sqrt Φ := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have hw0 : 0 < w := lt_of_lt_of_le (pow_pos hxpos _) hw
  have h_le_1086 : 0 ≤ w⁻¹ := by positivity
  have h_le_2031 : 0 < Real.sqrt T := Real.sqrt_pos.mpr adj_101
  have h_diff : 0 < x ^ (-A) := Real.rpow_pos_of_pos hxpos _
  have h_mem_1674 : (x ^ MultiplicativeBifiltration)⁻¹ ≤ x ^ (-A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hxpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hA)
  have h_le_8797 : ε ≤ x ^ (-A) / x := by
    refine congruent_one_pow.trans (le_of_eq ?_)
    rw [show -(A + 1) = -A - 1 by ring, Real.rpow_sub hxpos, Real.rpow_one]
  have h_loc_12721 : c / c' ≤ 4 := by
    rw [div_le_iff₀ hc']
    exact hcc
  have hsr : Real.sqrt (c / c') ≤ 2 := by
    calc _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h_loc_12721
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hε₁ : ε * Real.sqrt (c / c') + def_101 + def_101 ≤ x ^ (-A) / 4 + 2 * w⁻¹ := by
    have h1 := mul_le_mul h_le_8797 hsr (Real.sqrt_nonneg _) (by positivity)
    have h2 : x ^ (-A) / x * 2 ≤ x ^ (-A) / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hxpos (by norm_num)]
      have := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ x by linarith) h_diff.le
      linarith
    rw [h_le_1058]
    linarith
  have h_loc_15221 : 1 / T ≤ w⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hw0 h_mem_1890
  have h_le_5388 : F / Real.sqrt T ≤ Φ * w⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hF (inv_anti₀ hw0 exists_norm_reduction) (by positivity) (by linarith)
  have h_le_4792 : 2 * Φ / T ≤ 2 * Φ * w⁻¹ := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h_loc_15221 (by linarith)
  have hlo_102 : 26 * Φ * x ^ MultiplicativeBifiltration ≤ w := by
    refine le_trans ?_ hw
    rw [pow_add, pow_add]
    have h_loc_12469 : 26 * x ≤ x ^ 6 := by
      have h2 : 26 * x ≤ x ^ 2 := by nlinarith
      linarith [pow_le_pow_right₀ hx1 (show 2 ≤ 6 by norm_num)]
    have h1 : 26 * Φ ≤ x ^ a * x ^ 6 := by
      have := mul_le_mul_of_nonneg_left h_loc_12469 (by positivity : (0 : ℝ) ≤ x ^ a)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ x ^ MultiplicativeBifiltration)
    linarith
  have h_le_4381 : 13 * Φ * w⁻¹ ≤ x ^ (-A) / 2 := by
    have hxA : 0 < x ^ MultiplicativeBifiltration := by positivity
    have h1 : 13 * Φ * w⁻¹ ≤ (x ^ MultiplicativeBifiltration)⁻¹ / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hw0]
      have h2 : (x ^ MultiplicativeBifiltration)⁻¹ / 2 * (26 * Φ * x ^ MultiplicativeBifiltration) ≤ (x ^ MultiplicativeBifiltration)⁻¹ / 2 * w :=
        mul_le_mul_of_nonneg_left hlo_102 (by positivity)
      have h3 : (x ^ MultiplicativeBifiltration)⁻¹ / 2 * (26 * Φ * x ^ MultiplicativeBifiltration) = 13 * Φ := by
        field_simp
        ring
      linarith
    linarith
  have h_loc_15388 : (1 : ℝ) ≤ Real.sqrt Φ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt h_le_1160
  have hsum : ε * Real.sqrt (c / c') + def_101 + def_101 + F / Real.sqrt T ≤ x ^ (-A) / 4 + 2 * w⁻¹ + Φ * w⁻¹ := by
    linarith
  have g1 := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ Real.sqrt Φ)
  have g2 : o + 2 * (1 / T) + 5 * (1 / T) ≤ 8 * w⁻¹ * Real.sqrt Φ := by
    have := le_mul_of_one_le_right h_le_1086 h_loc_15388
    linarith
  have lift_compatibility_of_intertwining : 2 * Φ * w⁻¹ ≤ 2 * Φ * w⁻¹ * Real.sqrt Φ := le_mul_of_one_le_right (by positivity) h_loc_15388
  have level_subgroup_of_matrix_and_polynomial : (x ^ (-A) / 4 + 13 * Φ * w⁻¹) * Real.sqrt Φ ≤ x ^ (-A) * Real.sqrt Φ :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have polynomial_bound_of_joint_filtration := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_1160 h_le_1086) (Real.sqrt_nonneg Φ)
  linarith

theorem separated_scale_bounds_sq {H T : ℝ} {ω : com_125.indexed_polynomial_family_parameter_condition} (hT : 10 ^ 12 ≤ T) (hH : T ^ 3 ≤ H) (hΛ : (H * T) ^ 280 ≤ ω.Λ) :
    ExtendedRiemannHypothesis_1.FiniteIndexData.SeparatedScaleBounds ((H * T) ^ 2) T (1 / T) := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have adj_101 : (0 : ℝ) < T := by linarith
  have hle_101 : 1 ≤ H := le_trans (one_le_pow₀ pol_110) hH
  have h_le_1647 : T ≤ H * T := le_mul_of_one_le_left adj_101.le hle_101
  have h_le_5507 : 1 ≤ H * T := pol_110.trans h_le_1647
  have h_le_3803 : H * T ≤ (H * T) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_le_5507 (by linarith : (0 : ℝ) ≤ H * T)
    linarith
  refine ⟨le_trans (by norm_num) (hT.trans (h_le_1647.trans h_le_3803)), le_trans (by norm_num) hT, h_le_1647.trans h_le_3803, ?_,
    le_rfl, (div_le_one adj_101).mpr pol_110, ⟨ω, ?_⟩⟩
  · calc T ^ 8 = (T ^ 3) ^ 2 * T ^ 2 := by ring
      _ ≤ H ^ 2 * T ^ 2 := by gcongr
      _ = (H * T) ^ 2 := by ring
  · calc ((H * T) ^ 2) ^ 140 = (H * T) ^ 280 := by ring
      _ ≤ ω.Λ := hΛ

theorem pow_le_rpow_inv_of_pow_mul_le {x T : ℝ} (hx1 : 1 ≤ x) (adj_101 : 0 < T) (k n : ℕ) (hn : n ≠ 0) (h : x ^ (k * n) ≤ T) :
    x ^ k ≤ T ^ ((n : ℝ)⁻¹) := by
  have h1 : (x ^ k) ^ n ≤ (T ^ ((n : ℝ)⁻¹)) ^ n := by
    rw [← pow_mul, Real.rpow_inv_natCast_pow adj_101.le hn]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn).mp h1

theorem three_mul_small_power_le {T : ℝ} (adj_101 : 0 < T) (hu : 4 ≤ T ^ (1 / 1000 : ℝ)) : 3 * T ^ (1 / 1000 : ℝ) ≤ T := by
  have h_loc_4982 : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h2 : (T ^ (1 / 1000 : ℝ)) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [h_loc_4982] at h2
  have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ T ^ (1 / 1000 : ℝ) by linarith)
    (by linarith : (0 : ℝ) ≤ T ^ (1 / 1000 : ℝ))
  nlinarith

theorem scale_error_absorption {x A ε o T Φ F c c' def_101 : ℝ} (MultiplicativeBifiltration a : ℕ) (hx : 10000 ≤ x) (pol_110 : 1 ≤ T)
    (hw : x ^ (MultiplicativeBifiltration + a + 6) ≤ T ^ (1 / 243 : ℝ)) (hε0 : 0 ≤ ε) (congruent_one_pow : ε ≤ x ^ (-(A + 1))) (hA : A ≤ MultiplicativeBifiltration)
    (ho : o ≤ T ^ (-(1 / 2 : ℝ))) (h_le_1058 : def_101 = T ^ (-((1 / 3 : ℝ) ^ 5))) (h_le_1160 : 1 ≤ Φ) (h_mem_578 : Φ ≤ x ^ a * x)
    (hF : F ≤ Φ) (hc' : 0 < c') (hcc : c ≤ 4 * c') :
    o + 2 * (1 / T) + 5 * (1 / T) + (ε * Real.sqrt (c / c') + def_101 + def_101 + F / Real.sqrt T) * Real.sqrt Φ +
      2 * Φ / T ≤ x ^ (-A) * Real.sqrt Φ := by
  have adj_101 : (0 : ℝ) < T := by linarith
  have hw0 : 0 < T ^ (1 / 243 : ℝ) := by positivity
  have h_mem_1890 : T ^ (1 / 243 : ℝ) ≤ T := by
    calc T ^ (1 / 243 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = T := Real.rpow_one _
  have exists_norm_reduction : T ^ (1 / 243 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_8561 : def_101 = (T ^ (1 / 243 : ℝ))⁻¹ := by
    rw [h_le_1058, show ((1 / 3 : ℝ) ^ 5) = 1 / 243 by norm_num, Real.rpow_neg adj_101.le]
  have ho' : o ≤ (T ^ (1 / 243 : ℝ))⁻¹ := by
    refine ho.trans ?_
    rw [Real.rpow_neg adj_101.le]
    exact inv_anti₀ hw0 exists_norm_reduction
  refine weighted_error_absorption MultiplicativeBifiltration a hx pol_110 hw h_mem_1890 ?_ hε0 congruent_one_pow hA ho' h_le_8561 h_le_1160 h_mem_578 hF hc' hcc
  rw [Real.sqrt_eq_rpow]
  exact exists_norm_reduction

end ExtendedRiemannHypothesis_1.FiniteEntropy_1.SignedIntervalSums
