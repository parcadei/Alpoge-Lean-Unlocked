module

public import P.InvariantPairEstimate_M07945
public import P.ExistsParameterLambdaGe_M68482

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.PrimeConfiguration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem invariant_pair_family_estimate {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) (wed_100 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (c ρ₀ : ℝ≥0) (hc : (c : ℝ) + r + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (g α)) (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α) (exh_100 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    FiniteIndexData.cartier_image_condition (Inv_100.smul c (eval2_pderiv_sum_smul_map Q' v ρ₀ (invariant_family_of_approximations ρ₀ J))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) := by
  have h_ne_zero_706 := aev_102
  obtain ⟨h_loc_434, -, -⟩ := h_ne_zero_706
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  set G : ℝ := sc.G with h_loc_7129
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with h_loc_22791
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_thirtieth_power
  have matrix_comparison_of_local_data : 0 ≤ k := Real.rpow_nonneg adj_101.le _
  have h_mem_1604 : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have h_loc_22210 : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have h_le_7234 : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) h_loc_434 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear h_loc_434
  have val_151 : 1 ≤ k := le_trans (by norm_num) h_le_7234
  have hle_120 : sc.T ≤ G := sc.cubic_splitting_bound
  have h_le_955 : k ^ 20 ≤ sc.T := by rw [h_mem_1604]; exact pow_le_pow_right₀ val_151 (by norm_num)
  have h_le_2554 : k ^ 20 ≤ G := h_le_955.trans hle_120
  have h_le_7950 : k ^ 10 ≤ G := (pow_le_pow_right₀ val_151 (by norm_num)).trans h_le_2554
  have h_loc_213 : k ≤ G := (le_self_pow₀ val_151 (by norm_num)).trans h_le_2554
  have continuous_matrix_eq : 1 ≤ G := val_151.trans h_loc_213
  have hne_106 : 0 < G := by linarith
  have h_le_4239 : (10 : ℝ) ^ 100 ≤ G := by
    have := pow_le_pow_left₀ (by norm_num) h_le_7234 20
    rw [← pow_mul] at this
    exact this.trans h_le_2554
  have differential_eq : G ≤ G ^ 2 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have hc0 : (0 : ℝ) ≤ c := c.2
  have h_lt_505 : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_loc_24255 : (c : ℝ) ≤ k := by linarith
  have hrk : (r : ℝ) + ρ₀ ≤ k := by linarith
  have hY := ExtendedRiemannHypothesis_1.PrimeDistribution_13.modular_product_card_estimate aev_102 ρ₀ hrk J hnm
  rw [h_loc_22210] at hY
  obtain ⟨ω, hω⟩ := ExtendedRiemannHypothesis_1.PrimeDistribution_13.exists_parameter_lambda_ge ((G ^ 18) ^ 140)
  have h_loc_4634 : SeparatedScaleBounds (G ^ 18) (G ^ 2) (1 / G ^ 2) :=
    { bound_refl := by linarith [le_self_pow₀ continuous_matrix_eq (by norm_num : (18 : ℕ) ≠ 0)]
      power_lower_bound := by  linarith
      scale_condition_eq := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
      log_identity := by  rw [← pow_mul]; exact pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
      inv_scale_le := le_rfl
      inv_le_one_1 := (div_le_one (by positivity)).2 (one_le_pow₀ continuous_matrix_eq)
      exists_bounded_degree_coefficients := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ k ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), k := Finset.sum_le_sum fun α _ => exh_100 α
      _ = N * k := by simp [Finset.sum_const, Finset.card_univ, h_loc_22791]
      _ ≤ k * k := mul_le_mul_of_nonneg_right hnm matrix_comparison_of_local_data
      _ = k ^ 2 := by ring
  have h_le_7296 : Real.log G ≤ G := by linarith [Real.log_le_sub_one_of_pos hne_106]
  have hL : Real.log (k / (1 / G ^ 2)) ≤ 3 * G := by
    have h1 : k / (1 / G ^ 2) ≤ G ^ 3 := by
      rw [div_div_eq_mul_div, div_one, show G ^ 3 = G ^ 2 * G by ring, mul_comm]
      exact mul_le_mul_of_nonneg_left h_loc_213 (by positivity)
    calc Real.log (k / (1 / G ^ 2)) ≤ Real.log (G ^ 3) := Real.log_le_log (by positivity) h1
      _ = 3 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * G := by linarith
  have h_le_4325 : Real.log (G ^ 18) ≤ 18 * G := by
    rw [Real.log_pow]; push_cast; linarith
  have h_le_6709 : 0 ≤ Real.log (G ^ 18) := Real.log_nonneg (one_le_pow₀ continuous_matrix_eq)
  have hA : 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) ≤ 160 * k ^ 2 * G := by
    have h1 : (r : ℝ) + ρ₀ + 1 ≤ 2 * k := by linarith
    have h2 : 1 + Real.log (k / (1 / G ^ 2)) ≤ 4 * G := by linarith
    calc 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) ≤ 20 * (2 * k) * k * (4 * G) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) matrix_comparison_of_local_data) h2
          · linarith [Real.log_nonneg (show (1 : ℝ) ≤ k / (1 / G ^ 2) by
              rw [div_div_eq_mul_div, div_one]; exact one_le_mul_of_one_le_of_one_le val_151 (one_le_pow₀ continuous_matrix_eq))]
          · positivity
      _ = 160 * k ^ 2 * G := by ring
  have valuation_condition_of_analytic_hypotheses : k ^ 2 * G ≤ k ^ 10 * G := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ val_151 (by norm_num)) hne_106.le
  have h_le_515 : k ≤ k ^ 10 * G := by
    have := mul_le_mul (le_self_pow₀ val_151 (by norm_num : (10 : ℕ) ≠ 0)) continuous_matrix_eq zero_le_one (by positivity)
    linarith
  have hR1 : k ^ 10 * G + 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) + r + 2 ≤
      200 * k ^ 10 * G := by
    nlinarith
  have h_loc_8110 : 200 * k ^ 10 * G ≤ G ^ 2 := by
    have h1 : 200 * k ^ 10 ≤ k ^ 11 := by
      rw [show k ^ 11 = k * k ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg matrix_comparison_of_local_data 10)
    have h2 : k ^ 11 ≤ G := (pow_le_pow_right₀ val_151 (by norm_num)).trans h_le_2554
    calc 200 * k ^ 10 * G ≤ G * G := mul_le_mul_of_nonneg_right (h1.trans h2) hne_106.le
      _ = G ^ 2 := by ring
  have h_le_7368 : 3 * k ≤ G := by
    have : 3 * k ≤ k * k := mul_le_mul_of_nonneg_right (by linarith) matrix_comparison_of_local_data
    have h2 : k * k ≤ G := by rw [← pow_two]; exact (pow_le_pow_right₀ val_151 (by norm_num)).trans h_le_2554
    linarith
  have h_loc_3220 : (r : ℝ) + 2 ≤ G := by linarith
  have analytic_norm_bound_eq : ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ 18 * G ^ 14 := by
    calc ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G * (G ^ 2) ^ 6 * (18 * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h_loc_3220 (by positivity)) h_le_4325 h_le_6709 (by positivity)
      _ = 18 * G ^ 14 := by ring
  have hD0 : k ^ 10 * G ^ 2 ≤ G ^ 14 := by
    calc k ^ 10 * G ^ 2 ≤ G * G ^ 2 := mul_le_mul_of_nonneg_right h_le_7950 (by positivity)
      _ = G ^ 3 := by ring
      _ ≤ G ^ 14 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have integral_extension_eq : (19 : ℝ) * 10 ^ 9 ≤ G ^ 4 := by
    have := le_self_pow₀ continuous_matrix_eq (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have hD : k ^ 10 * G ^ 2 + ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G ^ 18 / 10 ^ 9 := by
    have h1 : 19 * G ^ 14 * 10 ^ 9 ≤ G ^ 18 := by
      calc 19 * G ^ 14 * 10 ^ 9 = (19 * 10 ^ 9) * G ^ 14 := by ring
        _ ≤ G ^ 4 * G ^ 14 := mul_le_mul_of_nonneg_right integral_extension_eq (by positivity)
        _ = G ^ 18 := by ring
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hE := finite_weight_family_estimate (q' := Q') h_loc_4634 v ρ₀ (hrk.trans (h_loc_213.trans differential_eq)) (σ := k) val_151 (h_loc_213.trans differential_eq) hH
    (hR1.trans h_loc_8110) hD hY
  have combine_polynomial_atlases : (c : ℝ) ≤ G ^ 2 := h_loc_24255.trans (h_loc_213.trans differential_eq)
  have hM := cartier_image_smul h_loc_4634 c combine_polynomial_atlases (hR1.trans h_loc_8110) hD hE
  refine cartier_image_condition_mono hM ?_ ?_ ?_
  ·
    have h1 : (c : ℝ) * (k ^ 10 * G + 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) + r + 2) ≤
        k * (200 * k ^ 10 * G) :=
      (mul_le_mul_of_nonneg_left hR1 hc0).trans (mul_le_mul_of_nonneg_right h_loc_24255 (by positivity))
    have h2 : k * (200 * k ^ 10 * G) ≤ G ^ 2 := by
      have h3 : k * (200 * k ^ 10) ≤ G := by
        have : 200 * k ^ 11 ≤ k ^ 12 := by
          rw [show k ^ 12 = k * k ^ 11 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h12 : k ^ 12 ≤ G := (pow_le_pow_right₀ val_151 (by norm_num)).trans h_le_2554
        calc k * (200 * k ^ 10) = 200 * k ^ 11 := by ring
          _ ≤ k ^ 12 := this
          _ ≤ G := h12
      calc k * (200 * k ^ 10 * G) = k * (200 * k ^ 10) * G := by ring
        _ ≤ G * G := mul_le_mul_of_nonneg_right h3 hne_106.le
        _ = G ^ 2 := by ring
    have h4 : 1 / G ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ continuous_matrix_eq)
    have h5 : 2 * G ^ 2 ≤ G ^ 4 := by
      have : 2 ≤ G ^ 2 := by linarith
      calc 2 * G ^ 2 ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = G ^ 4 := by ring
    linarith
  ·
    have h1 : (c : ℝ) * (k ^ 10 * G ^ 2 + ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18)) ≤
        G * (19 * G ^ 14) :=
      (mul_le_mul_of_nonneg_left (by linarith) hc0).trans
        (mul_le_mul_of_nonneg_right (h_loc_24255.trans h_loc_213) (by positivity))
    have h2 : (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G ^ 12 * (18 * G) := by
      rw [← pow_mul]; exact mul_le_mul_of_nonneg_left h_le_4325 (by positivity)
    have h3 : 37 * G ^ 15 ≤ G ^ 20 := by
      have h5 : (37 : ℝ) ≤ G ^ 5 := by linarith [le_self_pow₀ continuous_matrix_eq (by norm_num : (5 : ℕ) ≠ 0)]
      calc 37 * G ^ 15 ≤ G ^ 5 * G ^ 15 := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = G ^ 20 := by ring
    have h4 : G ^ 13 ≤ G ^ 15 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    have e1 : G * (19 * G ^ 14) = 19 * G ^ 15 := by ring
    have e2 : G ^ 12 * (18 * G) = 18 * G ^ 13 := by ring
    linarith
  ·
    set u : ℝ := 1 / sc.T ^ 2 with hu
    have hu0 : 0 ≤ u := by positivity
    have h_loc_17460 : 1 / G ^ 2 ≤ u := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ adj_101.le hle_120 2)
    have h2u : 2 / sc.T ^ 2 = 2 * u := by rw [hu]; ring
    have hw : 2 * ((r : ℝ) + ρ₀) + r + 3 ≤ 6 * k := by linarith
    have hw0 : 0 ≤ 2 * ((r : ℝ) + ρ₀) + r + 3 := by linarith
    have ho : 2 / sc.T ^ 2 + (2 * ((r : ℝ) + ρ₀) + r + 3) * (1 / G ^ 2) ≤ 8 * k * u := by
      have := mul_le_mul hw h_loc_17460 (by positivity) (by linarith)
      have h_loc_4741 : 2 * u ≤ 2 * k * u := mul_le_mul_of_nonneg_right (by linarith) hu0
      rw [h2u]; linarith
    have h1 : (c : ℝ) * (2 / sc.T ^ 2 + (2 * ((r : ℝ) + ρ₀) + r + 3) * (1 / G ^ 2)) ≤ k * (8 * k * u) :=
      (mul_le_mul_of_nonneg_left ho hc0).trans (mul_le_mul_of_nonneg_right h_loc_24255 (by positivity))
    have h_loc_102 : 9 * k ^ 2 ≤ sc.T := by
      have : 9 * k ^ 2 ≤ k ^ 3 := by
        rw [show k ^ 3 = k * k ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact this.trans (by rw [h_mem_1604]; exact pow_le_pow_right₀ val_151 (by norm_num))
    have hlo_156 : 9 * k ^ 2 * u ≤ 1 / sc.T := by
      calc 9 * k ^ 2 * u ≤ sc.T * u := mul_le_mul_of_nonneg_right h_loc_102 hu0
        _ = 1 / sc.T := by rw [hu]; field_simp
    have e1 : k * (8 * k * u) = 8 * k ^ 2 * u := by ring
    have h_loc_5274 : u ≤ k ^ 2 * u := le_mul_of_one_le_left hu0 (one_le_pow₀ val_151)
    linarith

end ExtendedRiemannHypothesis_1.complex_period_condition.PrimeConfiguration

