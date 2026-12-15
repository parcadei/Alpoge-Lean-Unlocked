module
public import P.FiniteListScaleEstimate_M30493
public import P.RootWeightBounds_M19812

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.LogarithmicEstimates_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.FiniteEntropy_1 ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

set_option maxHeartbeats 800000 in
theorem large_exponent_finite_measure_bound (extension_set_of_finset nat_matrix_to_real cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * extension_set_of_finset + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (extension_set_of_finset + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : UltrascaleSizeConditions (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : UltrascaleGrowthBounds extension_set_of_finset c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (2 * (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) * ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ) ≤ 2 ^ G) ∧
    (weighted_count_estimate h η m f e E + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), multiplicity_weight η m f s * ((e' s : ℝ) - e s) +
      multiplicity_weight η m f m) + L.sum * ultrascale_error_1 extension_set_of_finset sc h η (Fintype.card (Λ × Fin (m + 1))) (bounded_analytic_chart_of_prime extension_set_of_finset Θ) (Θ ^ 4) (window_scale h Θ)
      (Θ ^ (-c₁) / 4) (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) (differential_dependence_of_paired_bounds extension_set_of_finset h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10) ∧
    (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) ∧
    (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹) ≤
    o + sc.T⁻¹ / 4) ∧
    (ε + L.sum * ((Θ ^ 4) ^ extension_set_of_finset * (Real.sqrt (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
    L.length * o₁ sc ≤ Θ ^ (-c₁) / 4) ∧
    ((Θ + 2) * Real.log 2 + (Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + (70 + extension_set_of_finset) * Real.log sc.T + 20 * Θ ^ 4) +
    (lo + (nat_matrix_to_real + 30) * Real.log sc.T) + (L.sum * (Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U) ∧
    (0 ≤ weighted_count_estimate h η m f e E) ∧
    (0 ≤ ultrascale_error_1 extension_set_of_finset sc h η (Fintype.card (Λ × Fin (m + 1))) (bounded_analytic_chart_of_prime extension_set_of_finset Θ) (Θ ^ 4) (window_scale h Θ) (Θ ^ (-c₁) / 4)
      (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) (differential_dependence_of_paired_bounds extension_set_of_finset h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ∧
    0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ∧ 0 ≤ (sc.T ^ 2)⁻¹ ∧
    0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) ∧ 0 ≤ 2 * (sc.T ^ 2)⁻¹ ∧
    0 ≤ (Θ ^ 4) ^ extension_set_of_finset * (Real.sqrt (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc ∧ 0 ≤ o₁ sc ∧
    0 ≤ Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + 50 * Real.log sc.T ∧ 0 ≤ 10 * Real.log sc.T ∧
    0 ≤ Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + (70 + extension_set_of_finset) * Real.log sc.T + 20 * Θ ^ 4 ∧ 0 ≤ lo + (nat_matrix_to_real + 30) * Real.log sc.T) ∧
    (weighted_count_estimate h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), multiplicity_weight η m f s * ((e' s : ℝ) - e s) +
      L.sum * ultrascale_error_1 extension_set_of_finset sc h η (Fintype.card (Λ × Fin (m + 1))) (bounded_analytic_chart_of_prime extension_set_of_finset Θ) (Θ ^ 4) (window_scale h Θ) (Θ ^ (-c₁) / 4)
        (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) (differential_dependence_of_paired_bounds extension_set_of_finset h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10) ∧
    (∀ s ≤ m, Real.log (2 ^ e' s) + 30 * Real.log sc.T ≤
    U - (L.sum * (Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))) ∧
    (lo + (cS + 30) * Real.log sc.T ≤
    U - (L.sum * (Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))) := by
  have hc' : 1000000 * (extension_set_of_finset + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1) ≤ c := by
    have h := hc
    norm_num at h
    omega
  have h_loc_15537 : 10 ^ 6 * (extension_set_of_finset + ⌈c₁⌉₊ + 1) ≤ c := by norm_num; omega
  have h_le_2591 : (10 : ℝ) ^ 9 ≤ Θ := F.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_le_2591
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) F.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_22882 : (10 : ℝ) ^ 11 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) F.hundred_le_thirtieth_power
  have hcR : (1000000 : ℝ) ≤ c := by exact_mod_cast (show 1000000 ≤ c by omega)
  have h_le_5037 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_4601 : 1000000 * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right hcR h_le_5037) F.mul_log_scale_le
  have exc_100 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have h_le_6659 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_le_1350 : Θ ^ 2 ≤ sc.T := F.theta_pow_le_scale 2 (by omega)
  have h_le_2888 : (10 : ℝ) ^ 9 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_le_2591 h_le_3767.le
    linarith
  have theta_pow_le_scale_1 : (10 : ℝ) ^ 9 * Θ ≤ sc.T := by linarith
  have combined_bound_eq : sc.T ^ 3 ≤ h := F.T_pow 3 (by omega)
  have h_le_5289 : sc.T ≤ sc.T ^ 3 := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ pol_110 : (1 : ℝ) ≤ sc.T ^ 2) adj_101.le
    linarith
  have hh : (10 : ℝ) ^ 11 ≤ h := by linarith
  have log_height_linear_family : 0 ≤ h := by linarith
  have lie_103 : (0 : ℝ) ≤ L.sum := Nat.cast_nonneg _
  have hlen0 : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have hlen : (L.length : ℝ) ≤ 2 * Θ := F.exponential_scale_bound.trans F.period_index_le_exp
  have first_period_eq : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
  have h_loc_11725 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 := Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h1
    linarith [F.step_bound, F.two_le_size, mul_le_mul_of_nonneg_left h_le_5806 first_period_eq]
  have h_loc_10017 : (m : ℝ) ≤ Θ := by
    have := F.succ_mul_le_energy_one
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  have h_le_4826 : Θ⁻¹ ≤ 1 / 100 := by
    have h1 : Θ⁻¹ * Θ = 1 := inv_mul_cancel₀ h_le_3767.ne'
    have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ Θ by linarith) (inv_nonneg.2 h_le_3767.le)
    linarith
  have h_le_3447 : η ≤ 1 / 100 := by
    have := Real.rpow_le_rpow_of_exponent_le h_le_5806 (show -(c : ℝ) ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at this
    linarith [F.scale_eq_4]
  obtain ⟨h_loc_2546, hD0, hD', hw0, h_le_4465⟩ :=
    filtration_estimate_mono_exponents log_height_linear_family F.inv_sq_pos h_le_3447 H.exists_group_factorization H.valuation_eval_le_one H.linear_count_le_log_cube F.error_le H.error_nonneg H.error_le_of_box_approximation h_le_5806 h_loc_10017
  obtain ⟨hK0, h_le_3709, h_loc_1907, -⟩ := finite_list_scale_estimate extension_set_of_finset c₁ hc₁ c h_loc_15537 F
  have h_loc_24386 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) :=
    mul_nonneg (by positivity)
      (Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) pol_110)))
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = (Fintype.card Λ : ℝ) * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_lt_729 : multiplicity_weight η m f m ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [hcard]
    have := h_le_4465 m
    have : (0 : ℝ) ≤ Fintype.card Λ := Nat.cast_nonneg _
    linarith
  have h_loc_9557 : h * Real.log 2 * multiplicity_weight η m f m ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [mul_assoc]
    have := mul_le_mul_of_nonneg_right exc_100 (hw0 m)
    exact mul_le_mul_of_nonneg_left (by linarith) log_height_linear_family
  have height_ratio_le : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / (100 * Θ) ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) :=
    div_le_self (mul_nonneg log_height_linear_family first_period_eq) (by linarith)
  have key : 4 * (h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2) ≤ (h * sc.T) ^ 3 / 10 ^ 10 := by
    have e0 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 ≤ sc.T ^ 3 := by
      have := mul_le_mul h_loc_11725 h_le_1350 (by positivity) adj_101.le
      have h23 : sc.T ^ 2 ≤ sc.T ^ 3 := pow_le_pow_right₀ pol_110 (by norm_num)
      linarith
    have e1 := mul_le_mul_of_nonneg_left e0 log_height_linear_family
    have e2 : 0 ≤ h * sc.T ^ 3 * (h ^ 2 - 4 * 10 ^ 10) :=
      mul_nonneg (mul_nonneg log_height_linear_family (pow_nonneg adj_101.le 3))
        (by have := mul_le_mul hh hh (by norm_num) log_height_linear_family; linarith)
    linarith
  have h_loc_24950 : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 :=
    le_mul_of_one_le_right (mul_nonneg log_height_linear_family first_period_eq) (one_le_pow₀ h_le_5806)
  have hs1 : 1 ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) by linarith [F.two_le_size])
    rwa [Real.sqrt_one] at this
  have hq : Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ := by
    rw [Real.sqrt_mul first_period_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Real.sqrt (Θ ^ 2) := Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_left exc_100 (show (0 : ℝ) ≤ Θ + 2 by linarith)
          linarith)
      _ = Θ := Real.sqrt_sq h_le_3767.le
  have h_le_5513 : Real.log (sc.T ^ 2) = 2 * Real.log sc.T := by
    rw [Real.log_pow]
    norm_num
  have h_ne_zero_861 : 0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) := mul_nonneg (by positivity) (by rw [h_le_5513]; linarith)
  have hA : 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ≤ 2000 * (Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ) * (6 * Θ / 1000000) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) (by rw [h_le_5513]; linarith)
      (by rw [h_le_5513]; linarith) (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) h_le_3767.le))
  have h_mem_1609 := mul_le_mul F.period_index_le_exp hA h_ne_zero_861 (by linarith)
  have hx0 : 0 ≤ sc.T⁻¹ := inv_nonneg.2 adj_101.le
  have h_loc_8028 : sc.T * sc.T⁻¹ = 1 := mul_inv_cancel₀ adj_101.ne'
  have h_loc_358 : sc.T * sc.T⁻¹ ^ 2 = sc.T⁻¹ := by rw [sq, ← mul_assoc, h_loc_8028, one_mul]
  have hyx : (sc.T ^ 2)⁻¹ = sc.T⁻¹ ^ 2 := (inv_pow sc.T 2).symm
  have hy0 : 0 ≤ (sc.T ^ 2)⁻¹ := by positivity
  have h_le_3738 : 10 ^ 11 * sc.T⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right h_loc_22882 hx0]
  have hx2 : sc.T⁻¹ ^ 2 ≤ sc.T⁻¹ / 10 ^ 11 := by linarith [mul_le_mul_of_nonneg_left h_le_3738 hx0]
  have hy1 : (sc.T ^ 2)⁻¹ ≤ 1 := by rw [hyx]; linarith
  have h_loc_20000 : Θ * (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ / 10 ^ 9 := by
    rw [hyx]
    linarith [mul_le_mul_of_nonneg_right theta_pow_le_scale_1 (sq_nonneg sc.T⁻¹)]
  have h_loc_4921 : (L.length : ℝ) * (sc.T ^ 2)⁻¹ ≤ 2 * Θ := by
    have := mul_le_of_le_one_right hlen0 hy1
    linarith
  have h_le_7763 : 100 * (Θ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have h_loc_18083 : (100 : ℝ) ≤ Θ ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_right h_loc_18083 (mul_nonneg h_le_3767.le (Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ)))]
  have h_le_1065 : Θ ≤ Θ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := le_mul_of_one_le_right h_le_3767.le hs1
  have hρ := mul_le_mul_of_nonneg_right H.total_degree_le (Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ))
  have hp : 0 < h / Θ ^ (4 * extension_set_of_finset + 10) := div_pos (by linarith) (pow_pos h_le_3767 _)
  have h_le_6153 : 30 / (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) ≤ 30 * Θ ^ (4 * extension_set_of_finset + 10) / h := by
    calc 30 / (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) ≤ 30 / (h / Θ ^ (4 * extension_set_of_finset + 10)) := div_le_div_of_nonneg_left (by norm_num) hp F.two_le_order
      _ = 30 * Θ ^ (4 * extension_set_of_finset + 10) / h := by rw [div_div_eq_mul_div]
  have hpT : Θ ^ (4 * extension_set_of_finset + 11) / h ≤ sc.T⁻¹ ^ 2 := by
    have h_lt_328 : Θ ^ (4 * extension_set_of_finset + 11) ≤ sc.T := F.theta_pow_le_scale _ (by omega)
    calc Θ ^ (4 * extension_set_of_finset + 11) / h ≤ sc.T / h := div_le_div_of_nonneg_right h_lt_328 log_height_linear_family
      _ ≤ sc.T / sc.T ^ 3 := div_le_div_of_nonneg_left adj_101.le (pow_pos adj_101 3) combined_bound_eq
      _ = sc.T⁻¹ ^ 2 := by field_simp <;> ring
  have h_le_8218 : Θ * (30 / (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ)) ≤ sc.T⁻¹ / 10 ^ 9 := by
    have a1 := mul_le_mul_of_nonneg_left h_le_6153 h_le_3767.le
    have a2 : Θ * (30 * Θ ^ (4 * extension_set_of_finset + 10) / h) = 30 * (Θ ^ (4 * extension_set_of_finset + 11) / h) := by ring
    rw [a2] at a1
    linarith
  have exc_101 : 0 ≤ 30 / (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) := by positivity
  have hNO := mul_le_mul_of_nonneg_right F.period_index_le_exp (show 0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) by positivity)
  have h_loc_20689 := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 2 * (sc.T ^ 2)⁻¹ by positivity)
  have hcc : (c : ℝ) - c₁ ≥ 1 := by
    have h1 : c₁ ≤ ⌈c₁⌉₊ := Nat.le_ceil c₁
    have h2 : ((⌈c₁⌉₊ : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast (show ⌈c₁⌉₊ + 1 ≤ c by omega)
    linarith
  have hsplit : Θ ^ (-(c : ℝ)) = Θ ^ (-c₁) * Θ ^ (-((c : ℝ) - c₁)) := by
    rw [← Real.rpow_add h_le_3767]
    congr 1
    ring
  have hB : Θ ^ (-((c : ℝ) - c₁)) ≤ 1 / 100 := by
    have := Real.rpow_le_rpow_of_exponent_le h_le_5806 (show -((c : ℝ) - c₁) ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at this
    linarith
  have hc0 : 0 ≤ Θ ^ (-c₁) := Real.rpow_nonneg h_le_3767.le _
  have hε : ε ≤ Θ ^ (-c₁) / 100 := by
    have := H.epsilon_le_one_div_hundred
    rw [hsplit] at this
    linarith [mul_le_mul_of_nonneg_left hB hc0]
  have hX1 : (1 : ℝ) ≤ (Θ ^ 4) ^ extension_set_of_finset * Θ ^ 20 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ h_le_5806)) (one_le_pow₀ h_le_5806)
  have val_151 : (1 : ℝ) ≤ (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) := le_trans hX1 F.scale_pow_le_current_index_1
  have h_mem_1543 : (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) ≤ sc.T := by
    have e : (Θ ^ 4) ^ extension_set_of_finset * Θ ^ 20 * Θ = Θ ^ (4 * extension_set_of_finset + 21) := by ring
    have h1 : Θ ^ (4 * extension_set_of_finset + 21) ≤ sc.T := F.theta_pow_le_scale _ (by omega)
    have h2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ by linarith) (by linarith : (0 : ℝ) ≤ (Θ ^ 4) ^ extension_set_of_finset * Θ ^ 20)
    linarith [F.jet_submodule_le]
  have h_le_555 : 0 ≤ Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) := Real.log_nonneg val_151
  have h_loc_20826 : Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) ≤ Real.log sc.T := Real.log_le_log (by linarith) h_mem_1543
  have hAU : (L.sum : ℝ) * (Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T) ≤ Θ ^ 2 := by
    have p1 := mul_le_mul_of_nonneg_right F.period_index_le_exp (show 0 ≤ Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) + 50 * Real.log sc.T by linarith)
    have p2 := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 10 * Real.log sc.T by linarith)
    have projection_eq_of_bracket_eq_zero := mul_le_mul_of_nonneg_left h_loc_20826 h_le_3767.le
    have transpose_mul_form_eq_form_mul := mul_le_mul_of_nonneg_left h_loc_4601 h_le_3767.le
    linarith
  have h5 : Θ ^ 5 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Θ ^ 10000 ≤ sc.T := F.theta_pow_le_scale 10000 (by omega)
    have h2 := Real.rpow_le_rpow (pow_nonneg h_le_3767.le _) h1 (show (0 : ℝ) ≤ 1 / 2000 by norm_num)
    have h3 : (Θ ^ 10000) ^ (1 / 2000 : ℝ) = Θ ^ 5 := by
      rw [← Real.rpow_natCast Θ 10000, ← Real.rpow_mul h_le_3767.le, ← Real.rpow_natCast Θ 5]
      norm_num
    rwa [h3] at h2
  have h_le_1310 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg adj_101.le _
  have h_le_1933 : 40 * Θ ^ 4 ≤ Θ ^ 5 := by
    linarith [mul_le_mul_of_nonneg_left (show (40 : ℝ) ≤ Θ by linarith) (pow_nonneg h_le_3767.le 4)]
  have h_le_4466 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have h_le_8316 : Θ ≤ Θ ^ 4 := by simpa using pow_le_pow_right₀ h_le_5806 (show 1 ≤ 4 by norm_num)
  have h_le_4547 : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
    linarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ by linarith) (sq_nonneg Θ)]
  have h_le_8403 : 6 * Θ ≤ Θ ^ 2 := by linarith
  have h_le_7599 : 0 ≤ Θ ^ 3 := pow_nonneg h_le_3767.le 3
  have hU := H.hundred_le_u_of_scale_separation
  have h_loc_5898 := mul_le_mul_of_nonneg_left exc_100 (show (0 : ℝ) ≤ Θ + 2 by linarith)
  have h_le_7608 : ((70 : ℝ) + extension_set_of_finset) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 70 + extension_set_of_finset ≤ c by omega)) h_le_5037) F.mul_log_scale_le
  have h_loc_104 : ((nat_matrix_to_real : ℝ) + 30) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show nat_matrix_to_real + 30 ≤ c by omega)) h_le_5037) F.mul_log_scale_le
  have h_loc_23704 : ((cS : ℝ) + 30) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show cS + 30 ≤ c by omega)) h_le_5037) F.mul_log_scale_le
  have hlo := H.lo_le
  have hle_130 : 0 ≤ lo := le_trans H.zc_nonneg H.mul_add_le_three_mul
  have h_le_1001 : 0 ≤ o₁ sc := by
    unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_nonneg adj_101.le _
  have hG : 2 * (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) * ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ) ≤ 2 ^ G := by
    have matrix_comparison_of_local_data : (0 : ℝ) < (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) := by linarith
    calc 2 * (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) * ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ) ≤ 2 * (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) * (2 ^ G / (2 * (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ))) :=
          mul_le_mul_of_nonneg_left (by unfold ultrascale_bound_1; exact min_le_left _ _) (by positivity)
      _ = 2 ^ G := by field_simp
  refine ⟨hG, ?_, ?_, ?_, ?_, ?_, hD0, ⟨hK0, h_loc_24386, h_ne_zero_861, hy0, by positivity, by positivity, ?_, h_le_1001,
    by linarith, by linarith, ?_, ?_⟩, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · exact add_nonneg (mul_nonneg (pow_nonneg (pow_nonneg h_le_3767.le 4) extension_set_of_finset)
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg F.inv_sq_pos.le _)) (Real.sqrt_nonneg _)))
      (mul_nonneg (by norm_num) h_le_1001)
  · have := mul_nonneg (show (0 : ℝ) ≤ 70 + extension_set_of_finset by positivity) h_le_5037
    have := pow_nonneg h_le_3767.le 4
    linarith
  · have := mul_nonneg (show (0 : ℝ) ≤ nat_matrix_to_real + 30 by positivity) h_le_5037
    linarith
  · linarith [mul_nonneg log_height_linear_family first_period_eq]
  · intro s hs
    have hq : Real.log (2 ^ e' s) ≤ Θ := by
      rw [Real.log_pow]
      have := F.error_le s hs
      have := mul_le_mul_of_nonneg_left exc_100 (Nat.cast_nonneg (e' s) : (0 : ℝ) ≤ e' s)
      linarith
    linarith
  · linarith

end ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.LogarithmicEstimates_1
