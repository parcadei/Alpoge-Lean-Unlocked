module
public import P.UltrascaleGrowthBounds_M20042
public import P.ResidueConditionMono_M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.LogarithmicEstimates_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.FiniteEntropy_1 ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

theorem exp_integer_scale_mul_le_two_1 {η : ℝ} (hη : 0 < η) (h_loc_22427 : η ≤ 100⁻¹) : Real.exp (integer_scale η * η) ≤ 1.9 := by
  have h1 : (integer_scale η : ℝ) * η ≤ Real.log 1.8 + η := by
    unfold integer_scale
    have h3 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (Real.log 1.8 / η)) hη
    have h2 : Real.log 1.8 / η * η = Real.log 1.8 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  have h3 : Real.exp (integer_scale η * η) ≤ 1.8 * Real.exp η := by
    calc Real.exp (integer_scale η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h1
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have he : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
  have hA := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) (Real.exp_pos η).le
  have hB := mul_le_mul_of_nonneg_left h_loc_22427 (Real.exp_pos η).le
  norm_num at hA hB h3 ⊢
  nlinarith

theorem separated_scales_of_power_bound {ω : indexed_polynomial_family_parameter_condition} {h T : ℝ} (h_le_3732 : 1 ≤ h) (h_le_889 : 10 ^ 9 ≤ T) (h_loc_7889 : T ^ 15 ≤ h)
    (hΛ : (h * T) ^ 420 ≤ ω.Λ) : FiniteIndexData.SeparatedScaleBounds ((h * T) ^ 3) (T ^ 2) (T ^ 2)⁻¹ := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have h_loc_16353 : T ≤ h * T := le_mul_of_one_le_left adj_101.le h_le_3732
  have h_loc_7722 : (1 : ℝ) ≤ h * T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have h_loc_8943 : T ^ 16 ≤ h * T := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h_loc_7889 adj_101.le
  have h_le_7667 : h * T ≤ (h * T) ^ 3 := le_self_pow₀ h_loc_7722 (by norm_num)
  have polynomial_relation_iff : T ≤ T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have h_le_7563 : T ^ 2 ≤ T ^ 16 := pow_le_pow_right₀ pol_110 (by norm_num)
  exact
    { bound_refl := by linarith
      power_lower_bound := by  linarith
      scale_condition_eq := by  linarith
      log_identity := by
        calc (T ^    2) ^ 8 = T ^ 16 := by ring
          _ ≤ _ :=   by linarith
      inv_scale_le := by rw [one_div]
      inv_le_one_1 := inv_le_one_of_one_le₀ (by linarith)
      exists_bounded_degree_coefficients := ⟨ω, by
        calc ((h *   T) ^ 3) ^ 140 = (h * T) ^ 420 := by ring
          _ ≤ _ :=   hΛ⟩ }

theorem scaled_error_le_one {Θ k ϖ : ℝ} {extension_set_of_finset c : ℕ} (hΘ : 2 ≤ Θ) (matrix_comparison_of_local_data : 0 ≤ k)
    (hk : k ≤ 2 * ((Θ ^ 4) ^ extension_set_of_finset * Θ ^ 20)) (h_ne_zero_1094 : 0 ≤ ϖ) (hϖ : ϖ ≤ Θ ^ (-((c : ℝ) / 10)))
    (hc : (8 * extension_set_of_finset + 21) * 10 ≤ c) : k * (Θ ^ 4) ^ extension_set_of_finset * ϖ ≤ 1 := by
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have hA : k * (Θ ^ 4) ^ extension_set_of_finset ≤ Θ ^ (8 * extension_set_of_finset + 21) := by
    calc k * (Θ ^ 4) ^ extension_set_of_finset ≤ 2 * ((Θ ^ 4) ^ extension_set_of_finset * Θ ^ 20) * (Θ ^ 4) ^ extension_set_of_finset := by gcongr
      _ = 2 * Θ ^ (8 * extension_set_of_finset + 20) := by rw [← pow_mul]; ring
      _ ≤ Θ * Θ ^ (8 * extension_set_of_finset + 20) := by gcongr
      _ = Θ ^ (8 * extension_set_of_finset + 21) := by ring
  have hB : Θ ^ (8 * extension_set_of_finset + 21) * Θ ^ (-((c : ℝ) / 10)) ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h_le_3767]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    have : ((8 * extension_set_of_finset + 21 : ℕ) : ℝ) * 10 ≤ c := by exact_mod_cast hc
    push_cast at this ⊢
    linarith
  calc k * (Θ ^ 4) ^ extension_set_of_finset * ϖ ≤ Θ ^ (8 * extension_set_of_finset + 21) * Θ ^ (-((c : ℝ) / 10)) :=
        mul_le_mul hA hϖ h_ne_zero_1094 (by positivity)
    _ ≤ 1 := hB

theorem log_two_mul_le_pow {Θ k : ℝ} {K : ℕ} (hΘ : 2 ≤ Θ) (hk : 0 < k) (h_le_8571 : 2 * k ≤ Θ ^ K)
    (hK : (K : ℝ) ≤ 3 * Θ) : Real.log (2 * k) ≤ Θ ^ 4 := by
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have h_le_6185 : Real.log Θ ≤ Θ := by have := Real.log_le_sub_one_of_pos h_le_3767; linarith
  have h_le_4500 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith)
  have h_le_1350 : (3 : ℝ) ≤ Θ ^ 2 := by nlinarith
  calc Real.log (2 * k) ≤ Real.log (Θ ^ K) := Real.log_le_log (by linarith) h_le_8571
    _ = (K : ℝ) * Real.log Θ := Real.log_pow _ _
    _ ≤ (3 * Θ) * Θ := mul_le_mul hK h_le_6185 h_le_4500 (by positivity)
    _ ≤ Θ ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left h_le_1350 (sq_nonneg Θ)]

theorem matrix_algebra_conditions_rescale {extension_set_of_finset c : ℕ} {Θ : ℝ} {sc : RationalUltrascale} {h η : ℝ} {M : ℕ} (h_le_5806 : 1 ≤ Θ) (hc : 4 * extension_set_of_finset ≤ c)
    (hE : RationalMatrixAlgebraConditions c Θ sc h η M) : RationalMatrixAlgebraConditions extension_set_of_finset (Θ ^ 4) sc h η M := by
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have h_le_4227 : Θ ≤ Θ ^ 4 := le_self_pow₀ h_le_5806 (by norm_num)
  have decode_assignment := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.RationalMatrixAlgebraConditions.mono (show extension_set_of_finset ≤ c by omega) hE
  have finitary_prime_condition := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.RationalMatrixAlgebraConditions.mono hc hE
  exact { decode_assignment with
    power_le_tensor_height := by rw [← pow_mul]; exact finitary_prime_condition.power_le_tensor_height
    scale_eq_4 := by
      have h := finitary_prime_condition.scale_eq_4
      have hh : (Θ ^ 4) ^ (-(extension_set_of_finset : ℝ)) = Θ ^ (-((4 * extension_set_of_finset : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast Θ 4, ← Real.rpow_mul h_le_3767.le]; congr 1; push_cast; ring
      rw [hh]; exact h
    scaled_log_sq_le := decode_assignment.scaled_log_sq_le.trans h_le_4227
    log_scale_bound_1 := decode_assignment.log_scale_bound_1.trans h_le_4227
    log_scale_1 := decode_assignment.log_scale_1.trans h_le_4227 }

theorem ultrascale_matrix_estimate (extension_set_of_finset nat_matrix_to_real cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * extension_set_of_finset + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (extension_set_of_finset + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : UltrascaleSizeConditions (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (F : UltrascaleGrowthBounds extension_set_of_finset c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    WeightedUltrascaleParameters extension_set_of_finset (Θ ^ 4) w sc h η m f (measure_threshold_1 Θ) (integer_coefficients (bounded_analytic_chart_of_prime extension_set_of_finset Θ)) (bounded_analytic_chart_of_prime extension_set_of_finset Θ) (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))
    (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) (window_scale h Θ) (differential_dependence_of_paired_bounds extension_set_of_finset h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4) := by
  have h_loc_7234 : (100 : ℝ) ≤ Θ := by have := F.hundred_le_theta; norm_num at this; linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_3732 : (1 : ℝ) ≤ h := by simpa using F.T_pow 0 (Nat.zero_le _)
  have log_height_linear_family : (0 : ℝ) < h := by linarith
  have theta_pow_le_scale_1 : Θ ≤ sc.T := by simpa using F.theta_pow_le_scale 1 (by omega)
  have h_le_4227 : Θ ≤ Θ ^ 4 := le_self_pow₀ h_le_5806 (by norm_num)
  have h_loc_3391 : (4 : ℝ) ≤ Θ ^ 3 := le_trans (by linarith) (le_self_pow₀ h_le_5806 (by norm_num))
  have h_le_2473 : 4 * Θ ≤ Θ ^ 4 := by nlinarith only [h_loc_3391, h_le_3767]
  have h_le_1820 : (8 : ℝ) ≤ Θ ^ 10 := le_trans (by linarith) (le_self_pow₀ h_le_5806 (by norm_num))
  have hcR : (10 ^ 6 : ℝ) ≤ c := by exact_mod_cast (by omega : 10 ^ 6 ≤ c)
  have h_le_5037 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_474 : 1 ≤ Real.log sc.T := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have h_loc_13345 : (c : ℝ) ≤ 3 * Θ := by
    linarith only [F.mul_log_scale_le, mul_le_mul_of_nonneg_left h_le_474 (Nat.cast_nonneg (α := ℝ) c)]
  have exc_100 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have h_le_6659 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_loc_4792 : (Θ + 2) * Real.log 2 + 1 ≤ 4 * Θ := by
    linarith only [mul_le_mul_of_nonneg_left exc_100.le (by linarith : (0 : ℝ) ≤ Θ + 2), h_loc_7234]
  have hM2 : (2 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := F.two_le_size
  have h_loc_22993 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have h_loc_11725 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (4 * Θ) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    linarith only [h1, F.step_bound, h_loc_22993]
  have prime_measure_eq_4 : (3 : ℝ) ≤ (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Θ ^ 4) ^ extension_set_of_finset := one_le_pow₀ (one_le_pow₀ h_le_5806)
    have h2 : Θ ≤ Θ ^ 20 := le_self_pow₀ h_le_5806 (by norm_num)
    have h3 := mul_le_mul h1 h2 h_le_3767.le (by positivity)
    linarith only [h3, F.scale_pow_le_current_index_1, h_loc_7234]
  have h_le_5596 : (Θ ^ 4) ^ extension_set_of_finset * Θ ^ 20 = Θ ^ (4 * extension_set_of_finset + 20) := by rw [← pow_mul, ← pow_add]
  have valuation_condition_of_analytic_hypotheses : (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) ≤ 2 * Θ ^ (4 * extension_set_of_finset + 20) := h_le_5596 ▸ F.jet_submodule_le
  have h_le_8571 : 2 * (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) ≤ Θ ^ (4 * extension_set_of_finset + 21) := by
    calc 2 * (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) ≤ 4 * Θ ^ (4 * extension_set_of_finset + 20) := by linarith
      _ ≤ Θ * Θ ^ (4 * extension_set_of_finset + 20) := by gcongr; linarith
      _ = Θ ^ (4 * extension_set_of_finset + 21) := by ring
  have h_mem_1543 : (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hK : Θ ^ (4 * extension_set_of_finset + 21) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      calc Θ ^ (4 * extension_set_of_finset + 21) = Θ ^ (((1000 * (4 * extension_set_of_finset + 21) : ℕ) : ℝ) * (1 / 1000 : ℝ)) := by
            rw [← Real.rpow_natCast]; congr 1; push_cast; ring
        _ = (Θ ^ (1000 * (4 * extension_set_of_finset + 21))) ^ (1 / 1000 : ℝ) := by
            rw [Real.rpow_mul h_le_3767.le, Real.rpow_natCast]
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) (F.theta_pow_le_scale _ (by omega)) (by norm_num)
    linarith
  have h_loc_6494 : sc.T ^ extension_set_of_finset ≤ (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) := by
    calc sc.T ^ extension_set_of_finset = sc.T ^ (extension_set_of_finset + 1) / sc.T := by rw [pow_succ]; field_simp
      _ ≤ h / Θ ^ (4 * extension_set_of_finset + 10) :=
          div_le_div₀ log_height_linear_family.le (F.T_pow _ (by omega))      (by positivity) (F.theta_pow_le_scale _ (by omega))
      _ ≤ _ := F.two_le_order
  have hθ : (measure_threshold_1 Θ : ℝ) = (Θ ^ 10)⁻¹ := by
    rw [measure_threshold_1, Real.coe_toNNReal _ (by positivity), Real.rpow_neg h_le_3767.le,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have differential_compatibility_5 : (4 : ℝ) ≤ ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ) := by
    have h1 : Θ ^ (1 : ℝ) ≤ Θ ^ ((c : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le h_le_5806 (by linarith)
    rw [Real.rpow_one] at h1
    linarith [F.scale_power_mul_succ_le]
  have h_loc_22427 : η ≤ 100⁻¹ := by
    have h1 : Θ ^ (-(c : ℝ)) ≤ Θ ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h_le_5806 (by linarith)
    rw [Real.rpow_neg_one] at h1
    exact F.scale_eq_4.trans (h1.trans (inv_anti₀ (by norm_num) h_loc_7234))
  have h_mem_1607 : Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have hsq : ∀ x : ℝ, 1 ≤ x → Real.sqrt x ≤ x := fun x hx =>
      (Real.sqrt_le_sqrt (by nlinarith only [hx] : x ≤ x ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    exact hsq _ (by linarith)
  have polynomial_relation_iff : sc.T ≤ sc.T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have h_le_8075 : Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T ^ 2 := by
    calc Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)
        ≤ Θ ^ 3 * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := mul_le_mul_of_nonneg_left h_mem_1607 (by positivity)
      _ ≤ sc.T * sc.T := mul_le_mul (F.theta_pow_le_scale 3 (by omega)) h_loc_11725 (by positivity) (by positivity)
      _ = sc.T ^ 2 := by ring
  have h_le_6314 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (mul_le_mul_of_nonneg_left h_loc_4792 (by positivity)).trans F.step_bound
  have h_loc_2318 := H.log_dyadic_lower_bound 0 (Nat.zero_le _)
  rw [Real.log_pow] at h_loc_2318
  have hcc : (extension_set_of_finset : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : extension_set_of_finset + 1 ≤ c)
  have hl : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  exact {
    ne := inferInstance
    env := by rw [Fintype.card_prod, Fintype.card_fin]; exact matrix_algebra_conditions_rescale h_le_5806 (by omega) H.env
    two_le_order := h_loc_6494
    exists_uniform_prime_thresholds := H.exists_uniform_prime_thresholds
    exists_group_factorization := H.exists_group_factorization
    valuation_eval_le_one := H.valuation_eval_le_one
    ratio := exp_integer_scale_mul_le_two_1 F.inv_sq_pos h_loc_22427
    twice_height_div_le_theta := by
      have h_ne_zero_782 : h ≠ 0 := log_height_linear_family.ne'
      have h_ne_zero_651 : Θ ≠ 0 := h_le_3767.ne'
      rw [hθ, window_scale]; exact le_of_eq (by field_simp)
    norm_theta_le_of_entry_bound := by
      have h_loc_9582 : (measure_threshold_1 Θ : ℝ) ≤ 1 / 8 := by rw [hθ, one_div]; exact inv_anti₀ (by norm_num) h_le_1820
      exact_mod_cast h_loc_9582
    scale_pow_le_current_index_1 := by exact_mod_cast prime_measure_eq_4
    jet_submodule_le := h_mem_1543
    inj := by
      intro a b hab
      apply Fin.ext
      simp only [integer_coefficients, add_left_inj] at hab
      exact_mod_cast hab
    nodes := by
      intro v
      refine ⟨?_, ?_⟩
      · simp only [integer_coefficients]; omega
      · simp only [integer_coefficients]; push_cast
        exact_mod_cast (by have := v.isLt; omega : (v : ℕ) + 1 ≤ bounded_analytic_chart_of_prime extension_set_of_finset Θ)
    log_height_le_small_pow := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < bounded_analytic_chart_of_prime extension_set_of_finset Θ)
      have h2 := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 100)
      linarith
    prime_measure_estimate_pos := NNReal.coe_pos.mp (lt_of_lt_of_le (by positivity) h_loc_6494)
    log_node_product_eq_sum := by rw [F.t_eq]; field_simp
    scale_product_le_lambda := by rw [window_scale]; nlinarith only [h_le_1820, log_height_linear_family]
    le_of_maximal_lie_bound := by
      have h2 : (2 : ℝ) ≤ Θ ^ (4 * extension_set_of_finset + 10) := le_trans (by linarith) (le_self_pow₀ h_le_5806 (by omega))
      calc (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * extension_set_of_finset + 10) := F.le_of_maximal_lie_bound
        _ ≤ h := by rw [div_le_iff₀ (by positivity)]; nlinarith only [h2, log_height_linear_family]
    scale_power_mul_succ_le := differential_compatibility_5
    abs_mul_symplectic_le := F.abs_mul_symplectic_le
    varpi_sq_eq := by
      rw [scale_function, Real.sq_sqrt]
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by linarith)
    varpi_nonneg := F.varpi_nonneg
    weighted_varpi_le_one := scaled_error_le_one (by linarith) (Nat.cast_nonneg _) F.jet_submodule_le F.varpi_nonneg F.log_measure_le_rpow (by omega)
    m_le_n := H.nat_abs_le_level_bound
    zc_nonneg := H.zc_nonneg
    mul_add_le_three_mul := H.mul_add_le_three_mul
    floor := by linarith only [h_loc_2318, hl, mul_le_mul_of_nonneg_right hcc h_le_5037]
    log_sum_le_mul_log_two := by
      have h2 : (extension_set_of_finset : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
        mul_le_mul_of_nonneg_right (by linarith) h_le_5037
      linarith only [H.floor, h2]
    ceil := by linarith
    one_le_z := by
      have : 0 ≤ (Θ + 2) * Real.log 2 := mul_nonneg (by linarith) h_le_6659.le
      linarith
    valuation_bound_of_transcendental_ratio := h_le_6314
    nat_abs_le_level_bound := by
      have h_loc_23855 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith only [F.succ_mul_le_energy_one, h_loc_23855, h_le_4227]
    le_theta := by linarith
    log_twice_height_le_theta := log_two_mul_le_pow (by linarith) (by linarith) h_le_8571
      (le_trans (by exact_mod_cast (by omega : 4 * extension_set_of_finset + 21 ≤ c)) h_loc_13345)
    rat := separated_scales_of_power_bound h_le_3732 (by have := F.hundred_le_theta; linarith) (F.T_pow 15 (by omega))
      ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h_le_3732 pol_110) (by omega)).trans H.env.bound_trans_eq)
    error_le_inv_time := inv_anti₀ adj_101 polynomial_relation_iff
    le_half_scale := by linarith only [h_le_8075, sq_nonneg sc.T]
    add_six_le_fifth_pow := by
      have real_log_identity : sc.T ^ 5 ≤ sc.G ^ 5 := pow_le_pow_left₀ adj_101.le sc.cubic_splitting_bound 5
      have h_loc_10886 : sc.T ^ 2 ≤ sc.T ^ 5 := pow_le_pow_right₀ pol_110 (by norm_num)
      linarith only [real_log_identity, h_loc_10886, h_le_8075, polynomial_relation_iff, h_loc_22210]
    div_sqrt_card_le_theta := by
      have hs : 0 < Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Real.sqrt_pos.mpr (by linarith)
      rw [mul_div_right_comm, mul_div_assoc, div_self hs.ne', mul_one]
      have h3 := mul_le_mul_of_nonneg_right h_le_5806 (by positivity : (0 : ℝ) ≤ Θ ^ 3)
      linarith only [h3, h_loc_3391]
    card_mul_le_scale_1 := by linarith only [h_le_6314, h_loc_22993, polynomial_relation_iff]
    log_size_le_theta := by
      rw [Real.log_pow]; push_cast
      linarith only [H.env.scaled_log_sq_le, h_le_2473, h_le_3767]
    le_inv_sqrt_scale := by
      have h_loc_21124 : sc.T⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      have : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by positivity
      linarith only [h_loc_21124, H.valuation_le_one_of_integral_model, this]
    aux_le_one := by
      have : Θ ^ (-c₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h_le_5806
        (by have : (0 : ℝ) ≤ extension_set_of_finset := Nat.cast_nonneg _; linarith)
      linarith
    lo_le := by linarith [H.lo_le]
    root_submonoid_le := H.root_submonoid_le }

theorem ultrascale_matrix_approximation (extension_set_of_finset nat_matrix_to_real cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * extension_set_of_finset + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (extension_set_of_finset + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : UltrascaleSizeConditions (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (F : UltrascaleGrowthBounds extension_set_of_finset c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    UltrafilterWindowBounds nat_matrix_to_real w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) := by
  have h_loc_7234 : (100 : ℝ) ≤ Θ := by have := F.hundred_le_theta; norm_num at this; linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_3732 : (1 : ℝ) ≤ h := by simpa using F.T_pow 0 (Nat.zero_le _)
  have exc_100 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have h_le_6659 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_loc_4792 : (Θ + 2) * Real.log 2 + 1 ≤ 4 * Θ := by
    linarith only [mul_le_mul_of_nonneg_left exc_100.le (by linarith : (0 : ℝ) ≤ Θ + 2), h_loc_7234]
  have hM2 : (2 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := F.two_le_size
  have h_loc_22993 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have h_loc_11725 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (4 * Θ) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    linarith only [h1, F.step_bound, h_loc_22993]
  have h_mem_1607 : Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have hsq : ∀ x : ℝ, 1 ≤ x → Real.sqrt x ≤ x := fun x hx =>
      (Real.sqrt_le_sqrt (by nlinarith only [hx] : x ≤ x ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    exact hsq _ (by linarith)
  have polynomial_relation_iff : sc.T ≤ sc.T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have h_le_8075 : Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T ^ 2 := by
    calc Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)
        ≤ Θ ^ 3 * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := mul_le_mul_of_nonneg_left h_mem_1607 (by positivity)
      _ ≤ sc.T * sc.T := mul_le_mul (F.theta_pow_le_scale 3 (by omega)) h_loc_11725 (by positivity) (by positivity)
      _ = sc.T ^ 2 := by ring
  have h_le_6314 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (mul_le_mul_of_nonneg_left h_loc_4792 (by positivity)).trans F.step_bound
  have h_loc_2318 := H.log_dyadic_lower_bound 0 (Nat.zero_le _)
  rw [Real.log_pow] at h_loc_2318
  exact {
    inv_sq_pos := F.inv_sq_pos
    lo_nonneg := H.zc_nonneg.trans H.mul_add_le_three_mul
    mul_add_le_three_mul := H.mul_add_le_three_mul
    exists_small_power_specialization := H.env.exists_small_power_specialization
    linear_count_le_log_cube := H.env.linear_count_le_log_cube.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
    exists_uniform_prime_thresholds := H.exists_uniform_prime_thresholds
    exists_group_factorization := H.exists_group_factorization
    valuation_eval_le_one := H.valuation_eval_le_one
    floor := by
      have : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg pol_110)
      linarith only [h_loc_2318, this, h_le_6659]
    ceil := by linarith
    one_le_z := by
      have : 0 ≤ (Θ + 2) * Real.log 2 := mul_nonneg (by linarith) h_le_6659.le
      linarith
    valuation_bound_of_transcendental_ratio := h_le_6314
    rat := separated_scales_of_power_bound h_le_3732 (by have := F.hundred_le_theta; have := F.theta_pow_le_scale 1 (by omega); simp at this; linarith)
      (F.T_pow 15 (by omega))
      ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h_le_3732 pol_110) (by omega)).trans H.env.bound_trans_eq)
    le_half_scale := by linarith only [h_le_8075, sq_nonneg sc.T]
    card_mul_le_scale_1 := by linarith only [h_le_6314, h_loc_22993, polynomial_relation_iff]
    root_submonoid_le := H.root_submonoid_le }

theorem configuration_scale_estimate (extension_set_of_finset nat_matrix_to_real cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * extension_set_of_finset + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (extension_set_of_finset + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : UltrascaleSizeConditions (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : UltrascaleGrowthBounds extension_set_of_finset c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (WeightedUltrascaleParameters extension_set_of_finset (Θ ^ 4) w sc h η m f (measure_threshold_1 Θ) (integer_coefficients (bounded_analytic_chart_of_prime extension_set_of_finset Θ)) (bounded_analytic_chart_of_prime extension_set_of_finset Θ) (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))
    (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) (window_scale h Θ) (differential_dependence_of_paired_bounds extension_set_of_finset h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4)) ∧
    (UltrafilterWindowBounds nat_matrix_to_real w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4)) :=
  ⟨ultrascale_matrix_estimate extension_set_of_finset nat_matrix_to_real cS c₁ hc₁ c hc hm H F, ultrascale_matrix_approximation extension_set_of_finset nat_matrix_to_real cS c₁ hc₁ c hc hm H F⟩

end ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.LogarithmicEstimates_1
