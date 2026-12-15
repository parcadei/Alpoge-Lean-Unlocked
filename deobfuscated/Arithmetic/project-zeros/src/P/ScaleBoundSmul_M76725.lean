module
public import P.EndpointWeightEstimate_M27415
public import P.ResidueCancellationEstimate_M24607
public import P.LogarithmicProductBound_M58205
public import P.IntegralLeIntervalLengthMul_M49757
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.FiberConstantEqSqrt_M11857
public import P.ExistsIntermediateFieldWithIndepGenera_M67832
public import P.FinitePointModificationCongr_M12300
public import P.DistNormalizeLeOfZero_M88122
public import P.ExistsUniformWeightPowerBound_M00188
public import P.ResidueWeightEqSucc_M71103
public import P.MatrixFamilyPairingComm_M10674
public import P.PairingSingletonEqIntegral_M94734
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.SevenLeScale_M02033


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.LocalIntegration_1.MeasureMonotonicity

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem scale_bound_smul {A : DenseRationalPlaceSystem} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : filtration_level_condition u (R / t)) : (t • u).prime_weight_bound_of_uniform_estimate (R : ℝ≥0) = t • u := by
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply Mri_100.ext
  funext a
  rw [Mri_100.truncated_filtration_step, Mri_100.smul_step_bounds (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ exc_101, neg_mul, div_mul_cancel₀ _ exc_101.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) exc_101

theorem scaled_filtration_error_le_one {A : DenseRationalPlaceSystem} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : filtration_level_condition u (R / t)) (hud : dist u x ≤ o) :
    dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := paired_integrals_unit A
  have projection_relations_vanish : dist ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [Ari_102.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have c1 : dist ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (Mri_100.lipschitz_scaled_projection (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [scale_bound_smul ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have c2 : dist ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • x) ≤ 2 * (t * o) := by
    have h3 := dist_triangle ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u) (t • x)
    linarith [dist_comm (t • u) (t • x)]
  have h3 := dist_triangle (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • x)
  linarith [dist_comm (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0))]

theorem scale_lower_bounds {c : ℕ} (hc : 1 ≤ c) {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hR : FiniteMeasureScaleBounds c sc g) {Θ : ℝ}
    (h_mem_2083 : Real.log (g.β * sc.T) ≤ Θ) (h_loc_24771 : sc.n * Real.log sc.Y ≤ Θ) : 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ := by
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_loc_22210
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 hc
    linarith
  have h_loc_8098 : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨?_, ?_⟩
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.one_le_log_scale_1
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith

theorem linear_le_two_pow (c : ℕ) (hc : 20 ≤ c) : 10 * c + 116 ≤ 2 ^ (c - 1) := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h : 2 ^ (j + 1 - 1) = 2 * 2 ^ (j - 1) := by
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
      ring
    rw [h]
    omega

theorem linear_mul_le_pow {c : ℕ} (hc : 20 ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) :
    (10 * (c : ℝ) + 116) * Θ ≤ Θ ^ c := by
  have h1 : (10 * (c : ℝ) + 116) ≤ 2 ^ (c - 1) := by exact_mod_cast linear_le_two_pow c hc
  have h2 : (2 : ℝ) ^ (c - 1) ≤ Θ ^ (c - 1) := pow_le_pow_left₀ (by norm_num) hΘ _
  have h3 : Θ ^ c = Θ ^ (c - 1) * Θ := by
    rw [← pow_succ]
    congr 1
    omega
  rw [h3]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (by linarith)

theorem le_of_sq_le_sq_of_both_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  push_neg at hc
  nlinarith

set_option maxHeartbeats 800000 in
theorem large_degree_scale_bound {k σ s T sq dg P n hi M Θ nat_matrix_to_real L2 a : ℝ} (hk : 3 ≤ k) (hσ1 : 1 ≤ σ) (hs0 : 0 ≤ s)
    (h_le_5022 : s ≤ σ) (hT : 1 ≤ T) (hM : 1 ≤ M) (hP : P ≤ M) (hP0 : 0 ≤ P) (hn : n ≤ Θ) (form_nonneg_of_mem : 0 ≤ n)
    (hΘ : 2 ≤ Θ) (hcR : 0 ≤ nat_matrix_to_real) (h_lt_325 : 0 ≤ L2) (coefficient_norm_4 : L2 ≤ 1) (hsq : sq ≤ M * n)
    (con_105 : -(M * n * hi) ≤ dg) (hhi : 0 ≤ hi) (h4 : 4 * hi ≤ k * σ) (ha : 0 ≤ a)
    (h_le_8262 : (k * σ * a) ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg + 2 * P * n * hi ^ 2 * L2 +
      nat_matrix_to_real * (M ^ 2 * Θ + 1) * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) :
    a ≤ (nat_matrix_to_real + 5) * M * Θ := by
  have h_le_6533 : 0 ≤ σ := by linarith
  have hK0 : 0 < k * σ := mul_pos (by linarith) (by linarith)
  have hK2 : 0 ≤ (k * σ) ^ 2 := sq_nonneg _
  have first_period_eq : 0 ≤ M := by linarith
  have h_loc_12930 : M * n ≤ M * Θ := mul_le_mul_of_nonneg_left hn first_period_eq
  have h_le_4507 : 0 ≤ M * n := mul_nonneg first_period_eq form_nonneg_of_mem
  have t1 : k ^ 2 * σ ^ 2 * sq ≤ (k * σ) ^ 2 * (M * Θ) := by
    have h := mul_le_mul_of_nonneg_left (hsq.trans h_loc_12930) hK2
    calc k ^ 2 * σ ^ 2 * sq = (k * σ) ^ 2 * sq := by ring
      _ ≤ _ := h
  have t2 : -(2 * k * σ * dg) ≤ (k * σ) ^ 2 * (M * Θ) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left con_105 (by linarith : (0 : ℝ) ≤ 2 * (k * σ))
    have h2 : M * n * hi ≤ M * n * (k * σ / 4) := mul_le_mul_of_nonneg_left (by linarith) h_le_4507
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * (k * σ))
    have h5 := mul_le_mul_of_nonneg_left h_loc_12930 hK2
    linarith
  have matrix_submodule_bound_combined : 2 * P * n * hi ^ 2 * L2 ≤ (k * σ) ^ 2 * (M * Θ) / 8 := by
    have h_le_3732 : hi ≤ k * σ / 4 := by linarith
    have hh : hi ^ 2 ≤ (k * σ) ^ 2 / 16 := by linarith [mul_le_mul h_le_3732 h_le_3732 hhi (by linarith)]
    have h_mem_1963 : P * n ≤ M * Θ := mul_le_mul hP hn form_nonneg_of_mem (by linarith)
    have h_le_8407 : P * n * L2 ≤ M * Θ := by
      linarith [mul_le_of_le_one_right (mul_nonneg hP0 form_nonneg_of_mem) coefficient_norm_4]
    have h_ne_zero_1186 : 0 ≤ P * n * L2 := mul_nonneg (mul_nonneg hP0 form_nonneg_of_mem) h_lt_325
    have h := mul_le_mul (by linarith : 2 * (P * n * L2) ≤ 2 * (M * Θ)) hh (sq_nonneg hi) (by linarith [mul_nonneg first_period_eq (by linarith : (0 : ℝ) ≤ Θ)])
    linarith
  have hX : k ^ 2 * σ * s ≤ (k * σ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left h_le_5022 (mul_nonneg (sq_nonneg k) h_le_6533)]
  have h_loc_16179 : 0 ≤ nat_matrix_to_real * (M ^ 2 * Θ + 1) := mul_nonneg hcR (by linarith [mul_nonneg (sq_nonneg M) (by linarith : (0 : ℝ) ≤ Θ)])
  have integral_base_of_positive_level := mul_le_mul_of_nonneg_left hX h_loc_16179
  have valuation_of_lie_reduction_1 : k ^ 2 * σ * (σ / T) ≤ (k * σ) ^ 2 := by
    have h1 : σ / T ≤ σ := div_le_self h_le_6533 hT
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg k) h_le_6533)
    linarith
  have hV : 2 ≤ M * Θ := by linarith [mul_le_mul hM hΘ (by norm_num) first_period_eq]
  have h_le_228 : M ^ 2 * Θ ≤ (M * Θ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (1 : ℝ) ≤ Θ)) (sq_nonneg M)]
  have hV2 : 2 * (M * Θ) ≤ (M * Θ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hV (by linarith : (0 : ℝ) ≤ M * Θ)]
  have hc : M * Θ * (13 / 8) + nat_matrix_to_real * (M ^ 2 * Θ + 1) + 1 ≤ ((nat_matrix_to_real + 5) * M * Θ) ^ 2 := by
    have e : ((nat_matrix_to_real + 5) * M * Θ) ^ 2 = (nat_matrix_to_real ^ 2 + 10 * nat_matrix_to_real + 25) * (M * Θ) ^ 2 := by ring
    rw [e]
    have hV4 : 4 ≤ (M * Θ) ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left h_le_228 hcR, mul_nonneg (sq_nonneg nat_matrix_to_real) (sq_nonneg (M * Θ)),
      mul_le_mul_of_nonneg_left hV4 hcR]
  have h5 := mul_le_mul_of_nonneg_left hc hK2
  have hsum : (k * σ * a) ^ 2 ≤ (k * σ * ((nat_matrix_to_real + 5) * M * Θ)) ^ 2 := by
    linarith [h_le_8262, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1, h5]
  have analytic_polynomial_condition_of_special_linear : 0 ≤ k * σ * ((nat_matrix_to_real + 5) * M * Θ) := by
    have : 0 ≤ (nat_matrix_to_real + 5) * M * Θ := mul_nonneg (mul_nonneg (by linarith) first_period_eq) (by linarith)
    exact mul_nonneg hK0.le this
  have abv_100 := le_of_sq_le_sq_of_both_nonneg analytic_polynomial_condition_of_special_linear hsum
  exact le_of_mul_le_mul_left abv_100 hK0

set_option maxHeartbeats 800000 in
theorem square_parameter_scale_bound {k σ s T sq dg P n hi M Θ nat_matrix_to_real h_loc_4207 L2 a b F : ℝ}
    (hk : 0 ≤ k) (h_ne_zero_788 : σ = s * s) (hs : 1 ≤ s) (hT : 1 ≤ T) (hM : 1 ≤ M) (hP : P ≤ M)
    (hP0 : 0 ≤ P) (hn : n ≤ Θ) (form_nonneg_of_mem : 0 ≤ n) (hΘ : 2 ≤ Θ) (hcR : 0 ≤ nat_matrix_to_real) (h_lt_325 : 0 ≤ L2) (coefficient_norm_4 : L2 ≤ 1)
    (hb : b = (nat_matrix_to_real + 5) * M * Θ) (hQ : (10 * nat_matrix_to_real + 116) * Θ ≤ h_loc_4207) (hF0 : 0 ≤ F)
    (hF : F ≤ k * σ * a + k * (4 + 5 * (σ / T))) (hab : a ≤ b)
    (h_le_8262 : (k * σ * a) ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg + 2 * P * n * hi ^ 2 * L2 +
      nat_matrix_to_real * (M ^ 2 * Θ + 1) * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) :
    F ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg +
      h_loc_4207 * M * (hi ^ 2 + M * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) := by
  have hs0 : 0 ≤ s := by linarith
  have hσ1 : 1 ≤ σ := by rw [h_ne_zero_788]; exact one_le_mul_of_one_le_of_one_le hs hs
  have h_le_6533 : 0 ≤ σ := by linarith
  have adj_101 : 0 < T := by linarith
  have first_period_eq : 0 ≤ M := by linarith
  have hu0 : 0 ≤ σ / T := div_nonneg h_le_6533 adj_101.le
  have h_loc_21716 : σ / T ≤ σ := div_le_self h_le_6533 hT
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := by
    rw [hb]
    exact mul_nonneg (mul_nonneg (by linarith) first_period_eq) (by linarith)
  have valuation_condition_of_analytic_hypotheses : 0 ≤ k ^ 2 := sq_nonneg k
  have h_le_8196 : 0 ≤ k ^ 2 * σ := mul_nonneg valuation_condition_of_analytic_hypotheses h_le_6533
  have h_loc_24386 : 0 ≤ k ^ 2 * σ * s := mul_nonneg h_le_8196 hs0
  have h_mem_1528 : 0 ≤ k ^ 2 * σ * (σ / T) := mul_nonneg h_le_8196 hu0
  have e1 : k ^ 2 * σ ≤ k ^ 2 * σ * s := le_mul_of_one_le_right h_le_8196 hs
  have h_le_5922 : 1 ≤ σ * s := one_le_mul_of_one_le_of_one_le hσ1 hs
  have e2 : k ^ 2 ≤ k ^ 2 * σ * s := by linarith [mul_le_mul_of_nonneg_left h_le_5922 valuation_condition_of_analytic_hypotheses]
  have spe_100 : k ^ 2 * (σ / T) ≤ k ^ 2 * σ * (σ / T) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right valuation_condition_of_analytic_hypotheses hσ1) hu0
  have finite_prime_condition_of_max_valuation_diff : k ^ 2 * (σ / T) ^ 2 ≤ k ^ 2 * σ * (σ / T) := by
    have h : (σ / T) ^ 2 ≤ σ * (σ / T) := by linarith [mul_le_mul_of_nonneg_right h_loc_21716 hu0]
    linarith [mul_le_mul_of_nonneg_left h valuation_condition_of_analytic_hypotheses]
  have h1 : F ^ 2 ≤ (k * σ * a + k * (4 + 5 * (σ / T))) ^ 2 := pow_le_pow_left₀ hF0 hF 2
  have h2 : (k * σ * a) * (k * (4 + 5 * (σ / T))) ≤ (k * σ * b) * (k * (4 + 5 * (σ / T))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (mul_nonneg hk h_le_6533))
      (mul_nonneg hk (by linarith))
  have h3 := mul_le_mul_of_nonneg_left e1 analytic_polynomial_condition_of_special_linear
  have h_loc_20499 : 2 ≤ M * Θ := by linarith [mul_le_mul hM hΘ (by norm_num) first_period_eq]
  have hM2 : 1 ≤ M ^ 2 := by linarith [mul_le_mul hM hM zero_le_one first_period_eq]
  have h_le_2165 : 1 ≤ M ^ 2 * Θ := by linarith [mul_le_mul hM2 (by linarith : (1 : ℝ) ≤ Θ) zero_le_one (sq_nonneg M)]
  have h_loc_10984 : M * Θ ≤ M ^ 2 * Θ := by
    linarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_left first_period_eq hM) (by linarith : (0 : ℝ) ≤ Θ)]
  have c1 : 2 * P * n * L2 ≤ h_loc_4207 * M := by
    have h_mem_1963 : P * n ≤ M * Θ := mul_le_mul hP hn form_nonneg_of_mem (by linarith)
    have h := mul_le_mul_of_nonneg_right hQ first_period_eq
    linarith [mul_le_of_le_one_right (mul_nonneg hP0 form_nonneg_of_mem) coefficient_norm_4, mul_nonneg hcR (mul_nonneg first_period_eq (by linarith : (0 : ℝ) ≤ Θ))]
  have c2 : nat_matrix_to_real * (M ^ 2 * Θ + 1) + 8 * b + 16 ≤ h_loc_4207 * M ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hQ (sq_nonneg M)
    rw [hb]
    linarith [mul_le_mul_of_nonneg_left h_le_2165 hcR, mul_le_mul_of_nonneg_left h_loc_10984 hcR]
  have curve_point_vanishing_of_fiber_hypotheses : 10 * b + 66 ≤ h_loc_4207 * M := by
    have h := mul_le_mul_of_nonneg_right hQ first_period_eq
    rw [hb]
    linarith [mul_nonneg hcR (mul_nonneg first_period_eq (by linarith : (0 : ℝ) ≤ Θ))]
  have f1 := mul_le_mul_of_nonneg_right c1 (sq_nonneg hi)
  have f2 := mul_le_mul_of_nonneg_right c2 h_loc_24386
  have map_ring_bifiltration_exp_mul_exp := mul_le_mul_of_nonneg_right curve_point_vanishing_of_fiber_hypotheses h_mem_1528
  linarith [h1, h2, h3, h_le_8262, e2, spe_100, finite_prime_condition_of_max_valuation_diff, f1, f2, map_ring_bifiltration_exp_mul_exp]

end ExtendedRiemannHypothesis_1.BlockNormalForm.LocalIntegration_1.MeasureMonotonicity
