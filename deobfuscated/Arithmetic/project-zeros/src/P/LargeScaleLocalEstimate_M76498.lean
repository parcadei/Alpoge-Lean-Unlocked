module

public import P.RationalUltrascale_M24752
public import P.WeightedExceptionBound_M46911
public import P.UniformBoundOfGeneratedAlgebra_M34049
public import P.FiniteWeightedFiberBound_M01786
public import P.WeightedFiberEstimateOfEntropy_M61922
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.PairingSingletonEqIntegral_M94734

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteCountingMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

set_option maxHeartbeats 800000 in
theorem large_scale_local_estimate (w : com_125.FlatUltrafilterModel) {ι : Type} [Fintype ι] (x : ι → w.A.M.F) {Γ Γ' : Type}
    (B' : characteristic_locus → Γ) (Z : characteristic_locus → Γ') (hB : Loc B') (int_109 : Loc Z) {T G P e : ℝ} (hT : 100 ≤ T) (hP : 1 ≤ P)
    (hG : P ^ 3 * T ^ 30 ≤ G) (hK : (Fintype.card ι : ℝ) ≤ T) (hH : H B' ≤ T ^ 2) (he : e ≤ (P * T ^ 2)⁻¹)
    (hx0 : ∀ i, (x i).mul_volume_ball_le_lintegral_of_circle_average = 0) (hx : ∀ i, w.WeightedFiberEstimate (x i) G G e) :
    w.WeightedFiberEstimate (filtration_level_condition_bounded_filtration_map Z (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')) (G ^ 5) (G ^ 5) P⁻¹ := by
  classical
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have hP0 : 0 < P := by linarith
  have continuous_matrix_eq_2 : (10 : ℝ) ^ 10 ≤ T ^ 5 := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have hV1 : 1 ≤ P * T ^ 10 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ pol_110)
  have hV3 : (P * T ^ 10) ^ 3 ≤ G := by
    calc (P * T ^ 10) ^ 3 = P ^ 3 * T ^ 30 := by ring
      _ ≤ G := hG
  have hV2 : (P * T ^ 10) ^ 2 ≤ G := by
    refine le_trans ?_ hV3
    exact pow_le_pow_right₀ hV1 (by norm_num)
  have h_le_420 : P * T ^ 10 ≤ G := by
    refine le_trans ?_ hV3
    calc P * T ^ 10 = (P * T ^ 10) ^ 1 := (pow_one _).symm
      _ ≤ (P * T ^ 10) ^ 3 := pow_le_pow_right₀ hV1 (by norm_num)
  have h_ne_zero_1243 : T ^ 5 * 10 ^ 10 ≤ T ^ 10 := by
    calc T ^ 5 * 10 ^ 10 ≤ T ^ 5 * T ^ 5 := by gcongr
      _ = T ^ 10 := by ring
  have h_le_7729 : ∀ C : ℝ, 0 ≤ C → C ≤ 10 ^ 10 → C * P * T ^ 5 ≤ G := by
    intro C analytic_geometry hC
    calc C * P * T ^ 5 ≤ 10 ^ 10 * P * T ^ 5 := by gcongr
      _ = P * (T ^ 5 * 10 ^ 10) := by ring
      _ ≤ P * T ^ 10 := by gcongr
      _ ≤ G := h_le_420
  have h_le_6953 : T ≤ P * T ^ 5 := by
    calc T = 1 * T ^ 1 := by ring
      _ ≤ P * T ^ 5 := mul_le_mul hP (pow_le_pow_right₀ pol_110 (by norm_num)) (by positivity) hP0.le
  have h_le_5936 : P * T ≤ P * T ^ 5 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ pol_110 (show 1 ≤ 5 by norm_num)) hP0.le
  have hle_120 : 4000 * T ≤ G := by
    have := h_le_7729 4000 (by norm_num) (by norm_num)
    linarith
  have h_le_3193 : 4 * P * T ≤ G := by
    have := h_le_7729 4 (by norm_num) (by norm_num)
    linarith
  have hne_106 : 0 < G := by linarith
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have h_le_50 : 100 ≤ G := by linarith
  have h_loc_16545 : ∀ k : ℕ, 100 * G ^ k ≤ G ^ (k + 1) := fun k => by
    rw [pow_succ]; nlinarith [pow_pos hne_106 k]
  have h_le_5658 : ∀ k : ℕ, G ^ k ≤ G ^ (k + 1) := fun k => by
    have := h_loc_16545 k; nlinarith [pow_pos hne_106 k]
  have h_le_7932 : T * G ≤ G ^ 2 := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith) hne_106.le
  have h_le_3619 : G ≤ T * G := le_mul_of_one_le_left hne_106.le pol_110
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = (P * T ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (4 * P * T)⁻¹ := ⟨_, rfl⟩
  have h_loc_21431 : 0 < e₀ := by rw [he₀]; positivity
  have prime_bound_le : 0 < δ := by rw [hδ]; positivity
  have h_le_2209 : e₀ ≤ 1 := by
    rw [he₀]; refine inv_le_one_of_one_le₀ ?_
    exact one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ pol_110)
  have hδ1 : δ ≤ 1 := by
    rw [hδ]; refine inv_le_one_of_one_le₀ ?_
    nlinarith
  have h_loc_21184 : e₀⁻¹ = P * T ^ 2 := by rw [he₀, inv_inv]
  obtain ⟨K, h_loc_10744⟩ : ∃ K : ℕ, K = Fintype.card ι + 1 := ⟨_, rfl⟩
  have hK1 : (1 : ℝ) ≤ K := by
    rw [h_loc_10744]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  have hK2 : (K : ℝ) ≤ 2 * T := by rw [h_loc_10744]; push_cast; linarith
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : ℝ, S₁ = K * (G + 2) := ⟨_, rfl⟩
  have h_loc_20382 : 0 < S₁ := by rw [hS₁]; positivity
  have h_loc_21207 : S₁ ≤ 4 * T * G := by
    rw [hS₁]
    calc (K : ℝ) * (G + 2) ≤ (2 * T) * (2 * G) := by gcongr <;> linarith
      _ = 4 * T * G := by ring
  have h_loc_12881 : 1 ≤ S₁ := by
    rw [hS₁]; nlinarith
  have hle_124 : 0 ≤ Real.log (2 * S₁ / e₀) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_loc_21431]
    linarith
  obtain ⟨h_arg_973, h_loc_8880⟩ : ∃ h_arg_973 : ℝ, h_arg_973 = K * G + 2000 * K * S₁ * Real.log (2 * S₁ / e₀) := ⟨_, rfl⟩
  have h_loc_12726 : Real.log (2 * S₁ / e₀) ≤ 2 * S₁ * (P * T ^ 2) := by
    have hq : 2 * S₁ / e₀ = 2 * S₁ * (P * T ^ 2) := by rw [div_eq_mul_inv, h_loc_21184]
    rw [hq]
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * S₁ * (P * T ^ 2) by positivity)
    linarith
  have h_ne_zero_416 : 0 ≤ h_arg_973 := by
    rw [h_loc_8880]
    positivity
  have h_le_7554 : h_arg_973 ≤ 2 * G ^ 3 := by
    have h1 : (K : ℝ) * G ≤ G ^ 3 := by
      have hKG : (K : ℝ) ≤ G := by linarith
      calc (K : ℝ) * G ≤ G * G := by gcongr
        _ = G ^ 2 := by ring
        _ ≤ G ^ 3 := h_le_5658 2
    have h2 : 2000 * K * S₁ * Real.log (2 * S₁ / e₀) ≤ G ^ 3 := by
      calc 2000 * K * S₁ * Real.log (2 * S₁ / e₀)
          ≤ 2000 * (2 * T) * (4 * T * G) * (2 * (4 * T * G) * (P * T ^ 2)) := by
            gcongr
            · exact h_loc_12726.trans (by gcongr)
        _ = (128000 * P * T ^ 5) * G ^ 2 := by ring
        _ ≤ G * G ^ 2 := by gcongr; exact h_le_7729 128000 (by norm_num) (by norm_num)
        _ = G ^ 3 := by ring
    rw [h_loc_8880]; linarith
  obtain ⟨ω, -, -, hΛ, -⟩ := exists_bounded_prime_filtration (x := max (10 ^ 6) (max
      (8 * S₁ * (K : ℝ) ^ 3 * ((K : ℝ) * G + 2000 * K * S₁ * Real.log (2 * S₁ / e₀)) / (1 / 2 : ℝ) ^ 3)
      (max ((G ^ 4) ^ 10) ((G ^ 5) ^ 140)))) (le_max_left _ _)
  have h_cont_51 := (le_max_left _ _).trans ((le_max_right _ _).trans hΛ)
  have h_le_6791 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
  have h_loc_674 := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
  have hsum := (w.finite_weighted_fiber_bound Finset.univ (N := K) (by rw [h_loc_10744]; simp) (by rw [h_loc_10744]; omega) x
    (fun _ => 1) ω (R₀ := G) (B₀ := G) (e₀ := e₀) (e₁ := 1 / 2) (S := S₁) (fun i _ => hx0 i)
    (fun i _ => FlatUltrafilterModel.WeightedFiberEstimate.mono w (hx i) le_rfl le_rfl (he.trans he₀.symm.le)) (fun _ _ => le_rfl) continuous_matrix_eq hne_106.le h_loc_21431 h_le_2209
    (by norm_num) hS₁ h_cont_51).1
  simp only [one_smul] at hsum
  rw [← h_loc_8880] at hsum
  obtain ⟨y, hy, h_loc_14963⟩ := hsum
  have hF := weighted_fiber_estimate_of_entropy w hB (N := T) (e := e₀) pol_110 h_loc_21431 h_le_2209 hH
  obtain ⟨z, hz, h_diff_64⟩ := hF
  have h_le_1608 : 10 * T ^ 2 / e₀ = 10 * P * T ^ 4 := by rw [div_eq_mul_inv, h_loc_21184]; ring
  have h_le_4052 : 10 * T ^ 2 / e₀ ≤ G := by
    rw [h_le_1608]
    calc 10 * P * T ^ 4 ≤ 10 * P * T ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (by positivity)
      _ ≤ G := h_le_7729 10 (by norm_num) (by norm_num)
  have h_mem_1702 : 2000 * (T + 1) ≤ G := by linarith
  have integral_extension_eq : G ≤ G ^ 4 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have h_lt_422 : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have lift_compatibility_1 : G ^ 3 ≤ G ^ 4 := h_le_5658 3
  have differential_eq : G ^ 2 ≤ G ^ 3 := h_le_5658 2
  have h_lt_1221 : G ≤ G ^ 2 := by simpa using h_le_5658 1
  have h_le_703 : 100 * G ^ 3 ≤ G ^ 4 := h_loc_16545 3
  have h_le_4371 : 2 * S₁ ≤ G ^ 4 := by nlinarith
  obtain ⟨v, wed_100, h_loc_15804, -⟩ := uniform_bound_of_generated_algebra w.exists_bihomogeneous_coordinates ω (S := G ^ 4) (δ := δ) (by linarith)
    (by
      rw [hδ, one_div]
      refine inv_anti₀ (by positivity) ?_
      linarith)
    hδ1 (R := 2 * S₁) (R' := 10 * T ^ 2 / e₀) (B := h_arg_973) (B' := 2000 * (T + 1)) h_le_4371
    (by linarith)
    (by linarith) (by linarith) h_le_6791 hy hz
  obtain ⟨is_analytic_over, h_loc_16840⟩ : ∃ is_analytic_over : ℝ, is_analytic_over = 2 * S₁ + 10 * T ^ 2 / e₀ + δ := ⟨_, rfl⟩
  obtain ⟨coordinate_scale_bound, h_loc_12674⟩ : ∃ coordinate_scale_bound : ℝ, coordinate_scale_bound = h_arg_973 + 2000 * (T + 1) + 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * Real.log (G ^ 4) :=
    ⟨_, rfl⟩
  rw [← h_loc_16840, ← h_loc_12674] at wed_100
  have h_le_3414 : 0 ≤ 10 * T ^ 2 / e₀ := by positivity
  have h_lt_934 : 0 < is_analytic_over := by rw [h_loc_16840]; linarith
  have h_loc_958 : 1 ≤ T * G := by nlinarith
  have h_le_514 : is_analytic_over ≤ 10 * T * G := by rw [h_loc_16840]; linarith
  have h_le_1097 : is_analytic_over + 1 ≤ 11 * T * G := by linarith
  have h_le_7296 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos hne_106).trans (by linarith)
  have h_le_7740 : 0 ≤ Real.log G := Real.log_nonneg continuous_matrix_eq
  have h_le_6041 : coordinate_scale_bound ≤ 4 * G ^ 3 := by
    rw [h_loc_12674, Real.log_pow]
    have h1 : 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * ((4 : ℕ) * Real.log G) ≤ G ^ 3 := by
      calc 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * ((4 : ℕ) * Real.log G)
          ≤ 10 ^ 4 * (10 * T * G) * (4 * G) := by
            push_cast
            gcongr <;> linarith
        _ = (4 * 10 ^ 5 * T) * G ^ 2 := by ring
        _ ≤ G * G ^ 2 := by
            gcongr
            have := h_le_7729 (4 * 10 ^ 5) (by norm_num) (by norm_num)
            linarith
        _ = G ^ 3 := by ring
    linarith
  obtain ⟨NE, h_loc_24907⟩ : ∃ NE : ℕ, NE = ⌈(4 * is_analytic_over / δ) ^ 2⌉₊ := ⟨_, rfl⟩
  have h_le_149 : (4 * is_analytic_over / δ) ^ 2 ≤ NE := by rw [h_loc_24907]; exact Nat.le_ceil _
  have h_lt_1132 : 0 < NE := by
    have : (0 : ℝ) < NE := lt_of_lt_of_le (by positivity) h_le_149
    exact_mod_cast this
  have hq : 4 * is_analytic_over / δ = 16 * P * T * is_analytic_over := by rw [div_eq_mul_inv, hδ, inv_inv]; ring
  have h_loc_3711 : (NE : ℝ) ≤ 25601 * P ^ 2 * T ^ 4 * G ^ 2 := by
    have h1 : (NE : ℝ) < (4 * is_analytic_over / δ) ^ 2 + 1 := by rw [h_loc_24907]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : (4 * is_analytic_over / δ) ^ 2 ≤ 25600 * P ^ 2 * T ^ 4 * G ^ 2 := by
      rw [hq]
      calc (16 * P * T * is_analytic_over) ^ 2 ≤ (16 * P * T * (10 * T * G)) ^ 2 := by gcongr
        _ = 25600 * P ^ 2 * T ^ 4 * G ^ 2 := by ring
    have h3 : (1 : ℝ) ≤ P ^ 2 * T ^ 4 * G ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP) (one_le_pow₀ pol_110))
        (one_le_pow₀ continuous_matrix_eq)
    linarith
  have h_le_7061 : 25601 * P ^ 2 * T ^ 4 ≤ G := by
    refine le_trans ?_ hV2
    calc 25601 * P ^ 2 * T ^ 4 ≤ T ^ 16 * P ^ 2 * T ^ 4 := by
          gcongr
          calc (25601 : ℝ) ≤ 10 ^ 10 * 10 ^ 10 := by norm_num
            _ ≤ T ^ 5 * T ^ 5 := by gcongr
            _ ≤ T ^ 16 := by rw [← pow_add]; exact pow_le_pow_right₀ pol_110 (by norm_num)
      _ = (P * T ^ 10) ^ 2 := by ring
  have h_loc_24297 : (NE : ℝ) ≤ G ^ 5 := by
    calc (NE : ℝ) ≤ 25601 * P ^ 2 * T ^ 4 * G ^ 2 := h_loc_3711
      _ ≤ G * G ^ 2 := by gcongr
      _ = G ^ 3 := by ring
      _ ≤ G ^ 5 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have h_le_1388 : G ^ 4 ≤ G ^ 5 := h_le_5658 4
  have h_le_6017 : 100 * G ^ 4 ≤ G ^ 5 := h_loc_16545 4
  obtain ⟨w', hw', h_le_1620, -⟩ := rational_box_estimate w.exists_bihomogeneous_coordinates ω (S := G ^ 5) (δ := δ) (by linarith)
    (by
      rw [hδ, one_div]
      refine inv_anti₀ (by positivity) ?_
      linarith)
    hδ1 (R := is_analytic_over) (B := coordinate_scale_bound) (by linarith) (by linarith) int_109 wed_100 h_lt_1132 h_loc_24297 one_pos le_rfl h_loc_674
  have hsq : 4 * is_analytic_over / δ ≤ Real.sqrt NE := Real.le_sqrt_of_sq_le h_le_149
  have h_le_4414 : 0 < Real.sqrt NE := lt_of_lt_of_le (by positivity) hsq
  have h_loc_19293 : 2 * is_analytic_over / Real.sqrt NE ≤ δ / 2 := by
    rw [div_le_iff₀ h_le_4414]
    have : 2 * is_analytic_over = δ / 2 * (4 * is_analytic_over / δ) := by field_simp; ring
    rw [this]
    gcongr
  refine ⟨w', hw'.mono ?_ ?_, ?_⟩
  · linarith
  · rw [Real.log_pow]
    have h1 : 4 * 10 ^ 5 * (NE : ℝ) * (is_analytic_over + 1) * ((5 : ℕ) * Real.log G) ≤ G ^ 5 / 2 := by
      calc 4 * 10 ^ 5 * (NE : ℝ) * (is_analytic_over + 1) * ((5 : ℕ) * Real.log G)
          ≤ 4 * 10 ^ 5 * (25601 * P ^ 2 * T ^ 4 * G ^ 2) * (11 * T * G) * (5 * G) := by
            push_cast
            apply mul_le_mul (mul_le_mul (by gcongr) h_le_1097 (by linarith) (by positivity))
              (by linarith) (by positivity) (by positivity)
        _ = (563222 * 10 ^ 6 * T) * (P ^ 2 * T ^ 4) * G ^ 4 := by ring
        _ ≤ (T ^ 16 / 2) * (P ^ 2 * T ^ 4) * G ^ 4 := by
            gcongr
            have h5 : (563222 : ℝ) * 10 ^ 6 * 2 ≤ T ^ 15 := by
              calc (563222 : ℝ) * 10 ^ 6 * 2 ≤ 10 ^ 10 * 10 ^ 10 * 10 ^ 10 := by norm_num
                _ ≤ T ^ 5 * T ^ 5 * T ^ 5 := by gcongr
                _ = T ^ 15 := by ring
            rw [show T ^ 16 = T * T ^ 15 by ring]
            have := mul_le_mul_of_nonneg_left h5 adj_101.le
            linarith
        _ = (P * T ^ 10) ^ 2 * G ^ 4 / 2 := by ring
        _ ≤ G * G ^ 4 / 2 := by gcongr
        _ = G ^ 5 / 2 := by ring
    have h2 : coordinate_scale_bound ≤ G ^ 5 / 2 := by
      have : 4 * G ^ 3 ≤ G ^ 5 / 2 := by linarith
      linarith
    exact (add_le_add h2 h1).trans (le_of_eq (by ring))
  · rw [one_smul]
    have h_loc_18424 : dist y (prime_power_fiber_scaling_finset_sum Finset.univ x) ≤ 20 * (K : ℝ) * e₀ := h_loc_14963
    have h_le_8112 : dist z (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ e₀ := h_diff_64
    have h_le_3362 : dist v (y ⊞₂ z) ≤ δ := h_loc_15804
    have h_le_435 : dist w' (filtration_level_condition_bounded_filtration_map Z v) ≤ δ + 2 * is_analytic_over / Real.sqrt NE := h_le_1620
    have exists_normalized_moment_derivative : dist (filtration_level_condition_bounded_filtration_map Z v) (filtration_level_condition_bounded_filtration_map Z (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')) ≤
        dist v (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') := Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep.dist_filtration_map_le_2 Z _ _
    have has_deriv_at_linear_mul_difference : dist (y ⊞₂ z) (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤
        dist y (prime_power_fiber_scaling_finset_sum Finset.univ x) + dist z (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') := MetricCone.dist_translate_scaled_sum _ _ _ _
    have hlo_173 := dist_triangle v (y ⊞₂ z) (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
    have h_loc_19758 := dist_triangle w' (filtration_level_condition_bounded_filtration_map Z v) (filtration_level_condition_bounded_filtration_map Z (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B'))
    have polynomial_height_condition_holds_8 : 20 * (K : ℝ) * e₀ + e₀ ≤ 41 * (P * T)⁻¹ := by
      have h_loc_17865 : T * e₀ = (P * T)⁻¹ := by
        rw [he₀, mul_inv, mul_inv, pow_two, mul_inv]
        field_simp
      have h3 : 20 * (K : ℝ) + 1 ≤ 41 * T := by linarith
      have h2 := mul_le_mul_of_nonneg_right h3 h_loc_21431.le
      have h4 : 41 * T * e₀ = 41 * (T * e₀) := by ring
      linarith only [h2, h_loc_17865, h4]
    have h_le_4311 : δ = (P * T)⁻¹ / 4 := by rw [hδ]; field_simp
    have hfin : 41 * (P * T)⁻¹ + 5 / 2 * ((P * T)⁻¹ / 4) ≤ P⁻¹ := by
      have : (P * T)⁻¹ = P⁻¹ * T⁻¹ := mul_inv P T
      rw [this]
      have h1 : T⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
      have h0 : 0 < P⁻¹ := by positivity
      linarith only [mul_le_mul_of_nonneg_left h1 h0.le, h0]
    linarith only [exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference, hlo_173, h_loc_19758, h_loc_18424, h_le_8112, h_le_3362, h_le_435, h_loc_19293, polynomial_height_condition_holds_8, h_le_4311, hfin]

end ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteCountingMeasure
