module

public import P.SmoothHomogeneousPresentation_M40442
public import P.UniformBoundOfGeneratedAlgebra_M34049
public import P.ExistsRatOfHeightBound_M64312
public import P.WeightedExceptionBound_M46911
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.PairingSingletonEqIntegral_M94734

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueMass

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

set_option maxHeartbeats 800000 in
theorem invariant_pair_trace_estimate (w : com_125.FlatUltrafilterModel) (s : RationalUltrascale) {a : ℕ → ℝ → ℝ≥0} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q]
    (hG : s.T ^ 20 ≤ s.G) (he : s.e ≤ (s.T ^ 2)⁻¹) (exh_100 : Real.log Q₀ ≤ s.T / 2)
    (J₀ : w.InvariantPairApproximation s Q₀ a) (B₀ : characteristic_locus → ZMod Q₀) (X : characteristic_locus → ZMod q) (hBX : siegel_uniformization_1 (exi_114 B₀ X)) :
    w.WeightedFiberEstimate (filtration_level_condition_bounded_filtration_map X (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀)) (s.G ^ 10) (s.G ^ 10) (1 / s.T) := by
  obtain ⟨hB, hX, hi⟩ := uniform_pair_iff.1 hBX
  have hV : siegel_uniformization_1 (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) :=
    (Indep.finite_polynomial_system_estimate hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)).1
  set T := s.T with h_arg_14208
  set G := s.G with h_loc_7129
  have hT : 100 ≤ T := s.hundred_le_thirtieth_power
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have h_loc_19907 : T ^ 20 = T ^ 17 * T ^ 3 := by ring
  have h_loc_5650 : 100 ^ 17 ≤ T ^ 17 := pow_le_pow_left₀ (by norm_num) hT 17
  have hle_120 : T ≤ G := le_trans (le_self_pow₀ pol_110 (by norm_num)) hG
  have hne_106 : 0 < G := by linarith
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have h_le_2118 : 10 ^ 30 * T ^ 3 ≤ G := by
    have h1 : (10 : ℝ) ^ 30 ≤ 100 ^ 17 := by norm_num
    have h2 := mul_le_mul_of_nonneg_right (h1.trans h_loc_5650) (show (0 : ℝ) ≤ T ^ 3 by positivity)
    linarith only [h2, h_loc_19907, hG]
  have h_le_4239 : (10 : ℝ) ^ 36 ≤ G := by
    have h1 : (100 : ℝ) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 10 ^ 30 by norm_num)
    have h3 : (10 : ℝ) ^ 30 * 100 ^ 3 = 10 ^ 36 := by norm_num
    linarith only [h2, h3, h_le_2118]
  obtain ⟨y₀, hy₀, h_arg_4248⟩ := J₀.approx _ hV
  have h_le_2196 : H B₀ ≤ T ^ 2 := by
    rw [siegel_uniformization_1.H hB, ZMod.card]
    have h := mul_le_mul_of_nonneg_right pol_110 adj_101.le
    have e : T ^ 2 = T * T := by ring
    linarith only [exh_100, h, e, adj_101]
  have prime_bound_le : (0 : ℝ) < 1 / (10 * T) := by positivity
  have hδ1 : 1 / (10 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨s₀, hs₀, h_arg_13160, -⟩ := exists_rat_of_height_bound w.exists_bihomogeneous_coordinates hB.1 (σ := T) (δ := 1 / (10 * T)) pol_110 prime_bound_le hδ1 h_le_2196
  have hxw : (10 : ℝ) ^ 6 ≤ (G ^ 8) ^ 140 := by
    have h1 : (1 : ℝ) ≤ G ^ 8 := one_le_pow₀ continuous_matrix_eq
    calc (10 : ℝ) ^ 6 ≤ G := by linarith only [h_le_4239]
      _ ≤ G ^ 8 := le_self_pow₀ continuous_matrix_eq (by norm_num)
      _ ≤ (G ^ 8) ^ 140 := le_self_pow₀ h1 (by norm_num)
  obtain ⟨ω, -, -, hΛ, -⟩ := exists_bounded_prime_filtration hxw
  have h_loc_3903 : Real.log (T / (1 / (10 * T))) ≤ 10 * T ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < T / (1 / (10 * T)) by positivity)
    have e : T / (1 / (10 * T)) = 10 * T ^ 2 := by field_simp
    rw [e] at h ⊢
    linarith
  have h_le_5037 : 0 ≤ Real.log (T / (1 / (10 * T))) := by
    apply Real.log_nonneg
    rw [show T / (1 / (10 * T)) = 10 * T ^ 2 by field_simp]
    nlinarith
  obtain ⟨R₁, hR₁⟩ : ∃ R : ℝ, R = 20 * T * (1 + Real.log (T / (1 / (10 * T)))) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B : ℝ, B = 2000 * (T + 1) := ⟨_, rfl⟩
  rw [← hR₁, ← hB₁] at hs₀
  have h_le_6209 : 0 ≤ R₁ := by rw [hR₁]; positivity
  have h_le_6744 : R₁ ≤ G := by
    have h1 : R₁ ≤ 20 * T * (1 + 10 * T ^ 2) := by
      rw [hR₁]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have combined_bound_eq : T ≤ T ^ 3 := le_self_pow₀ pol_110 (by norm_num)
    have e : 20 * T * (1 + 10 * T ^ 2) = 20 * T + 200 * T ^ 3 := by ring
    have h2 : 20 * T * (1 + 10 * T ^ 2) ≤ 10 ^ 30 * T ^ 3 := by
      rw [e]; linarith only [combined_bound_eq, pow_pos adj_101 3]
    linarith only [h1, h2, h_le_2118]
  have h_le_7057 : B₁ ≤ G := by
    have combined_bound_eq : T ≤ T ^ 3 := le_self_pow₀ pol_110 (by norm_num)
    have : 2000 * (T + 1) ≤ 10 ^ 30 * T ^ 3 := by linarith only [combined_bound_eq, pol_110]
    rw [hB₁]; linarith only [this, h_le_2118]
  have differential_eq : G ≤ G ^ 2 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have h_le_5658 : 10 * G ≤ G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ G by linarith only [h_le_4239]) hne_106.le
    have e : G * G = G ^ 2 := by ring
    linarith only [h, e]
  have hS2 : (100 : ℝ) ≤ G ^ 2 := by linarith only [h_le_5658, h_le_4239]
  have h_le_1222 : 1 / G ^ 2 ≤ 1 / (10 * T) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [h_le_5658, hle_120])
  have h_le_861 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    refine le_trans ?_ hΛ
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  obtain ⟨w₁, hw₁, h_arg_6451, -⟩ := uniform_bound_of_generated_algebra w.exists_bihomogeneous_coordinates ω hS2 h_le_1222 hδ1 differential_eq (h_le_6744.trans differential_eq) differential_eq
    (h_le_7057.trans differential_eq) h_le_861 hy₀ hs₀
  obtain ⟨R₂, hR₂⟩ : ∃ R : ℝ, R = G + R₁ + 1 / (10 * T) := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B : ℝ, B = G + B₁ + 10 ^ 4 * (G + R₁ + 1) * Real.log (G ^ 2) := ⟨_, rfl⟩
  rw [← hR₂, ← hB₂] at hw₁
  have h_mem_2306 : 1 / (10 * T) ≤ 1 := hδ1
  have h_le_7296 : Real.log G ≤ G := by linarith [Real.log_le_sub_one_of_pos hne_106]
  have h_le_7740 : 0 ≤ Real.log G := Real.log_nonneg continuous_matrix_eq
  have h_le_2817 : G ≤ R₂ := by rw [hR₂]; linarith
  have h_le_1811 : R₂ ≤ 3 * G := by rw [hR₂]; linarith
  have h_le_2978 : B₂ ≤ G ^ 3 := by
    have hl : Real.log (G ^ 2) ≤ 2 * G := by rw [Real.log_pow]; push_cast; linarith
    have hlo_200 : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
    have h1 : 10 ^ 4 * (G + R₁ + 1) * Real.log (G ^ 2) ≤ 10 ^ 4 * (3 * G) * (2 * G) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hl hlo_200 (by positivity)
    have h2 : (10 : ℝ) ^ 36 * G ^ 2 ≤ G ^ 3 := by
      have : G ^ 3 = G * G ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h_le_4239 (by positivity)
    have h3 : 2 * G + 6 * 10 ^ 4 * G ^ 2 ≤ 10 ^ 36 * G ^ 2 := by
      linarith only [h_le_5658, pow_pos hne_106 2]
    have e : 10 ^ 4 * (3 * G) * (2 * G) = 6 * 10 ^ 4 * G ^ 2 := by ring
    rw [hB₂]; linarith only [h1, h2, h3, e, h_le_7057]
  have h_lt_301 : 0 < R₂ := by linarith
  have first_period_eq : (0 : ℝ) < (40 * R₂ * T) ^ 2 := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(40 * R₂ * T) ^ 2⌉₊ := ⟨_, rfl⟩
  have h_le_1119 : 0 < N := by rw [hN]; exact Nat.ceil_pos.2 first_period_eq
  have h_le_4754 : (40 * R₂ * T) ^ 2 ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
  have h_loc_22178 : (N : ℝ) ≤ 14401 * G ^ 4 := by
    have h1 : (N : ℝ) < (40 * R₂ * T) ^ 2 + 1 := by rw [hN]; exact Nat.ceil_lt_add_one first_period_eq.le
    have h_loc_13632 : 40 * R₂ * T ≤ 40 * (3 * G) * G :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_le_1811 (by norm_num)) hle_120 adj_101.le (by positivity)
    have h2b : 40 * (3 * G) * G = 120 * G ^ 2 := by ring
    have h3 : (40 * R₂ * T) ^ 2 ≤ (120 * G ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (h_loc_13632.trans h2b.le) 2
    have h_le_2024 : (120 * G ^ 2) ^ 2 = 14400 * G ^ 4 := by ring
    have h4 : (1 : ℝ) ≤ G ^ 4 := one_le_pow₀ continuous_matrix_eq
    linarith
  have polynomial_matrix_identity : G ^ 4 * G ^ 4 = G ^ 8 := by ring
  have h_loc_11470 : (10 : ℝ) ^ 36 ≤ G ^ 4 := h_le_4239.trans (le_self_pow₀ continuous_matrix_eq (by norm_num))
  have h_le_1406 : G ≤ G ^ 8 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have h_le_6782 : G ^ 2 ≤ G ^ 8 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have valuation_extension_6 : (100 : ℝ) ≤ G ^ 8 := by linarith only [h_le_1406, h_le_4239]
  have h_le_8341 : 1 / G ^ 8 ≤ 1 / (10 * T) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [h_le_5658, h_le_6782, hle_120])
  have h_le_5068 : R₂ ≤ G ^ 8 := by linarith only [h_le_1811, h_le_5658, h_le_6782, hne_106]
  have h_le_4571 : B₂ ≤ G ^ 8 := by
    have : G ^ 3 ≤ G ^ 8 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    linarith
  have h_le_7064 : (N : ℝ) ≤ G ^ 8 := by
    have h := mul_le_mul_of_nonneg_right (show (14401 : ℝ) ≤ G ^ 4 by linarith only [h_loc_11470])
      (show (0 : ℝ) ≤ G ^ 4 by positivity)
    linarith only [h, polynomial_matrix_identity, h_loc_22178]
  obtain ⟨w₂, hw₂, h_arg_2716, -⟩ := rational_box_estimate w.exists_bihomogeneous_coordinates ω valuation_extension_6 h_le_8341 hδ1 h_le_5068 h_le_4571 hX.1 hw₁ h_le_1119 h_le_7064
    (σ := 1) one_pos le_rfl hΛ
  refine ⟨w₂, hw₂.mono ?_ ?_, ?_⟩
  · have h1 : G ^ 2 ≤ G ^ 10 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    linarith only [h1, h_le_5658, continuous_matrix_eq, h_le_1811, h_mem_2306]
  · have h_loc_19093 : Real.log (G ^ 8) ≤ 8 * G := by rw [Real.log_pow]; push_cast; linarith
    have h_le_7133 : 0 ≤ Real.log (G ^ 8) := by rw [Real.log_pow]; positivity
    have hR1 : R₂ + 1 ≤ 4 * G := by linarith
    have height_bound_prod : 4 * 10 ^ 5 * (N : ℝ) * (R₂ + 1) * Real.log (G ^ 8) ≤
        4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G)     * (8 * G) := by
      have h0 : (0 : ℝ) ≤ 4 * 10 ^ 5 * (N : ℝ)     := by positivity
      have hA : 4 * 10 ^ 5 * (N : ℝ) ≤ 4 * 10 ^    5 * (14401 * G ^ 4) := by linarith
      have hB : 4 * 10 ^ 5 * (N : ℝ) * (R₂ + 1)    ≤ 4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G) :=
        mul_le_mul hA hR1 (by linarith) (by positivity)
      exact mul_le_mul hB h_loc_19093 h_le_7133 (by positivity)
    have intermediate_field_integrality_33 : (4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G) * (8 * G) : ℝ) = 184332800000 * G ^ 6 := by ring
    have hlo_156 : 10 ^ 12 * G ^ 6 ≤ G ^ 10 := by
      have e : G ^ 10 = G ^ 4 * G ^ 6 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_trans   (by norm_num) h_loc_11470) (by positivity)
    have h_loc_21707 : G ^ 3 ≤ G ^ 6 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    have abv_100 : (1 : ℝ) ≤ G ^ 6 := one_le_pow₀ continuous_matrix_eq
    linarith only [height_bound_prod, intermediate_field_integrality_33, hlo_156, h_loc_21707, h_le_2978, abv_100]
  ·
    have hsq : 40 * R₂ * T ≤ Real.sqrt N := by
      rw [← Real.sqrt_sq (show 0 ≤ 40 * R₂ * T by positivity)]
      exact Real.sqrt_le_sqrt h_le_4754
    have hq : 2 * R₂ / Real.sqrt N ≤ 1 / (20 * T) := by
      have hpos : 0 < 40 * R₂ * T := by positivity
      calc 2 * R₂ / Real.sqrt N ≤ 2 * R₂ / (40 * R₂ * T) :=
            div_le_div_of_nonneg_left (by positivity) hpos hsq
        _ = 1 / (20 * T) := by
            have : R₂ ≠ 0 := by positivity
            field_simp; ring
    have d2 : dist (filtration_level_condition_bounded_filtration_map X w₁) (filtration_level_condition_bounded_filtration_map X (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀)) ≤
        dist w₁ (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) := SiegelGeneratorStep.dist_filtration_map_le_2 X _ _
    have d3 := dist_triangle w₁ (y₀ ⊞₂ s₀) (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀)
    have analytic_complexity_bound := MetricCone.dist_translate_scaled_sum y₀ s₀ (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀)
    have valuation_bound_of_zero_free_polydisc := dist_triangle w₂ (filtration_level_condition_bounded_filtration_map X w₁) (filtration_level_condition_bounded_filtration_map X (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀))
    have lie_bracket_eq_zero_of_ne : s.e ≤ 1 / (100 * T) := by
      refine he.trans ?_
      rw [one_div]
      have h := mul_le_mul_of_nonneg_right hT adj_101.le
      have e : T ^ 2 = T * T := by ring
      exact inv_anti₀ (by positivity) (by linarith only [h, e])
    have hsum : 1 / (10 * T) + 1 / (20 * T) + (1 / (10 * T) + (1 / (100 * T) + 1 / (10 * T))) ≤ 1 / T := by
      have key : ∀ k : ℝ, 0 < k → 1 / (k * T) = (1 / T) / k := fun k hk => by field_simp
      rw [key 10 (by norm_num), key 20 (by norm_num), key 100 (by norm_num)]
      have ht := one_div_pos.2 adj_101
      linarith only [ht]
    linarith only [h_arg_2716, hq, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc, h_arg_6451, h_arg_4248, h_arg_13160, lie_bracket_eq_zero_of_ne, hsum]

end ExtendedRiemannHypothesis_1.ResidueMass
