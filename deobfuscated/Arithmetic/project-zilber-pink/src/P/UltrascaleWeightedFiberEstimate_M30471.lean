module
public import P.RationalUltrascale_M24752
public import P.DistResidueMapLe_M30227
public import P.ExistsWeightedFiberApproximation_M11466

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem height_ratio_le_tenth {t c H K Λ : ℝ} (ht : 10 ^ 4 ≤ t) (hc : c ≤ 10 ^ 16) (hH : H ≤ c * t ^ 3)
    (hK : 1 ≤ K * t ^ 4) (hΛ : t ^ 20 ≤ Λ) : H / (K * Λ) ≤ 1 / 10 := by
  have exc_101 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hK0 : 0 < K := by
    by_contra hk
    push_neg at hk
    have : K * t ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk (pow_nonneg exc_101.le 4)
    linarith
  have h_lt_382 : t ^ 16 ≤ K * Λ := by
    calc t ^ 16 = 1 * t ^ 16 := by ring
      _ ≤ (K * t ^ 4) * t ^ 16 := mul_le_mul_of_nonneg_right hK (pow_nonneg exc_101.le 16)
      _ = K * t ^ 20 := by ring
      _ ≤ K * Λ := mul_le_mul_of_nonneg_left hΛ hK0.le
  have h13 : (10 : ℝ) ^ 17 ≤ t ^ 13 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 13)
  have hc3 : c * t ^ 3 ≤ 10 ^ 16 * t ^ 3 := mul_le_mul_of_nonneg_right hc (pow_nonneg exc_101.le 3)
  have h_le_72 : 0 < K * Λ := lt_of_lt_of_le (pow_pos exc_101 16) h_lt_382
  rw [div_le_iff₀ h_le_72]
  have : 10 ^ 16 * t ^ 3 * 10 ≤ t ^ 16 := by
    calc 10 ^ 16 * t ^ 3 * 10 = 10 ^ 17 * t ^ 3 := by ring
      _ ≤ t ^ 13 * t ^ 3 := mul_le_mul_of_nonneg_right h13 (pow_nonneg exc_101.le 3)
      _ = t ^ 16 := by ring
  nlinarith

variable (w : FlatUltrafilterModel)

theorem FlatUltrafilterModel.residue_add_dist (P : Nat.Primes) {x f y z : w.A.M.F} {a b c : ℝ} (hy : dist y x ≤ a)
    (hz : dist z f ≤ b) (hd : dist (w.A.map_105 P (y ⊞₂ z)) (w.A.map_105 P y ⊞₂ w.A.map_105 P z) ≤ c) :
    dist (w.A.map_105 P (x ⊞₂ f)) (w.A.map_105 P x ⊞₂ w.A.map_105 P f) ≤ 2 * (a + b) + c := by
  have h1 : dist (w.A.map_105 P (x ⊞₂ f)) (w.A.map_105 P (y ⊞₂ z)) ≤ a + b := by
    refine le_trans (w.dist_residue_map_le_1 P _ _) (le_trans (dist_translate_scaled_sum _ _ _ _) ?_)
    rw [dist_comm x, dist_comm f]
    exact add_le_add hy hz
  have h3 : dist (w.A.map_105 P y ⊞₂ w.A.map_105 P z) (w.A.map_105 P x ⊞₂ w.A.map_105 P f) ≤ a + b :=
    le_trans (dist_translate_scaled_sum _ _ _ _)
      (add_le_add (le_trans (w.dist_residue_map_le_1 P _ _) hy) (le_trans (w.dist_residue_map_le_1 P _ _) hz))
  calc dist (w.A.map_105 P (x ⊞₂ f)) (w.A.map_105 P x ⊞₂ w.A.map_105 P f)
      ≤ dist (w.A.map_105 P (x ⊞₂ f)) (w.A.map_105 P (y ⊞₂ z)) +
          dist (w.A.map_105 P (y ⊞₂ z)) (w.A.map_105 P y ⊞₂ w.A.map_105 P z) +
          dist (w.A.map_105 P y ⊞₂ w.A.map_105 P z) (w.A.map_105 P x ⊞₂ w.A.map_105 P f) := dist_triangle4 _ _ _ _
    _ ≤ (a + b) + c + (a + b) := by gcongr
    _ = 2 * (a + b) + c := by ring

theorem FlatUltrafilterModel.ultrascale_weighted_fiber_estimate (sc : RationalUltrascale) {x x' f : w.A.M.F} {configuration_set ProductCoordinateModel h_loc_230 : ℝ}
    (hx : w.WeightedFiberEstimate x sc.G sc.G sc.e) (hx' : w.WeightedFiberEstimate x' sc.G sc.G sc.e) (eq_zero_of_rat_mul_integral : f.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hf : w.WeightedFiberEstimate f configuration_set ProductCoordinateModel sc.e) (h_loc_7160 : 1 ≤ configuration_set) (h_loc_22674 : configuration_set ≤ 10 * (sc.G / sc.e)) (h_le_1790 : 0 ≤ ProductCoordinateModel)
    (hBf : ProductCoordinateModel ≤ 3000 * sc.G)
    (h : sc.ω.hol_101 (1 / 2) fun P =>
      dist (w.A.map_105 P x ⊞₂ w.A.map_105 P f) (w.A.map_105 P x' ⊞₂ w.A.map_105 P f) ≤ h_loc_230) :
    dist (x ⊞₂ f) (x' ⊞₂ f) ≤ h_loc_230 + 20 * sc.e := by
  have he : 0 < sc.e := sc.ramification_index_pos
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have h_loc_6344 : sc.e ≤ 1 / sc.T := sc.linear_count_le_log_cube
  have he1 : sc.e ≤ 1 / 100 :=
    le_trans h_loc_6344 (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hG : 100 ≤ sc.G := le_trans hT hle_120
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.bound_trans_eq
  obtain ⟨t, h_arg_6956⟩ : ∃ t, t = sc.G / sc.e := ⟨_, rfl⟩
  rw [← h_arg_6956] at hΛ
  have h_loc_14954 : configuration_set ≤ 10 * t := by rw [h_arg_6956]; exact h_loc_22674
  have h_le_4013 : t * sc.e = sc.G := by rw [h_arg_6956, div_mul_cancel₀ _ he.ne']
  have ht : 10 ^ 4 ≤ t := by rw [h_arg_6956, le_div_iff₀ he]; nlinarith
  have h_loc_2815 : sc.G ≤ t := by rw [h_arg_6956, le_div_iff₀ he]; nlinarith
  have mem_base_of_mem_dvr_localizations : 1 ≤ t * sc.e := by rw [h_le_4013]; linarith
  have exc_101 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have h_ne_zero_1091 : t ≠ 0 := exc_101.ne'
  have height_affine_pair_le : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg exc_101.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  obtain ⟨δ, h_arg_4088⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_arg_4088]; positivity
  have prime_bound_le : δ ≠ 0 := hδ.ne'
  have hδ1 : δ ≤ 1 := by rw [h_arg_4088]; linarith
  have hS1 : sc.G + 2 * δ ≤ 11 * t := by rw [h_arg_4088]; linarith
  have h_loc_10910 : configuration_set + 2 * δ ≤ 11 * t := by rw [h_arg_4088]; linarith [h_loc_14954]
  obtain ⟨y₁, z₁, hy₁, hz₁, -, -, -, hm₁⟩ := w.exists_nearby_pair hx hf hδ hS1 h_loc_10910
  obtain ⟨y₂, z₂, hy₂, hz₂, -, -, -, hm₂⟩ := w.exists_nearby_pair hx' hf hδ hS1 h_loc_10910
  obtain ⟨K₁, h_arg_12371⟩ : ∃ K, K = δ ^ 2 / (8 * (11 * t)) := ⟨_, rfl⟩
  have hK₁ : 0 < K₁ := by rw [h_arg_12371]; exact div_pos (pow_pos hδ 2) (by linarith)
  have h_loc_12397 : 8 * (11 * t) * K₁ = δ ^ 2 := by rw [h_arg_12371]; field_simp
  have hq : 2 * (11 * t) / δ ≤ 2200 * t ^ 2 := by
    rw [div_le_iff₀ hδ, h_arg_4088]; nlinarith
  have hH₁ : sc.G + ProductCoordinateModel + 2000 * (11 * t) * (2 * (11 * t) / δ) ≤ 10 ^ 8 * t ^ 3 := by
    have : 2000 * (11 * t) * (2 * (11 * t) / δ) ≤ 2000 * (11 * t) * (2200 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    linarith only [this, h_loc_2815, height_affine_pair_le, hBf, exc_101]
  have h_le_1380 : 1 ≤ K₁ * t ^ 4 := by
    have : K₁ * t ^ 4 = sc.G ^ 2 * t / 880000 := by
      rw [h_arg_12371, h_arg_4088, ← h_le_4013]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    have hle_102 : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
      norm_num at this ⊢; linarith
    linarith only [mul_le_mul hle_102 ht (by norm_num) (by positivity)]
  have hs₁ := height_ratio_le_tenth ht (by norm_num) hH₁ h_le_1380 hΛ
  have h_loc_22551 : sc.ω.hol_101 (1 / 2 + (sc.G + ProductCoordinateModel + 2000 * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ) +
      (sc.G + ProductCoordinateModel + 2000 * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ)) fun P =>
        dist (w.A.map_105 P (x ⊞₂ f)) (w.A.map_105 P (x' ⊞₂ f)) ≤ h_loc_230 + 8 * sc.e + 18 * δ := by
    have m₁ := hm₁ sc.ω K₁ hK₁
    have m₂ := hm₂ sc.ω K₁ hK₁
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω h m₁) m₂)
      (le_of_eq (by ring)) ?_
    rintro P - ⟨⟨hP, hP₁, -⟩, hP₂, -⟩
    rw [h_loc_12397] at hP₁ hP₂
    have d₁ := w.residue_add_dist P hy₁ hz₁ (c := δ)
      (by have := Real.sqrt_le_sqrt hP₁; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
    have d₂ := w.residue_add_dist P hy₂ hz₂ (c := δ)
      (by have := Real.sqrt_le_sqrt hP₂; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
    calc dist (w.A.map_105 P (x ⊞₂ f)) (w.A.map_105 P (x' ⊞₂ f))
        ≤ dist (w.A.map_105 P (x ⊞₂ f)) (w.A.map_105 P x ⊞₂ w.A.map_105 P f) +
            dist (w.A.map_105 P x ⊞₂ w.A.map_105 P f) (w.A.map_105 P x' ⊞₂ w.A.map_105 P f) +
            dist (w.A.map_105 P x' ⊞₂ w.A.map_105 P f) (w.A.map_105 P (x' ⊞₂ f)) := dist_triangle4 _ _ _ _
      _ ≤ (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) + h_loc_230 +
            (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) := by
          rw [dist_comm (w.A.map_105 P x' ⊞₂ w.A.map_105 P f)]
          exact add_le_add (add_le_add d₁ hP) d₂
      _ = h_loc_230 + 8 * sc.e + 18 * δ := by ring
  obtain ⟨yx, h_arg_2187, hyx⟩ := id hx
  obtain ⟨yx', h_arg_10113, hyx'⟩ := id hx'
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨u, hu, hud, -⟩ := exists_weighted_fiber_approximation_1 w h_arg_2187 eq_zero_of_rat_mul_integral hf hδ hδ1 continuous_matrix_eq h_loc_7160 rfl rfl
  obtain ⟨u', hu', h_arg_2393, -⟩ := exists_weighted_fiber_approximation_1 w h_arg_10113 eq_zero_of_rat_mul_integral hf hδ hδ1 continuous_matrix_eq h_loc_7160 rfl rfl
  have hA : w.WeightedFiberEstimate (x ⊞₂ f) (2 * (sc.G + configuration_set + 4))
      (sc.G + ProductCoordinateModel + 2000 * (sc.G + configuration_set + 4) * Real.log (2 * (sc.G + configuration_set + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u, hu, ?_⟩
    calc dist u (x ⊞₂ f) ≤ dist u (yx ⊞₂ f) + dist (yx ⊞₂ f) (x ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx x + dist f f) := add_le_add hud (dist_translate_scaled_sum _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hA' : w.WeightedFiberEstimate (x' ⊞₂ f) (2 * (sc.G + configuration_set + 4))
      (sc.G + ProductCoordinateModel + 2000 * (sc.G + configuration_set + 4) * Real.log (2 * (sc.G + configuration_set + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u', hu', ?_⟩
    calc dist u' (x' ⊞₂ f) ≤ dist u' (yx' ⊞₂ f) + dist (yx' ⊞₂ f) (x' ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx' x' + dist f f) := add_le_add h_arg_2393 (dist_translate_scaled_sum _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hS₂ : sc.G + configuration_set + 4 ≤ 12 * t := by linarith [h_loc_14954]
  have h_le_3434 : 1 ≤ sc.G + configuration_set + 4 := by linarith
  have h_loc_16547 : t * 1 ≤ t * (t * sc.e) := mul_le_mul_of_nonneg_left mem_base_of_mem_dvr_localizations exc_101.le
  have hq₂ : 2 * (sc.G + configuration_set + 4) / δ ≤ 2400 * t ^ 2 := by
    rw [div_le_iff₀ hδ, h_arg_4088]; linarith only [h_loc_16547, hS₂]
  have hle_124 : 0 ≤ Real.log (2 * (sc.G + configuration_set + 4) / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ, h_arg_4088]; linarith)
  have exh_100 : Real.log (2 * (sc.G + configuration_set + 4) / δ) ≤ 2400 * t ^ 2 :=
    le_trans (Real.log_le_sub_one_of_pos (div_pos (by linarith) hδ)) (by linarith)
  have h_loc_24104 : sc.G + ProductCoordinateModel + 2000 * (sc.G + configuration_set + 4) * Real.log (2 * (sc.G + configuration_set + 4) / δ) ≤ 10 ^ 8 * t ^ 3 := by
    have h1 : 2000 * (sc.G + configuration_set + 4) * Real.log (2 * (sc.G + configuration_set + 4) / δ) ≤ 2000 * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hS₂ (by norm_num)) exh_100 hle_124 (by linarith)
    linarith only [h1, h_loc_2815, height_affine_pair_le, hBf, exc_101]
  have h_loc_18089 : 2 * (sc.G + configuration_set + 4) + 2 * δ ≤ 25 * t := by rw [h_arg_4088]; linarith
  obtain ⟨K₃, h_arg_8328⟩ : ∃ K, K = δ ^ 2 / (8 * (25 * t)) := ⟨_, rfl⟩
  have hK₃ : 0 < K₃ := by rw [h_arg_8328]; exact div_pos (pow_pos hδ 2) (by linarith)
  have h_loc_8647 : 8 * (25 * t) * K₃ = δ ^ 2 := by rw [h_arg_8328]; field_simp
  have h_ne_zero_406 : 2 * (25 * t) / δ ≤ 5000 * t ^ 2 := by
    rw [div_le_iff₀ hδ, h_arg_4088]; linarith only [h_loc_16547]
  have h_le_3335 : (sc.G + ProductCoordinateModel + 2000 * (sc.G + configuration_set + 4) * Real.log (2 * (sc.G + configuration_set + 4) / δ)) +
      (sc.G + ProductCoordinateModel + 2000 * (sc.G + configuration_set + 4) * Real.log (2 * (sc.G + configuration_set + 4) / δ)) +
      2000 * (25 * t) * (2 * (25 * t) / δ) ≤ 10 ^ 9 * t ^ 3 := by
    have h1 : 2000 * (25 * t) * (2 * (25 * t) / δ) ≤ 2000 * (25 * t) * (5000 * t ^ 2) :=
      mul_le_mul_of_nonneg_left h_ne_zero_406 (by linarith)
    linarith only [h1, h_loc_24104, height_affine_pair_le, exc_101]
  have differential_eq : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
    norm_num at this ⊢; linarith
  have h_le_3833 : 1 ≤ K₃ * t ^ 4 := by
    have : K₃ * t ^ 4 = sc.G ^ 2 * t / 2000000 := by
      rw [h_arg_8328, h_arg_4088, ← h_le_4013]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    linarith only [mul_le_mul differential_eq ht (by norm_num) (by positivity)]
  have hs₃ := height_ratio_le_tenth ht (by norm_num) h_le_3335 h_le_3833 hΛ
  have key := w.weighted_fiber_comparison hA hA' hδ h_loc_18089 h_loc_18089 hK₃ sc.ω h_loc_22551 (by linarith)
  rw [h_loc_8647, Real.sqrt_sq hδ.le] at key
  rw [h_arg_4088] at key
  linarith

end com_125
