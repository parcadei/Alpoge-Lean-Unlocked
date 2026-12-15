module
public import P.PairingSubLeDistMulNorm_M91284
public import P.UniformBoundOfGeneratedAlgebra_M34049
public import P.ExistsRatOfHeightBound_M64312

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel) {sc : RationalUltrascale}

theorem profile_comparison_nonneg (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ profile_comparison n a b :=
  Finset.sum_nonneg fun m _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (a m μ).2 (b m μ).2) (le_of_lt hμ)

theorem normalized_error_le_quarter_1 {e r Λ N : ℝ} (he : 0 < e) (hr : 10 ^ 4 ≤ r) (torsion_points_modular_matrix_property : 1 ≤ e * r) (hΛ : r ^ 20 ≤ Λ)
    (hN : N ≤ 10 ^ 5 * r ^ 5) : N / (e ^ 2 / (24 * r ^ 2) * Λ) ≤ 1 / 4 := by
  have hr0 : 0 < r := by linarith
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [div_le_iff₀ (by positivity)]
  have h_loc_5274 : (10 : ℝ) ^ 44 ≤ r ^ 11 := by
    calc (10 : ℝ) ^ 44 = (10 ^ 4) ^ 11 := by norm_num
      _ ≤ r ^ 11 := pow_le_pow_left₀ (by norm_num) hr _
  have hK : r ^ 16 / 96 ≤ 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) := by
    have h1 : 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) = (e * r) ^ 2 * Λ / (96 * r ^ 4) := by
      field_simp
      ring
    rw [h1, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h_loc_21736 : 1 ≤ (e * r) ^ 2 := one_le_pow₀ torsion_points_modular_matrix_property
    have h2 : r ^ 20 ≤ (e * r) ^ 2 * Λ :=
      calc r ^ 20 ≤ 1 * Λ := by linarith
        _ ≤ (e * r) ^ 2 * Λ := mul_le_mul_of_nonneg_right h_loc_21736 h_le_3902.le
    have h3 : r ^ 16 * (96 * r ^ 4) = 96 * r ^ 20 := by ring
    nlinarith only [h2, h3]
  have h3 : 10 ^ 5 * r ^ 5 ≤ r ^ 16 / 96 := by
    rw [le_div_iff₀ (by norm_num)]
    have : r ^ 16 = r ^ 5 * r ^ 11 := by ring
    rw [this]
    nlinarith [pow_pos hr0 5]
  linarith

theorem error_ratio_sq_bounds {G e : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) :
    10 ^ 4 ≤ G / e ∧ 1 ≤ e * (G / e) ∧ G ≤ (G / e) ^ 2 ∧ 20 * G * (1 + Real.log (G / e)) ≤ (G / e) ^ 2 ∧
      2000 * (G + 1) ≤ (G / e) ^ 2 ∧ 1 / (G / e) ^ 2 ≤ e ∧ 100 ≤ (G / e) ^ 2 := by
  have torsion_points_modular_matrix_property : e * (G / e) = G := by field_simp
  set r := G / e
  have hr : 10 ^ 4 ≤ r := by
    have : 10 ^ 4 * e ≤ G := by linarith
    calc (10 : ℝ) ^ 4 = 10 ^ 4 * e / e := by field_simp
      _ ≤ G / e := div_le_div_of_nonneg_right this he.le
  have hr0 : 0 < r := by linarith
  have h_mem_2016 : G ≤ r / 100 := by
    have := mul_le_mul_of_nonneg_right he1 hr0.le
    linarith
  have h_loc_5812 : r ≤ r ^ 2 / 10 ^ 4 := by nlinarith only [hr, hr0]
  have h_loc_10641 : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr0).trans (by linarith)
  have h_le_5905 : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hR : 20 * G * (1 + Real.log r) ≤ 20 * (r / 100) * (2 * r) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨hr, by rw [torsion_points_modular_matrix_property]; linarith, by nlinarith only [h_mem_2016, h_loc_5812, hr], by nlinarith only [hR, hr], ?_, ?_,
    by nlinarith only [hr]⟩
  · nlinarith only [h_mem_2016, h_loc_5812, hr]
  · rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ e * r := by rw [torsion_points_modular_matrix_property]; linarith
    nlinarith only [this, hr]

theorem FlatUltrafilterModel.joint_uniform_integral_estimate {q exponents : ℕ} [NeZero q] [NeZero exponents] {b a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q b)
    (MatrixParameterBounds : w.InvariantPairApproximation sc exponents a) {Z X : characteristic_locus → ZMod q} {U₀ : characteristic_locus → ZMod exponents} (hZU : siegel_uniformization_1 (exi_114 Z U₀)) (hX : siegel_uniformization_1 X)
    {τ₀ : ℝ} (h_loc_6163 : τ₀ ≤ 1 / 4) (h_arg_2493 : thi_100 (fun ω => exists_uniform_adjoint_residual_bound X ω ≠ exists_uniform_adjoint_residual_bound Z ω + exists_uniform_adjoint_residual_bound U₀ ω) ≤ τ₀) :
    profile_comparison sc.n b a - 1000 * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      matrix_family_bilinear_form (J.Y X) (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) := by
  obtain ⟨h_loc_8499, hlo_105, -⟩ := uniform_pair_iff.1 hZU
  have int_109 : Loc Z := h_loc_8499.1
  have h_le_5775 : 0 ≤ τ₀ := (ResidueSums.frame_weight_nonneg _).trans h_arg_2493
  have he := sc.ramification_index_pos
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have hτ := sc.tau_pos
  have he1 : sc.e ≤ 1 / 100 := sc.linear_count_le_log_cube.trans (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.tau_eq_1
    have h_loc_21736 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_loc_21736 (by norm_num)
    have h_loc_24669 : sc.e / sc.T ≤ sc.e := div_le_self he.le (by linarith)
    linarith
  set h_loc_15320 := √sc.T with h_arg_593
  have h_loc_1361 : h_loc_15320 ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have h_loc_23778 : 10 ≤ h_loc_15320 := by
    rw [h_arg_593, show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set φ := exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T with h_arg_10443
  have h_le_170 : 0 ≤ φ := Real.sqrt_nonneg _
  have h_ne_zero_883 : φ ≤ 2 * h_loc_15320 := by
    have hb := Real.binEntropy_le_log_two (p := 2 * τ₀ + 2 * sc.τ)
    have hl := Real.log_two_lt_d9
    have h4 : Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T ≤ (2 * h_loc_15320) ^ 2 := by
      have : (2 * τ₀ + 2 * sc.τ) * sc.T ≤ 1 * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    rw [h_arg_10443, exists_uniform_approximation_exponent]
    calc √(Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T) ≤ √((2 * h_loc_15320) ^ 2) :=
          Real.sqrt_le_sqrt h4
      _ = 2 * h_loc_15320 := Real.sqrt_sq (by linarith)
  set x := J.Y X with h_arg_5451
  set z := MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z with h_arg_4264
  have hx2 : isi_100 x ≤ 2 * h_loc_15320 := J.exists_uniform_weight_power_bound w hX
  have polynomial_differentiation : isi_100 (MatrixParameterBounds.Y U₀) ≤ 2 * h_loc_15320 := MatrixParameterBounds.exists_uniform_weight_power_bound w hlo_105
  have h_mem_1333 : H Z ≤ sc.T := by
    rw [siegel_uniformization_1.H h_loc_8499, ZMod.card]
    exact J.measure_eq_1
  have hf : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ h_loc_15320 := by
    rw [← Real.sqrt_sq (show 0 ≤ isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) from dist_nonneg), local_value_sq_eq int_109]
    exact Real.sqrt_le_sqrt h_mem_1333
  have hz3 : isi_100 z ≤ 3 * h_loc_15320 := by
    have h := ContinuousWeights.dist_translate_scaled_sum (MatrixParameterBounds.Y U₀) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) 0 0
    rw [ContinuousWeights.box_zero_eq_top] at h
    show dist z 0 ≤ _
    unfold isi_100 at polynomial_differentiation hf
    linarith
  have hx0 : 0 ≤ isi_100 x := dist_nonneg
  have h_loc_8439 : 0 ≤ isi_100 z := dist_nonneg
  obtain ⟨hr, h_arg_9609, h_arg_14662, h_loc_22674, hBf, hδ, h_loc_18083⟩ := error_ratio_sq_bounds (by linarith : 100 ≤ sc.G) he he1
  have hHG : H Z ≤ sc.G ^ 2 := by nlinarith only [h_mem_1333, hle_120, hT]
  obtain ⟨adic_matrix_lifting_of_estimates, hyf, transformed_vector_eigenvalue, h_loc_23864⟩ := exists_rat_of_height_bound w.exists_bihomogeneous_coordinates int_109 (σ := sc.G) (δ := sc.e) (by linarith) he
    (by linarith) hHG
  obtain ⟨distinguished_group_element, hya, hda⟩ := MatrixParameterBounds.approx U₀ hlo_105
  have hΛ : ((sc.G / sc.e) ^ 2) ^ 10 ≤ sc.ω.Λ := by rw [← pow_mul]; exact sc.bound_trans_eq
  obtain ⟨wz, hwz, h_arg_9746, h_loc_22551⟩ := uniform_bound_of_generated_algebra w.exists_bihomogeneous_coordinates sc.ω (S := (sc.G / sc.e) ^ 2) (δ := sc.e) h_loc_18083 hδ
    (by linarith) h_arg_14662 h_loc_22674 h_arg_14662 hBf hΛ hya hyf
  have h_le_1279 : dist wz z ≤ 3 * sc.e := by
    have h := ContinuousWeights.dist_translate_scaled_sum distinguished_group_element adic_matrix_lifting_of_estimates (MatrixParameterBounds.Y U₀) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)
    linarith [dist_triangle wz (distinguished_group_element ⊞₂ adic_matrix_lifting_of_estimates) z]
  have h_analytic_18 : w.WeightedFiberEstimate z (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + sc.e)
      (sc.G + 2000 * (sc.G + 1) + 10 ^ 4 * (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + 1) *
        Real.log ((sc.G / sc.e) ^ 2)) (3 * sc.e) := ⟨wz, hwz, h_le_1279⟩
  set ρ := sc.e * isi_100 z + (7 * sc.e + 4 * φ) * (isi_100 x + sc.e) with h_arg_4263
  set Q := isi_100 x ^ 2 + isi_100 z ^ 2 - 2 * profile_comparison sc.n b a + 2 * ρ with h_arg_4172
  have hN := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (J.names X hX) (MatrixParameterBounds.names U₀ hlo_105)) h_loc_22551
  have exists_square_parameter_configuration : ∀ P ∈ sc.ω.S, ((∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound X) →
      dist (w.A.map_105 P x) (w.con_100 P sc.n b E) ≤ sc.e) ∧ (∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound U₀) →
      dist (w.A.map_105 P (MatrixParameterBounds.Y U₀)) (w.con_100 P sc.n a E) ≤ sc.e)) ∧
      (dist (w.A.map_105 P wz) (w.A.map_105 P distinguished_group_element ⊞₂ w.A.map_105 P adic_matrix_lifting_of_estimates) ≤ sc.e ∧
        dist distinguished_group_element adic_matrix_lifting_of_estimates ≤ dist (w.A.map_105 P distinguished_group_element) (w.A.map_105 P adic_matrix_lifting_of_estimates) + sc.e) →
      dist (w.A.map_105 P x) (w.A.map_105 P z) ^ 2 ≤ Q := fun P hP h =>
    w.galois_joint_uniform_estimate J MatrixParameterBounds hZU hX h_le_5775 h_loc_6163 h_arg_2493 hda h_le_1279 hP h.1.1 h.1.2 h.2.1 (h_loc_23864 P)
  have hN' : sc.ω.hol_101 (sc.e + sc.e + sc.e) fun P => dist (w.A.map_105 P x) (w.A.map_105 P z) ≤ √Q :=
    indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω hN le_rfl fun P hP h => Real.le_sqrt_of_sq_le (exists_square_parameter_configuration P hP h)
  have h_ne_zero_368 : 0 ≤ Q := by
    obtain ⟨P, hP, hPQ⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists sc.ω hN (by linarith)
    have := exists_square_parameter_configuration P hP hPQ
    nlinarith [sq_nonneg (dist (w.A.map_105 P x) (w.A.map_105 P z))]
  set r := sc.G / sc.e with h_arg_1849
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have h_loc_10641 : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have h_le_5905 : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  set configuration_set := 20 * sc.G * (1 + Real.log (sc.G / sc.e)) with h_arg_4352
  have hS : sc.G + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hS' : sc.G + configuration_set + sc.e + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hK : 0 < sc.e ^ 2 / (24 * r ^ 2) := by positivity
  have hinv : 1 / sc.e ≤ r := by rw [div_le_iff₀ he]; linarith
  have polynomial_valuation_data : sc.G + (sc.G + 2000 * (sc.G + 1) + 10 ^ 4 * (sc.G + configuration_set + 1) * Real.log (r ^ 2)) +
      2000 * (3 * r ^ 2) * (2 * (3 * r ^ 2) / sc.e) ≤ 10 ^ 5 * r ^ 5 := by
    have h1 : 10 ^ 4 * (sc.G + configuration_set + 1) * Real.log (r ^ 2) ≤ 10 ^ 4 * (3 * r ^ 2) * (2 * r) :=
      mul_le_mul (by linarith) h_loc_10641 h_le_5905 (by positivity)
    have h2 : 2000 * (3 * r ^ 2) * (2 * (3 * r ^ 2) / sc.e) = 36000 * r ^ 4 * (1 / sc.e) := by
      field_simp
      ring
    have h3 : r ^ 4 * (1 / sc.e) ≤ r ^ 4 * r := mul_le_mul_of_nonneg_left hinv (by positivity)
    have h4 : r ^ 2 ≤ r ^ 5 / 10 ^ 12 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (10 : ℝ) ^ 12 ≤ r ^ 3 := by
        calc (10 : ℝ) ^ 12 = (10 ^ 4) ^ 3 := by norm_num
          _ ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr _
      nlinarith only [this, hr1]
    have h5 : r ^ 3 ≤ r ^ 5 / 10 ^ 8 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (10 : ℝ) ^ 8 ≤ r ^ 2 := by
        calc (10 : ℝ) ^ 8 = (10 ^ 4) ^ 2 := by norm_num
          _ ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr _
      nlinarith only [this, pow_pos hr0 3]
    have abv_100 : 10 ^ 4 * (3 * r ^ 2) * (2 * r) = 60000 * r ^ 3 := by ring
    have h7 : r ^ 4 * r = r ^ 5 := by ring
    linarith
  have h_le_7458 : r ^ 20 ≤ sc.ω.Λ := sc.bound_trans_eq
  have h_loc_1517 := normalized_error_le_quarter_1 he hr h_arg_9609 h_le_7458 polynomial_valuation_data
  have hd := w.weighted_fiber_comparison (J.approx X hX) h_analytic_18 he hS hS' hK sc.ω hN' (by linarith)
  have h_loc_9582 : √(8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2))) = sc.e := by
    rw [show 8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [h_loc_9582] at hd
  have hd' : dist x z ≤ √Q + 17 * sc.e := by linarith
  have hne_106 := profile_comparison_nonneg sc.n b a
  have h_le_5827 : sc.e * isi_100 z ≤ sc.e * (3 * h_loc_15320) := mul_le_mul_of_nonneg_left hz3 he.le
  have h_le_2977 : (7 * sc.e + 4 * φ) * (isi_100 x + sc.e) ≤ (7 * sc.e + 4 * φ) * (2 * h_loc_15320 + sc.e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hρ : ρ ≤ 17 * (sc.e * h_loc_15320) + 7 * sc.e ^ 2 + 8 * (φ * h_loc_15320) + 4 * (sc.e * φ) := by
    have : (7 * sc.e + 4 * φ) * (2 * h_loc_15320 + sc.e) =
        14 * (sc.e * h_loc_15320) + 7 * sc.e ^ 2 + 8 * (φ * h_loc_15320) + 4 * (sc.e * φ) := by ring
    linarith
  have h_loc_6344 : sc.e * h_loc_15320 ≤ h_loc_15320 / 100 := by nlinarith only [he1, h_loc_23778]
  have intertwine_transformed_operator : sc.e ^ 2 ≤ sc.e * h_loc_15320 := by nlinarith only [he, he1, h_loc_23778]
  have h_loc_3298 : sc.e * φ ≤ φ * h_loc_15320 := by nlinarith only [he1, h_loc_23778, h_le_170]
  have h_surj_15 : φ * h_loc_15320 ≤ 2 * h_loc_15320 ^ 2 := by nlinarith only [h_ne_zero_883, h_loc_23778]
  have h_le_7105 : h_loc_15320 ≤ h_loc_15320 ^ 2 / 10 := by nlinarith only [h_loc_23778]
  have h_le_4468 : isi_100 x ^ 2 ≤ 4 * h_loc_15320 ^ 2 := by nlinarith only [hx2, hx0]
  have h_le_1897 : isi_100 z ^ 2 ≤ 9 * h_loc_15320 ^ 2 := by nlinarith only [hz3, h_loc_8439]
  have h_le_2734 : Q ≤ (7 * h_loc_15320) ^ 2 := by
    rw [h_arg_4172]
    nlinarith only [h_le_4468, h_le_1897, hρ, hne_106, h_loc_6344, intertwine_transformed_operator, h_loc_3298, h_surj_15, h_le_7105, h_loc_23778]
  have hsq : √Q ≤ 7 * h_loc_15320 := (Real.sqrt_le_sqrt h_le_2734).trans_eq (Real.sqrt_sq (by linarith))
  have h_loc_12723 : dist x z ^ 2 ≤ (√Q + 17 * sc.e) ^ 2 := pow_le_pow_left₀ dist_nonneg hd' 2
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (√Q + 17 * sc.e) ^ 2 = Q + 34 * (sc.e * √Q) + 289 * sc.e ^ 2 := by
    have := Real.sq_sqrt h_ne_zero_368
    nlinarith only [this]
  have h_loc_117 : sc.e * √Q ≤ 7 * (sc.e * h_loc_15320) := by nlinarith only [hsq, he]
  have hip : matrix_family_bilinear_form x z = (isi_100 x ^ 2 + isi_100 z ^ 2 - dist x z ^ 2) / 2 := rfl
  rw [hip]
  have hgoal : 1000 * h_loc_15320 * (sc.e + φ) = 1000 * (sc.e * h_loc_15320) + 1000 * (φ * h_loc_15320) := by ring
  rw [hgoal]
  have uniform_local_cover_of_orbit_sum : 0 ≤ sc.e * h_loc_15320 := by positivity
  have h_le_5783 : 0 ≤ φ * h_loc_15320 := mul_nonneg h_le_170 (by linarith)
  linarith [h_arg_4172, h_loc_12723, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_117, hρ, intertwine_transformed_operator, h_loc_3298]

end com_125
