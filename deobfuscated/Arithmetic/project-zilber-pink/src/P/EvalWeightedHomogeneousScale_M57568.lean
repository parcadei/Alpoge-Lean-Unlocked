module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1.ShrinkingBallSystem

namespace RankLevelSizeBounds

theorem exponential_scale_growth_bound {N T G' e' c x : ℝ} (hN : 1 ≤ N) (hT : 100 ≤ T) (h_le_6531 : 1 ≤ G') (he'0 : 0 < e')
    (h_loc_10555 : Real.log (G' / e') ≤ T) (h_loc_17465 : N ≤ Real.exp T) (hc0 : 0 ≤ c) (hc : c ≤ 16) (hx1 : 1 ≤ x)
    (hx : x ≤ c * N ^ 2 * (G' / e')) : 0 ≤ Real.log x ∧ Real.log x ≤ 4 * T := by
  refine ⟨Real.log_nonneg hx1, ?_⟩
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hE : T + 1 ≤ Real.exp T := Real.add_one_le_exp T
  have tan_101 : 0 ≤ G' / e' := div_nonneg (by linarith) he'0.le
  have hq : G' / e' ≤ Real.exp T := (Real.log_le_iff_le_exp (div_pos (by linarith) he'0)).1 h_loc_10555
  have hN2 : N ^ 2 ≤ Real.exp T ^ 2 := pow_le_pow_left₀ (by linarith) h_loc_17465 2
  have h4 : Real.exp (4 * T) = Real.exp T * Real.exp T ^ 2 * Real.exp T := by
    rw [show 4 * T = T + T + T + T by ring, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [h4]
  calc x ≤ c * N ^ 2 * (G' / e') := hx
    _ ≤ Real.exp T * Real.exp T ^ 2 * Real.exp T :=
      mul_le_mul (mul_le_mul (by linarith) hN2 (by positivity) (by positivity)) hq tan_101 (by positivity)

theorem eval_weighted_homogeneous_scale {extension_set_of_finset N T G G' : ℝ} (extension_size_le : 1 ≤ extension_set_of_finset) (hN : 1 ≤ N) (pol_110 : 1 ≤ T) (h_le_6531 : 1 ≤ G')
    (hG : (50 * extension_set_of_finset * N ^ 2 * T) ^ 2 * G' ≤ G) :
    2500 * (N * (extension_set_of_finset * N ^ 2 * T * G')) ≤ G ∧ 2500 * (extension_set_of_finset * N ^ 2 * T * G') ≤ G ∧ N ≤ G ∧
      200000 * (extension_set_of_finset * N ^ 7 * G' * (extension_set_of_finset * N ^ 2 * T * G')) ≤ G ^ 3 := by
  have lie_103 : 0 ≤ N := by linarith
  have h_ne_zero_454 : 0 ≤ G' := by linarith
  have h_loc_6340 : 1 ≤ extension_set_of_finset * T := one_le_mul_of_one_le_of_one_le extension_size_le pol_110
  have hNN : N ≤ N ^ 2 := by nlinarith
  have h_loc_15841 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have hP1 : 1 ≤ extension_set_of_finset * N ^ 2 * T := by
    linarith [mul_nonneg (sub_nonneg.2 h_loc_6340) (sub_nonneg.2 h_loc_15841)]
  have hPN : N ≤ extension_set_of_finset * N ^ 2 * T := by linarith [mul_nonneg (sq_nonneg N) (sub_nonneg.2 h_loc_6340)]
  have hK1 : 1 ≤ extension_set_of_finset * N ^ 2 * T * G' := by
    linarith [mul_nonneg (sub_nonneg.2 hP1) (sub_nonneg.2 h_le_6531)]
  have hK0 : 0 ≤ extension_set_of_finset * N ^ 2 * T * G' := by linarith
  have hGK : 2500 * (extension_set_of_finset * N ^ 2 * T) * (extension_set_of_finset * N ^ 2 * T * G') ≤ G := by linarith
  have h_le_8289 : 2500 * (N * (extension_set_of_finset * N ^ 2 * T * G')) ≤ G := by
    linarith [mul_le_mul_of_nonneg_right hPN hK0]
  have h_le_4422 : N ≤ G := by linarith [mul_le_mul_of_nonneg_left hK1 lie_103, mul_nonneg lie_103 hK0]
  have hne_106 : 0 ≤ G := by linarith
  have h_le_3100 : 0 ≤ 2500 * (extension_set_of_finset * N ^ 2 * T) * (extension_set_of_finset * N ^ 2 * T * G') := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ extension_set_of_finset * N ^ 2 * T) hK0]
  have h_loc_24386 : 0 ≤ N ^ 7 * G' * (extension_set_of_finset * N ^ 2 * T * G') := mul_nonneg (mul_nonneg (pow_nonneg lie_103 7) h_ne_zero_454) hK0
  have h1 := mul_le_mul (mul_le_mul hGK hGK h_le_3100 hne_106) h_le_4422 lie_103 (mul_nonneg hne_106 hne_106)
  have h2 : extension_set_of_finset ≤ extension_set_of_finset ^ 3 * T ^ 3 := by
    have : 1 ≤ extension_set_of_finset ^ 2 * T ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ extension_size_le) (one_le_pow₀ pol_110)
    linarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ extension_set_of_finset)]
  have h3 := mul_le_mul_of_nonneg_right h2 h_loc_24386
  have h4 : 0 ≤ extension_set_of_finset ^ 3 * T ^ 3 * (N ^ 7 * G' * (extension_set_of_finset * N ^ 2 * T * G')) := mul_nonneg (by positivity) h_loc_24386
  refine ⟨h_le_8289, by linarith [mul_le_mul_of_nonneg_right hP1 hK0], h_le_4422, ?_⟩
  linarith [h1, h3, h4]

theorem tower_parameter_estimate {d extension_set_of_finset N T G e Λ G' A H₁ M₂ H₂ : ℝ} (exists_normalized_moment_derivative : 1 ≤ d) (hdc : d ≤ extension_set_of_finset) (hN : 1 ≤ N)
    (hT : 100 ≤ T) (hle_120 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T) (hΛ : (G / e) ^ 20 ≤ Λ) (h_le_6531 : 1 ≤ G')
    (hG : (50 * extension_set_of_finset * N ^ 2 * T) ^ 2 * G' ≤ G) (h_ne_zero_861 : 0 ≤ A) (hA : A ≤ 3 * N * G') (h_le_3915 : 0 ≤ H₁)
    (hH₁ : H₁ ≤ 13 * (extension_set_of_finset * N ^ 2 * T * G')) (h_le_7976 : 0 ≤ M₂) (hM₂ : M₂ ≤ 8 * N ^ 2 * G') (h_le_5189 : 0 ≤ H₂)
    (hH₂ : H₂ ≤ 45 * N * (extension_set_of_finset * N ^ 2 * T * G')) :
    d * (8 * A * N ^ 3 * H₁) / (e / (4 * N)) ^ 3 ≤ Λ ∧ d * (8 * M₂ * N ^ 3 * H₂) / (e / 4) ^ 3 ≤ Λ ∧
      2 * M₂ ≤ G ∧ H₂ ≤ G := by
  have extension_size_le : 1 ≤ extension_set_of_finset := exists_normalized_moment_derivative.trans hdc
  have pol_110 : 1 ≤ T := by linarith
  have lie_103 : 0 ≤ N := by linarith
  have h_ne_zero_454 : 0 ≤ G' := by linarith
  obtain ⟨h_le_8289, hGK, h_le_4422, h_loc_14487⟩ := eval_weighted_homogeneous_scale extension_size_le hN pol_110 h_le_6531 hG
  have h_loc_6340 : 1 ≤ extension_set_of_finset * T := one_le_mul_of_one_le_of_one_le extension_size_le pol_110
  have hK0 : 0 ≤ extension_set_of_finset * N ^ 2 * T * G' := by
    linarith [mul_le_mul_of_nonneg_left h_loc_6340 (mul_nonneg (sq_nonneg N) h_ne_zero_454), mul_nonneg (sq_nonneg N) h_ne_zero_454]
  have hne_106 : 0 ≤ G := by linarith
  have h_mem_1528 : 0 ≤ extension_set_of_finset * N ^ 7 * G' * (extension_set_of_finset * N ^ 2 * T * G') :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg lie_103 7)) h_ne_zero_454) hK0
  have hT' : 1 / T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h_le_7938 : 1 ≤ G / e := by rw [le_div_iff₀ he]; linarith
  have hfin : ∀ X : ℝ, X ≤ G ^ 3 → X / e ^ 3 ≤ Λ := fun X hX =>
    calc X / e ^ 3 ≤ G ^ 3 / e ^ 3 := div_le_div_of_nonneg_right hX (pow_pos he 3).le
      _ = (G / e) ^ 3 := (div_pow G e 3).symm
      _ ≤ (G / e) ^ 20 := pow_le_pow_right₀ h_le_7938 (by norm_num)
      _ ≤ Λ := hΛ
  have h_le_7242 : 0 ≤ 3 * N * G' := by have := mul_nonneg lie_103 h_ne_zero_454; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_div_eq_mul_div]
    apply hfin
    have s1 := mul_le_mul hA hH₁ h_le_3915 h_le_7242
    have s2 : 8 * A * N ^ 3 * H₁ ≤ 8 * (3 * N * G') * N ^ 3 * (13 * (extension_set_of_finset * N ^ 2 * T * G')) := by
      linarith [mul_le_mul_of_nonneg_left s1 (pow_nonneg lie_103 3)]
    have s0 : 0 ≤ 8 * A * N ^ 3 * H₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_ne_zero_861) (pow_nonneg lie_103 3)) h_le_3915
    have mul_vec_eq_zero_of_det_ne_zero := mul_le_mul hdc s2 s0 (by linarith)
    have determinant_product_equations_of_pos := mul_le_mul_of_nonneg_right mul_vec_eq_zero_of_det_ne_zero (pow_nonneg (by linarith : (0 : ℝ) ≤ 4 * N) 3)
    linarith [determinant_product_equations_of_pos, h_loc_14487, h_mem_1528]
  · rw [div_pow, div_div_eq_mul_div]
    apply hfin
    have first_period_eq : 0 ≤ 8 * N ^ 2 * G' := by have := mul_nonneg (sq_nonneg N) h_ne_zero_454; linarith
    have s1 := mul_le_mul hM₂ hH₂ h_le_5189 first_period_eq
    have s2 : 8 * M₂ * N ^ 3 * H₂ ≤
        8 * (8 * N ^ 2 * G') * N ^ 3 * (45 * N * (extension_set_of_finset * N ^ 2 * T * G')) := by
      linarith [mul_le_mul_of_nonneg_left s1 (pow_nonneg lie_103 3)]
    have s0 : 0 ≤ 8 * M₂ * N ^ 3 * H₂ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_le_7976) (pow_nonneg lie_103 3)) h_le_5189
    have mul_vec_eq_zero_of_det_ne_zero := mul_le_mul hdc s2 s0 (by linarith)
    have determinant_product_equations_of_pos := mul_le_mul_of_nonneg_right mul_vec_eq_zero_of_det_ne_zero (by norm_num : (0 : ℝ) ≤ 4 ^ 3)
    have h_le_6345 : 0 ≤ extension_set_of_finset * N ^ 6 * G' * (extension_set_of_finset * N ^ 2 * T * G') := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ extension_set_of_finset) (pow_nonneg lie_103 6)) h_ne_zero_454) hK0
      linarith
    have abv_100 := mul_le_mul_of_nonneg_left hN h_le_6345
    linarith [determinant_product_equations_of_pos, h_loc_14487, h_mem_1528, abv_100]
  · linarith [mul_le_mul_of_nonneg_left h_loc_6340 (mul_nonneg (sq_nonneg N) h_ne_zero_454)]
  · linarith [mul_nonneg lie_103 hK0]

theorem eventually_uniform_galois_estimate {d extension_set_of_finset N T G' L₁ L₂ : ℝ} (exists_normalized_moment_derivative : 1 ≤ d) (hdc : d ≤ extension_set_of_finset) (hN : 1 ≤ N) (hT : 100 ≤ T)
    (h_le_6531 : 1 ≤ G') (h_le_8729 : 0 ≤ L₁) (h1b : L₁ ≤ 4 * T) (h_loc_13632 : 0 ≤ L₂) (h2b : L₂ ≤ 4 * T) :
    0 ≤ N * (G' + 2) ∧ N * (G' + 2) ≤ 3 * N * G' ∧
    0 ≤ N * G' + extension_set_of_finset * N * (N * (G' + 2)) * L₁ ∧
    N * G' + extension_set_of_finset * N * (N * (G' + 2)) * L₁ ≤ 13 * (extension_set_of_finset * N ^ 2 * T * G') ∧
    0 ≤ N * (2 * (N * (G' + 2)) + 2) ∧ N * (2 * (N * (G' + 2)) + 2) ≤ 8 * N ^ 2 * G' ∧
    0 ≤ N * (N * G' + extension_set_of_finset * N * (N * (G' + 2)) * L₁) + extension_set_of_finset * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ ∧
    N * (N * G' + extension_set_of_finset * N * (N * (G' + 2)) * L₁) + extension_set_of_finset * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ ≤
      45 * N * (extension_set_of_finset * N ^ 2 * T * G') := by
  have lie_103 : 0 ≤ N := by linarith
  have h_ne_zero_454 : 0 ≤ G' := by linarith
  have extension_size_le : 0 ≤ extension_set_of_finset := by linarith
  have hle_103 : 0 ≤ extension_set_of_finset * N := mul_nonneg extension_size_le lie_103
  have h_le_7242 : 0 ≤ N * G' := mul_nonneg lie_103 h_ne_zero_454
  have hNN : N ≤ N ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN lie_103]
  have h_le_1073 : N ^ 2 ≤ N ^ 2 * G' := by linarith [mul_le_mul_of_nonneg_left h_le_6531 (sq_nonneg N)]
  have h_le_7204 : 0 ≤ N ^ 2 * G' := mul_nonneg (sq_nonneg N) h_ne_zero_454
  have h_loc_6340 : 1 ≤ extension_set_of_finset * T := one_le_mul_of_one_le_of_one_le (exists_normalized_moment_derivative.trans hdc) (by linarith)
  have hK : N ^ 2 * G' ≤ extension_set_of_finset * N ^ 2 * T * G' := by
    linarith [mul_le_mul_of_nonneg_left h_loc_6340 h_le_7204]
  have h_ne_zero_861 : 0 ≤ N * (G' + 2) := by linarith
  have hA : N * (G' + 2) ≤ 3 * N * G' := by linarith [mul_le_mul_of_nonneg_left h_le_6531 lie_103]
  have hI0 : 0 ≤ extension_set_of_finset * N * (N * (G' + 2)) * L₁ := mul_nonneg (mul_nonneg hle_103 h_ne_zero_861) h_le_8729
  have h_le_3915 : 0 ≤ N * G' + extension_set_of_finset * N * (N * (G' + 2)) * L₁ := by linarith
  have hH₁ : N * G' + extension_set_of_finset * N * (N * (G' + 2)) * L₁ ≤ 13 * (extension_set_of_finset * N ^ 2 * T * G') := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hA hle_103) h1b h_le_8729
      (by linarith [mul_nonneg hle_103 h_le_7242])
    linarith [mul_le_mul_of_nonneg_right hNN h_ne_zero_454]
  have h_le_7976 : 0 ≤ N * (2 * (N * (G' + 2)) + 2) := by linarith [sq_nonneg N]
  have hM₂ : N * (2 * (N * (G' + 2)) + 2) ≤ 8 * N ^ 2 * G' := by linarith
  have h_loc_3051 : 0 ≤ extension_set_of_finset * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ := mul_nonneg (mul_nonneg hle_103 h_le_7976) h_loc_13632
  refine ⟨h_ne_zero_861, hA, h_le_3915, hH₁, h_le_7976, hM₂, by linarith [mul_nonneg lie_103 h_le_3915], ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hH₁ lie_103
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hM₂ hle_103) h2b h_loc_13632 (by linarith [mul_nonneg hle_103 h_le_7204])
  linarith

end RankLevelSizeBounds

theorem power_ratio_scale_bound {d extension_set_of_finset N T G e Λ G' e' : ℝ} (exists_normalized_moment_derivative : 1 ≤ d) (hdc : d ≤ extension_set_of_finset) (hN : 1 ≤ N) (hT : 100 ≤ T)
    (hle_120 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T) (hΛ : (G / e) ^ 20 ≤ Λ) (h_le_6531 : 1 ≤ G') (he'0 : 0 < e')
    (h_le_734 : e' ≤ 1) (h_loc_10555 : Real.log (G' / e') ≤ T) (h_loc_17465 : N ≤ Real.exp T)
    (hG : (50 * extension_set_of_finset * N ^ 2 * T) ^ 2 * G' ≤ G) :
    0 ≤ N * G' + extension_set_of_finset * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)) ∧
    d * (8 * (N * (G' + 2)) * N ^ 3 *
        (N * G' + extension_set_of_finset * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))) /
      (e / (4 * N)) ^ 3 ≤ Λ ∧
    d * (8 * (N * (2 * (N * (G' + 2)) + 2)) * N ^ 3 *
        (N * (N * G' + extension_set_of_finset * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N))) +
          extension_set_of_finset * N * (N * (2 * (N * (G' + 2)) + 2)) * Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e'))) /
      (e / 4) ^ 3 ≤ Λ ∧
    2 * (N * (2 * (N * (G' + 2)) + 2)) ≤ G ∧
    N * (N * G' + extension_set_of_finset * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N))) +
        extension_set_of_finset * N * (N * (2 * (N * (G' + 2)) + 2)) * Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e') ≤ G := by
  have lie_103 : 0 ≤ N := by linarith
  have h_ne_zero_454 : 0 ≤ G' := by linarith
  have hNN : N ≤ N ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN lie_103]
  have h_loc_15841 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have h_le_1073 : N ^ 2 ≤ N ^ 2 * G' := by linarith [mul_le_mul_of_nonneg_left h_le_6531 (sq_nonneg N)]
  have h_le_7204 : 0 ≤ N ^ 2 * G' := mul_nonneg (sq_nonneg N) h_ne_zero_454
  have h_le_4977 : 1 ≤ 2 * (N * (G' + 2)) / (e' / N) := by
    rw [div_div_eq_mul_div, le_div_iff₀ he'0]; linarith
  have h_le_2555 : 2 * (N * (G' + 2)) / (e' / N) ≤ 6 * N ^ 2 * (G' / e') := by
    rw [div_div_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he'0.le
  have h_le_1357 : 1 ≤ 2 * (N * (2 * (N * (G' + 2)) + 2)) / e' := by
    rw [le_div_iff₀ he'0]; linarith
  have h_le_7349 : 2 * (N * (2 * (N * (G' + 2)) + 2)) / e' ≤ 16 * N ^ 2 * (G' / e') := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he'0.le
  obtain ⟨h_le_8729, h1b⟩ := RankLevelSizeBounds.exponential_scale_growth_bound hN hT h_le_6531 he'0 h_loc_10555 h_loc_17465 (by norm_num : (0 : ℝ) ≤ 6)
    (by norm_num) h_le_4977 h_le_2555
  obtain ⟨h_loc_13632, h2b⟩ := RankLevelSizeBounds.exponential_scale_growth_bound hN hT h_le_6531 he'0 h_loc_10555 h_loc_17465 (by norm_num : (0 : ℝ) ≤ 16)
    (by norm_num) h_le_1357 h_le_7349
  generalize Real.log (2 * (N * (G' + 2)) / (e' / N)) = L₁ at h_le_8729 h1b ⊢
  generalize Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e') = L₂ at h_loc_13632 h2b ⊢
  obtain ⟨h_ne_zero_861, hA, h_le_3915, hH₁, h_le_7976, hM₂, h_le_5189, hH₂⟩ := RankLevelSizeBounds.eventually_uniform_galois_estimate exists_normalized_moment_derivative hdc hN hT h_le_6531 h_le_8729 h1b h_loc_13632 h2b
  exact ⟨h_le_3915, RankLevelSizeBounds.tower_parameter_estimate exists_normalized_moment_derivative hdc hN hT hle_120 he he1 hΛ h_le_6531 hG h_ne_zero_861 hA h_le_3915 hH₁ h_le_7976 hM₂ h_le_5189 hH₂⟩

end com_125.Field.Quantitative_1.ShrinkingBallSystem
