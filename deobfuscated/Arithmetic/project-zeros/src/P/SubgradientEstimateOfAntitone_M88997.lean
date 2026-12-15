module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.RealNormalForm

theorem unit_parameter_estimate {k σ' SiegelGeometryCoreHypotheses first_variable_not_mem_ideal o g lo T NF : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ') (hT : 0 ≤ T) (h_le_6741 : SiegelGeometryCoreHypotheses ≤ T) (h_arg_7376 : 0 ≤ first_variable_not_mem_ideal)
    (h_loc_24386 : first_variable_not_mem_ideal ≤ T) (ho : o ≤ 1) (hg0 : 0 ≤ g) (hg : g ≤ 1) (hle_130 : 0 ≤ lo) (hlo : lo ≤ k * σ' / 4)
    (hNF : NF ≤ k * (σ' * SiegelGeometryCoreHypotheses + σ' * o + 4) + (lo * first_variable_not_mem_ideal + lo * g + 4)) :
    NF ≤ (2 * k + 2) * (σ' * T + σ' + 4) := by
  have e1 : σ' * SiegelGeometryCoreHypotheses + σ' * o + 4 ≤ σ' * T + σ' + 4 := by nlinarith
  have h_loc_19995 : k * (σ' * SiegelGeometryCoreHypotheses + σ' * o + 4) ≤ k * (σ' * T + σ' + 4) := mul_le_mul_of_nonneg_left e1 hk
  have e2 : lo * first_variable_not_mem_ideal ≤ k * σ' / 4 * T := mul_le_mul hlo h_loc_24386 h_arg_7376 (by positivity)
  have spe_100 : lo * g ≤ lo := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg hk hσ) hT, mul_nonneg hσ hT, mul_nonneg hk hσ]

theorem add_le_scaled_bound {k σ' lo G a b : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ') (hG : 0 ≤ G) (hlo : lo ≤ k * σ' / 4)
    (ha : a ≤ k * (σ' * G)) (hb : b ≤ lo * G) : a + b ≤ (2 * k + 2) * (σ' * G) := by
  have h3 : lo * G ≤ k * σ' / 4 * G := mul_le_mul_of_nonneg_right hlo hG
  nlinarith [mul_nonneg (mul_nonneg hk hσ) hG, mul_nonneg hσ hG]

theorem subgradient_estimate_of_antitone {o k T l Λ : ℝ} (hk : 0 ≤ k) (h_mem_1543 : k + 1 ≤ T) (hlo_200 : 0 ≤ l) (hl : l ≤ 1 + T) (hΛ : 0 < Λ) :
    o + (k + 2) ^ 2 * l / Λ ≤ o + (T + 1) ^ 2 * (1 + T) / Λ := by
  have h1 : (k + 2) ^ 2 ≤ (T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (k + 2) ^ 2 * l ≤ (T + 1) ^ 2 * (1 + T) := mul_le_mul h1 hl hlo_200 (by positivity)
  have h3 := div_le_div_of_nonneg_right h2 hΛ.le
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.RealNormalForm
