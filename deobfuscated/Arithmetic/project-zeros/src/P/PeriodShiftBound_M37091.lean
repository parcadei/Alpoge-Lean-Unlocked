module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.WeierstrassValuationBounds

theorem period_shift_bound {k σ' Y rank_bound SiegelGeometryCoreHypotheses NF o ε T M Θ c Pl hw IteratedIdealBounds Dg I I' r e₀ : ℝ}
    (hk : 1 ≤ k) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (h_le_1001 : 0 ≤ o) (h_le_1058 : o ≤ 1) (h_le_1450 : o * T ^ 10 ≤ ε)
    (h_mem_1528 : 0 ≤ Y) (h_le_7682 : Y ≤ rank_bound) (h_le_6297 : rank_bound ≤ T) (h_loc_24386 : 0 ≤ SiegelGeometryCoreHypotheses) (h_loc_732 : SiegelGeometryCoreHypotheses ≤ T) {h_loc_21576 : ℝ} (h_arg_2407 : 0 ≤ h_loc_21576) (h_loc_13758 : h_loc_21576 ≤ SiegelGeometryCoreHypotheses)
    (h_mem_2233 : M = 0 ∨ (1 ≤ M ∧ 1 ≤ Θ)) (h_le_1905 : rank_bound ≤ 2 * M * Θ) (h_loc_24984 : 0 ≤ Pl) (hPl : Pl ≤ M)
    (hc : 60 ≤ c) (hw0 : 0 ≤ hw)
    (h_arg_11209 : 0 ≤ NF) (hNF : NF ≤ k * (σ' * SiegelGeometryCoreHypotheses + σ' * o + 4)) (hr0 : 0 ≤ r) (hr : r ≤ o)
    (h_loc_21431 : 0 ≤ e₀) (he₀ : e₀ ≤ 11 * o)
    (hI' : k * σ' * IteratedIdealBounds - Dg - 2 * Pl - (k * ((σ' * o + 4) + σ' * o) * rank_bound + o * (k * (σ' * (h_loc_21576 + o)))) -
        r * Y - ((NF + Y) * e₀ + e₀ ^ 2 / 2) ≤ I')
    (hI : I' - k * (3 * (σ' * o) + 10) * Y ≤ I) :
    k * σ' * IteratedIdealBounds - Dg - (c * Θ ^ 2 * (M * (hw + k)) / 2 + k * σ' * ε) ≤ I := by
  have matrix_comparison_of_local_data : 0 ≤ k := by linarith
  have h_le_6533 : 0 ≤ σ' := by linarith
  have h_le_8159 : 0 ≤ rank_bound := h_mem_1528.trans h_le_7682
  have h_loc_7430 : 1 ≤ k * σ' := one_le_mul_of_one_le_of_one_le hk hσ
  have h_loc_15676 : 2 * Pl + 14 * (k * rank_bound) ≤ c * Θ ^ 2 * (M * (hw + k)) / 2 := by
    rcases h_mem_2233 with hM | ⟨hM, hΘ⟩
    · subst hM
      have hP : Pl = 0 := le_antisymm hPl h_loc_24984
      have hY : rank_bound = 0 := le_antisymm (by simpa using h_le_1905) h_le_8159
      subst hP hY
      simp
    · have first_period_eq : 0 ≤ M := by linarith
      have h_le_3767 : 0 ≤ Θ := by linarith
      have h_le_1350 : Θ ≤ Θ ^ 2 := by nlinarith
      have h_loc_20499 : M ≤ M * Θ ^ 2 := le_mul_of_one_le_right first_period_eq (by nlinarith)
      have h1 : rank_bound ≤ 2 * (M * Θ ^ 2) := by
        have : M * Θ ≤ M * Θ ^    2 := mul_le_mul_of_nonneg_left h_le_1350 first_period_eq
        linarith
      have h2 : k * rank_bound ≤ k * (2 * (M * Θ ^ 2)) := mul_le_mul_of_nonneg_left h1 matrix_comparison_of_local_data
      have h3 : M * Θ ^ 2 ≤ k     * (M * Θ ^ 2) := le_mul_of_one_le_left (by positivity) hk
      have h4 : 30 * (k * (M *    Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) / 2 := by
        have : 0 ≤ k * (M * Θ     ^ 2) := by positivity
        have := mul_le_mul_of_nonneg_right hc this
        linarith
      have h5 : 0 ≤ c * Θ ^ 2     * (M * hw) / 2 := by
        have : 0 ≤ c := by linarith
        positivity
      have abv_100 : c * Θ ^ 2 * (M * (hw + k)) / 2 = c * (k * (M * Θ ^ 2)) / 2 + c * Θ ^ 2 * (M * hw) / 2 := by ring
      linarith
  have h_loc_11628 : 0 ≤ k * σ' * o := by positivity
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_ne_zero_1243 : 40 * T ≤ T ^ 10 := by
    have h_loc_102 : (100 : ℝ) ≤ T ^ 9 := le_trans hT (le_self_pow₀ pol_110 (by norm_num))
    calc 40 * T ≤ T ^ 9 * T := by nlinarith
      _ = T ^ 10 := by ring
  have hs1 : 5 * (k * σ' * o) * rank_bound ≤ 5 * (k * σ' * o) * T := mul_le_mul_of_nonneg_left h_le_6297 (by positivity)
  have det_eq_weight_two_minor : o * (k * (σ' * (h_loc_21576 + o))) ≤ k * σ' * o * (T + 1) := by
    have : h_loc_21576 + o ≤ T + 1 := by linarith
    have h := mul_le_mul_of_nonneg_left this h_loc_11628
    have e : o * (k * (σ' * (h_loc_21576 + o))) = k * σ' * o * (h_loc_21576 + o) := by ring
    rw [e]; exact h
  have h_le_7763 : r * Y ≤ k * σ' * o * T := by
    have h1 : r * Y ≤ o * T := mul_le_mul hr (h_le_7682.trans h_le_6297) h_mem_1528 h_le_1001
    have h2 : o * T ≤ k * σ' * o * T := by
      have h := mul_le_mul_of_nonneg_right h_loc_7430 (by positivity : 0 ≤ o * T)
      have e : k * σ' * o * T = k * σ' * (o * T) := by ring
      rw [e]; linarith
    linarith
  have h_le_7935 : NF + Y ≤ k * σ' * (2 * T + 5) := by
    have h1 : k * (σ' * SiegelGeometryCoreHypotheses) ≤ k * σ' * T := by
      have h := mul_le_mul_of_nonneg_left h_loc_732 (by positivity : 0 ≤ k * σ')
      have e : k * (σ' * SiegelGeometryCoreHypotheses) = k * σ' * SiegelGeometryCoreHypotheses := by ring
      rw [e]; exact h
    have h2 : k * (σ' * o) ≤ k * σ' := by
      have h := mul_le_mul_of_nonneg_left h_le_1058 (by positivity : 0 ≤ k * σ')
      have e : k * (σ' * o) = k * σ' * o := by ring
      rw [e]; simpa using h
    have h3 : k ≤ k * σ' := le_mul_of_one_le_right matrix_comparison_of_local_data hσ
    have h4 : Y ≤ k * σ' * T := by
      have : T ≤ k * σ' * T := le_mul_of_one_le_left (by linarith) h_loc_7430
      linarith [h_le_7682.trans h_le_6297]
    have e1 : k * (σ' * SiegelGeometryCoreHypotheses + σ' * o + 4) = k * (σ' * SiegelGeometryCoreHypotheses) + k * (σ' * o) + 4 * k := by ring
    have e2 : k * σ' * (2 * T + 5) = 2 * (k * σ' * T) + 5 * (k * σ') := by ring
    linarith
  have h_le_1065 : (NF + Y) * e₀ ≤ 11 * (k * σ' * o) * (2 * T + 5) := by
    have h1 : (NF + Y) * e₀ ≤ (k * σ' * (2 * T + 5)) * (11 * o) :=
      mul_le_mul h_le_7935 he₀ h_loc_21431 (by positivity)
    linarith
  have h_le_6222 : e₀ ^ 2 / 2 ≤ 61 * (k * σ' * o) := by
    have h1 : e₀ ^ 2 ≤ (11 * o) ^ 2 := pow_le_pow_left₀ h_loc_21431 he₀ 2
    have h2 : (11 * o) ^ 2 ≤ 121 * o := by nlinarith
    have h3 : o ≤ k * σ' * o := le_mul_of_one_le_left h_le_1001 h_loc_7430
    linarith
  have h_loc_18716 : 5 * (k * σ' * o) * rank_bound + o * (k * (σ' * (h_loc_21576 + o))) + r * Y + (NF + Y) * e₀ + e₀ ^ 2 / 2 ≤
      k * σ' * ε := by
    have h0 : 30 * T + 117 ≤ T ^ 10 := le_trans (by linarith) h_ne_zero_1243
    have h1 : k * σ' * o * (30 * T + 117) ≤ k * σ' * o * T ^ 10 := mul_le_mul_of_nonneg_left h0 h_loc_11628
    have h2 : k * σ' * o * T ^ 10 ≤ k * σ' * ε := by
      have : k * σ' * (o * T ^ 10) ≤ k * σ' * ε := mul_le_mul_of_nonneg_left h_le_1450 (by positivity)
      linarith [this]
    have h_le_8643 : 0 ≤ k * σ' * o * T := by positivity
    linarith
  have h_loc_6230 : k * (3 * (σ' * o) + 10) * Y ≤ 3 * (k * σ' * o) * rank_bound + 10 * (k * rank_bound) := by
    have : k * (3 * (σ' * o) + 10) * Y ≤ k * (3 * (σ' * o) + 10) * rank_bound :=
      mul_le_mul_of_nonneg_left h_le_7682 (by positivity)
    have e : k * (3 * (σ' * o) + 10) * rank_bound = 3 * (k * σ' * o) * rank_bound + 10 * (k * rank_bound) := by ring
    linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : k * ((σ' * o + 4) + σ' * o) * rank_bound = 2 * (k * σ' * o) * rank_bound + 4 * (k * rank_bound) := by ring
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.WeierstrassValuationBounds
