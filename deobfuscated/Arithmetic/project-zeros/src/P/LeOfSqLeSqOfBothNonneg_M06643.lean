module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.RealInequalities

theorem le_of_sq_le_sq_of_both_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem scale_error_absorption_2 {k σ' Y rank_bound SiegelGeometryCoreHypotheses h_loc_21576 first_variable_not_mem_ideal NF o ε T M Θ c Pl lo hi ϖ q g IteratedIdealBounds Dg I I' r e₀ : ℝ}
    (hk : 3 ≤ k) (h_mem_1543 : k ≤ T) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (h_le_1001 : 0 ≤ o) (h_le_1058 : o ≤ 1) (h_le_1450 : o * T ^ 10 ≤ ε)
    (h_mem_1528 : 0 ≤ Y) (h_le_7682 : Y ≤ rank_bound) (h_le_6297 : rank_bound ≤ T) (h_loc_24386 : 0 ≤ SiegelGeometryCoreHypotheses) (h_loc_732 : SiegelGeometryCoreHypotheses ≤ T) (h_arg_2407 : 0 ≤ h_loc_21576) (h_loc_13758 : h_loc_21576 ≤ SiegelGeometryCoreHypotheses)
    (h_arg_7376 : 0 ≤ first_variable_not_mem_ideal) (h_le_3997 : first_variable_not_mem_ideal ≤ T)
    (h_mem_2233 : M = 0 ∨ (1 ≤ M ∧ 1 ≤ Θ)) (h_le_6204 : rank_bound ^ 2 ≤ 2 * M * Θ) (h_loc_24984 : 0 ≤ Pl) (hPl : Pl ≤ M)
    (hc : 200 ≤ c) (h_ne_zero_1094 : 0 ≤ ϖ) (h_le_1780 : 1 ≤ lo) (h_loc_12016 : lo ≤ hi) (h_le_7979 : 4 * lo ≤ k * σ')
    (hq : q = √M * Θ * ϖ) (hg0 : 0 ≤ g) (h_loc_20591 : g ≤ o)
    (h_arg_11209 : 0 ≤ NF) (hNF : NF ≤ k * (σ' * SiegelGeometryCoreHypotheses + σ' * o + 4) + (lo * first_variable_not_mem_ideal + lo * g + 4)) (hr0 : 0 ≤ r) (hr : r ≤ o)
    (h_loc_21431 : 0 ≤ e₀) (he₀ : e₀ ≤ 11 * o)
    (hI' : k * σ' * IteratedIdealBounds - Dg - 2 * Pl -
        ((((k + 1) * (σ' * o + 4 + lo * g) + k * σ' * o + lo * (q + o)) * rank_bound) +
          o * (k * (σ' * (h_loc_21576 + o)) + lo * (first_variable_not_mem_ideal + q + o))) -
        r * Y - ((NF + Y) * e₀ + e₀ ^ 2 / 2) ≤ I')
    (hI : I' - (k * (3 * (σ' * o) + 10) + (3 * (lo * g) + 10)) * Y ≤ I) :
    k * σ' * IteratedIdealBounds - Dg - (c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 + k * σ' * ε) ≤ I := by
  have matrix_comparison_of_local_data : 0 ≤ k := by linarith
  have h_le_6533 : 0 ≤ σ' := by linarith
  have h_le_8159 : 0 ≤ rank_bound := h_mem_1528.trans h_le_7682
  have h_loc_7430 : 1 ≤ k * σ' := one_le_mul_of_one_le_of_one_le (by linarith) hσ
  have hle_130 : 0 ≤ lo := by linarith
  have hK0 : 0 ≤ k * σ' := by linarith
  have hU : 0 ≤ k * σ' * o := mul_nonneg hK0 h_le_1001
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_loc_12477 : Y ≤ T := h_le_7682.trans h_le_6297
  have h_loc_15676 : 2 * Pl + 14 * (k + 1) * rank_bound + lo * q * rank_bound + o * (lo * q) ≤
      c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 := by
    rcases h_mem_2233 with hM | ⟨hM, hΘ⟩
    · subst hM
      have hP : Pl = 0 := le_antisymm hPl h_loc_24984
      have hY : rank_bound = 0 :=
        le_antisymm (le_of_sq_le_sq_of_both_nonneg h_le_8159 le_rfl (by linarith [h_le_6204])) h_le_8159
      have hq' : q = 0 := by simp [hq]
      rw [hP, hY, hq']
      simp
    · have first_period_eq : 0 ≤ M := by linarith
      have h_le_3767 : 0 ≤ Θ := by linarith
      have hs0 : 0 ≤ √M := Real.sqrt_nonneg _
      have hss : √M ^ 2 = M :=    Real.sq_sqrt first_period_eq
      have h_ne_zero_630 : 1 ≤ √M := Real.one_le_sqrt.mpr hM
      have hs1 : √M ≤ M := by
        calc √M ≤ √M * √M := le_mul_of_one_le_right hs0 h_ne_zero_630
          _ = M := Real.mul_self_sqrt first_period_eq
      have h_le_1350 : Θ ≤ Θ ^ 2 := le_self_pow₀ hΘ (by norm_num)
      have tan_101 : 0 ≤ q := by rw [hq]; exact mul_nonneg (mul_nonneg hs0 h_le_3767) h_ne_zero_1094
      have h_le_8169 : 1 ≤ M * Θ := one_le_mul_of_one_le_of_one_le hM hΘ
      have h_le_2374 : rank_bound ≤ 2 * M * Θ := by
        rcases le_total rank_bound 1 with h | h
        · linarith
        · have : rank_bound ≤ rank_bound ^ 2 := le_self_pow₀ h (by norm_num)
          linarith
      have h_le_7927 : q ≤ M * Θ ^  2 * ϖ := by
        have h1 : √M * Θ ≤ M *    Θ ^ 2 := mul_le_mul hs1 h_le_1350 h_le_3767 first_period_eq
        rw [hq]
        exact mul_le_mul_of_nonneg_right h1 h_ne_zero_1094
      have hV0 : 0 ≤ M * Θ ^ 2    * ϖ := by positivity
      have h_le_93 : q * rank_bound ≤ 2 * (M * Θ ^ 2 * ϖ) := by
        have hsq : (q * rank_bound) ^ 2 ≤ (2 * (M * Θ ^ 2 * ϖ)) ^ 2 := by
          have e : (q * rank_bound) ^ 2 = M * Θ ^ 2 * ϖ ^ 2 * rank_bound ^ 2 := by
            calc (q * rank_bound) ^ 2 = √M ^ 2 * Θ ^ 2 * ϖ ^ 2 * rank_bound ^ 2 := by rw [hq]; ring
              _ = M * Θ ^ 2 *     ϖ ^ 2 * rank_bound ^ 2 := by rw [hss]
          rw [e]
          have h1 : M * Θ ^ 2     * ϖ ^ 2 * rank_bound ^ 2 ≤ M * Θ ^ 2 * ϖ ^ 2 * (2 * M * Θ) :=
            mul_le_mul_of_nonneg_left h_le_6204 (by positivity)
          have h_ne_zero_973 : Θ ≤ 2 * Θ ^ 2 := by linarith
          have h2 := mul_le_mul_of_nonneg_left h_ne_zero_973 (by positivity : 0 ≤ 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2))
          have e2 : M * Θ ^ 2     * ϖ ^ 2 * (2 * M * Θ) = 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2) * Θ := by ring
          have spe_100 : (2 * (M * Θ ^ 2 * ϖ)) ^ 2 = 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2) * (2 * Θ ^ 2) := by ring
          rw [spe_100]
          linarith
        exact le_of_sq_le_sq_of_both_nonneg             (mul_nonneg tan_101 h_le_8159) (by linarith) hsq
      have h_le_7207 : lo * q ≤ hi  * (M * Θ ^ 2 * ϖ) := mul_le_mul h_loc_12016 h_le_7927 tan_101 (by linarith)
      have h_le_2728 : lo * (q *    rank_bound) ≤ hi * (2 * (M * Θ ^ 2 * ϖ)) :=
        mul_le_mul h_loc_12016 h_le_93 (mul_nonneg tan_101 h_le_8159) (by linarith)
      have h_le_234 : o * (lo * q) ≤ lo * q := mul_le_of_le_one_left (mul_nonneg hle_130 tan_101) h_le_1058
      have h_le_5542 : (k + 1) * rank_bound ≤ (2 * k) * (2 * M * Θ) := mul_le_mul (by linarith) h_le_2374 h_le_8159 (by linarith)
      have h_le_7628 : M * Θ ≤ M *  Θ ^ 2 := mul_le_mul_of_nonneg_left h_le_1350 first_period_eq
      have h_le_5072 : k * (M * Θ)  ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left h_le_7628 matrix_comparison_of_local_data
      have h_ne_zero_699 : 0 ≤ k * (M * Θ ^ 2) := by positivity
      have h_loc_5772 : M ≤ k * (M * Θ ^ 2) := by
        have h1 : M ≤ M * Θ ^     2 := le_mul_of_one_le_right first_period_eq (by linarith)
        have h2 : M * Θ ^ 2 ≤     k * (M * Θ ^ 2) := le_mul_of_one_le_left (by positivity) (by linarith)
        linarith
      have h_loc_17032 := mul_le_mul_of_nonneg_right hc h_ne_zero_699
      have h_le_3818 : 0 ≤ hi * (M  * Θ ^ 2 * ϖ) := mul_nonneg (by linarith) hV0
      have h_mem_256 := mul_le_mul_of_nonneg_right hc h_le_3818
      have abv_100 : c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 =
          c * (k * (M * Θ ^ 2))   / 2 + c * (hi * (M * Θ ^ 2 * ϖ)) / 2 := by ring
      have h_loc_14860 : lo * q * rank_bound = lo * (q * rank_bound) := by ring
      rw [abv_100, h_loc_14860]
      linarith
  have h_le_4645 : lo ≤ k * σ' / 4 := by linarith
  have h_le_3425 : lo * o ≤ k * σ' * o / 4 := by
    have := mul_le_mul_of_nonneg_right h_le_4645 h_le_1001
    linarith
  have hlg : lo * g ≤ k * σ' * o / 4 := le_trans (mul_le_mul_of_nonneg_left h_loc_20591 hle_130) h_le_3425
  have h_loc_8549 : 0 ≤ lo * g := mul_nonneg hle_130 hg0
  have val_151 : k + 1 ≤ 2 * k := by linarith
  have h_le_3555 : k + 1 ≤ 2 * T := by linarith
  have hA1 : (k + 1) * (σ' * o) ≤ 2 * (k * σ' * o) := by
    have := mul_le_mul_of_nonneg_right val_151 (mul_nonneg h_le_6533 h_le_1001)
    linarith
  have hA2 : (k + 1) * (lo * g) ≤ (2 * T) * (k * σ' * o / 4) := mul_le_mul h_le_3555 hlg h_loc_8549 (by linarith)
  have hS1 : (k + 1) * (σ' * o + lo * g) * rank_bound ≤ (2 * (k * σ' * o) + (2 * T) * (k * σ' * o / 4)) * T := by
    have h : (k + 1) * (σ' * o + lo * g) ≤ 2 * (k * σ' * o) + (2 * T) * (k * σ' * o / 4) := by
      have e : (k + 1) * (σ' * o + lo * g) = (k + 1) * (σ' * o) + (k + 1) * (lo * g) := by ring
      linarith
    exact mul_le_mul h h_le_6297 h_le_8159 (by positivity)
  have hS2 : k * σ' * o * rank_bound ≤ k * σ' * o * T := mul_le_mul_of_nonneg_left h_le_6297 hU
  have root_relations : lo * o * rank_bound ≤ k * σ' * o / 4 * T := mul_le_mul h_le_3425 h_le_6297 h_le_8159 (by positivity)
  have h_le_7536 : k * σ' * o * (h_loc_21576 + o) ≤ k * σ' * o * (T + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hU
  have h_le_7916 : lo * o * (first_variable_not_mem_ideal + o) ≤ k * σ' * o / 4 * (T + 1) :=
    mul_le_mul h_le_3425 (by linarith) (by linarith) (by positivity)
  have h_loc_24371 : o ≤ k * σ' * o := le_mul_of_one_le_left h_le_1001 h_loc_7430
  have polynomial_field_data : r * Y ≤ k * σ' * o * T := by
    have h1 : r * Y ≤ o * T := mul_le_mul hr h_loc_12477 h_mem_1528 h_le_1001
    have h2 : o * T ≤ k * σ' * o * T := mul_le_mul_of_nonneg_right h_loc_24371 (by linarith)
    linarith
  have h_le_5237 : NF + Y ≤ k * σ' * (3 * T + 10) := by
    have h1 : k * σ' * SiegelGeometryCoreHypotheses ≤ k * σ' * T := mul_le_mul_of_nonneg_left h_loc_732 hK0
    have h2 : k * σ' * o ≤ k * σ' := mul_le_of_le_one_right hK0 h_le_1058
    have h3 : k ≤ k * σ' := le_mul_of_one_le_right matrix_comparison_of_local_data hσ
    have h4 : lo * first_variable_not_mem_ideal ≤ k * σ' / 4 * T := mul_le_mul h_le_4645 h_le_3997 h_arg_7376 (by positivity)
    have h5 : T ≤ k * σ' * T := le_mul_of_one_le_left (by linarith) h_loc_7430
    have e1 : k * (σ' * SiegelGeometryCoreHypotheses + σ' * o + 4) = k * σ' * SiegelGeometryCoreHypotheses + k * σ' * o + 4 * k := by ring
    linarith
  have h_le_1860 : (NF + Y) * e₀ ≤ k * σ' * (3 * T + 10) * (11 * o) :=
    mul_le_mul h_le_5237 he₀ h_loc_21431 (by positivity)
  have h_loc_2888 : e₀ ^ 2 / 2 ≤ 61 * (k * σ' * o) := by
    have h1 : e₀ ^ 2 ≤ (11 * o) ^ 2 := pow_le_pow_left₀ h_loc_21431 he₀ 2
    have h2 : (11 * o) ^ 2 ≤ 121 * o := by
      have h3 : o * o ≤ o := mul_le_of_le_one_left h_le_1001 h_le_1058
      have e : (11 * o) ^ 2 = 121 * (o * o) := by ring
      linarith
    linarith
  have h_le_584 : k * σ' * o * Y ≤ k * σ' * o * T := mul_le_mul_of_nonneg_left h_loc_12477 hU
  have h_le_4517 : lo * g * Y ≤ k * σ' * o / 4 * T := mul_le_mul hlg h_loc_12477 h_mem_1528 (by positivity)
  have h_le_6497 : (k + 1) * Y ≤ (k + 1) * rank_bound := mul_le_mul_of_nonneg_left h_le_7682 (by linarith)
  have h_le_5502 : 43 * T + 173 ≤ T ^ 2 := by
    have h1 : 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT (by linarith)
    have e : T ^ 2 = T * T := by ring
    linarith
  have h_loc_20097 : (2 : ℝ) ≤ T ^ 8 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ pol_110 (by norm_num)))
  have h_ne_zero_1243 : 2 * T ^ 2 ≤ T ^ 10 := by
    calc 2 * T ^ 2 ≤ T ^ 8 * T ^ 2 := mul_le_mul_of_nonneg_right h_loc_20097 (sq_nonneg T)
      _ = T ^ 10 := by ring
  have dedekind_valuation := mul_le_mul_of_nonneg_left h_le_5502 hU
  have double_le_scaled_pow := mul_le_mul_of_nonneg_left h_ne_zero_1243 hU
  have h_loc_369 : k * σ' * (o * T ^ 10) ≤ k * σ' * ε := mul_le_mul_of_nonneg_left h_le_1450 hK0
  have hUT : 0 ≤ k * σ' * o * T := by positivity
  linarith [hI', hI, h_loc_15676, hS1, hS2, root_relations, h_le_7536, h_le_7916, polynomial_field_data, h_le_1860, h_loc_2888, h_le_584, h_le_4517, h_le_6497, dedekind_valuation, double_le_scaled_pow, h_loc_369]

end ExtendedRiemannHypothesis_1.BlockNormalForm.RealInequalities
