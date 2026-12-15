import P.GlobalAbsoluteValueBoundHolds_M61172

namespace w_arith.IntermediateFieldIndependence_2.Height

theorem submodule_valuation_property_1 : valued_submodule_condition_8 := by
  intro lo up sh L Ω F _ _ _ _ _ _ t ht hg C
  have g2 : (2 : ℝ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
  have gp : (0 : ℝ) < 4 * prime_matrix_condition_of_siegel_geometry Ω F * (prime_matrix_condition_of_siegel_geometry Ω F - 1) := by nlinarith
  have com_109 : 0 ≤ C.mem_level_three_of_related := by
    by_contra! hk
    obtain ⟨η, hη⟩ : ∃ η, C.mem_level_three_of_related = 4 * prime_matrix_condition_of_siegel_geometry Ω F * (prime_matrix_condition_of_siegel_geometry Ω F - 1) * η := ⟨_, (mul_div_cancel₀ _ gp.ne').symm⟩
    have e0 : η < 0 := by
      by_contra! h
      nlinarith
    have hl : ∀ x h, place_weight_condition_1 C x h → η ≤ h := fun x h hx => by
      rcases le_total h 0 with h0 | h0
      · exact le_of_mul_le_mul_left (hη ▸ lo L Ω F t ht hg C x h hx h0) gp
      · linarith
    have : -η * (prime_matrix_condition_of_siegel_geometry Ω F - 1) ≤ 0 := by
      refine h_arg_1992.lead (n₀ := 2) (c := |C.la| + (prime_matrix_condition_of_siegel_geometry Ω F - 1)) fun c hc => ?_
      obtain ⟨s, hs, h0, h1⟩ := sh L Ω F t ht hg C c hc
      have h2 := up L Ω F t ht hg C η hl c hc s hs h0
      have c2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
      have h3 := neg_abs_le C.la
      have h4 := abs_nonneg C.la
      rw [hη] at h1 h2
      generalize bivariate_polynomial_size (C.ν c) s = v at *
      generalize (prime_matrix_condition_of_siegel_geometry Ω F : ℝ) = g at *
      have h5 : v ≤ c * η * (2 * g - 1) := by
        refine le_of_mul_le_mul_left ?_ (show 0 < 2 * g - 2 by linarith)
        linarith
      have abv_100 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add_left h5 1)
        (mul_nonneg (by linarith) (by linarith)))
      have h7 : 0 ≤ c * (-η * (g - 1)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      refine le_of_mul_le_mul_left ?_ (show 0 < 2 * (c : ℝ) - 1 by linarith)
      nlinarith [mul_nonneg h7 (mul_nonneg (show 0 ≤ (c : ℝ) by linarith) (show 0 ≤ g - 2 by linarith)),
        mul_nonneg h4 (show 0 ≤ (c : ℝ) - 1 by linarith)]
    nlinarith
  refine ⟨com_109, fun x h hx => ?_⟩
  by_contra! h0
  have := lo L Ω F t ht hg C x h hx h0.le
  nlinarith

end w_arith.IntermediateFieldIndependence_2.Height
