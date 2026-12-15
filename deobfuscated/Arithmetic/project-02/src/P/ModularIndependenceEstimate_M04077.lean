import P.AdmissibleSubobjectAction_M14858
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem modular_independence_estimate : linear_independence_mod_condition := by
  intro hA h_loc_20630 valuation_test_element h_loc_9630 hC hP hD L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs h_loc_15676 e he b
  obtain ⟨hu, ⟨w, hw, hwu⟩, -⟩ := (hA.mean L Ω t hb).eventually_norm_sub_fderiv_le_second_variable C.N b
  obtain ⟨q, c, hq⟩ := valuation_test_element L Ω F t hb hg C b (r + 1) (by have := hs.card; omega)
  obtain ⟨p0, hδ, ht, h_loc_9509⟩ := h_loc_20630 L Ω F t hb hg C h_loc_15676 b _ q c hq
  have hdr := h_loc_9630 L Ω F t hb hg C b _ q c hq
  have dif_105 := hD L Ω F t hb hg C r d₀ d a₀ a hs b q e c hq he
  obtain ⟨has_matrix_derivative_at_ratio, h_loc_24226, -⟩ := hC L Ω t hb C.N b d₀ hs.map_of_equiv_add_smul.1 hs.map_of_equiv_add_smul.2 w hw hwu
  have h_ne_zero_861 : 0 ≤ ∑ j, eta_100 (b.1 (c j)) := sum_nonneg fun j _ => (hq.size j).1
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x : Ω, x ≠ 0 → (b.1 x : ℝ) = Real.exp (-eta_100 (b.1 x)) := fun x hx => by
    rw [eta_100, neg_neg, Real.exp_log]
    exact_mod_cast pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [map_zero, ratio_multiplier_zero] at hwu
    exact hu.ne hwu
  have key : ∀ (x : Ω) (s : ℝ), x ≠ 0 → eta_100 (b.1 x) ≤ s → ∀ y (n : ℝ≥0), b.1 (x / d₀ w * y) ≤ n →
      (b.1 y : ℝ) ≤ Real.exp (iff_exists_bounded_block_data C.N b + s) * n := fun x s hx hxs y n h => by
    have e1 : y = d₀ w / x * (x / d₀ w * y) := by field_simp
    rw [e1, map_mul, NNReal.coe_mul]
    refine mul_le_mul ?_ (by exact_mod_cast h) (by positivity) (by positivity)
    rw [map_div₀, NNReal.coe_div, parabolic_lie_automorphism_exp_of_nilpotent_ad _ has_matrix_derivative_at_ratio, parabolic_lie_automorphism_exp_of_nilpotent_ad _ hx, ← Real.exp_sub, h_loc_24226]
    exact Real.exp_le_exp.2 (by linarith)
  by_cases hG : C.Num_100 b
  · rw [if_pos hG] at dif_105
    refine ⟨p0 _ (by linarith), by linarith, fun y hy => ?_⟩
    have := (hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu y hy).1
    rw [if_pos hG] at this
    rw [add_sub_assoc]
    exact key 1 _ one_ne_zero (by rw [map_one, multiplier_one]; linarith) _ _ this
  · rw [if_neg hG] at dif_105
    obtain ⟨p1, h2⟩ := h_loc_9509 hG
    refine ⟨p1 _ dif_105, by linarith, fun y hy => ?_⟩
    have := (hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu y hy).1
    rw [if_neg hG] at this
    rw [add_sub_assoc]
    exact key w _ hw0 (by linarith) _ _ this

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
