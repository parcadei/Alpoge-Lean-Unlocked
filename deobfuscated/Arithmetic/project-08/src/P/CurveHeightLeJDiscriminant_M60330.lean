module

public import P.WeierstrassBoundConstant_M45620

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open WeierstrassCurve

private theorem complex_curve_height_pos_of_discr_ne_zero_1 {W : WeierstrassCurve ℂ} (hΔ : W.Δ ≠ 0) : 0 < complex_curve_height W := by
  rcases eq_or_ne W.c₄ 0 with h₄ | h₄
  · have h₆ : W.c₆ ≠ 0 := by
      rintro h₆
      apply hΔ
      have h := W.c_relation
      rw [h₄, h₆] at h
      simpa using h
    exact lt_max_of_lt_right (pow_pos (norm_pos_iff.2 h₆) 2)
  · exact lt_max_of_lt_left (pow_pos (norm_pos_iff.2 h₄) 3)

private theorem curve_height_le_j_discriminant {W : WeierstrassCurve ℂ} (hΔ : W.Δ ≠ 0) :
    complex_curve_height W ≤ 1729 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := by
  have hM : 1 ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ := le_max_left _ _
  have hD : 0 ≤ ‖W.Δ‖ := norm_nonneg _
  have h₄ : ‖W.c₄‖ ^ 3 ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := by
    have h : ‖W.c₄‖ ^ 3 = ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := by
      rw [← norm_pow, ← norm_mul, div_mul_cancel₀ _ hΔ]
    rw [h]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hD
  have h₆ : ‖W.c₆‖ ^ 2 ≤ ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by
    have h : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    calc ‖W.c₆‖ ^ 2 = ‖W.c₄ ^ 3 - 1728 * W.Δ‖ := by rw [← norm_pow, h]
      _ ≤ ‖W.c₄ ^ 3‖ + ‖1728 * W.Δ‖ := norm_sub_le _ _
      _ = ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by rw [norm_pow, norm_mul]; norm_num
  have h_loc_17268 : ‖W.Δ‖ ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := le_mul_of_one_le_left hD hM
  exact max_le (by nlinarith) (by nlinarith)

theorem dedekind_curve_reduction_criterion : dedekind_curve_prime_hypothesis := by
  intro hU hR hC₀ h_loc_18763 W p T hΔ hp hp3 hT
  obtain ⟨L, hL⟩ := hU W hΔ
  obtain ⟨L', h_loc_23360, hL'⟩ := hR W L p T hΔ hL hp hp3 hT
  have hS := complex_curve_height_pos_of_discr_ne_zero_1 hΔ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ha : 0 < complex_curve_height W ^ (-(1 / 12 : ℝ)) := Real.rpow_pos_of_pos hS _
  have h_loc_24409 : (complex_curve_height W ^ (-(1 / 12 : ℝ))) ^ 12 = (complex_curve_height W)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS.le]
    norm_num [Real.rpow_neg_one]
  have h_loc_24452 : ∀ ω ∈ L'.lattice, ω ≠ 0 → complex_curve_height W ^ (-(1 / 12 : ℝ)) / p ≤ ‖ω‖ := by
    intro ω hω h_loc_968
    have h := h_loc_18763 W L hL _ (h_loc_23360 ω hω) (mul_ne_zero (by exact_mod_cast hp.ne_zero) h_loc_968)
    rw [norm_mul, Complex.norm_natCast] at h
    rw [div_le_iff₀ hp0]
    linarith
  have hdisc : ‖period_invariant L'‖ ≤ (weierstrass_bound_constant : ℝ) * (p : ℝ) ^ 12 * complex_curve_height W :=
    calc ‖period_invariant L'‖
        ≤ (weierstrass_bound_constant : ℝ) / (complex_curve_height W ^ (-(1 / 12 : ℝ)) / p) ^ 12 :=
          hC₀ L' _ (div_pos ha hp0) h_loc_24452
      _ = (weierstrass_bound_constant : ℝ) * (p : ℝ) ^ 12 * complex_curve_height W := by
          rw [div_pow, h_loc_24409, div_div_eq_mul_div, div_inv_eq_mul]
  have hconst : 1729 * (weierstrass_bound_constant : ℝ) ≤ weierstrass_power_of_two_bound := by
    norm_num [weierstrass_bound_constant, weierstrass_power_of_two_bound]
  have h_lt_1169 : 0 < ‖W.Δ‖ := norm_pos_iff.2 hΔ
  have h : 1 * ‖W.Δ‖ ≤ (weierstrass_power_of_two_bound : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ *
      ‖torsion_point_invariant W p T‖ * ‖W.Δ‖ :=
    calc 1 * ‖W.Δ‖ = ‖period_invariant L'‖ * ‖torsion_point_invariant W p T‖ := by
          rw [one_mul, ← norm_mul, hL']
      _ ≤ (weierstrass_bound_constant : ℝ) * (p : ℝ) ^ 12 * complex_curve_height W * ‖torsion_point_invariant W p T‖ := by gcongr
      _ ≤ (weierstrass_bound_constant : ℝ) * (p : ℝ) ^ 12 * (1729 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖) *
          ‖torsion_point_invariant W p T‖ := by gcongr; exact curve_height_le_j_discriminant hΔ
      _ = 1729 * (weierstrass_bound_constant : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ *
          ‖torsion_point_invariant W p T‖ * ‖W.Δ‖ := by ring
      _ ≤ _ := by gcongr
  exact le_of_mul_le_mul_right h h_lt_1169

end Corollaries_1.WeierstrassArithmetic_3
