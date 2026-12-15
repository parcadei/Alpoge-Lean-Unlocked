import P.PolynomialParameterBoundOfPowLe_M82316
import P.PullbackPlaceIff_M33241

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem core_valuation_hypothesis : index_block_hypothesis := by
  intro hC hK h_le_3895 L Ω F _ _ _ _ _ _ b S V hb hV X B f hT π hπ β
  have ch := h_le_3895 L Ω F b S V hb hV f hT.full
  obtain ⟨p, hp, hA⟩ := hT.pole
  have hx : ∀ c, X.x - algebraMap Ω F c ≠ 0 := fun c h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  have hc : π.2 - π.1 ≠ 0 := sub_ne_zero.2 (Finset.mem_offDiag.1 hπ).2.2.symm
  have hbc : 0 < b (π.2 - π.1) := by simpa [pos_iff_ne_zero] using hc
  have hc' : algebraMap Ω F (π.2 - π.1) ≠ 0 := (_root_.map_ne_zero _).2 hc
  set c := π.2 - π.1 with h_arg_12545
  set h := pair_transform X.x p π with hh
  have weighted_polynomial_element_1 : h ∈ V.A Ω f := hA π hπ
  have log_height_linear_family : h ≠ 0 := div_ne_zero hc' (hx _)
  have hr : ∀ γ, V.EquivariantDomainMap f γ → V.v γ.1 h ≤ 1 ∧ V.EquivariantDomainMap h γ := fun γ hγ => ⟨weighted_polynomial_element_1.2 _, ch.reg h weighted_polynomial_element_1 γ hγ⟩
  have key : ∀ e, scaled_ball_mean_le_integral X.x e (e + π.2 - π.1) * h = 1 - algebraMap Ω F ((e - p π) / c) * h := fun e => by
    have : e + π.2 - π.1 - e = c := by rw [h_arg_12545]; ring
    simp only [scaled_ball_mean_le_integral, this, hh, pair_transform, ← h_arg_12545, map_div₀, map_sub (algebraMap Ω F) e]
    field_simp [hx (p π)]
    ring
  have hκ : ∀ e, b (e - π.1) ≤ b c → b ((e - p π) / c) ≤ 1 := fun e he => by
    rw [map_div₀, div_le_one₀ hbc]
    simpa using b.map_sub_le he (hp.valuation_eq_one_and_power_bound π hπ).le
  have split_frame_polynomial_bound : ∀ γ, V.EquivariantDomainMap f γ → ∀ e, b (e - π.1) ≤ b c → (V.padic_matrix_polynomial_condition γ (scaled_ball_mean_le_integral X.x e (e + π.2 - π.1)) ↔
      b (1 - (e - p π) / c * algebraMap L Ω (V.ev γ h)) < 1) := fun γ hγ e he => by
    have h1 := padic_condition_mul hC hV (evaluation_remainder_condition hC hb hV (hr γ hγ)) (integral_constant_compatibility hC hb hV (hκ e he)).1
      (integral_constant_compatibility hC hb hV (hκ e he)).2
    rw [← padic_condition_iff_valuation_lt_one (β := γ) hC hb hV]
    have e1 : algebraMap Ω F (1 - (e - p π) / c * algebraMap L Ω (V.ev γ h)) = scaled_ball_mean_le_integral X.x e (e + π.2 - π.1) * h +
        (h - algebraic_relation_of_cofinite_specializations Ω (V.ev γ h)) * algebraMap Ω F ((e - p π) / c) := by
      rw [key, map_sub, map_mul, map_one]; ring
    rw [e1]
    refine ⟨fun h2 => padic_polynomial_condition_add hC hV (padic_condition_mul hC hV h2 (hr γ hγ).1 (hr γ hγ).2) h1, fun h2 => ?_⟩
    have h3 : V.padic_matrix_polynomial_condition γ (scaled_ball_mean_le_integral X.x e (e + π.2 - π.1) * h) := by simpa using padic_polynomial_condition_sub hC hV h2 h1
    have h4 : ¬V.padic_matrix_polynomial_condition γ h := fun h4 => not_padic_condition_one (β := γ) hC hb hV (by
      have := padic_polynomial_condition_add hC hV h3 (padic_condition_mul hC hV h4 (integral_constant_compatibility hC hb hV (hκ e he)).1 (integral_constant_compatibility hC hb hV (hκ e he)).2)
      rw [key] at this
      simpa [mul_comm] using this)
    have h5 := equivariant_domain_inv hC hV (hr γ hγ) h4
    simpa [log_height_linear_family] using padic_condition_mul hC hV h3 h5.2.2.1 h5.2.2.2
  have out : ∀ γ, V.EquivariantDomainMap f γ → (V.padic_matrix_polynomial_condition γ (scaled_ball_mean_le_integral X.x π.1 π.2)⁻¹ ↔ V.ev γ h = 0) := fun γ hγ => by
    have com_109 := key π.1
    rw [add_sub_cancel_left] at com_109
    have hd : scaled_ball_mean_le_integral X.x π.1 π.2 ≠ 0 := div_ne_zero (hx _) hc'
    have hk := hκ π.1 (by simp)
    have r1 : V.v γ.1 (scaled_ball_mean_le_integral X.x π.1 π.2 * h) ≤ 1 ∧ V.EquivariantDomainMap (scaled_ball_mean_le_integral X.x π.1 π.2 * h) γ := by
      have := equivariant_domain_closed_under_addition hC hV (integral_constant_compatibility (β := γ) (c := 1) hC hb hV (by simp))
        (domain_mul hC hV (integral_constant_compatibility (c := -((π.1 - p π) / c)) hC hb hV (by rwa [Valuation.map_neg])) (hr γ hγ))
      rw [com_109]
      simpa only [map_one, map_neg, neg_mul, ← sub_eq_add_neg] using this
    refine ⟨fun h2 => ((pullback_place_iff hC).1 ?_).2.2, fun h2 => ?_⟩
    · simpa [hd] using padic_condition_mul hC hV h2 r1.1 r1.2
    · have h3 : V.padic_matrix_polynomial_condition γ h := (pullback_place_iff hC).2 ⟨(hr γ hγ).1, (hr γ hγ).2, h2⟩
      have h4 : ¬V.padic_matrix_polynomial_condition γ (scaled_ball_mean_le_integral X.x π.1 π.2 * h) := fun h4 => not_padic_condition_one (β := γ) hC hb hV (by
        have := padic_polynomial_condition_add hC hV h4 (padic_condition_mul hC hV h3 (integral_constant_compatibility hC hb hV hk).1 (integral_constant_compatibility hC hb hV hk).2)
        rw [com_109] at this
        simpa [mul_comm] using this)
      have h5 := equivariant_domain_inv hC hV r1 h4
      have := padic_condition_mul hC hV h3 h5.2.2.1 h5.2.2.2
      rwa [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ log_height_linear_family, mul_one] at this
  refine ⟨fun β' hg => ⟨?_, fun e he => ?_⟩, fun y e hy hyx h_loc_11337 heB he => ?_⟩
  · rw [out β hg.1, out β' hg.2.1, hg.2.2 h weighted_polynomial_element_1]; exact id
  · rw [split_frame_polynomial_bound β hg.1 e he, split_frame_polynomial_bound β' hg.2.1 e he, hg.2.2 h weighted_polynomial_element_1]; exact id
  · rw [split_frame_polynomial_bound β hy.1 e he]
    have hyh : y.finrank_le_sum_local_contributions 0 h := weighted_polynomial_element_1.1 y hy.2.1
    have e2 : h * (X.x - algebraMap Ω F (p π)) = algebraMap Ω F c := div_mul_cancel₀ _ (hx _)
    have spe_100 : y.val h * (e - p π) = c := by
      have := congrArg y.val e2
      rwa [y.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 hyh
        (y.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hyx (y.constant_regular_at_place hC.field_algebra_condition _)), y.val_sub_1 hC hyx (y.constant_regular_at_place hC.field_algebra_condition _),
        y.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31, y.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31,
        h_loc_11337] at this
    have finite_prime_condition_of_max_valuation_diff : 1 - (e - p π) / c * algebraMap L Ω (V.ev β h) =
        (y.val h - algebraMap L Ω (V.ev β h)) * ((e - p π) / c) := by
      rw [sub_mul, ← mul_div_assoc, spe_100, div_self hc, mul_comm]
    rw [finite_prime_condition_of_max_valuation_diff, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hy.2.2 h weighted_polynomial_element_1) (hκ e he)

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
