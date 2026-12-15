import P.IntegralFrameRootEstimate_M20195
import P.EventuallyScaledRatioUpperBound_M94732
import P.ExistsPoleLowerBound_M18772
import P.IntegralRelationAtRoot_M79001

open Set Filter Bornology

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
open ArithmeticProducts

theorem analytic_filter_condition : differentiable_germ_condition_1 := by
  intro _ e h_loc_16134 hgr A γ k φ f a D ω hA hk hφ hf hn hr
  obtain ⟨b, hb⟩ := (e.finite_coordinate_condition_8 A γ k φ f hA hk hφ hf).1
  have exi_115 := eventually_fiber_card e.finite_coordinate_condition_8 hA hk hφ hf
  obtain ⟨hd, hd'⟩ := h_loc_16134 A γ k φ f ω hA hk hφ hf
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl := hr.integral_frame_root_estimate hk hφ
    simp [lattice_weight_sum, filtered_piece_le_homogeneous_image]
  obtain ⟨n, ho⟩ : ∃ n : ℕ, a.1.order = -n := ⟨(-a.1.order).toNat, by have := hA.1 a a.2; omega⟩
  obtain ⟨c, hc, R, hR⟩ := hgr A γ k n φ a hA hk hφ ha ho
  have h_loc_15676 : ∀ᶠ T : ℂ in cobounded ℂ, R < ‖T‖ := tendsto_norm_cobounded_atTop.eventually_gt_atTop R
  refine ⟨fun h => ⟨(hr.map_quadratic_form hk hφ ha ho).2 (lt_of_not_ge fun hle => h.ne ?_),
    hd' a D hr (exists_product_eq_denominator_mul hb hk exi_115 hr.1 h)⟩, fun h => eventually_fiber_decay hb
      (finite_fiber_trace_identity hb hk exi_115 hn hr.1 fun y => ((hd h.2).2 a D y hr).imp fun _ hQ => hQ.2) ?_⟩
  · obtain ⟨c', hc', hl⟩ := eventually_scaled_ratio_lower_bound hc hr.1 hk hle
    refine weight_sum_top_of_slow_decay hc' ?_
    filter_upwards [hl, h_loc_15676, exi_115.filter_mono (le_cofinite ℂ)] with T hl hT hcard
    obtain ⟨x, rfl⟩ := nonempty_of_ncard_ne_zero (hcard.trans_ne hk.ne')
    exact ⟨x, rfl, hl _ (hR x hT).1⟩
  · obtain ⟨C, hu⟩ := eventually_scaled_ratio_upper_bound hc ((hr.map_quadratic_form hk hφ ha ho).1 h.1)
    refine ⟨k, C, hk, ?_⟩
    filter_upwards [hu, h_loc_15676] with T hu hT
    rintro x rfl
    exact hu _ (hR x hT).2

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
