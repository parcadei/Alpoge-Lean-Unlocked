import P.WittPolynomialRepresentative_M36841

namespace w_arith.IntermediateFieldIndependence_2.Height

open uniform_ideal_estimate
open scoped Classical NNReal

theorem submodule_norm_comparison : valued_submodule_bound := by
  intro cl scaled_det_eq_of_mem_span definable_of_prime_presentations co _ us L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB x
  obtain ⟨y, hy, frame_residual, h_mem_2506⟩ := us L S hB (M.sp x)
  obtain ⟨s, hs, h1, rfl⟩ := scaled_det_eq_of_mem_span.exists_theta_mem_mul_with_smul_identity L Ω F t ht hg X b S M hM hB 3 (by omega) y hy
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := IntermediateFieldIntegrality_2.gen cl definable_of_prime_presentations co ht hg hM x (by omega) hs h1
  obtain ⟨v1, -, def_101⟩ := (definable_of_prime_presentations L Ω F t ht hg X b S M hM).2.2.1 (M.sp x)
  obtain ⟨h2, h3⟩ := hM.value _ _ g1
  have tendsto_inv_pow_at_top_zero : M.cusp_norm_bounds X (-1) (M.gen X (M.sp x)) (M.sp x).1 ≠ 0 := (hM.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero v1.le).1 v1
  have s0 := ((scaled_det_eq_of_mem_span.skel L S).2.2.1 (M.sp x)).1
  have := SquareCornerBounds.eq_one_of_frame_mul_eq (h3 x (M.over_specialization x)) ((Place_1.value_ne_zero_iff_order_eq_zero _ cl
    (g2 ▸ mul_ne_zero frame_residual (zpow_ne_zero _ tendsto_inv_pow_at_top_zero)) h2).2 (by
      rw [Place_1.ord_div _ cl.intermediate_field_polynomial_condition_holds_6 tendsto_inv_pow_at_top_zero s0] at def_101
      rw [cl.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ frame_residual (pow_ne_zero _ s0), Place_1.valuation_exponent_pow _ cl.intermediate_field_polynomial_condition_holds_6 s0] at h_mem_2506
      rw [g2, cl.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ frame_residual (zpow_ne_zero _ tendsto_inv_pow_at_top_zero), Place_1.valuation_exponent_zpow_1 _ cl.intermediate_field_polynomial_condition_holds_6 tendsto_inv_pow_at_top_zero]
      push_cast at h_mem_2506
      omega))
  rw [(co Ω F X x _ (x.rec_101 cl.algebraic_extension_condition_3)).2.2.2.2.2.2.1 _ (g1.1 x (M.over_specialization x)),
    (lift_compatibility_of_intertwining 0 (by simpa using (mem_place_ring_iff cl).1 hs x)).2, map_mul, map_zpow₀, zpow_ofNat] at this
  exact ⟨s, hs, h1, this⟩

end w_arith.IntermediateFieldIndependence_2.Height
