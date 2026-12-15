import P.MRingComplexityFiltration_M47911

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.N.ContinuousMatrixMaps
open Matrix Complex Filter Topology finite_scale_index.IsHypersurfacePresentation Metric

theorem norm_sq_mul_pow_le_sum_of_squares : compact_domain_coordinate_bound := fun _ a => a.norm_sq_mul_pow_le_sum_of_squares.imp fun _ h _ ⟨t, ht, x, hx, e⟩ => ⟨t, ht, x, hx, e, h t ht x hx _ e⟩

theorem analytic_exp_bound : polynomial_method_hypothesis_1 := fun D M κ _ θ 𝒯 _ _ B a x₀ h => by
  obtain ⟨Θ, ana_103, -, h_loc_230, h0, e⟩ := B.ext a
  obtain ⟨u, v, hu, wed_100, exists_injective_matrix_extension, sum_mul_map_sub_sum, s⟩ := generalized_tube_lemma (isCompact_closedBall (0 : Fin a.m → ℂ) 1)
    (isCompact_singleton (x := D.co D.y₀ x₀)) (isOpen_analyticAt ℂ Θ) fun p m => ana_103 p ⟨m.1, x₀, h, m.2.symm⟩
  obtain ⟨δ, d0, d⟩ := (isCompact_closedBall (0 : Fin a.m → ℂ) 1).exists_thickening_subset_open hu exists_injective_matrix_extension
  rw [thickening_closedBall d0 zero_le_one] at d
  obtain ⟨δ', h_loc_19278, d'⟩ := Metric.isOpen_iff.1 wed_100 _ (sum_mul_map_sub_sum rfl)
  have c : ∀ᶠ η : ℝ in 𝓝 0, Real.exp (Real.pi * η / M) < δ + 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using d0)
  obtain ⟨η, ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩, eta_pos⟩ := (((c.and ((gt_mem_nhds h_loc_19278).and (gt_mem_nhds h0))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨η, eta_pos, Θ, fun p m => s ⟨d (ball_subset_ball c1.le m.1), d' (ball_subset_ball c2.le m.2)⟩,
    (e x₀ h).mono fun x k z y hz => k z y fun j => (neg_lt_neg curve_point_vanishing_of_fiber_hypotheses).trans (hz j)⟩

end finite_scale_index.N.ContinuousMatrixMaps
