import P.WedgeDerivativePullbackSmul_M39739
set_option autoImplicit false

noncomputable section
open Filter Topology
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem analytic_diff_of_derivative_conditions : AnalyticContinuityHypotheses → local_section_representation_under_presentation → eventually_trace_mul_ne_zero → log_deriv_pullback_derivative_condition := by
  intro o tm nm σ J J' _ _ D hD p U G G' P hc s hs
  have pj : ∀ t ∈ U, HomogeneousMetricData σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht =>
    (hD (G' t) (o.spanning_family_vanishing_criterion _ _ _ _ 0 0 J' U G' hc.top t ht)).1
  obtain ⟨O, scheme_over_field, h_loc_24446, h_mem_485, Φ, cusp_norm_bounds, mv⟩ := o.DedekindArithmetic_10 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj s hs
  obtain ⟨μ', h1, h2, h3⟩ := o.matrix_filter_condition_1 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj s O Φ h_loc_24446 scheme_over_field h_mem_485 mv
  refine ⟨O, scheme_over_field, h_mem_485, Φ, μ', ⟨h_loc_24446, fun x t ht => ?_, h2, ?_⟩, h3,
    nm σ J J' D hD p U G G' P hc s O scheme_over_field Φ h_mem_485 cusp_norm_bounds fun x => mv x s scheme_over_field⟩
  · obtain ⟨A, c₀, c, φ, Q, m, x0, xA⟩ := mv x t ht
    obtain ⟨A', h_loc_16640, h_arg_7403, sub, hF⟩ := tm σ J J' D hD p U G G' P hc s O Φ A c₀ c φ Q h_mem_485 m _ xA
    have l := h1 A' c₀ c φ Q ⟨h_loc_16640, sub.trans m.sub, m.differential_at_center, m.integral_of_derivation_valuation_bounds, m.smooth.mono sub, fun q a => m.holo q (sub a),
      fun q a => m.det q (sub a), fun t y a => m.eq t y (sub a)⟩
    refine ⟨A', c₀, c, φ, ⟨l.isOpen, l.sub, l.differential_at_center, l.integral_of_derivation_valuation_bounds, l.smooth, l.holo, l.det, l.eq, l.metric, l.has_deriv_at_matrix_subst, ?_⟩, x0, h_arg_7403⟩
    rintro _ rfl
    exact hF
  · rintro _ rfl t ht
    exact ((hD (G' t) (o.spanning_family_vanishing_criterion _ _ _ _ 0 0 J' U G' hc.top t (h_mem_485 ht))).2.2 (G t) (P t) (hc.patch t (h_mem_485 ht))).1.1

end ProjectiveVarieties_1.centralizes_rational_vector
