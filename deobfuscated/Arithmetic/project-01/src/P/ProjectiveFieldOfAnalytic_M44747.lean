import P.RadicalModuleHypotheses_M20782
import P.TendstoOfFlatValuationTransfer_M69144
set_option autoImplicit false

theorem ProjectiveVarieties_1.projective_field_of_analytic : ProjectiveVarieties_1.RadicalModuleHypotheses → ProjectiveVarieties_1.analytic_curve_with_prescribed_derivation → ProjectiveVarieties_1.evaluation_derivative_linear_combination → ProjectiveVarieties_1.bounded_degree_map_invariant_under_gl := by
  intro exists_map_of_projective_relations fl definable_of_prime_presentations s N n d a b p c θ k A _ _ _ _ _ δ F g m mu f f'
  funext φ
  refine congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M.det.re) (ProjectiveVarieties_1.lie_trace_nondegeneracy.cont_diff_and_polynomial_of_linear_generators fun v => ?_)
  obtain ⟨r, Φ, tendsto_inv_pow_at_top_zero, rfl, h⟩ := fl p k A δ φ v
  obtain ⟨u, w⟩ := definable_of_prime_presentations s N n d a b 1 k A F _ Φ f Metric.isOpen_ball fun x => (h x).1
  obtain ⟨u', w'⟩ := definable_of_prime_presentations s N n d a b 1 k A _ _ Φ f' Metric.isOpen_ball fun x => (h x).1
  have q := m.invariant 1 _ _ _ (fun y => g.val.map (Φ y : A →+* ℂ)) u u' (fun i j => (h (g.val i j)).1)
    (fun y _ => ⟨ProjectiveVarieties_1.lie_trace_nondegeneracy.det_eq_vandermonde_sum _ g, ProjectiveVarieties_1.lie_trace_nondegeneracy.common_zero_iff_of_span_eq (Φ y : A →+* ℂ) g (((exists_map_of_projective_relations.exists_ratio_generators s N d).2 A F mu).2.1 g)⟩) 0 (Metric.mem_ball_self tendsto_inv_pow_at_top_zero) fun _ => 1
  rw [ProjectiveVarieties_1.exists_rational_intertwiner_of_weight_vanishing, ProjectiveVarieties_1.exists_rational_intertwiner_of_weight_vanishing, w p δ v 0 _ fun x => (h x).2, w' p δ v 0 _ fun x => (h x).2, map_sum, map_sum] at q
  simp only [map_smul] at q
  exact q
