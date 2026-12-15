import P.AnalyticCoordinateData_M41451
import P.PadicComplexValuation_M66645

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology Set

theorem polynomial_control_of_analytic_continuation (h4 : upper_half_plane_action_laws) (h_loc_9582 : analytic_continuation_condition_40) : tangent_condition_of_vanishing_derivatives := by
  intro g r 𝔩 T₀ hN
  obtain ⟨D', Φ, Ξ, hC⟩ := h_loc_9582 g r 𝔩 T₀ hN
  have dif_105 : (exists_homogeneous_of_bounded_polynomial T₀).det ≠ 0 := (h4 g r T₀ hN.1).1
  have hcol : ∀ a j, exists_homogeneous_of_bounded_polynomial T₀ a (Sum.inl j) = Matrix.fromRows T₀ 1 a j := fun a j => by
    simp [exists_homogeneous_of_bounded_polynomial, stacked_period_matrix]
  obtain ⟨𝒬, h1, h2⟩ := AnalyticDifferentials_2.block_matrix_open_domain (exists_homogeneous_of_bounded_polynomial T₀) dif_105 T₀ hcol hC.op.1 hC.op.2.2.1 Φ Ξ hC.ind hC.ana_103 hC.op.2.2.2.1
    (fun c hc => by
      obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := hC.rat c hc
      exact ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩)
    (eval_eq_sum_of_degree_cover 𝔩 T₀ : Set (WittCoordinateLift (g + r))) (fun Δ => by
      have k := (hC.tan 0 hC.op.2.2.1).2 Δ
      rw [hC.op.2.2.2.1] at k
      exact k)
  refine ⟨𝒬, fun P hP T hT => h1 P hP T (by rw [hC.op.2.2.2.2]; exact hT), fun Δ hΔ => h2 Δ hΔ⟩

end is_admissible_matrix
