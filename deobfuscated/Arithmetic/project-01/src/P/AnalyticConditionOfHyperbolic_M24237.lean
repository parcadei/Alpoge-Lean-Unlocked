import P.ExplicitBounds_M91209
import P.AevalPderivPolynomialAeval_M33254

set_option autoImplicit false
open Topology Filter
open scoped Matrix

namespace SmoothHypersurfaces_1

theorem analytic_condition_of_hyperbolic : w_arith.Hyperbolic_1.matrix_analyticity_hypothesis → analytic_valuation_condition := by
  intro _ k A _ _ _ _ p δ W U Φ g V _ hW o analytic_at_of_det_ne_zero integral_projection_criterion is_adic_complete_span_singleton h
  have H := fun y (m : y ∈ U) => hW.2 _ (𝓝 y) Φ (Φ y) fun a => (analytic_at_of_det_ne_zero a y m).continuousAt
  have matrix_reduction_of_auxiliary_bounds : ∀ y ∈ U, ContinuousAt (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) y := fun y m => by
    have c1 : ContinuousAt (fun y => W (Φ y)) y := (H y m).1
    have c2 := (c1.mul ((integral_projection_criterion y m).continuousAt.norm.pow 2)).log
      (mul_ne_zero (hW.1 _).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 (h y m).1)))
    exact c2
  refine ⟨⟨ContinuousOn.upperSemicontinuousOn fun y m => (matrix_reduction_of_auxiliary_bounds y m).continuousWithinAt,
    fun y m => ⟨_, (matrix_reduction_of_auxiliary_bounds y m).eventually (eventually_ge_nhds (sub_one_lt _))⟩⟩, fun y m => ?_⟩
  obtain ⟨-, c, c0, c2⟩ := H y m
  obtain ⟨c', c1, curve_point_vanishing_of_fiber_hypotheses⟩ := AnalyticRegularity_1.eventually_det_norm_controls_sum (is_adic_complete_span_singleton.continuousAt (o.mem_nhds m)) (h y m).2.1 c0
  have integer_ring_criterion_of_saturation : ∀ᶠ z in 𝓝 y, z ∈ U := o.mem_nhds m
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := Metric.eventually_nhds_iff_ball.1 (c2.and (curve_point_vanishing_of_fiber_hypotheses.and integer_ring_criterion_of_saturation))
  refine ⟨r, tendsto_inv_pow_at_top_zero, c', c1, fun z hz ψ hψ homogeneous_relation_matrix M hM => ?_⟩
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := hr z hz
  refine (s2 M hM).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨f, C, a1, a2, a3⟩ := s1 (fun s => Φ (z + s • M j)) (M j ᵥ* V z) (by simp) fun a =>
    AnalyticRegularity_1.aev_100 (f := fun y => Φ y a) (b := fun y i => Φ y (δ i a)) (analytic_at_of_det_ne_zero a z mul_vec_eq_zero_of_det_ne_zero) ((h z mul_vec_eq_zero_of_det_ne_zero).2.2 a) (M j)
  exact AnalyticRegularity_1.ana_100 (Ψ := fun y => W (Φ y)) hψ (M j) (fun _ => hW.1 _) (integral_projection_criterion z mul_vec_eq_zero_of_det_ne_zero) (h z mul_vec_eq_zero_of_det_ne_zero).1 a1 a2 a3 homogeneous_relation_matrix

end SmoothHypersurfaces_1
