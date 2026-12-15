import P.ValuationReductionOfLocalConditions_M44265
import P.AevalPderivPolynomialAeval_M33254

set_option autoImplicit false
open Topology Filter
open scoped Matrix
open MvPolynomial Metric w_arith w_arith.V.SchemeSetting_1 w_arith.Hyperbolic_1

namespace ProjectiveVarieties_1

theorem analytic_condition_of_hyperbolic : matrix_analyticity_hypothesis → analytic_valuation_condition := by
  intro _ k A _ _ _ _ p δ W U Φ g V _ hW o analytic_at_of_det_ne_zero integral_projection_criterion h
  obtain ⟨bounded_projection_weight, hP⟩ := hW.2 U Φ V o analytic_at_of_det_ne_zero fun y m => ⟨(h y m).2.1, (h y m).2.2⟩
  have matrix_reduction_of_auxiliary_bounds : ∀ y ∈ U, ContinuousAt (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) y := fun y m =>
    ((bounded_projection_weight.continuousAt (o.mem_nhds m)).mul ((integral_projection_criterion y m).continuousAt.norm.pow 2)).log
      (mul_ne_zero (hW.1 _).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 (h y m).1)))
  refine ⟨⟨ContinuousOn.upperSemicontinuousOn fun y m => (matrix_reduction_of_auxiliary_bounds y m).continuousWithinAt,
    fun y m => ⟨_, (matrix_reduction_of_auxiliary_bounds y m).eventually (eventually_ge_nhds (sub_one_lt _))⟩⟩, fun y m => ?_⟩
  obtain ⟨c, c0, c2⟩ := hP y m
  obtain ⟨c', c1, curve_point_vanishing_of_fiber_hypotheses⟩ := SmoothHypersurfaces_1.AnalyticRegularity_1.eventually_det_norm_controls_sum (V := fun _ : Space_1 p => (1 : Matrix (Fin p) (Fin p) ℂ)) (y := y)
    continuousAt_const (by simp) c0
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := Metric.eventually_nhds_iff_ball.1 (c2.and (curve_point_vanishing_of_fiber_hypotheses.and (o.mem_nhds m)))
  refine ⟨r, tendsto_inv_pow_at_top_zero, c', c1, fun z hz ψ hψ homogeneous_relation_matrix M hM => ?_⟩
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := hr z hz
  refine (s2 M hM).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨f, C, a1, a2, a3⟩ := s1 (M j)
  have e : M j ᵥ* (1 : Matrix (Fin p) (Fin p) ℂ) = M j := Matrix.vecMul_one _
  beta_reduce
  rw [e]
  exact SmoothHypersurfaces_1.AnalyticRegularity_1.ana_100 (Ψ := fun y => W (Φ y)) hψ (M j) (fun _ => hW.1 _) (integral_projection_criterion z mul_vec_eq_zero_of_det_ne_zero) (h z mul_vec_eq_zero_of_det_ne_zero).1 a1 a2 a3 homogeneous_relation_matrix

end ProjectiveVarieties_1
