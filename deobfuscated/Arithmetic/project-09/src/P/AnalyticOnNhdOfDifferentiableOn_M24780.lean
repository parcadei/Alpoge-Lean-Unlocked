import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.TorusMapMemClosedBall_M68283
import P.TorusMapMemClosedBall_M33546
import P.NormSqMulVolumeLeLintegral_M02222
import P.TorusMapMemClosedBall_M16659

open MeasureTheory Metric Set Filter Topology

namespace w_arith.Hyperbolic_1

open DifferentialIntegration.analytic_map_measure_condition in
private theorem analytic_on_nhd_of_differentiable_on {n : ℕ} {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω)
    {f : Space_1 n → ℂ} (hf : DifferentiableOn ℂ f Ω) : AnalyticOnNhd ℂ f Ω := by
  intro y hy
  obtain ⟨R, hR, h_loc_6901⟩ := nhds_basis_closedBall.mem_iff.1 (h_mem_2487.mem_nhds hy)
  have hd := hf.mono h_loc_6901
  exact ContinuousUnitPaths.cauchy_torus_integral_formula hR hd.continuousOn
    (fun z hz => TorusContinuity.cauchy_formula_on_ball hR hd hz) y (mem_ball_self hR)

open DifferentialIntegration.analytic_map_measure_condition in
theorem analytic_measure_bound_1 : analytic_map_measure_condition := by
  intro n Ω h_mem_2487
  refine ⟨fun h hh => ⟨analytic_on_nhd_of_differentiable_on h_mem_2487 hh, fun y s hs hsub =>
    ClosedBallEstimates.norm_sq_mul_volume_le_lintegral hs (hh.mono hsub)⟩,
    fun h hb => exists_subseq_tendsto_differentiable_germ.exists_convergent_subsequence_of_local_bounds h_mem_2487 h hb⟩

end w_arith.Hyperbolic_1
