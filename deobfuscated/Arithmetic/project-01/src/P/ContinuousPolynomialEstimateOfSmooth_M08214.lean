import P.SmallRangeSequence_M91970
import P.MulVolumeBallLeLintegralOfCircleAverag_M75128
set_option autoImplicit false

open Metric Filter Topology w_arith.Hyperbolic_1

namespace ProjectiveVarieties_1

theorem continuous_polynomial_estimate_of_smooth : SmoothHypersurfaceEstimates → operator_compatibility → local_growth_le_directional_bound → intermediate_valuation_condition_5 := fun z _ T p => by
  refine ⟨_, fun v w₀ r K B Δ tendsto_inv_pow_at_top_zero hK h_ne_zero_33 wed_100 => TorusMeasure.exists_quartic_duplication_matrix tendsto_inv_pow_at_top_zero hK h_ne_zero_33 wed_100 fun G period_function_space hG u hu => ?_⟩
  have c : ∀ y ∈ ball w₀ r, ContinuousAt (fun y => Real.log (G y)) y := fun y hy => (hG y hy).1.log (period_function_space y).ne'
  have wt : analytic_weight_condition_2 (ball w₀ r) fun y => Real.log (G y) :=
    ⟨ContinuousOn.upperSemicontinuousOn fun y hy => (c y hy).continuousWithinAt, fun y hy =>
      ⟨Real.log (G y) - 1, (c y hy).eventually (le_mem_nhds (sub_one_lt _))⟩⟩
  refine ((z.structural_condition_22 p _ _ isOpen_ball wt).1 fun y hy ψ hψ homogeneous_relation_matrix v => ?_).2 w₀ u
    fun ζ hζ => TorusMeasure.filtered_span_power_bound w₀ (mem_closedBall_zero_iff.1 hζ) hu
  refine T p _ ψ y v 0 (hψ.contDiffAt.of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))) homogeneous_relation_matrix ?_
  simp only [Real.exp_log (period_function_space _)]
  exact (hG y hy).2 v

end ProjectiveVarieties_1
