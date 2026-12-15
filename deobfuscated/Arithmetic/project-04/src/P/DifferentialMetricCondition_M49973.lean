module
public import P.AnalyticTruncationOrder_M64584

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily

theorem differential_metric_condition : lattice_function_condition := by
  intro f R B k hR hf hB
  have nonvanishing_on_closed_ball_of_frequently : DiffContOnCl ℂ f (Metric.ball 0 R) :=
    (hf.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR nonvanishing_on_closed_ball_of_frequently
    fun z hz => hB z (Metric.sphere_subset_closedBall hz)

end Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily
