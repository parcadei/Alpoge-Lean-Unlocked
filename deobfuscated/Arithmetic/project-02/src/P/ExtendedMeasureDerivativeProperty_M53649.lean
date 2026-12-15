import P.MeromorphicFactorEvalNormLe_M24921
import P.ExistsIntegerGrowthOrder_M95601

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

open MeromorphicDifferentials in
theorem extended_measure_derivative_property : analytic_regular_condition_3 := by
  intro sh map_tensor_action_1 de X _ C k β e σ r hC h
  exact ⟨fun f i hf => differentiable_on_meromorphic_domain sh hC h hf i,
    fun f hf => ⟨meromorphic_at_chart_origin sh hC h, meromorphic_of_differentiable_germ sh hC h hf⟩,
    fun φ i hφ => exists_cusp_growth_of_regular sh hC h hφ i, fun φ i hφ => exists_cusp_growth_of_meromorphic_unit sh hC h hφ i,
    (de X C k β e σ r hC h).1, (de X C k β e σ r hC h).2, map_tensor_action_1 X C k β e σ r hC h⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
