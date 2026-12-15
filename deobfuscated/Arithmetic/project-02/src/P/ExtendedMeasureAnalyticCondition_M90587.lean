import P.DifferentiableFunctionInv_M56677
import P.ExistsTwoSidedLogBound_M31569

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

open PolynomialMeasures_1 in
theorem extended_measure_analytic_condition : analytic_inverse_condition_2 := by
  intro sh bifiltration_and_deriv_compatibility_of_over fl n X _ U hU
  obtain ⟨hQ, h_loc_16034, h_loc_24305, hchar⟩ := bifiltration_and_deriv_compatibility_of_over n X U hU
  exact ⟨hQ, h_loc_16034, h_loc_24305, hchar, fun f hf h => differentiable_function_inv fl hU hf h, separated_basis_zero, separated_basis_alpha,
    fun B B' => separated_basis_add, fun φ hφ => ⟨continuous_on_meromorphic_unit sh hU hφ, exists_natural_discriminant_growth_bound fl hU hφ⟩⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
