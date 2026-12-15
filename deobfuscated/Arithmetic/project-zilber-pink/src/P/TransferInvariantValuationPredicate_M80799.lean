module

public import P.ChartMeasureEqOfTailZero_M58821

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

structure PrimeLinearModel (D : CommonMeasureFamily W) (η l : ℝ) (G : ReductionCompatible W j) where
  T : MeasureUltralimitData (fiber_subobject_action W j) (lifting_coefficient_condition G)
  Z : NormalizedActionData p T.N
  direction_eq_low_span : ∀ d : finite_coordinate_space p, d ≠ 0 → Z.F 1 d = T.low (projective_reduction_family G (Submodule.span (ZMod p) {d}))
  functional_eq_transfer : ∀ φ, etale_chart_condition p φ → Z.H 1 φ = T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (chart_measure_element D η l G φ)

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

namespace PrimeLinearModel

variable (O : PrimeLinearModel D η l G)

abbrev transfer_invariant_valuation_predicate (u : W.M.F) : O.T.N.F := O.T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u

abbrev G' (a : weighted_polynomial_submodule_of_lattice_pairs p j) : O.T.N.F := O.transfer_invariant_valuation_predicate (G.up (j + 1) (even_coordinate_form a))

def fiber_coordinate (g : fib_100 p j) (i : ℕ) : O.T.N.F := O.T.low fun d => fiber_reduction_term G g ((Finset.range d).erase i)

end PrimeLinearModel

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
