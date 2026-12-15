module

public import P.ExistsPrimeLinearModel_M82139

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

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

structure PrimeLinearModel.Lift (O : PrimeLinearModel D η l G) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0)
    (q : ReductionCompatible W (j + 1)) : Prop where
  frame_vanishing_and_independence : measurable_bounded_on_fundamental_interval p γ
  equivariant_filtration_assignment_of_approx : EquivariantFiltrationAssignment q
  le : Le q fun E => ϱ • witt_lift_matrix_condition W E
  up_pairing_eq : ∀ L, siegel_uniformization_1 L → matrix_family_bilinear_form (q L) (G.up (j + 1) L) = ϱ * (j * det_scaled_evaluations_eq_smul η)
  transfer_invariant_valuation_predicate : O.transfer_invariant_valuation_predicate (q (even_coordinate_form (lie_preservation_equations 0))) = ϱ • O.G' (lie_preservation_equations 0) ⊞₂ O.Z.F γ (Finsupp.single 0 1)
  mab_100 : ∀ L, siegel_uniformization_1 L → SquareCornerBounds (invariant_form_matrix W (j + 1) L) (q L) (coefficient_bound_of_algebraic_independence D η l j ϱ γ L)

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
