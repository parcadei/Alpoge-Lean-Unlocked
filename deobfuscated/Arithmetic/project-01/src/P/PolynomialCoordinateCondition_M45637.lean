module
public import P.DegreeGrowthCondition_M60167
public import P.SymmetricCoordinateApply_M37153
public import P.PolynomialElimination_M37705
public import P.ThetaCharacteristicExpansion_M09677
public import P.ExistsPrimitivePolynomialPresentation_M72393
public import P.ContinuousPolynomialEval_M92914
public import P.ContDiffChartPair_M57295
public import P.PolynomialEstimate_M96960
public import P.DifferentiabilityProperty_M76317
public import P.ContDiffChartPair_M78295
public import P.MatrixGroupConditionHolds_M48801
public import P.PolynomialFactorConditionHolds_M15187
public import P.PolynomialSystemConditionHolds_M94730

@[expose] public section

namespace w_arith.AbelianHeights_1

open RealPolynomialCoordinates

private lemma polynomial_bound_pos {L B B' : ℕ → ℕ} {g : ℕ} (h : 0 < L g) :
    0 < combined_polynomial_bound L B B' g := by
  unfold combined_polynomial_bound
  positivity

theorem polynomial_coordinate_condition_16 : polynomial_estimate_condition_2 := by
  intro int_109 hC hI h_arg_4801 L B B' c hL hc hB hB' g
  refine ⟨polynomial_bound_pos (hL g).1, fun M hM hdvd => ?_⟩
  have hL' : L g ∣ M :=
    ((dvd_mul_right (L g) (2 * max (B g) 1)).trans (dvd_mul_right _ _)).trans hdvd
  have h2 : 2 * max (B g) 1 ∣ M :=
    ((dvd_mul_left (2 * max (B g) 1) (L g)).trans (dvd_mul_right _ _)).trans hdvd
  have h4 : 4 * max (B' g) 1 ∣ M := (dvd_mul_left _ _).trans hdvd
  exact hI (differential_polynomial_condition_holds polynomial_elimination) h_arg_4801
    polynomial_relation_condition_holds_15 polynomial_elimination polynomial_normalization_property
    continuous_integral_polynomial_condition
    (differential_continuity_criterion_holds polynomial_estimate differentiability_property)
    continuous_differential_condition_holds g M hM ((hL g).2 M hM hL')
    (int_109 matrix_group_condition_holds polynomial_factor_condition_holds_1 polynomial_elimination g
      (c g) (B g) (hc g).1 (hc g).2 (hB g) M hM h2)
    (hC matrix_group_condition_holds polynomial_factor_condition_holds_1 polynomial_elimination
      polynomial_system_condition_holds_2 g (c g) (B' g) (hc g).1 (hc g).2 (hB' g) M hM h4)

end w_arith.AbelianHeights_1
