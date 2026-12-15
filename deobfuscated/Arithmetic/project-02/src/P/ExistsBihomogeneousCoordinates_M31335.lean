import P.BlockEvaluationBound_M13189
import P.BlockEvaluationBound_M90107
import P.GrowthDualityHypothesesOfSizeBounds_M90275
import P.BlockEvaluationBound_M18505
import P.BlockEvaluationBound_M12395
import P.ValuationGrowthHypotheses_M52930
import P.BlockEvaluationBound_M08133
import P.PolynomialMatrixInductionStep_M67985

namespace w_arith.ValuedFieldExtensions_5

open IntermediateFieldIndependence_2 valued_extension_condition

structure GeometricReductionHypotheses : Prop where
  field_group_property : radial_contraction_quadratic_inequality
  line : NormalLevelSubgroup → DiscriminantErrorHypotheses
  inter : NormalLevelSubgroup → DiscriminantErrorHypotheses → effective_form_valuation_extension_condition
  matrix_condition_2 : NormalLevelSubgroup → radial_contraction_quadratic_inequality → valuation_lifting_condition ∧ valuation_restriction_condition_13
  sheaf : NormalLevelSubgroup → DiscriminantErrorHypotheses → respects_degree_bound.padic_complex_valuation_condition → effective_form_valuation_extension_condition → valuation_lifting_condition → valuation_restriction_condition_13 → PointSubgroupData
  val : Bou_101 → binary_polynomial_value_condition → TranscendentalPlaceData.bounded_valuation_restriction_condition → TranscendentalPlaceData.valuation_extension_compatibility_1 → Val.EquivariantRadialContraction
  cert : Loc.GrowthDualityHypotheses → Local_1

structure PlaceExtensionPrinciples : Prop where
  place : AbsoluteValueExtensionLaws
  absolute_value_extension_data : AbsoluteValueExtensionLaws → SpectralCoordinateHypotheses
  extend_absolute_value : Bou_101 → AbsoluteValueExtensionLaws → Val.EquivariantRadialContraction → SpectralCoordinateHypotheses → ArchimedeanFormConditions
  core : Bou_101 → AbsoluteValueExtensionLaws → SpectralCoordinateHypotheses → ArchimedeanFormConditions → valued_extension_condition.Core
  term : ValuationNormMeanHypotheses → TranscendentalPlaceData.bounded_valuation_restriction_condition → Val.EquivariantRadialContraction → AbsoluteValueExtensionLaws → ValuativeSubspaces.Dual → RingExpr.EquivariantRadialContraction
  eventually_transfer_to_alg_closed_fields : Bou_101 → TranscendentalPlaceData.valuation_extension_compatibility_1 → Val.EquivariantRadialContraction → IntegralZeroSetBounds.EquivariantRadialContraction
  data : NormalLevelSubgroup → finite_support_field_condition → Val.EquivariantRadialContraction → AbsoluteValueExtensionLaws → RingExpr.EquivariantRadialContraction → IntegralZeroSetBounds.EquivariantRadialContraction → Local_1 → PointSubgroupData → is_arithmetic_subgroup ∧ approximation_bound_of_polynomial_direction
  arithmetic_and_polynomial_implications : AbsoluteValueExtensionLaws → SpectralCoordinateHypotheses → valued_extension_condition.DifferentialExactnessHypotheses → valued_extension_condition.Core → ideal_bound_condition_2 →
    (is_arithmetic_subgroup → dedekind_weight_condition_2) ∧ (approximation_bound_of_polynomial_direction → polynomial_height_condition_9)

theorem GeometricReductionHypotheses.exists_bihomogeneous_coordinates (g : GeometricReductionHypotheses) (k : NormalLevelSubgroup) : Val.EquivariantRadialContraction := g.val k.has_100 k.pairing k.transcendental_place_valuation k.place_algebra_condition

theorem GeometricReductionHypotheses.valuation_condition_of_geometric_reduction (g : GeometricReductionHypotheses) (k : NormalLevelSubgroup) (s : respects_degree_bound.padic_complex_valuation_condition) : PointSubgroupData :=
  g.sheaf k (g.line k) s (g.inter k (g.line k)) (g.matrix_condition_2 k g.field_group_property).1 (g.matrix_condition_2 k g.field_group_property).2

theorem value_direct_sum_ge_log_card (g : GeometricReductionHypotheses) (a : PlaceExtensionPrinciples) (k : NormalLevelSubgroup) (n : finite_support_field_condition) (u : ValuativeSubspaces.Dual) (s : respects_degree_bound.padic_complex_valuation_condition)
    (d : ideal_bound_condition_2) : dedekind_weight_condition_2 ∧ polynomial_height_condition_9 :=
  have v := g.exists_bihomogeneous_coordinates k
  have m := a.absolute_value_extension_data a.place
  have c := a.extend_absolute_value k.has_100 a.place v m
  have r := a.data k n v a.place (a.term k.valuation_group_data k.transcendental_place_valuation v a.place u) (a.eventually_transfer_to_alg_closed_fields k.has_100 k.place_algebra_condition v)
    (g.cert (Loc.growth_duality_hypotheses_of_size_bounds k (g.line k) v)) (g.valuation_condition_of_geometric_reduction k s)
  have e := a.arithmetic_and_polynomial_implications a.place m c.form (a.core k.has_100 a.place m c) d
  ⟨e.1 r.1, e.2 r.2⟩

end w_arith.ValuedFieldExtensions_5
