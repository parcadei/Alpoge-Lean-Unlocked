import P.ValuationIdealStatement_M50354
import P.LocalComponentLifting_M72276
import P.IntegralOutsideOfPow_M93757
import P.PrimeSpecializationOfUniformizer_M33104
import P.FiniteResidueProperty_M54124
import P.TenVariableDegreeInduction_M47561
import P.RingMapCompCompatible_M81187
import P.RingMapCompCompatible_M08953
import P.IsFormMap_M59232
import P.ExistsQuarticDuplicationMatrix_M35892
import P.RingMapCompCompatible_M84044
import P.TenVariableDegreeInduction_M27051
import P.ValuationCoePosOfNeZero_M09803

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel

theorem model_lifting_principles_1 : ModelLiftingPrinciples where
  valuation_property_1 := valuation_ideal_statement
  core_condition_12 := analytic_section_property_1
  regularity_condition_2 := continuous_bound_of_local_data
  comparison_condition_7 := core_property_of_analytic_valuation
  residue_data_1 := finite_residue_property
  compatibility_condition_10 := finite_nat_result
  base_condition_10 := base_condition_holds_3
  core_condition_20 := integral_cell_reduction
  filtered_piece_le_homogeneous_image := valuation_independence_bound_holds
  size := valuation_finset_principle
  valuation_of_core := nondegeneracy_condition_holds
  integrality_of_core := core_reduction_condition_holds
  algebra_condition_of_core_hypotheses := submodule_valuation_property

theorem algebra_condition_of_core_hypotheses (differential_family_estimate_2 : meromorphic_continuity_condition_1) (cells : OppositeUnipotentFactorization.CoreHypotheses) (roots : BoxMeasureSpace.analytic_differentiation_condition) (analytic_fin_spec : BoxMeasureSpace.analytic_splitting_after_power_substitution) :
    valuation_differential_condition := valuation_differential_of_model_lifting differential_family_estimate_2 cells roots analytic_fin_spec model_lifting_principles_1

end w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel
