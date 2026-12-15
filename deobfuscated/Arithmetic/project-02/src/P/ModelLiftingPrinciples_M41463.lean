import P.FilteredLiftLogBound_M83202
import P.WeightedFinsetEstimate_M20287
import P.MapOfIntertwining_M80795
import P.OneMemWeightFiltrationZero_M05541
import P.FinitePolynomialSystemEstimate_M91768
import P.LogDiscriminantNonneg_M58836
import P.ExistsDiscriminantLogBound_M40843
import P.FinitePlaceSumEstimates_M51963
import P.InfinitePlaceApplyLeHouse_M97770
import P.ValuationExponentMul_M89862
import P.InfinitePlaceApplyLeHouse_M07568
import P.ValuationExponentMul_M41253
import P.ValuationExponentMul_M14462
import P.RelationTermWeightSucc_M76768
import P.OrderSucc_M83890
import P.ComputablePolynomialDegreeEstimate_M90615
import P.IdealEstimateLinearIndependence_M28107
import P.NumberFieldIndependenceConditionHolds_M24622
import P.LinearIndependenceHolds_M32013

namespace w_arith.Flat.One
open w_arith.AllDegreesForm_1

theorem model_lifting_principles_1 : ModelLiftingPrinciples where
  line := polynomial_solution_exists_1
  extend := exists_nondegenerate_form
  first := padic_polynomial_reduction
  second := number_field_polynomial_condition_67
  values := polynomial_relation_bound_8
  formula := coefficient_height_le
  expansion_of_uniformizer := finite_place_sum_estimates
  base := polynomial_identity_of_valuation_and_bound
  finite := admissible_family_estimate
  infinite := dedekind_ring_of_decomposition_and_independence
  sums_1 := dedekind_field_bound_holds_1
  cover := growth_bound_of_squarefree_specialization
  slope := principal_ideal_condition_1

theorem slope_one_explicit_of_conductor_and_dedekind (curve_equation_bounds : natural_number_condition) (h : ConductorRingHypotheses) (witt_variable_renaming_of_polynomial_bounds : LieFactorIsomorphism.dedekind_arithmetic_condition_15) :
    SlopeOneExplicit_1 :=
  explicit_slope_one_bound discriminant_bound_3 (effective_bound_of_model_lifting h model_lifting_principles_1 witt_variable_renaming_of_polynomial_bounds number_field_independence_condition_holds ideal_estimate_linear_independence linear_independence_holds
    (ridout_form_condition.ValuationOperatorBounds.computable_polynomial_degree_estimate 3) (fun n hn => le_trans (by omega) (Nat.le_mul_of_pos_right (12000 * n)
      (pow_pos (by unfold E.PrimeResidueEstimates.residue_index; omega) 2))) curve_equation_bounds)

end w_arith.Flat.One
