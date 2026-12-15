import P.ModelLiftingPrinciples_M66158
import P.ContDiffClmApplyOfContDiff_M85702
import P.FiniteAbsoluteValueCriterion_M78115
import P.GeneratorInv_M05196
import P.ValuedChartConditions_M48587
import P.FiniteIndexSetBound_M54760
import P.RemainingEdgesSublist_M23171
import P.PairedBranchStepMul_M13471
import P.GroupFormSwap_M68226
import P.RemainingEdgesSublist_M79303
import P.NumberFieldCoordinateConditions_M48144
import P.GroupConditionHolds_M36699
import P.ExistsTensorPowerBoundOfMonotone_M43950
import P.FiniteSetEstimate_M75876
import P.RemainingEdgesSublist_M82036
import P.TransversalRelationTransitive_M59519
import P.PairedBranchStepMul_M87948
import P.IteratedDerivationFinCons_M83245
import P.PairedBranchStepMul_M44138

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds

theorem model_lifting_principles_1 : ModelLiftingPrinciples where
  compatibility_condition_15 := finite_family_criterion_3
  number_field_abs_val_condition_1 := finite_absolute_value_criterion
  supplementary_condition := finite_set_principle_1
  structural_condition_18 := finite_branch_result
  main_hypothesis := finite_index_set_bound_1
  least := integer_list_principle
  chain := auxiliary_hypothesis_holds_1
  auxiliary_condition_22 := finite_set_criterion_4
  filtered_finite_place_log_norm_sum := finite_set_bound_13
  system_condition := finite_transposition_result
  compatibility_condition_27 := group_condition_holds
  fix := finite_orbit_bound
  auxiliary_condition_6 := finite_set_estimate_9
  reduction_condition_1 := finite_index_criterion_3
  twist := local_divisor_spaces_2
  basic_condition_2 := finite_type_bound
  comparison_condition_8 := finite_norm_criterion
  auxiliary_hypothesis_19 := finite_norm_estimate_1

theorem group_bound_data : CarryLiftHypotheses := carry_lift_of_model_lifting Order.model_lifting_principles_1 model_lifting_principles_1

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
