import P.ModelLiftingPrinciples_M66158
import P.ContDiffClmApplyOfContDiff_M85702
import P.FiniteAbsoluteValueCriterion_M78115
import P.GeneratorInv_M05196
import P.ValuedChartConditions_M48587
import P.RemainingEdgesSublist_M23171
import P.PairedBranchStepMul_M13471
import P.GroupFormSwap_M68226
import P.RemainingEdgesSublist_M79303
import P.RemainingEdgesSublist_M82036
import P.IteratedDerivationFinCons_M83245
import P.NumberFieldCoordinateConditions_M48144
import P.GroupConditionHolds_M36699
import P.ExistsTensorPowerBoundOfMonotone_M43950
import P.IteratedDerivationFinCons_M97712
import P.FiniteGraphCriterion_M26038
import P.GeneratorInv_M82110
import P.NaturalListPrinciple_M38395
import P.ProjectionGenerator_M15728
import P.FiniteNaturalPrinciple_M15137
import P.TransversalRelationTransitive_M09750
import P.TransposeEqSelfOfNotMem_M82128
import P.PairedBranchStepMul_M65246
import P.PairedBranchStepMul_M65063

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
open FiniteGroupBounds

theorem model_lifting_principles_1 : ModelLiftingPrinciples where
  erase := finite_group_condition_2
  finite_family_bound_14 := finite_graph_criterion
  finset_index_eq := finite_family_estimate
  nat_list_eq := natural_list_principle
  finite_set_condition_11 := group_power_condition
  finite_nat_bound_eq := finite_natural_principle
  finite_group_condition_3 := finite_group_condition_5
  index_condition_3 := finite_index_bound_8
  finite_type_identity := finite_family_card_bound_3
  finite_norm_bound_11 := finite_norm_estimate_5

theorem differential_membership_iff : CMFieldProperties_1 := by
  have o := Order.model_lifting_principles_1
  have normalForm := o.normalForm
  have branch := o.branch normalForm
  have compatibility_condition_28 := o.compatibility_condition_28 normalForm branch (o.height_one_prime_tower normalForm branch)
  have auxiliary_condition_15 := o.auxiliary_condition_15 normalForm branch
  have finite_index_condition_8 := o.finite_index_condition_8
  have compatibility_condition_15 := FiniteGroupBounds.finite_family_criterion_3 normalForm
  have number_field_abs_val_condition_1 := FiniteGroupBounds.finite_absolute_value_criterion compatibility_condition_15
  have supplementary_condition := FiniteGroupBounds.finite_set_principle_1 normalForm branch auxiliary_condition_15 compatibility_condition_15
  have structural_condition_18 := FiniteGroupBounds.finite_branch_result normalForm branch finite_index_condition_8 compatibility_condition_15 supplementary_condition
  have least := FiniteGroupBounds.integer_list_principle normalForm branch compatibility_condition_15
  have chain := FiniteGroupBounds.auxiliary_hypothesis_holds_1 normalForm branch compatibility_condition_28 compatibility_condition_15 least
  have auxiliary_condition_22 := FiniteGroupBounds.finite_set_criterion_4 compatibility_condition_28 compatibility_condition_15 chain
  have filtered_finite_place_log_norm_sum := FiniteGroupBounds.finite_set_bound_13 normalForm branch compatibility_condition_15 least
  have reduction_condition_1 := FiniteGroupBounds.finite_index_criterion_3 normalForm branch compatibility_condition_28 compatibility_condition_15 chain
  have comparison_condition_8 := FiniteGroupBounds.finite_norm_criterion normalForm compatibility_condition_15 number_field_abs_val_condition_1
  exact ⟨normalForm, branch, compatibility_condition_28, o.initial_condition_8 o.finite_real_family, finite_index_condition_8, o.finite_coordinate_condition_6, compatibility_condition_15, number_field_abs_val_condition_1,
    structural_condition_18, chain, auxiliary_condition_22, filtered_finite_place_log_norm_sum, reduction_condition_1, comparison_condition_8⟩

theorem finite_filter_laws : FiniteFilterLaws := model_lifting_principles_1.top differential_membership_iff

theorem group_bound_data : CarryLiftHypotheses where
  translation_bound_of_steps := differential_membership_iff.compatibility_condition_15
  carry := differential_membership_iff.number_field_abs_val_condition_1
  lift d V _ _ ε π φ ε' h hd hf := finite_filter_laws.index_condition_3 d V ε π φ ε' h hf fun i hi => absurd hi (hd i)
  system_condition := finite_transposition_result differential_membership_iff.normalForm differential_membership_iff.branch differential_membership_iff.compatibility_condition_15 differential_membership_iff.chain differential_membership_iff.filtered_finite_place_log_norm_sum
  flat := group_condition_holds differential_membership_iff.compatibility_condition_15 differential_membership_iff.number_field_abs_val_condition_1 differential_membership_iff.chain
  fix := finite_orbit_bound differential_membership_iff.normalForm differential_membership_iff.branch differential_membership_iff.compatibility_condition_15 differential_membership_iff.chain differential_membership_iff.filtered_finite_place_log_norm_sum
  twist d V _ _ ε m col φ l _ := finite_filter_laws.finite_group_condition_3 d V ε m col φ l
  group d V _ _ ε v h := finite_filter_laws.finite_norm_bound_11 d V ε v h.2

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
