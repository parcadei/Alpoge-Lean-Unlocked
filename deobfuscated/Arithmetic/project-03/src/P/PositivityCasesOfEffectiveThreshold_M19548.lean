import P.ClassDichotomyEffectiveMono_M44675
import P.SkolemResidueClassCriterion_M48845
import P.SkolemPositivityPropertyHolds_M97048
import P.IntegralRelationOfRelativelyClosed_M15990
import P.TendstoSumGeometricModes_M12567
import P.NormEvalLeCoeffSumMulPow_M96673
import P.MemDominantIndicesOfEqModulus_M56468

namespace w_arith.Roth_1.Positivity_1

theorem positivity_cases_of_effective_threshold (h_loc_24298 : SignThresholdEffective_1) (h_arg_12538 : skolem_positivity_condition)
    (h_loc_11430 : skolem_positivity_condition_1) (h_arg_3205 : skolem_dominance_condition) :
    ClassFormExists_1 ∧ ClassFormCount_1 ∧ SignThresholdEffective_1 ∧ PositivityStableOrOscillating_1 ∧
      PositivitySimpleDominant_1 ∧ PositivityTame_1 ∧ PositivityOrderFive_1 :=
  effective_polynomial_criterion skolem_positivity_property_holds finite_polynomial_principle skolem_positivity_condition_holds
    finite_sequence_condition (finite_condition_of_cancellation (skolem_positivity_condition_holds skolem_positivity_property_holds
      finite_polynomial_principle)) modular_polynomial_criterion h_loc_24298 h_arg_12538 h_loc_11430 h_arg_3205 natural_polynomial_criterion
    finite_polynomial_condition_7 skolem_threshold_condition_holds

end w_arith.Roth_1.Positivity_1
