import P.PrimePowerConditionOfResidueConditions_M39488
import P.WeightIntegralEqDoubleSum_M01980

namespace w_arith.E.ResidueIndices.InseparableResidueComparison.modular_congruence_condition
open w_arith.E.ResidueIndices w_arith.E.ResidueIndices.InseparableResidueComparison.FiniteEnumeration_13

theorem structural_reduction : initial_base_hypothesis := fun _ _ _ => weight_integral_prime_residue_condition_holds

theorem arithmetic_reduction : initial_auxiliary_hypothesis := fun _ _ _ hoff => modular_congruence_of_prime_reduction hoff

end w_arith.E.ResidueIndices.InseparableResidueComparison.modular_congruence_condition
