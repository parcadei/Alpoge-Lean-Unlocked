import P.ModelLiftingPrinciples_M74246
import P.ResidueMeasureTheorem_M77512
import P.PrimeResidueConditionHolds_M03349
import P.PrimeResidueConditionHolds_M46179
import P.ModularGeneratingConditionHolds_M11885
import P.CoreCriterion_M03897
import P.PrimeResidueImplication_M27578
import P.ExistsBihomogeneousCoordinates_M42999
import P.PrimeComputability_M57821
import P.FiniteListCondition_M08194
import P.PrimeModularNat_M81235
import P.MapWeightedResidueZero_M85996
import P.PrimeResidueListTheorem_M63969
import P.PrimeCyclicBoundHolds_M81095
import P.ListCoverConditionHolds_M75054
import P.FiniteListResidueTheorem_M92978
import P.OneLeLogNormDiscrSum_M88900
import P.ListProductBoundEqSum_M42227
import P.SumMapFlatMapLe_M46796
import P.ListConditionHolds_M85664
import P.FiniteListComputation_M93410

namespace w_arith.E.RationalUltrascale

theorem logarithmic_bound_data : SubmoduleLimitHypotheses where
  var := residue_measure_theorem
  exists_uniform_growth_constants := prime_residue_condition_holds_4
  rep := SubmoduleLimitModel.prime_residue_condition_of_measure_estimate
  prime_residue_condition_holds_13 := SubmoduleLimitModel.prime_residue_condition_holds_13
  fib := ResidueIndices.prime_residue_condition_holds_1
  modular_generating_condition_holds := ResidueIndices.modular_generating_condition_holds
  steps :=
    let ⟨e1, e2, ist_101, tez_100, mk, exists_homogeneous_monomial_sum, dot_product_singleton_words, r1, r2, _, com_108⟩ := ArithmeticHypotheses.core_criterion_3
    ⟨e1, e2, ist_101, tez_100, mk, exists_homogeneous_monomial_sum, dot_product_singleton_words, r1, r2, com_108⟩
  eventually_transfer_to_alg_closed_fields := IntegralZeroSetBounds.prime_residue_implication_1 residue_measure_theorem prime_residue_condition_holds_4 SubmoduleLimitModel.prime_residue_condition_of_measure_estimate
  exact := BlockNormalForm.exists_bihomogeneous_coordinates
  differential_membership_iff := PrimeListAlgorithms.InseparableResidueComparison.prime_residue_list_bound PrimeListAlgorithms.finite_residue_principle_1 PrimeListAlgorithms.prime_residue_principle PrimeListAlgorithms.finite_configuration_criterion PrimeListAlgorithms.modular_counting_principle
      PrimeListAlgorithms.InseparableResidueComparison.finite_list_computation

end w_arith.E.RationalUltrascale
