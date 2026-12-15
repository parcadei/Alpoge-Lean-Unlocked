import P.PrimeResidueOfResidueMeasure_M44110

namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.paired_weight_condition_1
open w_arith.E w_arith.E.SubmoduleLimitModel

theorem paired_weight_condition_holds : paired_weight_condition_1 := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.moment_bounds_of_normalization P hP).modular_action_equivariance E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨κ₁, l, hz⟩ := (S.exact P hP).zeta
  exact hz.modular_action_equivariance E a g hU

theorem core_reduction_criterion_1 : prime_congruence_hypothesis_1 := fun _ _ => paired_weight_condition_holds

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.paired_weight_condition_1
