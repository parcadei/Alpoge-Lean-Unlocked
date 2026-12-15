import P.GrowthBoundLeAckermann_M25107
import P.UniformLevelHeightAndThetaDegreeBounds_M12351
import P.ModelLiftingPrinciples_M00488
import P.ExistsAbelianVarietyGoodReduction_M73446
import P.DedekindExtensionConditionHolds_M58321
import P.BranchIndexType_M29495
import P.ExistsMarkedCurveFamily_M41704
import P.StableUnderBaseChangedEndomorphism_M25818
import P.WeightedCenteredEstimate_M99834

namespace w_arith.NatBounds.ArithmeticEstimates
open w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.Neron_1

theorem exists_scalar_transform_of_homogeneous : ComplexPeriodPresentation := (complex_period_and_height_bounds graded_operator_model_lifting_principles model_lifting_principles analytic_at_zero_of_series growth_bound_le_ackermann).1

theorem lang_silverman_bound_ackermann : eventual_model_height_bound_spec fun g n d => ack 28 (g + n + d + 5) :=
  (complex_period_and_height_bounds graded_operator_model_lifting_principles model_lifting_principles analytic_at_zero_of_series growth_bound_le_ackermann).2.1

theorem ackermann_number_field_bound_2 : uniform_triple_bound fun g n d => ack 28 (g + n + d + 5) :=
  (complex_period_and_height_bounds graded_operator_model_lifting_principles model_lifting_principles analytic_at_zero_of_series growth_bound_le_ackermann).2.2

theorem ackermann_real_bound_1 : uniform_reduction_bound fun g n d => ack 28 (g + n + d + 5) := fun n K _ A hA S hS m hm =>
  number_ring_condition_holds_1 number_ring_factorization_holds number_field_ideal_estimate_holds height_condition_dedekind _ _ _ m _
    (fun x hx => integral_integer_condition_holds K A x hx.isIntegral) hm (lang_silverman_bound_ackermann n K A hA S hS m hm)

theorem dedekind_norm_condition_of_witt_hypotheses : branch_index_type := fun g => by
  obtain ⟨K, _, A, S, hg, hA, hS⟩ := exists_abelian_variety_good_reduction g
  obtain ⟨m, hm, -⟩ := dedekind_extension_condition_holds_12 K A hA S hS
  exact ⟨K, ‹_›, A, S, m, hg, hA, hS, hm, fun L _ _ a => prime_ideal_theorem K L a A⟩

end w_arith.NatBounds.ArithmeticEstimates
