import P.FiniteSumRealBound_M53846
import P.PrimeCutoffConditionHolds_M89334
import P.PrimePowerMomentReduction_M21730
import P.QuadraticProductEstimate_M17847
import P.NonnegativeLogBound_M13860

namespace ExplicitBounds_1

def counting_and_weight_hypotheses : Prop :=
  finite_sum_bound_2 ∧ finite_weight_condition_9 ∧ real_sum_comparison ∧ finite_average_condition ∧ weighted_sum_condition_2 ∧ real_family_bound ∧
  finite_sum_condition_2 ∧ prime_residue_condition_21 ∧ prime_cutoff_condition_2 ∧ residue_class_bound ∧ prime_modulus_bound ∧
  residue_distribution_condition_1 ∧ prime_local_compatibility ∧ modular_counting_bound ∧ nonnegative_weight_condition_2 ∧
  nonnegative_log_condition_1

theorem residue_bound_1 : counting_and_weight_hypotheses :=
  ⟨finite_sum_real_bound, finite_sum_real_estimate, finite_real_condition_2, finite_real_comparison, finite_sum_real_inequality, finite_real_parameter_bound,
    finite_set_condition_1, prime_index_criterion, prime_cutoff_condition_holds, prime_finset_card_bound, prime_number_bound,
    prime_parameter_criterion, prime_local_compatibility_holds, residue_exponential_estimate, finite_set_selection,
    nonnegative_log_bound⟩

end ExplicitBounds_1
