import P.SumLogPrimeMono_M22911
import P.LatticeInfBound_M60654
import P.GaussianScaleDifferenceLe_M72871

noncomputable section

namespace ExplicitBounds_1.PrimeIndexedFamilies

theorem prime_finset_principle : prime_set_hypothesis :=
  ⟨local_pair_weight_log_bound, prime_support_criterion, prime_finset_auxiliary_bound, prime_cutoff_condition_holds_1,
    prime_support_estimate_1, finite_prime_estimate_6, prime_box_estimate, prime_window_condition_holds, prime_matrix_estimate_1,
    prime_matrix_finset_condition, integral_measure_bound, real_integral_estimate, measure_integral_comparison,
    prime_integral_estimate⟩

end ExplicitBounds_1.PrimeIndexedFamilies
