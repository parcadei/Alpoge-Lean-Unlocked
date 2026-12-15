module
public import P.FinitePrimeEstimateOfInvariance_M40830
public import P.LargePrimeSquareDensityBound_M28878
public import P.SquarefreeEqFilteredProdPrimeFactors_M61518
public import P.ExistsDenseSubinterval_M76930
public import P.FiniteIndexCondition_M49275
public import P.FinitePrimeCountEstimate_M82858
public import P.ModEqProdPrimeSqOfDvd_M87513
public import P.SumReciprocalSqIntervalLe_M50039
public import P.PrimeCutoffSpec_M02265
public import P.SumInvSqLeSubInv_M83976
public import P.InfiniteSquarefreeNaturals_M23982
public import P.PrimeLeSqOfBounds_M63423
public import P.OneLePrimeParameter_M90013
public import P.FinitePrimeFamilyEstimate_M72432
public import P.PeriodicCountErrorBound_M91385
public import P.PrimeConditionAddFactorialSq_M68826
public import P.SquarefreeCutoffIff_M91903
public import P.PeriodicCountErrorBound_M29010
public import P.FiniteFilterCondition_M45033
public import P.SumGroupByPrimeCutoff_M02400
public import P.PowDivSubOnePowLe_M50970
public import P.RpowLePowOfLe_M69470
public import P.FiniteSetFilterLimit_M53556
public import P.PrimrecPow_M68124

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

theorem eventual_bound_of_finite_estimate {c : ℕ → ℕ → ℕ} (hc : consecutive_product_radical_bound c) :
    topological_bound_condition c :=
  finite_prime_estimate_of_invariance hc effective_prime_square_selection_holds large_prime_square_density_bound squarefree_radical_estimate
    exists_dense_subinterval finite_index_condition_20 effective_gap_count_estimate finite_prime_count_estimate finite_prime_index_bound finite_prime_criterion
    finite_prime_family_estimate periodic_count_error_bound real_auxiliary_estimate real_bound_holds finite_prime_condition_7
    finite_prime_set_condition_holds_1 cauchy_squarefree_gap_frequency finite_filter_condition_1 squarefree_mean_identity squarefree_gap_tail_decomposition_1 squarefree_gap_tail_estimate
    squarefree_gap_average_tendsto finite_set_filter_limit

theorem computable_finite_transform {c : ℕ → ℕ → ℕ} (hc : Computable₂ c) :
    Computable₂ (prime_iteration_bound c) :=
  computability_criterion_2 c hc

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
