module
public import P.ComputableBoundOfConsecutiveCount_M53855
public import P.EqSingleAddSubOfNeZero_M63099
public import P.PellSolutionLtMul_M97740
public import P.CardDoublingSetLeLog_M26632
public import P.RadicalPow_M94759
public import P.PolynomialParameterBoundOfPowLe_M32392
public import P.EffectivePowerBoundHolds_M19321
public import P.ComputablePointwiseMul_M13311

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1 w_arith.FiniteIndexFilters

theorem computable_majorant_of_growth {K : ℕ → ℕ} (hK : growth_bound_condition K) :
    computable_growth_condition (iterated_computable_bound K) :=
  computable_bound_of_consecutive_count hK prime_support_condition_1 (natural_counting_condition natural_number_criterion_1) natural_upper_bound
    explicit_consecutive_count_bound

theorem computable_threshold_of_growth {K : ℕ → ℕ} (hK : growth_bound_condition K) :
    computation_bound_condition (computation_bound_1 K) :=
  computable_bound_of_effective_power hK effective_power_bound_holds

theorem computable_majorant {K : ℕ → ℕ} (hK : Computable K) :
    Computable (iterated_computable_bound K) :=
  computability_condition_holds_7 K hK

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
