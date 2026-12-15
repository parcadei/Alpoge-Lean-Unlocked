module
public import P.FiniteCountSpecOfUniformBounds_M83163
public import P.ArithmeticStatement_M86146
public import P.FinsetComputabilityHolds_M14481
public import P.RootLeScaledCoeffSum_M98618
public import P.DvdMulFactorOfDvd_M25039
public import P.IntegerExponentConditionOfEqualSums_M59353
public import P.PrimeDvdOfDvdSignedPow_M01963
public import P.PrimitivePowerSumCondition_M84251
public import P.EffectiveFiniteCountThresholdExists_M56238
public import P.PrimrecFiniteCount_M56518

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1

theorem finite_count_spec_of_parameter_bounds {K : ℕ → ℕ} {κ C : ℕ} (hK : growth_bound_condition K)
    (hN : primitive_zero_sum_radical_bound_1 4 κ C) : finite_search_threshold (computable_cardinality_bound_1 (K 0) κ C) :=
  finite_count_spec_of_uniform_bounds finset_computability_holds fermat_exponent_cutoff_exists finite_set_computability_1
    finite_enumeration_is_complete finite_search_condition_3 finite_check_is_correct effective_finite_count_threshold_exists hK hN

theorem finite_index_filter_condition {K : ℕ → ℕ} {κ C : ℕ} (hK : growth_bound_condition K)
    (hN : primitive_zero_sum_radical_bound_1 4 κ C) : w_arith.FiniteIndexFilters.arithmetic_statement :=
  ⟨_, finite_count_spec_of_parameter_bounds hK hN⟩

theorem computable_finite_set_bound_1 :
    Computable fun p : ℕ × ℕ × ℕ => computable_cardinality_bound_1 p.1 p.2.1 p.2.2 :=
  finite_count_computability

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
