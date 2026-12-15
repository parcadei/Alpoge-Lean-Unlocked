module

public import P.ExistsFieldEstimateOfSmooth_M96125
public import P.LePowSevenOfRpowBound_M59440
public import P.NatAbsPairSignCases_M35793
public import P.IntegralAdjoinTransfer_M50799
public import P.IntegerPairCountEstimate_M61252
public import P.ComputableNatMul_M20553
public import P.FinitePowerEstimateComputability_M29513
public import P.RealEstimateHolds_M14485
public import P.ExtendedMeasureConditionHolds_M03740
public import P.FiniteSetMeasureBound_M66413
public import P.PairModulusDvdAbsInvariant_M03267
public import P.FiniteMeasureConditionHolds_M40146
public import P.IntegerPairBoundPos_M09950
public import P.OneLeNaturalRadical_M89534
public import P.AbsInvariantLePairScale_M20328
public import P.FifthLeRpowNegSixth_M23231
public import P.FiniteMeasureEstimate_M30798
public import P.LSeriesFinsetBound_M81084
public import P.ComputableFiniteSumBound_M10480
public import P.IntegerPairScaleLeMax_M84963
public import P.FactorizationProdPrimes_M74872
public import P.SumMoebiusDivisors_M28814
public import P.MeasureFinsetBound_M87223
public import P.FiniteMeasureEstimate_M22013
public import P.FiniteRealConditionOfMeasure_M20394
public import P.ShortWeierstrassDiscriminant_M90474
public import P.OneLeNaturalRadical_M28178
public import P.PairIndicesCoprime_M72176

public section

namespace Corollaries_1.PrimeWeights_3

open AbcStatement_1

theorem finite_set_condition_holds_4 : finite_set_bound_of_measure_estimates :=
  finset_estimate_of_computations finite_computation_identity finite_count_computation
    finite_sum_computation finite_product_computation computable_finite_pair_condition computable_finite_sum_bound
    finite_bound_computation finite_log_bound_computability

theorem finite_count_bound_of_measure_and_field_bounds : finite_count_bound_of_uniform_measure_bound :=
  finset_estimate_of_pair_count finite_set_condition_holds_4 computable_finite_sum_bound finite_set_computability_property
    integer_pair_count_estimate finite_power_estimate_computability

theorem effective_finset_estimate : finite_set_condition_15 :=
  combined_finset_estimate finite_set_condition_holds_4 finite_count_bound_of_measure_and_field_bounds
    rational_integer_computability pair_factor_computability

theorem finite_set_condition_holds_2 : finite_set_condition_12 :=
  finite_set_condition_of_measure_estimates finite_set_condition_holds_4 real_estimate_holds
    extended_measure_condition_holds finite_measure_estimate_5 finite_real_condition_of_measure finite_measure_condition_holds_3
    finite_measure_estimate_3 prime_support_estimate_2 l_series_finset_bound
    measure_finset_bound finite_measure_count_bound finite_set_measure_bound_1

theorem finset_count_corollary : finite_family_condition_36 :=
  finset_count_of_basic_estimate finite_set_condition_holds_4

theorem finite_family_condition_holds_2 : finite_sum_condition_3 :=
  finset_bound_of_pair_estimate finite_count_bound_of_measure_and_field_bounds

theorem combined_count_corollary : finite_card_condition := finset_bound_of_combined_estimate effective_finset_estimate

theorem finite_set_estimate_7 : finite_subset_condition := finset_bound_of_finite_set_condition finite_set_condition_holds_2

theorem computability_condition_holds_1 : finite_computation_bound := measure_bound_computability

theorem exists_computable_finite_family_bounds (hA : computable_natural_inequality_threshold)
    (hC : ∃ C : ℕ → ℕ, Computable C ∧ uniform_measure_bound C) :
    (∃ D, Computable D ∧ uniform_finite_set_bound D) ∧ (∃ D, Computable D ∧ dedekind_ideal_count_condition D) ∧
      (∃ D, Computable D ∧ finite_set_bound_family D) ∧ (∃ D, Computable D ∧ finite_set_estimate_family D) := by
  obtain ⟨K, hK, hK'⟩ := hA
  obtain ⟨C, hC, hC'⟩ := hC
  obtain ⟨h₁, h₂, h₃, h₄⟩ := computability_condition_holds_1 K C hK hC
  exact ⟨⟨_, h₁, finite_set_condition_holds_4 K C hK' hC'⟩,
    ⟨_, h₂, finite_count_bound_of_measure_and_field_bounds K C hK' hC'⟩, ⟨_, h₃, effective_finset_estimate K C hK' hC'⟩,
    ⟨_, h₄, finite_set_condition_holds_2 K C hK' hC'⟩⟩

theorem smooth_hypersurface_of_finset_bound (h : finite_set_bound_10) : SmoothHypersurfaceEstimates := fun ε hε =>
  let ⟨_, hC⟩ := h ε hε
  ⟨_, natural_inequality_of_card_bound hε hC⟩

theorem number_field_estimate_max_two (C : ℕ → ℕ) (h : uniform_finite_set_bound C) :
    number_field_estimate fun n => max (C n) 2 := fun n => by
  simpa using natural_inequality_of_card_bound (by positivity) (h n)

theorem smooth_hypersurface_of_finset_estimate (h : finite_set_compatibility) : SmoothHypersurfaceEstimates := fun ε hε =>
  let ⟨_, hC⟩ := h ε hε
  ⟨_, pair_subset_card_bound hC⟩

theorem finite_estimate_iff_smooth_hypersurface (hC : multivariate_degree_condition) : finite_set_bound_10 ↔ SmoothHypersurfaceEstimates :=
  ⟨smooth_hypersurface_of_finset_bound, fun hA => finset_count_corollary hA hC⟩

theorem family_estimate_iff_smooth_hypersurface (hC : multivariate_degree_condition) : finite_set_compatibility ↔ SmoothHypersurfaceEstimates :=
  ⟨smooth_hypersurface_of_finset_estimate, fun hA => combined_count_corollary hA hC⟩

theorem integer_weight_bounds_of_sign {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    0 < real_weight_of_int σ ∧ real_weight_of_int σ ≤ 1 :=
  ⟨(real_estimate_holds σ hσ).2.1, (real_estimate_holds σ hσ).2.2.1⟩

theorem finite_measure_property : finite_measure_bound :=
  measure_finset_bound real_estimate_holds extended_measure_condition_holds
    (finite_measure_estimate_3 finite_measure_estimate_5 finite_real_condition_of_measure finite_measure_condition_holds_3)
    finite_measure_condition_holds_3 prime_support_estimate_2 l_series_finset_bound

theorem finite_family_estimate_3 : finite_computability_condition_1 := finite_set_computability_property computable_finite_sum_bound

end Corollaries_1.PrimeWeights_3
