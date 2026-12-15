module
public import P.SmoothCenterResolutionWithNormalizedGa_M18687
public import P.LocalExponentSumSubCorrection_M52190
public import P.GaloisCongruenceAndLocalMeasureEstimat_M17333
public import P.GaloisLogEstimate_M23454
public import P.GaloisMeasureConditionOfLog_M36162
public import P.GaloisScalePrimeEstimate_M73526
public import P.ParameterBoundMono_M17673
public import P.GaloisBoundOfMeasureCondition_M79876
public import P.FamilyBoundComponent_M59124
public import P.GaloisMeasureImplication_M90409
public import P.SumCharacterReindex_M96766
public import P.ExponentialRadiusMono_M74540
public import P.SumPrimesIicEqIoc_M10965
public import P.FrequentlySmallPrimeWeightIncrement_M47327
public import P.RiemannHypothesisOfZeroFreeStrips_M78917

@[expose] public section

noncomputable section
namespace com_125

theorem riemann_hypothesis_of_log_and_resolution (h_loc_22189 : galois_congruence_and_local_measure_estimates) (hI : SmoothCenterResolutionWithNormalizedGap) : RiemannHypothesis := by
  have h_loc_20917 : galois_measure_condition := galois_measure_condition_of_log h_loc_22189
  have h_loc_16275 : galois_measure_condition_1 := galois_measure_condition_step h_loc_20917
  have h_loc_16300 : galois_field_measure_condition := galois_measure_of_principle (galois_bound_of_measure_condition h_loc_16275)
  have h_loc_21157 : galois_number_field_condition_7 := galois_measure_implication h_loc_16275 (galois_field_of_measure_condition h_loc_20917) h_loc_20917
  refine riemann_hypothesis_of_delta_estimates fun δ _ hδ => measure_condition_of_prime_bound (by linarith) ?_
  exact prime_measure_of_galois (nonempty_flat_ultrafilter hI) h_loc_16300 h_loc_21157 (log_bound_of_galois_field_measure h_loc_16300) (galois_condition_of_measure h_loc_16300) δ hδ

theorem riemann_hypothesis_of_resolution (hI : SmoothCenterResolutionWithNormalizedGap) : RiemannHypothesis :=
  riemann_hypothesis_of_log_and_resolution galois_log_estimate hI

end com_125
