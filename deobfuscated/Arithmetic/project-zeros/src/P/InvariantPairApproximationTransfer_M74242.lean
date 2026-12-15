module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.MidpointApproximationComparison_M84415
public import P.ProfileComparisonComm_M69737

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem invariant_pair_approximation_transfer (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : modular_divisibility_data_condition_1 sc) (h_arg_127 : w.InvariantPairApproximation sc Q a)
    (h_arg_14195 : w.InvariantPairApproximation sc Q b) (h_arg_2472 : w.InvariantPairApproximation sc Q (a + b))
    (h_arg_13689 : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • (a + b))) {h_arg_7384 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • (a + b))}
    (h_arg_10096 : ResidueMomentBounds h_arg_7384)
    (h_arg_433 : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • ((a + b) + a))) {h_arg_10906 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • ((a + b) + a))}
    (h_arg_1540 : ResidueMomentBounds h_arg_10906)
    (h_arg_8815 : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • ((a + b) + b))) {h_arg_3702 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • ((a + b) + b))}
    (h_arg_199 : ResidueMomentBounds h_arg_3702) {h_arg_12272 : ResidueCellEstimate w sc q a} {h_loc_3898 : ResidueCellEstimate w sc q b}
    {h_arg_2521 : ResidueCellEstimate w sc q (a + b)} (ha : ResidueMomentBounds h_arg_12272) (hb : ResidueMomentBounds h_loc_3898) (hab : ResidueMomentBounds h_arg_2521) :
    SquareCornerBounds (add h_arg_12272.toInv_100 h_loc_3898.toInv_100) h_arg_2521.toInv_100 (neg_mul_error_bound sc 2) := by
  unfold ExtendedRiemannHypothesis_1.FiniteIndexData.SquareCornerBounds
  intro X hX
  show dist (h_arg_12272.Y X ⊞₂ h_loc_3898.Y X) (h_arg_2521.Y X) ≤ neg_mul_error_bound sc 2
  have h_le_889 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_le_889
  have h_loc_4310 := IntegralEstimates.integrable_supported_profile h_arg_127.concatenate_intervals.1 h_arg_127.concatenate_intervals.1 h_arg_127.le_one h_arg_127.le_one h_arg_127.supp
  have h_loc_21929 := IntegralEstimates.integrable_supported_profile h_arg_127.concatenate_intervals.1 h_arg_14195.concatenate_intervals.1 h_arg_127.le_one h_arg_14195.le_one h_arg_127.supp
  have h_loc_16996 := IntegralEstimates.integrable_supported_profile h_arg_14195.concatenate_intervals.1 h_arg_127.concatenate_intervals.1 h_arg_14195.le_one h_arg_127.le_one h_arg_14195.supp
  have h_loc_11020 := IntegralEstimates.integrable_supported_profile h_arg_14195.concatenate_intervals.1 h_arg_14195.concatenate_intervals.1 h_arg_14195.le_one h_arg_14195.le_one h_arg_14195.supp
  have h_loc_8530 := IntegralEstimates.integrable_supported_profile h_arg_2472.concatenate_intervals.1 h_arg_127.concatenate_intervals.1 h_arg_2472.le_one h_arg_127.le_one h_arg_2472.supp
  have extended_coordinate_function := IntegralEstimates.integrable_supported_profile h_arg_2472.concatenate_intervals.1 h_arg_14195.concatenate_intervals.1 h_arg_2472.le_one h_arg_14195.le_one h_arg_2472.supp
  have h_loc_12819 : profile_comparison sc.n (a + b) a = profile_comparison sc.n a a + profile_comparison sc.n a b := by
    rw [IntegralEstimates.profile_comparison_comm, IntegralEstimates.profile_comparison_add_right _ _ _ _ h_loc_4310 h_loc_21929]
  have h_loc_18051 : profile_comparison sc.n (a + b) b = profile_comparison sc.n a b + profile_comparison sc.n b b := by
    rw [IntegralEstimates.profile_comparison_comm, IntegralEstimates.profile_comparison_add_right _ _ _ _ h_loc_16996 h_loc_11020, IntegralEstimates.profile_comparison_comm sc.n b a]
  have rational_valuation_condition_holds : profile_comparison sc.n (a + b) (a + b) =
      profile_comparison sc.n a a + 2 * profile_comparison sc.n a b + profile_comparison sc.n b b := by
    rw [IntegralEstimates.profile_comparison_add_right _ _ _ _ h_loc_8530 extended_coordinate_function, h_loc_12819, h_loc_18051]
    ring
  have h1 := midpoint_approximation_comparison hQ h_loc_21966 hT h_arg_127 h_arg_14195 h_arg_13689 h_arg_10096 ha hb hX
  have h2 := midpoint_approximation_comparison hQ h_loc_21966 hT h_arg_2472 h_arg_127 h_arg_433 h_arg_1540 hab ha hX
  have h3 := midpoint_approximation_comparison hQ h_loc_21966 hT h_arg_2472 h_arg_14195 h_arg_8815 h_arg_199 hab hb hX
  rw [h_loc_12819] at h2
  rw [h_loc_18051] at h3
  have n1 := ha.norm_sq_eq_step_sum X hX
  have power_growth_estimate_of_le_pow := hb.norm_sq_eq_step_sum X hX
  have polynomial_bound_by_sixth_power := hab.norm_sq_eq_step_sum X hX
  rw [rational_valuation_condition_holds] at polynomial_bound_by_sixth_power
  have key := IntegralEstimates.bilinear_error_estimate (u := h_arg_12272.Y X) (v := h_loc_3898.Y X) (z := h_arg_2521.Y X) (η := 1 / sc.T)
    (δ := neg_mul_error_bound sc 2 ^ 2 / 100) (A := profile_comparison sc.n a a) (B := profile_comparison sc.n b b) (C := profile_comparison sc.n a b)
    (by linarith [(abs_le.mp n1).2]) (by linarith [(abs_le.mp power_growth_estimate_of_le_pow).2]) (by linarith [(abs_le.mp polynomial_bound_by_sixth_power).2])
    (by linarith [(abs_le.mp h1).2]) (by linarith [(abs_le.mp h2).1]) (by linarith [(abs_le.mp h3).1])
  have continuous_matrix_eq_2 : (10 : ℝ) ^ 18 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_loc_8855 : 0 < sc.T := by linarith [show (0 : ℝ) < 10 ^ 18 by positivity]
  have hu0 : 0 < sc.T ^ (-(1 / 9 : ℝ)) := Real.rpow_pos_of_pos h_loc_8855 _
  have h_le_6657 : (sc.T ^ (-(1 / 9 : ℝ))) ^ 9 = 1 / sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_loc_8855.le]
    norm_num [Real.rpow_neg_one]
  have intertwine_transformed_operator : neg_mul_error_bound sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by
    unfold neg_mul_error_bound
    norm_num
  have hu1 : sc.T ^ (-(1 / 9 : ℝ)) ≤ 1 / 100 := by
    refine (pow_le_pow_iff_left₀ hu0.le (by norm_num) (by norm_num : (9 : ℕ) ≠ 0)).1 ?_
    rw [h_le_6657, div_le_iff₀ h_loc_8855]
    nlinarith
  have hsq : dist (h_arg_12272.Y X ⊞₂ h_loc_3898.Y X) (h_arg_2521.Y X) ^ 2 ≤ neg_mul_error_bound sc 2 ^ 2 := by
    refine key.trans ?_
    rw [← h_le_6657, intertwine_transformed_operator]
    set u := sc.T ^ (-(1 / 9 : ℝ))
    have h7 : u ^ 7 ≤ 1 / 100 :=
      le_trans (pow_le_of_le_one hu0.le (by linarith) (by norm_num)) hu1
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith [mul_le_mul_of_nonneg_left h7 hu2]
  exact (pow_le_pow_iff_left₀ dist_nonneg (by rw [intertwine_transformed_operator]; positivity) two_ne_zero).1 hsq

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
