module
public import P.CoordinateDerivationEstimates_M49040
public import P.FiniteProjectiveSetEstimate_M92779
public import P.SwapIntegerIndices_M82098
public import P.CoordinateDerivationBound_M79310
public import P.ScaledDepthWeightLowerBound_M87147
public import P.IntegralCoordinateCompatibility_M26011
public import P.ResidueBilinearLowerBound_M71638
public import P.IndexLeOfCoeffNotDvd_M58795
public import P.WeightedMatrixConditionResidue_M40657
public import P.ControlledFiberMapComparison_M81450

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem h_arg_13865.single_depth_weight_nsmul {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {Λ : ThresholdIndexedPath K} {ζ ζ' : TranscendentalParameter Λ M} (n : ℕ) (hn : 0 < n)
    (f : OnePoint K → OnePoint K)
    (positive_matrix_family_data : ∀ s z, TranscendentalParameter.estimate_of_single_depth_weight s ((n : ℝ≥0) • z) ζ' = (n : ℝ) * TranscendentalParameter.estimate_of_single_depth_weight (f s) z ζ)
    {s s' : OnePoint K} (hs : f s = s') (z : M.F) (Lv : ℝ≥0) (m o : ℝ)
    (h : ((Lv / n : ℝ≥0) : ℝ) * m - o ≤ TranscendentalParameter.estimate_of_single_depth_weight s' ((Lv / n) • z) ζ) :
    (Lv : ℝ) * m - n * o ≤ TranscendentalParameter.estimate_of_single_depth_weight s (Lv • z) ζ' := by
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have hz : Lv • z = (n : ℝ≥0) • ((Lv / n) • z) := by rw [smul_smul, mul_div_cancel₀ _ hn']
  rw [hz, positive_matrix_family_data, hs]
  have form_nonneg_of_mem : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (n : ℝ) * ((Lv / n : ℝ≥0) : ℝ) = Lv := by
    rw [NNReal.coe_div, NNReal.coe_natCast]
    field_simp
  have h2 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h3 : (n : ℝ) * (((Lv / n : ℝ≥0) : ℝ) * m - o) = Lv * m - n * o := by
    rw [mul_sub, ← mul_assoc, hc]
  linarith

theorem h_arg_13865.log_one_add_le_sq_1 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) :
    Real.log (1 + h) ≤ T ^ 2 := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_le_5537 : 1 ≤ T ^ 62 := one_le_pow₀ pol_110
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 63 = T * T ^ 62 := by ring
    rw [this]; nlinarith
  have h2 : Real.log (1 + h) ≤ 63 * Real.log T := by
    have e : Real.log (T ^ 63) = 63 * Real.log T := by rw [Real.log_pow]; norm_num
    rw [← e]; exact Real.log_le_log (by linarith) h1
  have h3 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos (show 0 < T by linarith); linarith
  nlinarith

theorem h_arg_13865.le_of_quadratic_bounds {a Z : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ Z) (int_109 : 1 ≤ Z) : a ≤ Z := by
  nlinarith

theorem h_arg_13865.block_evaluation_bound {x AnalyticActionHypotheses is_compatible_lie_extension threshold_subspace_1 h_arg_6389 β θ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (map_zeta_ratio : 1 ≤ AnalyticActionHypotheses) (lie_103 : 0 ≤ is_compatible_lie_extension)
    (h_loc_10578 : 0 ≤ threshold_subspace_1) (hN : is_compatible_lie_extension ≤ AnalyticActionHypotheses) (hU : threshold_subspace_1 ≤ AnalyticActionHypotheses) (h_ne_zero_1056 : 0 < β) (h_mem_1336 : β ≤ h_arg_6389) (hθ : 0 ≤ θ) :
    x ^ 2 * (is_compatible_lie_extension + threshold_subspace_1) / 2 + 12 * (h_arg_6389 * (AnalyticActionHypotheses + 1) * x ^ 8 + 20 * AnalyticActionHypotheses ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * h_arg_6389) +
        2 * ((AnalyticActionHypotheses + 1) * x ^ 8) / x ^ 2 ≤ 10 ^ 6 * AnalyticActionHypotheses ^ (10 ^ 6 : ℝ) * (θ + x) ^ ((1 : ℝ) / 8) := by
  have ha0 : 0 < h_arg_6389 := by linarith
  have hxk : ∀ k : ℕ, k ≠ 0 → x ^ k ≤ x := fun k hk => pow_le_of_le_one hx0.le hx1 hk
  have h_loc_23581 : AnalyticActionHypotheses ≤ AnalyticActionHypotheses ^ 3 := le_self_pow₀ map_zeta_ratio (by norm_num)
  have t1 : x ^ 2 * (is_compatible_lie_extension + threshold_subspace_1) / 2 ≤ AnalyticActionHypotheses ^ 3 * x := by
    have h := mul_le_mul (hxk 2 (by norm_num)) (show is_compatible_lie_extension + threshold_subspace_1 ≤ 2 * AnalyticActionHypotheses by linarith) (by linarith) hx0.le
    nlinarith
  have t2 : 12 * (h_arg_6389 * (AnalyticActionHypotheses + 1) * x ^ 8 + 20 * AnalyticActionHypotheses ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * h_arg_6389) ≤
      12 * (AnalyticActionHypotheses + 1) * x ^ 4 + 240 * AnalyticActionHypotheses ^ 3 * x ^ 16 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 20 * AnalyticActionHypotheses ^ 3 * β * x ^ 20 ≤ 20 * AnalyticActionHypotheses ^ 3 * h_arg_6389 * x ^ 20 := by
      have := mul_le_mul_of_nonneg_left h_mem_1336 (by positivity : (0 : ℝ) ≤ 20 * AnalyticActionHypotheses ^ 3 * x ^ 20)
      linarith
    have e1 : (12 * (AnalyticActionHypotheses + 1) * x ^ 4 + 240 * AnalyticActionHypotheses ^ 3 * x ^ 16) * ((x ^ 2) ^ 2 * h_arg_6389) =
        12 * (h_arg_6389 * (AnalyticActionHypotheses + 1) * x ^ 8) + 12 * (20 * AnalyticActionHypotheses ^ 3 * h_arg_6389 * x ^ 20) := by ring
    rw [e1]
    linarith
  have matrix_submodule_bound_combined : 2 * ((AnalyticActionHypotheses + 1) * x ^ 8) / x ^ 2 = 2 * (AnalyticActionHypotheses + 1) * x ^ 6 := by
    rw [div_eq_iff (by positivity)]
    ring
  have evr_100 : 12 * (AnalyticActionHypotheses + 1) * x ^ 4 ≤ 24 * AnalyticActionHypotheses ^ 3 * x := by
    have := mul_le_mul (show AnalyticActionHypotheses + 1 ≤ 2 * AnalyticActionHypotheses ^ 3 by linarith) (hxk 4 (by norm_num)) (by positivity) (by linarith)
    linarith
  have blm_100 : 240 * AnalyticActionHypotheses ^ 3 * x ^ 16 ≤ 240 * AnalyticActionHypotheses ^ 3 * x := by
    have := mul_le_mul_of_nonneg_left (hxk 16 (by norm_num)) (by positivity : (0 : ℝ) ≤ 240 * AnalyticActionHypotheses ^ 3)
    linarith
  have def_100 : 2 * (AnalyticActionHypotheses + 1) * x ^ 6 ≤ 4 * AnalyticActionHypotheses ^ 3 * x := by
    have := mul_le_mul (show AnalyticActionHypotheses + 1 ≤ 2 * AnalyticActionHypotheses ^ 3 by linarith) (hxk 6 (by norm_num)) (by positivity) (by linarith)
    linarith
  have hsum : x ^ 2 * (is_compatible_lie_extension + threshold_subspace_1) / 2 + 12 * (h_arg_6389 * (AnalyticActionHypotheses + 1) * x ^ 8 + 20 * AnalyticActionHypotheses ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * h_arg_6389) +
      2 * ((AnalyticActionHypotheses + 1) * x ^ 8) / x ^ 2 ≤ 269 * AnalyticActionHypotheses ^ 3 * x := by
    rw [matrix_submodule_bound_combined]; linarith
  have c1 : x ≤ x ^ ((1 : ℝ) / 8) := by
    have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (show (1 : ℝ) / 8 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have c2 : x ^ ((1 : ℝ) / 8) ≤ (θ + x) ^ ((1 : ℝ) / 8) :=
    Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)
  have curve_point_vanishing_of_fiber_hypotheses : AnalyticActionHypotheses ^ 3 ≤ AnalyticActionHypotheses ^ (10 ^ 6 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le map_zeta_ratio (show (3 : ℝ) ≤ 10 ^ 6 by norm_num)
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have valuation_extension_of_approximation : 0 ≤ (θ + x) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (by linarith) _
  have curve_point_bound_of_auxiliary_bounds : 0 ≤ AnalyticActionHypotheses ^ 3 := by positivity
  have polynomial_reduction_of_finite_count : 269 * AnalyticActionHypotheses ^ 3 ≤ 10 ^ 6 * AnalyticActionHypotheses ^ (10 ^ 6 : ℝ) := by linarith
  have polynomial_criterion_of_valuation_bounds : 269 * AnalyticActionHypotheses ^ 3 * x ≤ 269 * AnalyticActionHypotheses ^ 3 * (θ + x) ^ ((1 : ℝ) / 8) :=
    mul_le_mul_of_nonneg_left (c1.trans c2) (by positivity)
  have polynomial_elimination_of_local_criteria := mul_le_mul_of_nonneg_right polynomial_reduction_of_finite_count valuation_extension_of_approximation
  linarith

end ExtendedRiemannHypothesis_1.GaloisAction
