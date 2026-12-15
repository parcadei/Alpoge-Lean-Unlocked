import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.HyperbolicBoundNonneg_M39576
import P.RadicalBoundPosOfUnit_M08374
import P.AnalyticLiftOnClosedBall_M34036
import P.RadicalBoundPosOfUnit_M48976

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1

theorem auxiliary_condition_valid : polynomial_elimination_auxiliary_condition := by
  intro hL hG h_loc_12706 h_loc_18719 N n C δ φ hφ
  refine ⟨⟨fun y => HyperbolicCoordinates.regular_away_from_pole_criterion fun V => C.gram_form_eq_quadratic_of_sum δ φ y V, ?_, fun y hy => ?_⟩, ?_, fun X B z hX hB hF =>
    AnalyticTaylorSeries_1.analytic_matrix_estimate hL h_loc_12706 C δ hφ X B z hX hB hF, fun X B hX hB hF => ?_⟩
  · refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
    have h := fun V => HyperbolicCoordinates.continuous_on_analytic_disk C δ hφ V
    unfold HyperbolicCoordinates.regular_away_from_pole_criterion
    fun_prop (disch := assumption)
  · obtain ⟨A, hA, complex_function_pairing⟩ := HyperbolicCoordinates.gram_form_eq_hermitian_potential hL h_loc_12706 C δ hφ hy
    have hq : Matrix.of (HyperbolicCoordinates.regular_away_from_pole_criterion fun V => C.gram_form_eq_quadratic_of_sum δ φ y V) = A := by
      rw [← HyperbolicCoordinates.recover_hermitian_matrix hA]; congr 2; funext V; exact complex_function_pairing V
    refine ⟨?_, fun V => ?_⟩
    · show (Matrix.of (HyperbolicCoordinates.regular_away_from_pole_criterion fun V => C.gram_form_eq_quadratic_of_sum δ φ y V)).IsHermitian
      rw [hq]; exact hA
    · show C.gram_form_eq_quadratic_of_sum δ φ y V = exists_hermitian_quadratic_potential (Matrix.of (HyperbolicCoordinates.regular_away_from_pole_criterion fun V => C.gram_form_eq_quadratic_of_sum δ φ y V)) V
      rw [hq, complex_function_pairing]
  · obtain ⟨b, hb⟩ := SmoothComplexFamilies.exists_lipschitz_remainder hL h_loc_12706 h_loc_18719 C hφ
    have h_ne_zero_1195 : b ≤ |b| + |1 + δ| * |b| + |(n : ℝ) + 1 - δ| := by
      nlinarith [abs_nonneg (1 + δ), abs_nonneg b, abs_nonneg ((n : ℝ) + 1 - δ), le_abs_self b,
        mul_nonneg (abs_nonneg (1 + δ)) (abs_nonneg b)]
    refine ⟨|b| + |1 + δ| * |b| + |(n : ℝ) + 1 - δ|, fun y hy => ?_⟩
    obtain ⟨h_loc_7993, hV⟩ := hb y hy
    refine ⟨h_loc_7993.trans h_ne_zero_1195, fun V => ⟨?_, ?_, fun c a hc => SmoothComplexFamilies.gram_form_change_of_basis hL h_loc_12706 C δ hφ hy V hc a⟩⟩
    · obtain ⟨hK, hl⟩ := hV V
      have hf : 0 ≤ measurable_fiber_integral_sum y V := (((h_loc_12706 N 0).2 y hy.1).2 V).2.1
      unfold ConeMatrixWitness.gram_form_eq_quadratic_of_sum
      calc |(1 + δ) * exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span y)) V - ((n : ℝ) + 1 - δ) * measurable_fiber_integral_sum y V + mem_weight_subgroup_of_block_diagonal φ y V|
          ≤ |1 + δ| * |exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span y)) V| + |(n : ℝ) + 1 - δ| * measurable_fiber_integral_sum y V + |mem_weight_subgroup_of_block_diagonal φ y V| := by
            have h1 := abs_add_le ((1 + δ) * exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span y)) V - ((n : ℝ) + 1 - δ) * measurable_fiber_integral_sum y V)
              (mem_weight_subgroup_of_block_diagonal φ y V)
            have h2 := abs_sub ((1 + δ) * exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span y)) V) (((n : ℝ) + 1 - δ) * measurable_fiber_integral_sum y V)
            rw [abs_mul, abs_mul, abs_of_nonneg hf] at h2
            linarith
        _ ≤ |1 + δ| * (b * measurable_fiber_integral_sum y V) + |(n : ℝ) + 1 - δ| * measurable_fiber_integral_sum y V + b * measurable_fiber_integral_sum y V := by
            gcongr
        _ ≤ _ := by
            nlinarith [abs_nonneg (1 + δ), le_abs_self b, mul_nonneg (abs_nonneg (1 + δ)) hf,
              mul_le_mul_of_nonneg_left (le_abs_self b) (mul_nonneg (abs_nonneg (1 + δ)) hf)]
    · have hf : 0 ≤ measurable_fiber_integral_sum y V := (((h_loc_12706 N 0).2 y hy.1).2 V).2.1
      exact (hV V).2.trans (mul_le_mul_of_nonneg_right h_ne_zero_1195 hf)
  · have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => box_approximation_bound δ φ (X t) (B t)) z := fun z hz =>
      (AnalyticTaylorSeries_1.analytic_matrix_estimate hL h_loc_12706 C δ hφ X B z (hX z hz) (hB z hz)
        (AnalyticConeLimits.analytic_lift_on_closed_ball h_loc_12706 C.toCone hX hB hF hz)).1
    rw [hG.1 _ hu, ConeMatrixWitness.complex_curve_bound]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [(AnalyticTaylorSeries_1.analytic_matrix_estimate hL h_loc_12706 C δ hφ X B z (hX z hz') (hB z hz')
        (AnalyticConeLimits.analytic_lift_on_closed_ball h_loc_12706 C.toCone hX hB hF hz')).2]

end w_arith.Hyperbolic_1
