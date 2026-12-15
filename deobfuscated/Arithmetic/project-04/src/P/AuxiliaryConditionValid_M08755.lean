import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.DualTangentFamilyEstimate_M54754
import P.RadicalBoundPosOfUnit_M72316
import P.HyperbolicBoundNonneg_M06713
import P.RadicalBoundPosOfUnit_M52068

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1

private lemma abs_linear_combination_le_1 {a κ q f l b : ℝ} (hf : 0 ≤ f) (hq : |q| ≤ b * f) (hl : |l| ≤ b * f) :
    |a * q - κ * f + l| ≤ (|b| + |a| * |b| + |κ|) * f := by
  have hb : b * f ≤ |b| * f := mul_le_mul_of_nonneg_right (le_abs_self b) hf
  have h1 : |a * q| ≤ |a| * (|b| * f) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq.trans hb) (abs_nonneg a)
  have h2 : |κ * f| = |κ| * f := by rw [abs_mul, abs_of_nonneg hf]
  calc |a * q - κ * f + l| ≤ |a * q| + |κ * f| + |l| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ |a| * (|b| * f) + |κ| * f + |b| * f := by rw [h2]; linarith
    _ = _ := by ring

theorem auxiliary_condition_valid : polynomial_elimination_auxiliary_condition := by
  intro hL hG h_loc_12706 h_loc_18719 N n C δ φ hφ
  refine ⟨⟨fun y => MeasureContinuity_8.regular_away_from_pole_criterion fun V => C.gram_form_eq_quadratic_of_sum δ φ y V, ?_, fun y hy => ?_⟩, ?_, fun X c z hX hc hB =>
    HyperbolicDifferentiation_1.analytic_matrix_estimate hL h_loc_12706 C δ hφ X c z hX hc hB, fun X c hX hc hB => ?_⟩
  · refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
    have h := fun V => MeasureContinuity_8.continuous_on_analytic_disk C δ hφ V
    unfold MeasureContinuity_8.regular_away_from_pole_criterion
    fun_prop (disch := assumption)
  · obtain ⟨A, hA, complex_function_pairing⟩ := MeasureContinuity_8.gram_form_eq_hermitian_potential hL h_loc_12706 C δ hφ hy
    have hq : Matrix.of (MeasureContinuity_8.regular_away_from_pole_criterion fun V => C.gram_form_eq_quadratic_of_sum δ φ y V) = A := by
      rw [← MeasureContinuity_8.recover_hermitian_matrix hA]; congr 2; funext V; exact complex_function_pairing V
    refine ⟨?_, fun V => ?_⟩
    · show (Matrix.of (MeasureContinuity_8.regular_away_from_pole_criterion fun V => C.gram_form_eq_quadratic_of_sum δ φ y V)).IsHermitian
      rw [hq]; exact hA
    · show C.gram_form_eq_quadratic_of_sum δ φ y V = exists_hermitian_quadratic_potential (Matrix.of (MeasureContinuity_8.regular_away_from_pole_criterion fun V => C.gram_form_eq_quadratic_of_sum δ φ y V)) V
      rw [hq, complex_function_pairing]
  · obtain ⟨b, hb⟩ := AnalyticExtension_2.exists_lipschitz_remainder hL h_loc_12706 h_loc_18719 C hφ
    set κ : ℝ := ((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ
    have h_ne_zero_1195 : b ≤ |b| + |1 + δ| * |b| + |κ| := by
      nlinarith [abs_nonneg (1 + δ), abs_nonneg b, abs_nonneg κ, le_abs_self b,
        mul_nonneg (abs_nonneg (1 + δ)) (abs_nonneg b)]
    refine ⟨|b| + |1 + δ| * |b| + |κ|, fun y hy => ?_⟩
    obtain ⟨h_loc_7993, hV⟩ := hb y hy
    refine ⟨h_loc_7993.trans h_ne_zero_1195, fun V => ⟨?_, ?_, fun c a hc => AnalyticExtension_2.gram_form_change_of_basis hL h_loc_12706 C δ hφ hy V hc a⟩⟩
    · have hf : 0 ≤ measurable_fiber_integral_sum y V := (((h_loc_12706 N 0).2 y hy.1).2 V).2.1
      exact abs_linear_combination_le_1 hf (hV V).1 (hV V).2
    · have hf : 0 ≤ measurable_fiber_integral_sum y V := (((h_loc_12706 N 0).2 y hy.1).2 V).2.1
      exact (hV V).2.trans (mul_le_mul_of_nonneg_right h_ne_zero_1195 hf)
  · have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => C.box_approximation_bound δ φ (X t) (c t)) z := fun z hz =>
      (HyperbolicDifferentiation_1.analytic_matrix_estimate hL h_loc_12706 C δ hφ X c z (hX z hz) (hc z hz)
        (AnalyticLimit.dual_tangent_family_estimate_1 h_loc_12706 C.toPair hX hc hB hz)).1
    rw [hG.1 _ hu, ConeMatrixWitness.complex_curve_bound]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [(HyperbolicDifferentiation_1.analytic_matrix_estimate hL h_loc_12706 C δ hφ X c z (hX z hz') (hc z hz')
        (AnalyticLimit.dual_tangent_family_estimate_1 h_loc_12706 C.toPair hX hc hB hz')).2]

end w_arith.Hyperbolic_1.Log_1
