import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.AnalyticAtMvPolynomialEval_M73561
import P.HomogeneousLinearCombination_M25726
import P.UnitSphereAnalyticBound_M55185
import P.RadicalBoundPosOfUnit_M48417
import P.RadicalBoundPosOfUnit_M16823
import P.RadicalBoundPosOfUnit_M90815
import P.RadicalBoundPosOfUnit_M97333
import P.IntegrableOnUnitBall_M30166
import P.ContDiffRadicalCertificate_M37545

noncomputable section

open MeasureTheory Metric Set

namespace w_arith.Hyperbolic_1

open MultivariatePolynomialMeasure PolynomialSpaceCoordinates PolynomialMeasurability PolynomialCones AnalyticDerivative_7 AnalyticDifferential_1 SmoothHomogeneousForms
  AnalyticPolynomial_1 AnalyticLocalContinuity AnalyticMeasure AnalyticRegularity

private theorem lattice_weight_sum_nonneg_1 {N : ℕ} (X : ℂ → Space_1 N) : 0 ≤ lattice_weight_sum X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

theorem integral_comparison : existence_hypothesis_1 := by
  intro hL hG h_loc_12706 h_loc_18719 _ h_loc_18029 h_arg_4990 h_loc_21774 N n C δ φ hφ
  obtain ⟨R, e, σ, c, hc⟩ := h_arg_4990 N n C δ φ hφ
  obtain ⟨β, h_le_1699, hβ⟩ := exists_uniform_growth_exponent_1 h_loc_12706 h_loc_18719 h_loc_21774 hc
  obtain ⟨A₀, hA₀⟩ := weighted_norm_unit_bound h_loc_18719 C.toCone σ c
  obtain ⟨A₁, hA₁⟩ := exists_uniform_analytic_matrix_bound hL σ hc.1 c h_le_1699
  refine ⟨max A₀ A₁, fun T => ?_⟩
  obtain ⟨T', hT'⟩ := exists_uniform_analytic_bound (C := C.toCone) hL hG σ c β T
  refine ⟨T', fun X B L hX hX1 => ?_⟩
  obtain ⟨han, hpd⟩ := analytic_frame_estimate hc hX hX1
  obtain ⟨U, h_analytic_47, dif_105, h_subset_144⟩ := h_loc_18029 n (polynomial_pairing_matrix σ c L X) han hpd
  obtain ⟨hframe, h_loc_16330⟩ := analytic_cone_estimate_3 h_loc_18719 hc hX hX1 h_analytic_47 dif_105 h_subset_144
  have hσ := homogeneous_system_pointwise_condition h_loc_18719 hc
  have hcmp := analytic_family_composition_estimate (C := C.toCone) hL hG h_loc_12706 hβ hX hX1
    (fun z hz => complex_frame_estimate h_loc_18719 hc hX hz) h_analytic_47 dif_105 h_subset_144
  refine ⟨frame_index_map U B, hT' X B L U hX hX1 h_analytic_47 h_subset_144 hcmp, hframe, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h_loc_16330 z hz
    refine ⟨h1, ?_, h2⟩
    rw [cone_tangent_frame_analytic c hσ h_loc_18719 hX.1 (sphere_subset_closedBall hz) (h_subset_144 z hz)]
    exact (hA₀ _ (hX.1 z (sphere_subset_closedBall hz)).1.1 (hX1 z hz)).trans (le_max_left _ _)
  · have h_le_3549 := unit_sphere_analytic_bound hL hG h_loc_12706 hX.2.1.1 (fun z hz => (hX.1 z hz).1.1.1) hX1
    refine (analytic_family_transformation hG c hX h_analytic_47
      (fun z hz => cone_polynomial_coordinate_estimate c hσ h_loc_18719 hX.1 (ball_subset_closedBall hz)
        (hcmp z (ball_subset_closedBall hz)))
      (fun z hz => ?_)).trans ?_
    · rw [hX1 z hz, one_pow, one_mul,
        cone_tangent_frame_analytic c hσ h_loc_18719 hX.1 (sphere_subset_closedBall hz) (h_subset_144 z hz)]
    · refine (hA₁ X hX.2.1.1 fun z hz => ⟨(hX.1 z hz).1.1.1, h_le_3549 z hz⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [lattice_weight_sum_nonneg_1 X])

end w_arith.Hyperbolic_1
