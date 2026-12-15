import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.ExistsEmbeddingTensorRetraction_M73876
import P.ExistsUniformGrowthExponent_M39692
import P.RadicalBoundPosOfUnit_M98416
import P.SpecializationTransformSection_M85828
import P.RadicalBoundPosOfUnit_M22764
import P.RadicalBoundPosOfUnit_M07366
import P.RadicalBoundPosOfUnit_M28956
import P.ContDiffRadicalCertificate_M78725
import P.RadicalBoundPosOfUnit_M16823
import P.IntegrableOnUnitBall_M30166
import P.UnitSphereAnalyticBound_M55185

noncomputable section

open MeasureTheory Metric Set

namespace w_arith.Hyperbolic_1.Log_1

open HyperbolicPolynomials

variable {N : ℕ}

private theorem lattice_weight_sum_nonneg_1 (X : ℂ → Space_1 N) : 0 ≤ lattice_weight_sum X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

theorem base_condition_holds_4 : differential_condition_of_theta_table := by
  intro hL hG h_loc_12706 h_loc_18719 h_loc_18029 h_loc_21774 hPL _ h_arg_4990 N n C δ φ hφ
  obtain ⟨h, hc⟩ := h_arg_4990 N n C δ φ hφ
  obtain ⟨β, h_le_1699, hβ⟩ := AnalyticMeasurability_1.exists_uniform_growth_exponent_1 h_loc_12706 h_loc_18719 h_loc_21774 hc
  obtain ⟨A₀, hA₀⟩ := PolynomialCones.weighted_norm_unit_bound h_loc_18719 C.toCone C.field h
  obtain ⟨A₁, hA₁⟩ := SmoothHomogeneousForms.exists_uniform_analytic_matrix_bound hL C.field C.degrees.1 h h_le_1699
  refine ⟨max A₀ A₁, fun T => ?_⟩
  obtain ⟨T', hT'⟩ := AnalyticDerivativeSeries.exists_uniform_analytic_threshold hL hG C.toPair h β T
  refine ⟨T', fun X c L hX hX1 => ?_⟩
  obtain ⟨han, hpd⟩ := AnalyticMap_1.analytic_family_bound_of_differentiability h_loc_18719 hc hX
  obtain ⟨U, h_analytic_47, dif_105, h_subset_144⟩ := h_loc_18029 n (polynomial_pairing_matrix C.value h L X) han
    fun z hz => hpd z (sphere_subset_closedBall hz)
  obtain ⟨hbasis, h_loc_16330⟩ := PolynomialUnivariateView.polynomial_family_bound_of_derivative hPL hc hX hX1 dif_105 h_subset_144
  have hcmp := LogarithmicDerivatives.analytic_family_composition_estimate hL hG h_loc_12706 hβ hX hX1 hpd h_analytic_47 dif_105 h_subset_144
  refine ⟨transform_section_component U c, hT' X c L U hX hX1 h_analytic_47 h_subset_144 hcmp, hbasis, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h_loc_16330 z hz
    refine ⟨h1, ?_, h2⟩
    rw [PolynomialVariables_4.cone_tangent_frame_analytic hPL hX (sphere_subset_closedBall hz) (h_subset_144 z hz)]
    exact (hA₀ _ (hX.1 z (sphere_subset_closedBall hz)).1 (hX1 z hz)).trans (le_max_left _ _)
  · have h_le_3549 := AnalyticRegularity.unit_sphere_analytic_bound hL hG h_loc_12706 hX.2.1.1 (fun z hz => (hX.1 z hz).1.1) hX1
    refine (AnalyticDifferentiation_4.analytic_family_transformation hG h hX h_analytic_47
      (fun z hz => PolynomialVariables_4.cone_polynomial_coordinate_estimate hPL hX (ball_subset_closedBall hz)
        (hcmp z (ball_subset_closedBall hz)))
      (fun z hz => ?_)).trans ?_
    · rw [hX1 z hz, one_pow, one_mul,
        PolynomialVariables_4.cone_tangent_frame_analytic hPL hX (sphere_subset_closedBall hz) (h_subset_144 z hz)]
    · refine (hA₁ X hX.2.1.1 fun z hz => ⟨(hX.1 z hz).1.1, h_le_3549 z hz⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [lattice_weight_sum_nonneg_1 X])

end w_arith.Hyperbolic_1.Log_1
