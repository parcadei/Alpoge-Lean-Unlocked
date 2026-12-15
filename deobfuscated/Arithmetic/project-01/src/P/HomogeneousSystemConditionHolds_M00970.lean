import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.ExistsRelationNonzeroModResidue_M35822
import P.NormEvalLe_M44240
import P.OneSubInvertibleOfNormLtOne_M22560
import P.MulMemUnitInterval_M94221
import P.HasDerivAtPolynomialEval_M29032

namespace w_arith.Hyperbolic_1.Log_1

theorem homogeneous_system_condition_holds : homogeneous_system_condition_1 := by
  intro hC N n C T
  set T₁ : ℝ := |T| + 1 with hT₁
  have h_lt_103 : 0 < T₁ := by positivity
  obtain ⟨ρ, hρ, X, hX⟩ := support_coeff_mem_filtration.exists_polynomial_path_fixed_point C.field T₁ h_lt_103
  have han : ∀ (y : Space_1 N) (c : Space_1 C.R), ‖y‖ < T₁ → ‖c‖ < ρ → AnalyticAt ℂ X (y, c) :=
    fun y c hy hc => AnalyticDerivative_4.differentiability_of_path_fixed_point C.field T₁ ρ X hX y c hy hc
  obtain ⟨h_loc_8421, has_deriv_at_radial_eval⟩ := AnalyticContinuity_2.continuity_of_path_fixed_point C.field T₁ ρ hρ X hX han
  set one : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
  set E : Space_1 N × Space_1 C.R → Space_1 N := fun p l => X p l one with hE
  have h_loc_2006 : ∀ (y : Space_1 N) (c : Space_1 C.R), ‖y‖ < T₁ → ‖c‖ < ρ → AnalyticAt ℂ E (y, c) := by
    intro y c hy hc
    rw [analyticAt_pi_iff]
    intro l
    exact ((ContinuousMap.evalCLM ℂ one).comp (ContinuousLinearMap.proj l)).analyticAt _ |>.comp (han y c hy hc)
  refine ⟨ρ / 8, by positivity, E, fun y hy => ?_⟩
  have hy₁ : ‖y‖ < T₁ := by rw [hT₁]; linarith [le_abs_self T]
  have h_loc_1940 : E (y, 0) = y := h_loc_8421 y hy₁
  refine ⟨h_loc_1940, fun c => ?_, fun c hc => ?_⟩
  · have h1 := has_deriv_at_radial_eval y c 0 hy₁ (by simpa using half_pos hρ)
    have h2 : HasDerivAt (fun s : ℂ => E (y, s • c)) (fderiv ℂ E (y, 0) (0, (1 : ℂ) • c)) 0 := by
      have hd : HasFDerivAt E (fderiv ℂ E (y, 0)) (y, 0) :=
        ((h_loc_2006 y 0 hy₁ (by simpa using hρ)).differentiableAt).hasFDerivAt
      have hl : HasDerivAt (fun s : ℂ => (y, s • c)) ((0 : Space_1 N), (1 : ℂ) • c) 0 :=
        (hasDerivAt_const (0 : ℂ) y).prodMk ((hasDerivAt_id (0 : ℂ)).smul_const c)
      exact hd.comp_hasDerivAt_of_eq (x := (0 : ℂ)) hl (by simp)
    have h3 := h2.unique h1
    simp only [one_smul, zero_smul] at h3
    rw [h3]
    exact congrArg (fun z => coordinate_representation_binop C.field z c) (by simpa using h_loc_1940)
  · have h_le_4880 : ‖c‖ ≤ ρ / 8 := by simpa using hc
    have hc' : ‖c‖ < ρ := by linarith
    have hg : ∀ t ∈ Metric.ball (0    : ℂ) 3,
        HasDerivAt (fun t : ℂ => E (y, t • c)) (coordinate_representation_binop C.field (E (y, t • c)) c) t := by
      intro t ht
      have height_comparison_of_auxiliary_hypotheses : ‖t‖ < 3 := by simpa using ht
      have : ‖t • c‖ < ρ / 2 := by
        rw [norm_smul]
        calc ‖t‖ * ‖c‖ ≤ 3 * (ρ / 8) := by
              apply mul_le_mul height_comparison_of_auxiliary_hypotheses.le h_le_4880 (norm_nonneg _) (by norm_num)
          _ < ρ / 2 := by linarith
      exact has_deriv_at_radial_eval y c t hy₁ this
    have hg0 : E (y, (0 : ℂ) • c) = y := by simpa using h_loc_1940
    have hg1 : E (y, (1 : ℂ) • c) = E (y, c) := by simp
    refine ⟨h_loc_2006 y c hy₁ hc', fun exists_ad_nilpotent_eigenvector_of_row_pairings => ?_, fun combine_arithmetic_bounds => ?_⟩
    · have := PolynomialCurveDerivatives.map_one_mem_insert_zero hC C c (fun t : ℂ => E (y, t • c)) hg (by rw [hg0]; exact exists_ad_nilpotent_eigenvector_of_row_pairings)
      rwa [hg1] at this
    · have := PolynomialCurveDerivatives.solution_at_one_mem_insert_zero hC C c (fun t : ℂ => E (y, t • c)) hg (by rw [hg0]; exact combine_arithmetic_bounds)
      rwa [hg1] at this

end w_arith.Hyperbolic_1.Log_1
