import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.LaplacianNormSq_M00542
import P.NormDotProductLe_M65169
import P.ContinuousComplexCoordinateFunction_M80399
import P.CircleAverageComm_M26253
import P.CircleIntegrableCircleAverage_M98231

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open w_arith.Hyperbolic_1.DifferentialIntegration.polynomial_elimination_base_hypothesis

namespace w_arith.Hyperbolic_1


theorem base_hypothesis_holds_1 : polynomial_elimination_base_hypothesis := by
  intro hG h_loc_23519 intermediate_field_matrix_2 local_measure_eq h_le_3895 N n C δ φ ρ T hφ hρ η hη
  obtain ⟨ρ₁, h_le_7006, h_arg_9931, hfr⟩ := AnalyticTaylorSeries.exists_smooth_family_extension intermediate_field_matrix_2 h_le_3895 C.toCone ρ T hρ
  obtain ⟨s₀, hs₀, complex_function_pairing⟩ := HyperbolicDifferentiation.analytic_family_growth_estimate local_measure_eq C δ φ ρ T hφ hρ η hη
  have h_loc_7036 := (local_measure_eq N n C δ φ hφ).2.2.2
  have h_loc_1671 := (local_measure_eq N n C δ φ hφ).2.2.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min h_le_7006 hs₀)] with s hs
  intro X B L V Y hX hV hY
  obtain ⟨F, hF⟩ := hfr X B L V Y hX hV hY
  have hs0 : 0 < s := hs.1
  have h_lt_555 : s < ρ₁ := hs.2.trans_le (min_le_left _ _)
  have h_lt_279 : s < s₀ := hs.2.trans_le (min_le_right _ _)
  obtain ⟨W, R, -, h_loc_7534⟩ := hY.2
  have h_mem_543 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) :=
    fun t ht z hz => (hY.1 t (ball_subset_ball h_arg_9931 ht) z hz).1
  have h_mem_1528 : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = X 0 := fun t ht => (h_loc_7534 t (ball_subset_ball h_arg_9931 ht)).2.2.1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ₁ := mem_ball_self h_le_7006
  have hYX : ∀ z ∈ closedBall (0 : ℂ) 1, Y 0 z = X z := fun z hz => by
    simpa using (h_loc_7534 0 (ball_subset_ball h_arg_9931 h0)).2.1 z hz
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ → ℝ, P = fun t z => box_approximation_bound δ φ (Y t z) (F t z) := ⟨_, rfl⟩
  have hchar : ∀ t ∈ ball (0 : ℂ) ρ₁, C.complex_curve_bound δ φ (Y t) =
      Real.circleAverage (P t) 0 1 - box_approximation_bound δ φ (X 0) (F 0 0) := by
    intro t ht
    subst hP
    rw [h_loc_7036 (Y t) (F t) (fun z hz => (h_mem_543 t ht z hz).comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => ((hF t ht).1 z hz).1.comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => ((hF t ht).1 z hz).2), h_mem_1528 t ht, (hF t ht).2]
  have h_loc_19867 : C.complex_curve_bound δ φ X = Real.circleAverage (P 0) 0 1 - box_approximation_bound δ φ (X 0) (F 0 0) := by
    subst hP
    rw [h_loc_7036 X (F 0) hX.2.1.1 (fun z hz => ((hF 0 h0).1 z hz).1.comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => by rw [← hYX z hz]; exact ((hF 0 h0).1 z hz).2)]
    congr 1
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_one] at hz
    simp only [hYX z (sphere_subset_closedBall hz)]
  have h_mem_1940 : ∀ p ∈ closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1, p.1 ∈ ball (0 : ℂ) ρ₁ ∧ p.2 ∈ closedBall (0 : ℂ) 1 :=
    fun p hp => ⟨closedBall_subset_ball h_lt_555 hp.1, sphere_subset_closedBall hp.2⟩
  have hPc : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1) := by
    subst hP
    exact HyperbolicDifferentiation.continuous_on_frame h_loc_23519 C.toCone δ φ hφ _ Y F
      (fun p hp => (h_mem_543 p.1 (h_mem_1940 p hp).1 p.2 (h_mem_1940 p hp).2).continuousAt.continuousWithinAt)
      (fun p hp => ((hF p.1 (h_mem_1940 p hp).1).1 p.2 (h_mem_1940 p hp).2).1.continuousAt.continuousWithinAt)
      (fun p hp => ((hF p.1 (h_mem_1940 p hp).1).1 p.2 (h_mem_1940 p hp).2).2)
  have habs : |s| = s := abs_of_pos hs0
  have h_cont_77 : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (sphere (0 : ℂ) |s| ×ˢ sphere (0 : ℂ) 1) :=
    hPc.mono (prod_mono (by rw [habs]; exact sphere_subset_closedBall) le_rfl)
  obtain ⟨hint, hswap⟩ := MeasureContinuity_6.circle_average_comm P s h_cont_77
  have h_loc_6706 := MeasureContinuity_4.circle_integrable_circle_average P s h_cont_77
  have h_cont_60 : ContinuousOn (P 0) (sphere (0 : ℂ) 1) :=
    hPc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨mem_closedBall_self hs0.le, hz⟩)
  have h_loc_14728 := HyperbolicDifferentiation.continuous_on_gram_form local_measure_eq C δ φ T hφ X B L V hX hV
  have hK : EqOn (fun t => C.complex_curve_bound δ φ (Y t))
      (fun t => Real.circleAverage (P t) 0 1 - box_approximation_bound δ φ (X 0) (F 0 0)) (sphere (0 : ℂ) |s|) := by
    intro t ht
    rw [habs] at ht
    exact hchar t (sphere_subset_ball h_lt_555 ht)
  have h_integrable_37 : CircleIntegrable (fun t => Real.circleAverage (P t) 0 1 - box_approximation_bound δ φ (X 0) (F 0 0)) 0 s :=
    hint.sub (circleIntegrable_const _ _ _)
  refine ⟨(circleIntegrable_congr hK).2 h_integrable_37, ?_⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z ∈ sphere (0 : ℂ) |1|, Real.circleAverage (fun t => P t z) 0 s ≤
      P 0 z + s ^ 2 * (C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z) + η) := by
    intro z hz
    subst hP
    rw [abs_one] at hz
    have bounded_integral_weighted_coeff : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hmem : ∀ u ∈ closedBall (0 : ℂ) 1, (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁ := by
      intro u hu
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
      rw [mem_closedBall_zero_iff] at hu
      nlinarith
    have hopen : IsOpen {u : ℂ | (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁} :=
      isOpen_ball.preimage (continuous_const.mul continuous_id)
    have coefficient_linear_map_3 : ∀ u : ℂ, AnalyticAt ℂ (fun u : ℂ => ((s : ℂ) * u, z)) u := fun u => by fun_prop
    have h_mem_1021 : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => Y ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z)) (h_mem_543 _ (hmem u hu) z bounded_integral_weighted_coeff) (coefficient_linear_map_3 u)
    have h_mem_1520 : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => F ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => F p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z)) ((hF _ (hmem u hu)).1 z bounded_integral_weighted_coeff).1 (coefficient_linear_map_3 u)
    have h_mem_442 : ∀ u ∈ closedBall (0 : ℂ) 1, ∀ᶠ v in 𝓝 u,
        C.IntegralDifferentialBasis (Y ((s : ℂ) * v) z) (F ((s : ℂ) * v) z) := fun u hu =>
      Filter.eventually_of_mem (hopen.mem_nhds (hmem u hu)) fun v wed_100 => ((hF _ wed_100).1 z bounded_integral_weighted_coeff).2
    have blo_104 := ContinuousDerivative_7.circle_average_sub_le hG (fun u => box_approximation_bound δ φ (Y ((s : ℂ) * u) z) (F ((s : ℂ) * u) z)) (s ^ 2 * (C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z) + η))
      (fun u hu => (h_loc_1671 _ _ u (h_mem_1021 u hu) (h_mem_1520 u hu) (h_mem_442 u hu)).1) (by
        intro u hu
        have hu' : u ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hu
        rw [(h_loc_1671 _ _ u (h_mem_1021 u hu') (h_mem_1520 u hu') (h_mem_442 u hu')).2]
        have hd : deriv (fun u => Y ((s : ℂ) * u) z) u = (s : ℂ) • deriv (fun t => Y t z) ((s : ℂ) * u) :=
          deriv_comp_mul_left (f := fun t => Y t z) (c := (s : ℂ)) (x := u)
        rw [hd, Complex.coe_smul, HyperbolicDifferentiation.gram_form_real_smul]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        apply complex_function_pairing X B L V Y hX hV hY _ _ z hz
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
        rw [mem_ball_zero_iff] at hu
        nlinarith)
    rw [Real.circleAverage_eq_circleAverage_zero_one]
    simp only [mul_zero, add_zero] at blo_104 ⊢
    linarith
  have h_integrable_38 : CircleIntegrable (fun z => P 0 z + s ^ 2 * (C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z) + η)) 0 1 :=
    (h_cont_60.add (continuousOn_const.mul (h_loc_14728.add continuousOn_const))).circleIntegrable zero_le_one
  have hmono := Real.circleAverage_mono h_loc_6706 h_integrable_38 exists_ad_nilpotent_eigenvector_of_row_pairings
  have hsplit : Real.circleAverage (fun z => P 0 z + s ^ 2 * (C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z) + η)) 0 1 =
      Real.circleAverage (P 0) 0 1 + s ^ 2 * (Real.circleAverage (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z)) 0 1 + η) := by
    have hf1 : CircleIntegrable (P 0) 0 1 := h_cont_60.circleIntegrable zero_le_one
    have hf2 : CircleIntegrable (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z)) 0 1 := h_loc_14728.circleIntegrable zero_le_one
    rw [Real.circleAverage_fun_add (f₂ := fun z => s ^ 2 * (C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z) + η)) hf1
      ((continuousOn_const.mul (h_loc_14728.add continuousOn_const)).circleIntegrable zero_le_one)]
    congr 1
    have e : (fun z => s ^ 2 * (C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z) + η)) = fun z => s ^ 2 • (C.gram_form_eq_quadratic_of_sum δ φ (X z) (V z) + η) := rfl
    rw [e, Real.circleAverage_fun_smul, Real.circleAverage_fun_add hf2 (circleIntegrable_const η 0 1),
      Real.circleAverage_const, smul_eq_mul]
  rw [Real.circleAverage_congr_sphere hK, Real.circleAverage_fun_sub hint (circleIntegrable_const _ _ _),
    Real.circleAverage_const, hswap, h_loc_19867]
  linarith

end w_arith.Hyperbolic_1
