import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.AnalyticNormBounds

variable {N n : ℕ}

private lemma quadratic_value_smul_eq_sq_mul (c : ℂ) (v : Space_1 N) : exists_bounded_radical_certificate (c • v) = ‖c‖ ^ 2 * exists_bounded_radical_certificate v := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma vector_bound_nonneg (v : Space_1 N) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma radical_ne_zero_1 {v : Space_1 N} (wed_100 : v ≠ 0) : exists_bounded_radical_certificate v ≠ 0 := by
  intro h
  apply wed_100
  funext i
  have h0 : ∀ j ∈ Finset.univ, 0 ≤ ‖v j‖ ^ 2 := fun j _ => by positivity
  have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h i (Finset.mem_univ i)
  simpa using this

private lemma continuous_complex_coordinate_function : Continuous (exists_bounded_radical_certificate : Space_1 N → ℝ) := by
  unfold exists_bounded_radical_certificate
  fun_prop

private lemma continuous_inner_product_bound : Continuous (fun B : Fin (n + 1) → Space_1 N => sum_100 B) := by
  unfold sum_100
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

private lemma complex_curve_bound_smul (hF : DifferentialExactnessHypotheses) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ)
    (hφ : field_point_condition φ) (X : ℂ → Space_1 N) (hX : C.local_series_growth X) (c : ℂ) (hc : c ≠ 0) :
    C.complex_curve_bound δ φ (fun z => c • X z) = C.complex_curve_bound δ φ X := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  unfold ConeMatrixWitness.complex_curve_bound
  refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
  have hd : DifferentiableAt ℂ X z := hX.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have h := ((hb (X z) (hX.2 z hz)).2 (deriv X z)).2.2 c 0 hc
  simp only [zero_smul, add_zero] at h
  have has_deriv_at_radial_eval : deriv (fun z => c • X z) z = c • deriv X z := (hd.hasDerivAt.const_smul c).deriv
  simp only [has_deriv_at_radial_eval, h]

private lemma exists_normalized_adjoint_curve (hC : analytic_section_differentiability_condition) (C : ConeMatrixWitness N n) (x : Space_1 N) (X : ℂ → Space_1 N)
    (hX : C.BoundedAdjointLattice x X) : ∃ c : ℂ, c ≠ 0 ∧ C.BoundedAdjointLattice x (fun z => c • X z) ∧ c • X 0 = x := by
  obtain ⟨hdisc, ⟨c0, hc0⟩, hint⟩ := hX
  have h_loc_24386 : X 0 ∈ C.homogeneous_system_of_integral_extension := hdisc.2 0 (mem_ball_self one_pos)
  have h_le_6229 : c0 ≠ 0 := by
    rintro rfl
    exact h_loc_24386.1 (by simpa using hc0)
  have hcx : c0⁻¹ • X 0 = x := by rw [hc0, smul_smul, inv_mul_cancel₀ h_le_6229, one_smul]
  refine ⟨c0⁻¹, inv_ne_zero h_le_6229, ⟨⟨hdisc.1.const_smul c0⁻¹, fun z hz => ?_⟩, ⟨1, by rw [one_smul]; exact hcx⟩, ?_⟩,
    hcx⟩
  · exact (((hC N n C.toCone).2.2 (X z) (hdisc.2 z hz)).1 c0⁻¹ (inv_ne_zero h_le_6229)).1
  · refine hint.congr_fun (fun z hz => ?_) measurableSet_ball
    have hd : DifferentiableAt ℂ X z := hdisc.1.differentiableAt (isOpen_ball.mem_nhds hz)
    have has_deriv_at_radial_eval : deriv (fun z => c0⁻¹ • X z) z = c0⁻¹ • deriv X z := (hd.hasDerivAt.const_smul c0⁻¹).deriv
    simp only [has_deriv_at_radial_eval, quadratic_value_smul_eq_sq_mul]
    rw [mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (inv_ne_zero h_le_6229)))]

private lemma meromorphic_unit_at_cusp_dilate (X : ℂ → Space_1 N) (hX : DifferentiableOn ℂ X (ball 0 1)) (r : ℝ)
    (hr : r ∈ Ioo (0 : ℝ) 1) : IsMeromorphicUnitAtCusp (fun z => X (r * z)) := by
  have hmaps : MapsTo (fun z : ℂ => (r : ℂ) * z) (ball (0 : ℂ) r⁻¹) (ball 0 1) := by
    intro z hz
    simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1] at hz ⊢
    calc r * ‖z‖ < r * r⁻¹ := by gcongr; exact hr.1
      _ = 1 := mul_inv_cancel₀ hr.1.ne'
  have hd : DifferentiableOn ℂ (fun z => X (r * z)) (ball 0 r⁻¹) :=
    hX.comp (differentiableOn_id.const_mul _) hmaps
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 r⁻¹ := closedBall_subset_ball ((one_lt_inv₀ hr.1).2 hr.2)
  refine ⟨hd.continuousOn.mono hsub, hd.mono (ball_subset_closedBall.trans hsub), ?_⟩
  have h_diff_20 : DifferentiableOn ℂ (deriv fun z => X (r * z)) (ball 0 r⁻¹) := hd.deriv isOpen_ball
  have hc : ContinuousOn (fun z => ‖deriv (fun z => X (r * z)) z‖ ^ 2) (closedBall 0 1) :=
    ((h_diff_20.continuousOn.mono hsub).norm).pow 2
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma analytic_on_nhd_fin_cons {s : Set ℂ} (W : ℂ → Space_1 N) (B : ℂ → Fin n → Space_1 N)
    (hW : AnalyticOnNhd ℂ W s) (hB : AnalyticOnNhd ℂ B s) :
    AnalyticOnNhd ℂ (fun z => (Fin.cons (W z) (B z) : Fin (n + 1) → Space_1 N)) s := by
  intro z hz
  rw [analyticAt_pi_iff]
  intro i
  induction i using Fin.cases with
  | zero => simpa using hW z hz
  | succ j => simpa using analyticAt_pi_iff.1 (hB z hz) j

private lemma continuous_on_frame (hG : PrimeFamilyEstimates) (C : Cone N n) (δ : ℝ) (ψ : Space_1 N → ℝ)
    (hψ : ContinuousOn ψ {0}ᶜ) (W : ℂ → Space_1 N) (B : ℂ → Fin (n + 1) → Space_1 N) (s : Set ℂ)
    (hW : ContinuousOn W s) (hB : ContinuousOn B s) (hfr : ∀ z ∈ s, C.IntegralDifferentialBasis (W z) (B z)) :
    ContinuousOn (fun z => box_approximation_bound δ ψ (W z) (B z)) s := by
  have hpos : ∀ z ∈ s, sum_100 (B z) ≠ 0 := fun z hz =>
    (((hG N (n + 1)).1 (B z)).2.1.2 (hfr z hz).2.2).ne'
  have eva_108 : ∀ z ∈ s, W z ≠ 0 := fun z hz => (hfr z hz).1.1
  unfold box_approximation_bound
  refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
  · exact continuousOn_const.mul ((continuous_inner_product_bound.comp_continuousOn hB).log hpos)
  · exact continuousOn_const.mul
      ((continuous_complex_coordinate_function.comp_continuousOn hW).log fun z hz => radical_ne_zero_1 (eva_108 z hz))
  · exact hψ.comp hW fun z hz => eva_108 z hz

theorem complex_curve_bound_lower (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) (hF : DifferentialExactnessHypotheses)
    (hD : curve_bound_dilation_estimate) (hT : local_section_analytic_differential_condition) (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (hφ : field_point_condition φ)
    (x : Space_1 N) (hL : C.integer_parameter_condition δ x) :
    ∃ A, ∀ X, C.BoundedAdjointLattice x X → -A ≤ C.complex_curve_bound δ φ X := by
  obtain ⟨exists_preimage_of_mem_degree_zero, h_ne_zero_861⟩ := hL
  have local_measure_eq := hF N n C δ φ hφ
  obtain ⟨h_le_2240, h_loc_4172⟩ := local_measure_eq.2.1
  obtain ⟨hecke_transform, h_loc_15673⟩ := hD N n C δ φ hφ
  refine ⟨exists_preimage_of_mem_degree_zero + 2 * h_le_2240, fun X hX => ?_⟩
  obtain ⟨c, hc, hX', hc0⟩ := exists_normalized_adjoint_curve hC C x X hX
  rw [← complex_curve_bound_smul hF C δ φ hφ X hX.1 c hc]
  set Y : ℂ → Space_1 N := fun z => c • X z with h_loc_21456
  have key : ∀ r ∈ Ioo (0 : ℝ) 1, -(exists_preimage_of_mem_degree_zero + 2 * h_le_2240) ≤ C.complex_curve_bound δ φ (fun z => Y (↑(r * r) * z)) := by
    intro r hr
    have h_loc_6922 := meromorphic_unit_at_cusp_dilate Y hX'.1.1 r hr
    have h_mem_351 : ∀ z ∈ closedBall (0 : ℂ) 1, Y (↑r * z) ∈ C.homogeneous_system_of_integral_extension := by
      intro z hz
      refine hX'.1.2 _ ?_
      simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1]
      simp only [mem_closedBall, dist_zero_right] at hz
      nlinarith [hr.1, hr.2, norm_nonneg z]
    obtain ⟨T, hT'⟩ := hT N n C.toCone _ h_loc_6922 h_mem_351
    obtain ⟨B, L, h_le_6850⟩ := hT' r hr
    have h_loc_24996 : (fun z : ℂ => Y (↑(r * r) * z)) = fun z => (fun z => Y (↑r * z)) (↑r * z) := by
      funext z
      simp only [Complex.ofReal_mul, mul_assoc]
    rw [← h_loc_24996] at h_le_6850
    set W : ℂ → Space_1 N := fun z => Y (↑(r * r) * z) with h_loc_14994
    set ProductCoordinateModel : ℂ → Fin (n + 1) → Space_1 N := fun z => Fin.cons (W z) (B z) with h_arg_7764
    have h_analytic_53 : AnalyticOnNhd ℂ W (closedBall 0 1) := h_le_6850.2.1.1
    have hBf : AnalyticOnNhd ℂ ProductCoordinateModel (closedBall 0 1) := analytic_on_nhd_fin_cons W B h_analytic_53 h_le_6850.2.2.1.1
    have h_loc_12983 : ∀ z ∈ closedBall (0 : ℂ) 1, C.IntegralDifferentialBasis (W z) (ProductCoordinateModel z) := fun z hz => (h_le_6850.1 z hz).1
    have h_ne_zero_699 : W 0 = x := by
      show Y (↑(r * r) * 0) = x
      rw [mul_zero]
      exact hc0
    have hei_109 := h_ne_zero_861 W ProductCoordinateModel h_analytic_53 hBf h_ne_zero_699 h_loc_12983
    have hchar := local_measure_eq.2.2.2 W ProductCoordinateModel h_analytic_53 hBf h_loc_12983
    have h_cont_42 : ContinuousOn W (closedBall 0 1) := h_analytic_53.continuousOn
    have hBc : ContinuousOn ProductCoordinateModel (closedBall 0 1) := hBf.continuousOn
    have hp0 : CircleIntegrable (fun z => box_approximation_bound δ 0 (W z) (ProductCoordinateModel z)) 0 1 :=
      ((continuous_on_frame hG C.toCone δ 0 continuousOn_const W ProductCoordinateModel _ h_cont_42 hBc h_loc_12983).mono
        sphere_subset_closedBall).circleIntegrable zero_le_one
    have eva_108 : ∀ z ∈ closedBall (0 : ℂ) 1, W z ≠ 0 := fun z hz => (h_loc_12983 z hz).1.1
    have hφc : CircleIntegrable (fun z => φ (W z)) 0 1 :=
      ((hφ.1.continuousOn.comp h_cont_42 fun z hz => eva_108 z hz).mono sphere_subset_closedBall).circleIntegrable
        zero_le_one
    have hsplit : (fun z => box_approximation_bound δ φ (W z) (ProductCoordinateModel z)) = fun z => box_approximation_bound δ 0 (W z) (ProductCoordinateModel z) + φ (W z) := by
      funext z
      simp only [box_approximation_bound, Pi.zero_apply, add_zero]
    have h_loc_454 : box_approximation_bound δ φ (W 0) (ProductCoordinateModel 0) = box_approximation_bound δ 0 (W 0) (ProductCoordinateModel 0) + φ (W 0) := by
      simp only [box_approximation_bound, Pi.zero_apply, add_zero]
    rw [hchar, hsplit, Real.circleAverage_fun_add hp0 hφc, h_loc_454]
    have h_le_3566 : -h_le_2240 ≤ Real.circleAverage (fun z => φ (W z)) 0 1 := by
      calc -h_le_2240 = Real.circleAverage (fun _ => -h_le_2240) 0 1 := (Real.circleAverage_const _ _ _).symm
        _ ≤ _ := by
          refine Real.circleAverage_mono (circleIntegrable_const _ _ _) hφc fun z hz => ?_
          rw [abs_one] at hz
          exact (abs_le.1 (h_loc_4172 (W z) (h_loc_12983 z (sphere_subset_closedBall hz)).1).1).1
    have h_le_170 : φ (W 0) ≤ h_le_2240 := (abs_le.1 (h_loc_4172 (W 0) (h_loc_12983 0 (mem_closedBall_self zero_le_one)).1).1).2
    rw [h_ne_zero_699] at h_le_170 ⊢
    linarith
  have hE : 0 ≤ lattice_weight_sum Y := setIntegral_nonneg measurableSet_ball fun z _ =>
    div_nonneg (vector_bound_nonneg _) (vector_bound_nonneg _)
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  set K : ℝ := |hecke_transform| * lattice_weight_sum Y with hK
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg _) hE
  set t : ℝ := θ / (2 * (K + 1)) with ht
  have h_lt_269 : 0 < t := div_pos hθ (by linarith)
  have h2t : 2 * t * (K + 1) = θ := by
    rw [ht]
    field_simp
  set r : ℝ := Real.exp (-t) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hs : r * r ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hr0 hr0, by nlinarith⟩
  have exh_100 : -Real.log (r * r) = 2 * t := by
    rw [Real.log_mul hr0.ne' hr0.ne', hr, Real.log_exp]
    ring
  have h_loc_23220 := (h_loc_15673 x Y hX' (r * r) hs).2.2
  rw [exh_100] at h_loc_23220
  have hk := key r ⟨hr0, hr1⟩
  have h_le_7069 : hecke_transform * lattice_weight_sum Y * (2 * t) ≤ K * (2 * t) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hE) (by linarith)
  have h_le_1872 : K * (2 * t) ≤ θ := by nlinarith
  have habs := (abs_sub_le_iff.1 h_loc_23220).2
  linarith

end w_arith.Hyperbolic_1.AnalyticNormBounds
