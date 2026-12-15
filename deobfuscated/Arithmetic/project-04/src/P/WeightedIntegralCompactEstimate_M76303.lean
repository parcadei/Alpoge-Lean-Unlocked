import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.DifferentiableCurve

variable {n : ℕ}

theorem ae_strongly_measurable_block_derivative {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {f : Space_1 n → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {v : Space_1 n → Space_1 n} (wed_100 : AEStronglyMeasurable v (volume.restrict Ω)) :
    AEStronglyMeasurable (fun y => mem_weight_subgroup_of_block_diagonal f y (v y)) (volume.restrict Ω) := by
  have h1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ f y) Ω := hf.fderiv_of_isOpen h_mem_2487 (WithTop.coe_le_coe.2 le_top)
  have h2 : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ f) y) Ω := h1.continuousOn_fderiv_of_isOpen h_mem_2487 le_rfl
  have hD := h2.aestronglyMeasurable (μ := volume) h_mem_2487.measurableSet
  have hc1 : Continuous (fun p : (Space_1 n →L[ℝ] Space_1 n →L[ℝ] ℝ) × Space_1 n => p.1 p.2 p.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  have nor_101 : Continuous (fun p : (Space_1 n →L[ℝ] Space_1 n →L[ℝ] ℝ) × Space_1 n => p.1 (I • p.2) (I • p.2)) :=
    (continuous_fst.clm_apply (continuous_snd.const_smul I)).clm_apply (continuous_snd.const_smul I)
  exact ((hc1.add nor_101).div_const 4).comp_aestronglyMeasurable (hD.prodMk wed_100)

theorem norm_direction_le_one (j : Fin n) : ‖(drop_nonpos_of_zero_direction j : Space_1 n)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = j
  · subst h; simp [drop_nonpos_of_zero_direction]
  · simp [drop_nonpos_of_zero_direction, h]

theorem fderiv_complex_of_real_1 {f : Space_1 n → ℝ} {y : Space_1 n} (hf : DifferentiableAt ℝ f y) :
    fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
  (ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).fderiv

theorem norm_intertwiner_le_fderiv_mul {f : Space_1 n → ℝ} {y : Space_1 n} (hf : DifferentiableAt ℝ f y) (v : Space_1 n) :
    ‖exists_real_invertible_intertwiner (fun z => (f z : ℂ)) y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  have h1 : ‖fderiv ℝ f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := (fderiv ℝ f y).le_opNorm v
  have h2 : ‖fderiv ℝ f y (I • v)‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
    simpa [norm_smul] using (fderiv ℝ f y).le_opNorm (I • v)
  simp only [exists_real_invertible_intertwiner, fderiv_complex_of_real_1 hf, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  rw [norm_div]
  have h3 := norm_sub_le ((fderiv ℝ f y v : ℂ)) (I * (fderiv ℝ f y (I • v) : ℂ))
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real] at h3
  simp only [Complex.norm_ofNat]
  linarith

theorem norm_directional_derivative_le_fderiv_mul {f : Space_1 n → ℝ} {y : Space_1 n} (hf : DifferentiableAt ℝ f y) (v : Space_1 n) :
    ‖directional_derivative (fun z => (f z : ℂ)) y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  have h1 : ‖fderiv ℝ f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := (fderiv ℝ f y).le_opNorm v
  have h2 : ‖fderiv ℝ f y (I • v)‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
    simpa [norm_smul] using (fderiv ℝ f y).le_opNorm (I • v)
  simp only [directional_derivative, fderiv_complex_of_real_1 hf, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  rw [norm_div]
  have h3 := norm_add_le ((fderiv ℝ f y v : ℂ)) (I * (fderiv ℝ f y (I • v) : ℂ))
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real] at h3
  simp only [Complex.norm_ofNat]
  linarith

theorem norm_sum_mul_sq_le (a c : Fin n → ℂ) : ‖∑ j, a j * c j‖ ^ 2 ≤ exists_bounded_radical_certificate a * exists_bounded_radical_certificate c := by
  unfold exists_bounded_radical_certificate
  calc ‖∑ j, a j * c j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖c j‖) ^ 2 := by
        gcongr; exact (norm_sum_le _ _).trans (by simp)
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem norm_sub_sq_le_1 (a c : ℂ) : ‖a - c‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  nlinarith [norm_sub_le a c, norm_nonneg a, norm_nonneg c, norm_nonneg (a - c), sq_nonneg (‖a‖ - ‖c‖)]

theorem norm_sq_le_coordinate_bound (v : Space_1 n) (l : Fin n) : ‖v l‖ ^ 2 ≤ exists_bounded_radical_certificate v := by
  unfold exists_bounded_radical_certificate
  exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ l)

theorem integral_domination_on_support {Ω K : Set (Space_1 n)} (hK : IsCompact K)
    {f : Space_1 n → ℂ} (hf : AEStronglyMeasurable f (volume.restrict Ω)) (h0 : ∀ y ∉ K, f y = 0)
    {g : Space_1 n → ℝ} (hg0 : ∀ y, 0 ≤ g y) (hg : ∫⁻ y in Ω, ENNReal.ofReal (g y) ≠ ⊤) {M : ℝ}
    (hfg : ∀ y ∈ K, ‖f y‖ ≤ M * (g y + 1)) : Integrable f (volume.restrict Ω) := by
  refine ⟨hf, ?_⟩
  have hM : ∀ y, ‖f y‖ₑ ≤ ENNReal.ofReal M * (ENNReal.ofReal (g y) + K.indicator 1 y) := by
    intro y
    by_cases hy : y ∈ K
    · rw [← ofReal_norm, indicator_of_mem hy, Pi.one_apply, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (hg0 y) zero_le_one, ← ENNReal.ofReal_mul' (by linarith [hg0 y])]
      exact ENNReal.ofReal_le_ofReal (hfg y hy)
    · simp [h0 y hy]
  have h_le_6180 : MeasurableSet K := hK.measurableSet
  calc ∫⁻ y, ‖f y‖ₑ ∂(volume.restrict Ω) ≤ ∫⁻ y in Ω, ENNReal.ofReal M *
        (ENNReal.ofReal (g y) + K.indicator 1 y) := lintegral_mono hM
    _ = ENNReal.ofReal M * ((∫⁻ y in Ω, ENNReal.ofReal (g y)) + (volume.restrict Ω) K) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_right' _ ((measurable_one.indicator h_le_6180).aemeasurable), lintegral_indicator_one h_le_6180]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hg.lt_top,
        (Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top⟩)

theorem weighted_integral_compact_estimate {Ω K : Set (Space_1 n)} (h_measurable_35 : MeasurableSet Ω) (hK : IsCompact K)
    (h_subset_14 : K ⊆ Ω) {a c : Space_1 n → ℂ} {w : Space_1 n → ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hw : ContinuousOn w Ω) (hg : ∫⁻ y in Ω, ENNReal.ofReal (‖a y‖ ^ 2 * Real.exp (-w y)) ≠ ⊤)
    (hc : ContinuousOn c Ω) (hc0 : ∀ y ∉ K, c y = 0) : Integrable (fun y => a y * c y) (volume.restrict Ω) := by
  obtain ⟨has_scaled_derivative_denominators, h_loc_4856⟩ := hK.exists_bound_of_continuousOn (hc.mono h_subset_14)
  obtain ⟨coordinate_product_multilinear, h_loc_21970⟩ := hK.exists_bound_of_continuousOn ((Real.continuous_exp.comp_continuousOn hw).mono h_subset_14)
  refine integral_domination_on_support hK (ha.mul (hc.aestronglyMeasurable h_measurable_35)) (fun y hy => by simp [hc0 y hy])
    (g := fun y => ‖a y‖ ^ 2 * Real.exp (-w y)) (fun y => by positivity) hg
    (M := max has_scaled_derivative_denominators 0 * max coordinate_product_multilinear 1) (fun y hy => ?_)
  have h1 : ‖c y‖ ≤ max has_scaled_derivative_denominators 0 := (h_loc_4856 y hy).trans (le_max_left _ _)
  have h2 : Real.exp (w y) ≤ max coordinate_product_multilinear 1 := by
    have := h_loc_21970 y hy
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
    exact this.trans (le_max_left _ _)
  have h3 : ‖a y‖ ≤ ‖a y‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖a y‖ - 1), norm_nonneg (a y)]
  have h4 : ‖a y‖ ^ 2 = ‖a y‖ ^ 2 * Real.exp (-w y) * Real.exp (w y) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  have hg0 : 0 ≤ ‖a y‖ ^ 2 * Real.exp (-w y) := by positivity
  have hM1 : 1 ≤ max coordinate_product_multilinear 1 := le_max_right _ _
  have analytic_geometry : 0 ≤ max has_scaled_derivative_denominators 0 := le_max_right _ _
  rw [norm_mul]
  have h5 : ‖a y‖ ≤ ‖a y‖ ^ 2 * Real.exp (-w y) * max coordinate_product_multilinear 1 + 1 := by
    calc ‖a y‖ ≤ ‖a y‖ ^ 2 + 1 := h3
      _ = ‖a y‖ ^ 2 * Real.exp (-w y) * Real.exp (w y) + 1 := by rw [← h4]
      _ ≤ _ := by gcongr
  calc ‖a y‖ * ‖c y‖ ≤ (‖a y‖ ^ 2 * Real.exp (-w y) * max coordinate_product_multilinear 1 + 1) * max has_scaled_derivative_denominators 0 :=
        mul_le_mul h5 h1 (norm_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hM1 analytic_geometry, mul_nonneg analytic_geometry hg0]

theorem fderiv_eq_zero_of_not_mem_tsupport {f : Space_1 n → ℂ} {y : Space_1 n} (hy : y ∉ tsupport f) :
    fderiv ℝ f y = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hy
  rw [hy.fderiv_eq]; simp

end w_arith.Hyperbolic_1.DifferentiableCurve
