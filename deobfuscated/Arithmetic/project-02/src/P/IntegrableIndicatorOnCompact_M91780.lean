import P.ScaledKernelZeroOfLeDist_M03557

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.DifferentiableMap_1
open w_arith.Hyperbolic_1.CompactSupportBounds
variable {n : ℕ}

private theorem integrable_indicator_on_compact {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {u : Space_1 n → ℂ}
    (hu : LocallyIntegrableOn u Ω) {K : Set (Space_1 n)} (hK : IsCompact K) (h_subset_14 : K ⊆ Ω) :
    IntegrableOn (Ω.indicator u) K := by
  rw [IntegrableOn, integrable_indicator_iff h_mem_2487.measurableSet, IntegrableOn,
    Measure.restrict_restrict h_mem_2487.measurableSet, inter_eq_right.2 h_subset_14]
  exact hu.integrableOn_compact_subset h_subset_14 hK

private theorem measurable_indicator_of_locally_integrable {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {u : Space_1 n → ℂ}
    (hu : LocallyIntegrableOn u Ω) : AEStronglyMeasurable (Ω.indicator u) volume :=
  (aestronglyMeasurable_indicator_iff h_mem_2487.measurableSet).2 hu.aestronglyMeasurable

theorem integrable_cutoff_kernel {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) {Ω : Set (Space_1 n)}
    (h_mem_2487 : IsOpen Ω) {u : Space_1 n → ℂ} (hu : LocallyIntegrableOn u Ω) {s : ℝ} (hs : 0 < s) {y : Space_1 n}
    (hy : closedBall y s ⊆ Ω) : Integrable fun x => scaled_kernel ρ s y x • Ω.indicator u x := by
  have hK := (integrable_indicator_on_compact h_mem_2487 hu (isCompact_closedBall y s) hy).continuousOn_smul
    ((continuous_scaled_kernel hρ s).comp (Continuous.prodMk_right y)).continuousOn (isCompact_closedBall y s)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hK
  intro x hx
  by_contra hxb
  rw [mem_closedBall, not_le] at hxb
  exact hx (by simp [scaled_kernel_zero_of_le_dist hρ hs hxb.le])

theorem compact_support_scaled_kernel {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) {Ω : Set (Space_1 n)}
    (h_mem_2487 : IsOpen Ω) {u : Space_1 n → ℂ} (hu : LocallyIntegrableOn u Ω) {s : ℝ} (hs : 0 < s)
    {φ : Space_1 n → ℝ} (hφ : Continuous φ) (h_surj_15 : HasCompactSupport φ) (h_arg_7240 : cthickening s (tsupport φ) ⊆ Ω) :
    ∫ z, φ z • weighted_transform ρ s (Ω.indicator u) z =
      ∫ x, (∫ z, φ z * scaled_kernel ρ s z x) • Ω.indicator u x := by
  set K := tsupport φ
  set L := cthickening s K
  have hL : IsCompact L := h_surj_15.isCompact.cthickening
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support h_surj_15
  obtain ⟨C, hC⟩ := scaled_kernel_bounded_above hρ s
  have hg : Integrable (fun x => ‖L.indicator (Ω.indicator u) x‖) :=
    ((integrable_indicator_iff hL.measurableSet).2
      (integrable_indicator_on_compact h_mem_2487 hu hL h_arg_7240)).norm
  have hf : Integrable (K.indicator fun _ => M * C) :=
    (integrable_indicator_iff h_surj_15.isCompact.measurableSet).2
      (integrableOn_const h_surj_15.isCompact.measure_lt_top.ne)
  have hint : Integrable (Function.uncurry fun z x => (φ z * scaled_kernel ρ s z x) • Ω.indicator u x)
      (volume.prod volume) := by
    refine (hf.mul_prod hg).mono' ?_ (Eventually.of_forall fun p => ?_)
    · show AEStronglyMeasurable (fun p : Space_1 n × Space_1 n =>
        (φ p.1 * scaled_kernel ρ s p.1 p.2) • Ω.indicator u p.2) (volume.prod volume)
      exact (((hφ.comp continuous_fst).mul (continuous_scaled_kernel hρ s)).aestronglyMeasurable).smul
        (measurable_indicator_of_locally_integrable h_mem_2487 hu).comp_snd
    · obtain ⟨z, x⟩ := p
      simp only [Function.uncurry_apply_pair]
      by_cases hz : z ∈ K
      · by_cases hx : dist x z < s
        · have hxL : x ∈ L := mem_cthickening_of_dist_le x z s K hz hx.le
          have h0 : 0 ≤ scaled_kernel ρ s z x := scaled_kernel_nonneg hρ s z x
          rw [indicator_of_mem hz, indicator_of_mem hxL, norm_smul, norm_mul, Real.norm_of_nonneg h0]
          gcongr
          · exact (norm_nonneg _).trans (hM z)
          · exact hM z
          · exact hC z x
        · rw [scaled_kernel_zero_of_le_dist hρ hs (not_lt.1 hx)]
          simp only [mul_zero, zero_smul, norm_zero]
          have first_period_eq : 0 ≤ M := (norm_nonneg _).trans (hM z)
          have analytic_geometry : 0 ≤ C := (scaled_kernel_nonneg hρ s z z).trans (hC z z)
          exact mul_nonneg (indicator_nonneg (fun _ _ => mul_nonneg first_period_eq analytic_geometry) _) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hz]
        simp only [zero_mul, zero_smul, norm_zero]
        rw [indicator_of_notMem hz, zero_mul]
  calc ∫ z, φ z • weighted_transform ρ s (Ω.indicator u) z
        = ∫ z, ∫ x, (φ z * scaled_kernel ρ s z x) • Ω.indicator u x := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [weighted_transform, ← integral_smul, smul_smul]
    _ = ∫ x, ∫ z, (φ z * scaled_kernel ρ s z x) • Ω.indicator u x := integral_integral_swap hint
    _ = ∫ x, (∫ z, φ z * scaled_kernel ρ s z x) • Ω.indicator u x := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          exact integral_smul_const _ _

private theorem complex_differentiable_of_basis {g : Space_1 n → ℂ} {L : Space_1 n →L[ℝ] ℂ}
    {y : Space_1 n} (hg : HasFDerivAt g L y) (hL : ∀ j, L (I • drop_nonpos_of_zero_direction j) = I * L (drop_nonpos_of_zero_direction j)) :
    DifferentiableAt ℂ g y := by
  let L' : Space_1 n →L[ℂ] ℂ := ∑ j, L (drop_nonpos_of_zero_direction j) • ContinuousLinearMap.proj j
  have h_loc_24748 : ∀ v : Space_1 n, L v = ∑ j, v j * L (drop_nonpos_of_zero_direction j) := by
    intro v
    have wed_100 : v = ∑ j, ((v j).re • drop_nonpos_of_zero_direction j + (v j).im • (I • drop_nonpos_of_zero_direction j)) := by
      ext k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, drop_nonpos_of_zero_direction]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    conv_lhs => rw [wed_100]
    simp only [map_sum, map_add, map_smul, hL]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im (v j)]
    ring
  have hres : L'.restrictScalars ℝ = L := by
    ext v
    simp [L', h_loc_24748 v, mul_comm]
  exact (hasFDerivAt_of_restrictScalars ℝ hg hres).differentiableAt

theorem scaled_kernel_of_weak_derivative {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) {Ω : Set (Space_1 n)}
    (h_mem_2487 : IsOpen Ω) {u : Space_1 n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h_loc_12464 : ∀ θ, analytic_on_domain_1 Ω θ → ∀ j, ∫ y in Ω, u y * directional_derivative θ y (drop_nonpos_of_zero_direction j) = 0) {s : ℝ} (hs : 0 < s)
    {y : Space_1 n} (hy : closedBall y s ⊆ Ω) : DifferentiableAt ℂ (weighted_transform ρ s (Ω.indicator u)) y := by
  obtain ⟨δ, hδ, h_loc_15609⟩ := (isCompact_closedBall y s).exists_cthickening_subset_open h_mem_2487 hy
  rw [cthickening_closedBall hδ.le hs.le] at h_loc_15609
  set L := closedBall y (δ + s) with h_loc_21268
  have hL : IsCompact L := isCompact_closedBall y _
  have h_le_6177 : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  have h_loc_11599 : Differentiable ℝ ρ := hρ.1.differentiable (by simp)
  have h_loc_19504 : Continuous (fderiv ℝ ρ) := hρ.1.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := h_loc_19504.bounded_above_of_compact_support (h_le_6177.fderiv (𝕜 := ℝ))
  set c : ℝ := (s ^ (2 * n))⁻¹ with hc
  set D : Space_1 n → Space_1 n → Space_1 n →L[ℝ] ℝ := fun w x =>
    c • (fderiv ℝ ρ (s⁻¹ • (x - w))).comp (s⁻¹ • ContinuousLinearMap.id ℝ (Space_1 n)) with hD
  have hne_103 : ∀ w x, HasFDerivAt (fun x => scaled_kernel ρ s w x) (D w x) x := by
    intro w x
    exact ((h_loc_11599 _).hasFDerivAt.comp x (((hasFDerivAt_id x).sub_const w).const_smul s⁻¹)).const_mul c
  have h_le_1648 : ∀ w x, HasFDerivAt (fun w => scaled_kernel ρ s w x) (-D w x) w := by
    intro w x
    have := ((h_loc_11599 _).hasFDerivAt.comp w (((hasFDerivAt_id w).const_sub x).const_smul s⁻¹)).const_mul c
    convert this using 1
    · ext v
      rfl
    · ext v
      simp [hD, Pi.smul_apply]
  have h_le_8606 : ∀ w x, s ≤ dist x w → D w x = 0 := by
    intro w x hwx
    have hnot : s⁻¹ • (x - w) ∉ tsupport ρ := by
      intro hmem
      have h1 := hρ.2.2.1 hmem
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), ← dist_eq_norm] at h1
      have : 1 ≤ s⁻¹ * dist x w := by
        rw [le_inv_mul_iff₀ hs]
        simpa using hwx
      linarith
    have : fderiv ℝ ρ (s⁻¹ • (x - w)) = 0 :=
      Function.notMem_support.1 fun h => hnot (support_fderiv_subset ℝ h)
    simp [hD, this]
  set ConvexCoordinateChart : ℝ := |c| * (B * |s⁻¹|)
  have h_le_3096 : ∀ w x, ‖D w x‖ ≤ ConvexCoordinateChart := by
    intro w x
    simp only [hD]
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul (hB _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hB 0))
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  have h_loc_15828 : Integrable (fun x => ‖L.indicator (Ω.indicator u) x‖) :=
    ((integrable_indicator_iff hL.measurableSet).2
      (integrable_indicator_on_compact h_mem_2487 hu hL h_loc_15609)).norm
  have hum := measurable_indicator_of_locally_integrable h_mem_2487 hu
  have h_loc_1476 : ∀ w, Continuous fun x => D w x := by
    intro w
    exact ((h_loc_19504.comp ((continuous_id.sub continuous_const).const_smul s⁻¹)).clm_comp
      continuous_const).const_smul c
  set F' : Space_1 n → Space_1 n → Space_1 n →L[ℝ] ℂ := fun w x => (-D w x).smulRight (Ω.indicator u x)
  have h_measurable_60 : ∀ w, AEStronglyMeasurable (F' w) volume := by
    intro w
    have hg : Continuous (Function.uncurry fun (A : Space_1 n →L[ℝ] ℝ) (z : ℂ) => A.smulRight z) :=
      (ContinuousLinearMap.smulRightL ℝ (Space_1 n) ℂ).continuous₂
    exact hg.comp_aestronglyMeasurable₂ (h_loc_1476 w).neg.aestronglyMeasurable hum
  have hbound : ∀ x, ∀ w ∈ ball y δ, ‖F' w x‖ ≤ ConvexCoordinateChart * ‖L.indicator (Ω.indicator u) x‖ := by
    intro x w hw
    simp only [F', ContinuousLinearMap.norm_smulRight_apply, norm_neg]
    by_cases hx : dist x w < s
    · have hxL : x ∈ L := by
        rw [h_loc_21268, mem_closedBall]
        rw [mem_ball] at hw
        linarith [dist_triangle x w y]
      rw [indicator_of_mem hxL]
      gcongr
      exact h_le_3096 w x
    · rw [h_le_8606 w x (not_lt.1 hx), norm_zero, zero_mul]
      exact mul_nonneg ((norm_nonneg _).trans (h_le_3096 w x)) (norm_nonneg _)
  have h_integrable_4 : Integrable (F' y) :=
    (h_loc_15828.const_mul ConvexCoordinateChart).mono' (h_measurable_60 y)
      (Eventually.of_forall fun x => hbound x y (mem_ball_self hδ))
  have hderiv : HasFDerivAt (weighted_transform ρ s (Ω.indicator u)) (∫ x, F' y x) y := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds y hδ)
      (Eventually.of_forall fun w => ?_) (integrable_cutoff_kernel hρ h_mem_2487 hu hs hy)
      (h_measurable_60 y) (Eventually.of_forall hbound) (h_loc_15828.const_mul ConvexCoordinateChart)
      (Eventually.of_forall fun x w _ => (h_le_1648 w x).smul_const _)
    exact ((continuous_scaled_kernel hρ s).comp (Continuous.prodMk_right w)).aestronglyMeasurable.smul hum
  refine complex_differentiable_of_basis hderiv fun j => ?_
  set θ : Space_1 n → ℂ := fun x => ((scaled_kernel ρ s y x : ℝ) : ℂ) with hθ
  have hfd : ∀ x, fderiv ℝ θ x = Complex.ofRealCLM.comp (D y x) := fun x =>
    (Complex.ofRealCLM.hasFDerivAt.comp x (hne_103 y x)).fderiv
  have hsupp : tsupport θ ⊆ closedBall y s := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra hxb
    rw [mem_closedBall, not_le] at hxb
    exact hx (by simp [hθ, scaled_kernel_zero_of_le_dist hρ hs hxb.le])
  have h_loc_3318 : analytic_on_domain_1 Ω θ := by
    refine ⟨?_, IsCompact.of_isClosed_subset (isCompact_closedBall y s) (isClosed_tsupport θ) hsupp,
      hsupp.trans hy⟩
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (hρ.1.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)))
  have hw := h_loc_12464 θ h_loc_3318 j
  rw [← integral_indicator h_mem_2487.measurableSet] at hw
  simp_rw [indicator_mul_left, directional_derivative, hfd] at hw
  have hav : ∀ v, Integrable fun x => Ω.indicator u x * ((D y x v : ℝ) : ℂ) := by
    intro v
    refine (h_integrable_4.apply_continuousLinearMap v).neg.congr (Eventually.of_forall fun x => ?_)
    simp [F', Complex.real_smul, mul_comm]
  have h_loc_24748 : ∀ v, (∫ x, F' y x) v = -∫ x, Ω.indicator u x * ((D y x v : ℝ) : ℂ) := by
    intro v
    rw [ContinuousLinearMap.integral_apply h_integrable_4, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [F', Complex.real_smul, mul_comm]
  have hsplit : (fun x => Ω.indicator u x *
      (((Complex.ofRealCLM.comp (D y x)) (drop_nonpos_of_zero_direction j) + I * (Complex.ofRealCLM.comp (D y x)) (I • drop_nonpos_of_zero_direction j)) / 2)) =
      fun x => (1 / 2 : ℂ) * (Ω.indicator u x * ((D y x (drop_nonpos_of_zero_direction j) : ℝ) : ℂ)) +
        (I / 2) * (Ω.indicator u x * ((D y x (I • drop_nonpos_of_zero_direction j) : ℝ) : ℂ)) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    ring
  rw [hsplit, integral_add ((hav _).const_mul _) ((hav _).const_mul _), integral_const_mul,
    integral_const_mul] at hw
  rw [h_loc_24748, h_loc_24748]
  linear_combination (2 * I) * hw - (∫ x, Ω.indicator u x * ((D y x (I • drop_nonpos_of_zero_direction j) : ℝ) : ℂ)) * Complex.I_sq

end w_arith.Hyperbolic_1.DifferentiableMap_1
