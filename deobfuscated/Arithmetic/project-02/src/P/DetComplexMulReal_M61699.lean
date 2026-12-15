import P.ModelLiftingPrinciples_M49747

noncomputable section

open MeasureTheory Metric Real Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.DifferentialExactness

private theorem norm_pow_le_circle_average {f : ℂ → ℂ} {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 ρ)) :
    ‖f 0‖ ^ p ≤ circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ := by
  have h_loc_20819 : sphere (0 : ℂ) |ρ| ⊆ closedBall 0 ρ := by
    rw [abs_of_pos hρ]; exact sphere_subset_closedBall
  have hcont : ContinuousOn f (sphere (0 : ℂ) |ρ|) := hf.continuousOn.mono h_loc_20819
  have ten_101 : ContinuousOn (fun z ↦ ‖f z‖ ^ p) (sphere (0 : ℂ) |ρ|) :=
    hcont.norm.rpow_const fun _ _ ↦ Or.inr hp.le
  by_cases h0 : f 0 = 0
  · rw [h0, norm_zero, Real.zero_rpow hp.ne']
    exact circleAverage_nonneg_of_nonneg fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hf' : AnalyticOnNhd ℂ f (closedBall 0 |ρ|) := by rwa [abs_of_pos hρ]
  have exh_100 : Real.log ‖f 0‖ ≤ circleAverage (fun z ↦ Real.log ‖f z‖) 0 ρ := by
    rw [hf'.circleAverage_log_norm hρ.ne' h0]
    refine le_add_of_nonneg_left (finsum_nonneg fun u ↦ ?_)
    by_cases hu : u ∈ closedBall (0 : ℂ) |ρ|
    · refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf' u) ?_
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · apply Real.log_nonneg
        have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
        rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div hn]
        simpa [abs_of_pos hρ] using hu
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have house_zero_2 : f ⁻¹' {0}ᶜ ∈ Filter.codiscreteWithin (sphere (0 : ℂ) |ρ|) :=
    Filter.codiscreteWithin_mono h_loc_20819
      (hf.preimage_zero_mem_codiscreteWithin h0 (mem_closedBall_self hρ.le)
        (isConnected_closedBall hρ.le))
  have hI1 : CircleIntegrable (fun z ↦ Real.log ‖f z‖) 0 ρ :=
    MeromorphicOn.circleIntegrable_log_norm (hf.meromorphicOn.mono_set h_loc_20819)
  have key : ∀ ε > 0, ‖f 0‖ ^ p ≤ circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ + ε ^ p := by
    intro ε hε
    set m : ℂ → ℝ := fun z ↦ max ‖f z‖ ε with hm
    have h_lt_203 : ∀ z, 0 < m z := fun z ↦ lt_max_of_lt_right hε
    have h_cont_45 : ContinuousOn m (sphere (0 : ℂ) |ρ|) :=
      hcont.norm.sup continuousOn_const
    have h_le_4430 : ContinuousOn (fun z ↦ Real.log (m z)) (sphere (0 : ℂ) |ρ|) :=
      h_cont_45.log fun z _ ↦ (h_lt_203 z).ne'
    have hI2 : CircleIntegrable (fun z ↦ Real.log (m z)) 0 ρ := h_le_4430.circleIntegrable'
    set g : ℂ → ℝ := fun z ↦ if f z = 0 then Real.log (m z) else Real.log ‖f z‖ with hg
    have hfg : (fun z ↦ Real.log ‖f z‖) =ᶠ[Filter.codiscreteWithin (sphere (0 : ℂ) |ρ|)] g := by
      filter_upwards [house_zero_2] with z hz
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at hz
      simp [hg, hz]
    have h_integrable_83 : CircleIntegrable g 0 ρ := hI1.congr_codiscreteWithin hfg
    have hgm : ∀ z, g z ≤ Real.log (m z) := by
      intro z
      by_cases hz : f z = 0
      · simp [hg, hz]
      · simp only [hg, hz, ite_false]
        exact Real.log_le_log (norm_pos_iff.2 hz) (le_max_left _ _)
    set a := circleAverage (fun z ↦ p * Real.log (m z)) 0 ρ with ha
    have hla : p * Real.log ‖f 0‖ ≤ a := by
      have e : circleAverage (fun z ↦ p * Real.log (m z)) 0 ρ =
          p * circleAverage (fun z ↦ Real.log (m z)) 0 ρ := by
        simpa only [smul_eq_mul] using
          circleAverage_fun_smul (a := p) (f := fun z ↦ Real.log (m z)) (c := 0) (R := ρ)
      rw [ha, e]
      refine mul_le_mul_of_nonneg_left ?_ hp.le
      calc Real.log ‖f 0‖ ≤ circleAverage (fun z ↦ Real.log ‖f z‖) 0 ρ := exh_100
        _ = circleAverage g 0 ρ := circleAverage_congr_codiscreteWithin hfg hρ.ne'
        _ ≤ _ := circleAverage_mono h_integrable_83 hI2 fun z _ ↦ hgm z
    have imaginary_unit_cube : CircleIntegrable (fun z ↦ p * Real.log (m z)) 0 ρ :=
      (continuousOn_const.mul h_le_4430).circleIntegrable'
    have h_integrable_11 : CircleIntegrable (fun z ↦ Real.exp a * (p * Real.log (m z))) 0 ρ :=
      (continuousOn_const.mul (continuousOn_const.mul h_le_4430)).circleIntegrable'
    have h_loc_9696 : CircleIntegrable (fun z ↦ m z ^ p) 0 ρ :=
      (h_cont_45.rpow_const fun _ _ ↦ Or.inr hp.le).circleIntegrable'
    have htan : Real.exp a ≤ circleAverage (fun z ↦ m z ^ p) 0 ρ := by
      have coefficient_linear_map_3 : circleAverage (fun z ↦ Real.exp a * (1 - a) + Real.exp a * (p * Real.log (m z))) 0 ρ
          = Real.exp a := by
        have e : circleAverage (fun z ↦ Real.exp a * (p * Real.log (m z))) 0 ρ =
            Real.exp a * a := by
          simpa only [smul_eq_mul, ← ha] using circleAverage_fun_smul (a := Real.exp a)
            (f := fun z ↦ p * Real.log (m z)) (c := 0) (R := ρ)
        rw [circleAverage_fun_add (circleIntegrable_const _ _ _) h_integrable_11, circleAverage_const, e]
        ring
      rw [← coefficient_linear_map_3]
      refine circleAverage_mono (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_const.mul h_le_4430))).circleIntegrable' h_loc_9696
        fun z _ ↦ ?_
      have h1 := Real.add_one_le_exp (p * Real.log (m z) - a)
      have h2 : Real.exp a * Real.exp (p * Real.log (m z) - a) = m z ^ p := by
        rw [← Real.exp_add, add_sub_cancel, Real.rpow_def_of_pos (h_lt_203 z), mul_comm]
      rw [← h2]
      nlinarith [Real.exp_pos a]
    have hmax : circleAverage (fun z ↦ m z ^ p) 0 ρ ≤ circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ + ε ^ p := by
      rw [← circleAverage_const (ε ^ p) 0 ρ, ← circleAverage_fun_add ten_101.circleIntegrable'
        (circleIntegrable_const _ _ _)]
      refine circleAverage_mono h_loc_9696 (ten_101.circleIntegrable'.add (circleIntegrable_const _ _ _))
        fun z _ ↦ ?_
      have hn : 0 ≤ ‖f z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
      have he : 0 ≤ ε ^ p := Real.rpow_nonneg hε.le _
      rcases le_total ‖f z‖ ε with h | h
      · simp only [hm, max_eq_right h]; linarith
      · simp only [hm, max_eq_left h]; linarith
    calc ‖f 0‖ ^ p = Real.exp (p * Real.log ‖f 0‖) := by
          rw [Real.rpow_def_of_pos (norm_pos_iff.2 h0), mul_comm]
      _ ≤ Real.exp a := Real.exp_le_exp.2 hla
      _ ≤ _ := htan.trans hmax
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have := key (δ ^ p⁻¹) (Real.rpow_pos_of_pos hδ _)
  rwa [Real.rpow_inv_rpow hδ.le hp.ne'] at this

private lemma enorm_pow_le_circle_lintegral {f : ℂ → ℂ} {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 ρ)) :
    ENNReal.ofReal (2 * π) * ‖f 0‖ₑ ^ p ≤ ∫⁻ θ in Ioo (-π) π, ‖f (circleMap 0 ρ θ)‖ₑ ^ p := by
  have hc : Continuous fun θ ↦ ‖f (circleMap 0 ρ θ)‖ ^ p :=
    (hf.continuousOn.comp_continuous (continuous_circleMap 0 ρ)
      (fun θ ↦ circleMap_mem_closedBall 0 hρ.le θ)).norm.rpow_const (fun _ ↦ Or.inr hp.le)
  have he : ∀ z : ℂ, ‖z‖ₑ ^ p = ENNReal.ofReal (‖z‖ ^ p) := fun z ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal, ← ENNReal.ofReal_mul (by positivity)]
  · apply ENNReal.ofReal_le_ofReal
    have h1 : ∫ θ in Ioo (-π) π, ‖f (circleMap 0 ρ θ)‖ ^ p =
        ∫ θ in (-π)..π, ‖f (circleMap 0 ρ θ)‖ ^ p := by
      rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]
    have hper : Function.Periodic (fun θ ↦ ‖f (circleMap 0 ρ θ)‖ ^ p) (2 * π) :=
      fun θ ↦ by simp only [periodic_circleMap 0 ρ θ]
    have h2 := hper.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at h2
    rw [h1, h2]
    have h3 := norm_pow_le_circle_average hρ hp hf
    rw [circleAverage_def, smul_eq_mul] at h3
    have hpi : 0 < 2 * π := by positivity
    calc 2 * π * ‖f 0‖ ^ p ≤ 2 * π * ((2 * π)⁻¹ * ∫ θ in 0..2 * π, ‖f (circleMap 0 ρ θ)‖ ^ p) :=
          mul_le_mul_of_nonneg_left h3 hpi.le
      _ = _ := by field_simp
  · exact (hc.continuousOn.integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self
  · exact Filter.Eventually.of_forall fun θ ↦ by positivity

private lemma lintegral_radius {r : ℝ} (hr : 0 < r) :
    ∫⁻ ρ in Ioo 0 r, ENNReal.ofReal ρ = ENNReal.ofReal (r ^ 2 / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr.le, integral_id]
  · ring_nf
  · exact (continuous_id.continuousOn.integrableOn_Icc (a := 0) (b := r)).mono_set
      Ioo_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun x hx ↦ hx.1.le)

private theorem enorm_pow_le_disk_lintegral {f : ℂ → ℂ} {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 r)) :
    ‖f 0‖ₑ ^ p * ENNReal.ofReal (r ^ 2) ≤ ∫⁻ s in ball (0 : ℂ) r, ‖f s‖ₑ ^ p := by
  have ha : AnalyticOnNhd ℂ f (ball 0 r) := hf.analyticOnNhd isOpen_ball
  set F : ℂ → ENNReal := fun s ↦ ‖f s‖ₑ ^ p
  set C : ENNReal := ENNReal.ofReal (2 * π) * ‖f 0‖ₑ ^ p
  have hsymm : ∀ ρ θ : ℝ, Complex.polarCoord.symm (ρ, θ) = circleMap 0 ρ θ := fun ρ θ ↦ by
    simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have combine_arithmetic_bounds : ∀ ρ ∈ Ioo 0 r, ENNReal.ofReal ρ * C ≤
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * F (Complex.polarCoord.symm (ρ, θ)) := by
    intro ρ hρ
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    simp_rw [hsymm]
    exact enorm_pow_le_circle_lintegral hρ.1 hp (ha.mono (closedBall_subset_ball hρ.2))
  have hS : MeasurableSet (Ioo (0 : ℝ) r ×ˢ Ioo (-π) π) := measurableSet_Ioo.prod measurableSet_Ioo
  calc ‖f 0‖ₑ ^ p * ENNReal.ofReal (r ^ 2)
      ≤ C * ENNReal.ofReal (r ^ 2 / 2) := by
        rw [show C = ‖f 0‖ₑ ^ p * ENNReal.ofReal (2 * π) from mul_comm _ _, mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        nlinarith [pi_gt_three, sq_nonneg r]
    _ = ∫⁻ ρ in Ioo 0 r, ENNReal.ofReal ρ * C := by
        rw [lintegral_mul_const' _ _ (by simp [C, ENNReal.mul_eq_top, ENNReal.rpow_eq_top_iff, hp.le]),
          lintegral_radius hr, mul_comm]
    _ ≤ ∫⁻ ρ in Ioo 0 r, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * F (Complex.polarCoord.symm (ρ, θ)) :=
        setLIntegral_mono' measurableSet_Ioo combine_arithmetic_bounds
    _ ≤ ∫⁻ q in Ioo (0 : ℝ) r ×ˢ Ioo (-π) π, ENNReal.ofReal q.1 * F (Complex.polarCoord.symm q) := by
        have hsub : Ioo (0 : ℝ) r ×ˢ Ioo (-π) π ⊆ Complex.polarCoord.target := by
          rw [Complex.polarCoord_target]
          exact prod_mono (fun x hx ↦ hx.1) subset_rfl
        have hmaps : MapsTo Complex.polarCoord.symm (Ioo (0 : ℝ) r ×ˢ Ioo (-π) π) (ball 0 r) :=
          fun q hq ↦ by
            rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hq.1.1]
            exact hq.1.2
        have hFc : ContinuousOn F (ball 0 r) :=
          (ENNReal.continuous_rpow_const).comp_continuousOn hf.continuousOn.enorm
        have hG : AEMeasurable (fun q : ℝ × ℝ ↦ F (Complex.polarCoord.symm q))
            (volume.restrict (Ioo (0 : ℝ) r ×ˢ Ioo (-π) π)) :=
          (hFc.comp (Complex.polarCoord.continuousOn_symm.mono hsub) hmaps).aemeasurable hS
        have hm : AEMeasurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 * F (Complex.polarCoord.symm q))
            (volume.restrict (Ioo (0 : ℝ) r ×ˢ Ioo (-π) π)) :=
          (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable.mul hG
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm ⊢
        exact (lintegral_prod _ hm).ge
    _ ≤ ∫⁻ q in polarCoord.target,
          ENNReal.ofReal q.1 • (ball (0 : ℂ) r).indicator F (Complex.polarCoord.symm q) := by
        refine (setLIntegral_mono' hS fun q hq ↦ ?_).trans (lintegral_mono_set ?_)
        · have hmem : Complex.polarCoord.symm q ∈ ball (0 : ℂ) r := by
            rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hq.1.1]
            exact hq.1.2
          rw [indicator_of_mem hmem, smul_eq_mul]
        · rw [polarCoord_target]
          exact prod_mono (fun x hx ↦ hx.1) subset_rfl
    _ = ∫⁻ s in ball (0 : ℂ) r, F s := by
        rw [Complex.lintegral_comp_polarCoord_symm, lintegral_indicator measurableSet_ball]

private theorem exists_disjoint_injective_partition {φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hφ : DifferentiableOn ℂ φ U) :
    ∃ A : ℕ → Set ℂ, (∀ n, MeasurableSet (A n)) ∧ Pairwise (Function.onFun Disjoint A) ∧
      (∀ n, A n ⊆ U) ∧ (∀ n, Set.InjOn φ (A n)) ∧ {s ∈ U | deriv φ s ≠ 0} ⊆ ⋃ n, A n := by
  have hloc : ∀ x ∈ {s ∈ U | deriv φ s ≠ 0}, ∃ W : Set ℂ, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      Set.InjOn φ W := by
    rintro x ⟨hxU, hx⟩
    have hd : HasStrictDerivAt φ (deriv φ x) x :=
      ((hφ.contDiffOn (n := 1) hU).contDiffAt (hU.mem_nhds hxU)).hasStrictDerivAt one_ne_zero
    obtain ⟨W, h_loc_15165, h_loc_22970, hxW⟩ := _root_.mem_nhds_iff.1
      ((hd.eventually_left_inverse hx).and (hU.mem_nhds hxU))
    refine ⟨W, h_loc_22970, hxW, fun y hy ↦ (h_loc_15165 hy).2, fun y hy z hz hyz ↦ ?_⟩
    rw [← (h_loc_15165 hy).1, ← (h_loc_15165 hz).1, hyz]
  choose! W h_loc_22970 hxW hWU h_loc_25164 using hloc
  obtain ⟨t, htV, htc, h_ne_131⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := W) (s := {s ∈ U | deriv φ s ≠ 0})
    fun x hx ↦ mem_nhdsWithin_of_mem_nhds ((h_loc_22970 x hx).mem_nhds (hxW x hx))
  rcases t.eq_empty_or_nonempty with rfl | eva_108
  · refine ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, fun _ _ _ ↦ disjoint_bot_left,
      fun _ ↦ Set.empty_subset _, fun _ ↦ Set.injOn_empty _, ?_⟩
    simpa using h_ne_131
  obtain ⟨e, rfl⟩ := htc.exists_eq_range eva_108
  have he : ∀ n, e n ∈ {s ∈ U | deriv φ s ≠ 0} := fun n ↦ htV ⟨n, rfl⟩
  refine ⟨disjointed (fun n ↦ W (e n)),
    MeasurableSet.disjointed fun n ↦ (h_loc_22970 _ (he n)).measurableSet, disjoint_disjointed _,
    fun n ↦ (disjointed_subset _ n).trans (hWU _ (he n)),
    fun n ↦ (h_loc_25164 _ (he n)).mono (disjointed_subset _ n), ?_⟩
  rw [iUnion_disjointed]
  intro x hx
  obtain ⟨y, ⟨n, rfl⟩, hy⟩ := Set.mem_iUnion₂.1 (h_ne_131 hx)
  exact Set.mem_iUnion.2 ⟨n, hy⟩

private lemma det_complex_mul_real (d : ℂ) :
    (((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ).det = ‖d‖ ^ 2 := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq]

private lemma sum_lintegral_le_lintegral_sum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → ENNReal) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∫⁻ x, f n x ∂μ ≤ ∫⁻ x, ∑ n ∈ Finset.range N, f n x ∂μ := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact (add_le_add ih le_rfl).trans (le_lintegral_add _ _)

private lemma tsum_lintegral_le_lintegral_tsum_1 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → ENNReal) : ∑' n, ∫⁻ x, f n x ∂μ ≤ ∫⁻ x, ∑' n, f n x ∂μ := by
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N ↦ (sum_lintegral_le_lintegral_sum μ f N).trans
    (lintegral_mono fun x ↦ ENNReal.sum_le_tsum _)

private theorem complex_area_formula_le {φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hφ : DifferentiableOn ℂ φ U) (G : ℂ → ENNReal) :
    ∫⁻ s in U, G s * ‖deriv φ s‖ₑ ^ 2 ≤ ∫⁻ T : ℂ, ∑' s : {s // s ∈ U ∧ φ s = T}, G s := by
  obtain ⟨A, h_measurable_7, valuation_test_element, hAU, h_le_8091, hcov⟩ := exists_disjoint_injective_partition hU hφ
  let g : ℕ → ℂ → ENNReal := fun n T ↦ ∑' s : {s // s ∈ A n ∧ φ s = T}, G s
  have local_sq_error_cutoff_estimate : ∀ n, ∫⁻ s in A n, G s * ‖deriv φ s‖ₑ ^ 2 ≤ ∫⁻ T, g n T := by
    intro n
    have hd : ∀ x ∈ A n, HasFDerivWithinAt φ
        (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv φ x)).restrictScalars ℝ) (A n) x := fun x hx ↦
      (((hφ x (hAU n hx)).differentiableAt (hU.mem_nhds (hAU n hx))).hasDerivAt.hasFDerivAt
        |>.restrictScalars ℝ).hasFDerivWithinAt
    have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (h_measurable_7 n) hd (h_le_8091 n) (g n)
    calc ∫⁻ s in A n, G s * ‖deriv φ s‖ₑ ^ 2
        = ∫⁻ x in A n, ENNReal.ofReal
            |(((1 : ℂ →L[ℂ] ℂ).smulRight (deriv φ x)).restrictScalars ℝ).det| * g n (φ x) := by
          refine setLIntegral_congr_fun (h_measurable_7 n) (fun x hx ↦ ?_)
          have hg : g n (φ x) = G x := by
            refine (tsum_eq_single ⟨x, hx, rfl⟩ fun b hb ↦ absurd ?_ hb).trans rfl
            exact Subtype.ext (h_le_8091 n b.2.1 hx b.2.2)
          rw [hg, det_complex_mul_real, abs_of_nonneg (by positivity),
            ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_comm]
      _ = ∫⁻ T in φ '' A n, g n T := key.symm
      _ ≤ ∫⁻ T, g n T := setLIntegral_le_lintegral _ _
  set S := ⋃ n, A n
  have h_loc_22687 : MeasurableSet S := MeasurableSet.iUnion h_measurable_7
  let F : ℂ → ENNReal := fun s ↦ G s * ‖deriv φ s‖ₑ ^ 2
  have zero : ∫⁻ s in U \ S, F s = 0 := by
    rw [setLIntegral_congr_fun (hU.measurableSet.diff h_loc_22687) (g := fun _ ↦ 0) (fun x hx ↦ ?_),
      lintegral_zero]
    have : deriv φ x = 0 := by
      by_contra h
      exact hx.2 (hcov ⟨hx.1, h⟩)
    simp [F, this]
  have fibre : ∀ T, ∑' n, g n T ≤ ∑' s : {s // s ∈ U ∧ φ s = T}, G s := by
    intro T
    rw [← ENNReal.tsum_sigma (fun n (s : {s // s ∈ A n ∧ φ s = T}) ↦ G s)]
    let e : (Σ n, {s // s ∈ A n ∧ φ s = T}) → {s // s ∈ U ∧ φ s = T} :=
      fun p ↦ ⟨p.2.1, hAU p.1 p.2.2.1, p.2.2.2⟩
    have he : Function.Injective e := by
      rintro ⟨m, s, hs⟩ ⟨n, t, ht⟩ h
      have hst : s = t := congrArg Subtype.val h
      subst hst
      have hmn : m = n := by
        by_contra eva_108
        exact Set.disjoint_left.mp (valuation_test_element eva_108) hs.1 ht.1
      subst hmn
      rfl
    exact ENNReal.tsum_comp_le_tsum_of_injective he (fun s ↦ G s)
  have hsub : U ⊆ (U \ S) ∪ S := by
    intro x hx
    by_cases h : x ∈ S
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  calc ∫⁻ s in U, F s
      ≤ ∫⁻ s in (U \ S) ∪ S, F s := lintegral_mono_set hsub
    _ ≤ (∫⁻ s in U \ S, F s) + ∫⁻ s in S, F s := lintegral_union_le _ _ _
    _ ≤ ∑' n, ∫⁻ s in A n, F s := by
        rw [zero, zero_add]; exact lintegral_iUnion_le _ _
    _ ≤ ∑' n, ∫⁻ T, g n T := ENNReal.tsum_le_tsum local_sq_error_cutoff_estimate
    _ ≤ ∫⁻ T, ∑' n, g n T := tsum_lintegral_le_lintegral_tsum_1 _ _
    _ ≤ _ := lintegral_mono fibre

theorem matrix_valuation_estimate : exists_valued_linear_form_bounds :=
  ⟨fun _ _ _ hr hp hf ↦ enorm_pow_le_disk_lintegral hr hp hf,
    fun _ G _ hU hφ _ ↦ complex_area_formula_le hU hφ G⟩

end w_arith.PolynomialLinearAlgebra_1.DifferentialExactness
