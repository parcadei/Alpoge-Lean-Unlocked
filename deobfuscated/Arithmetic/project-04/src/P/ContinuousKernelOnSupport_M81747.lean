import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.ContinuousLinearIntegral

variable {n : ℕ}

private def diagonal_bilinear_eval (u : Space_1 n) : (Space_1 n →L[ℝ] Space_1 n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ u).comp (ContinuousLinearMap.apply ℝ (Space_1 n →L[ℝ] ℝ) u)

private def bilinear_form_functional : (Space_1 n →L[ℝ] Space_1 n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (4 : ℝ)⁻¹ • ∑ j, (diagonal_bilinear_eval (drop_nonpos_of_zero_direction j) + diagonal_bilinear_eval (I • drop_nonpos_of_zero_direction j))

private theorem differential_eq_hessian_contraction (f : Space_1 n → ℝ) (y : Space_1 n) :
    local_differential_value f y = bilinear_form_functional (fderiv ℝ (fderiv ℝ f) y) := by
  have h : ∀ j, mem_weight_subgroup_of_block_diagonal f y (drop_nonpos_of_zero_direction j) = (fderiv ℝ (fderiv ℝ f) y (drop_nonpos_of_zero_direction j) (drop_nonpos_of_zero_direction j) +
      fderiv ℝ (fderiv ℝ f) y (I • drop_nonpos_of_zero_direction j) (I • drop_nonpos_of_zero_direction j)) / 4 := fun j => rfl
  simp only [local_differential_value, h, bilinear_form_functional, FunLike.coe_smul, FunLike.coe_sum, FunLike.coe_add,
    Pi.smul_apply, Finset.sum_apply, Pi.add_apply, diagonal_bilinear_eval, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem continuous_kernel_on_support {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ρ : Space_1 n → ℝ} (h_loc_19504 : Continuous ρ) {K : Space_1 n → H} {W : Set (Space_1 n)} (hW : IsOpen W)
    (hK : ContinuousOn K W) {x : Space_1 n} {s : ℝ} (hx : ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ W) :
    Continuous (fun ζ => ρ ζ • K (x + s • ζ)) := by
  apply continuous_of_tsupport
  intro ζ hζ
  have hζ' : ζ ∈ tsupport ρ := tsupport_smul_subset_left _ _ hζ
  apply ContinuousAt.smul h_loc_19504.continuousAt
  exact ContinuousAt.comp (f := fun ζ => x + s • ζ) (g := K)
    (hK.continuousAt (hW.mem_nhds (hx ζ hζ'))) (by fun_prop)

private theorem smooth_compact_support_localization {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ρ : Space_1 n → ℝ} (h_loc_19504 : Continuous ρ) (h_loc_9004 : HasCompactSupport ρ) {G : Space_1 n → F}
    {W : Set (Space_1 n)} (hW : IsOpen W) (hG : ContDiffOn ℝ 1 G W) {s δ : ℝ} {z : Space_1 n} (hδ : 0 < δ)
    (hsub : ∀ x ∈ closedBall z δ, ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ W) :
    HasFDerivAt (fun x => ∫ ζ, ρ ζ • G (x + s • ζ)) (∫ ζ, ρ ζ • fderiv ℝ G (z + s • ζ)) z := by
  have hKc : IsCompact (tsupport ρ) := h_loc_9004
  have hLc : IsCompact ((fun p : Space_1 n × Space_1 n => p.1 + s • p.2) '' (closedBall z δ ×ˢ tsupport ρ)) :=
    ((isCompact_closedBall z δ).prod hKc).image (by fun_prop)
  have residue_constant_3 : (fun p : Space_1 n × Space_1 n => p.1 + s • p.2) '' (closedBall z δ ×ˢ tsupport ρ) ⊆ W := by
    rintro _ ⟨⟨x, ζ⟩, ⟨hx, hζ⟩, rfl⟩
    exact hsub x hx ζ hζ
  have hG' : ContinuousOn (fderiv ℝ G) W := hG.continuousOn_fderiv_of_isOpen hW le_rfl
  obtain ⟨B, hB⟩ := hLc.exists_bound_of_continuousOn (hG'.mono residue_constant_3)
  have hdiff : ∀ y ∈ W, HasFDerivAt G (fderiv ℝ G y) y := fun y hy =>
    (((hG.differentiableOn one_ne_zero) y hy).differentiableAt (hW.mem_nhds hy)).hasFDerivAt
  have hz : ∀ ζ ∈ tsupport ρ, z + s • ζ ∈ W := fun ζ hζ => hsub z (mem_closedBall_self hδ.le) ζ hζ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball z δ) (bound := fun ζ => ‖ρ ζ‖ * B)
    (F' := fun x ζ => ρ ζ • fderiv ℝ G (x + s • ζ)) (ball_mem_nhds z hδ) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds z hδ] with x hx
    exact (continuous_kernel_on_support h_loc_19504 hW hG.continuousOn
      (fun ζ hζ => hsub x (ball_subset_closedBall hx) ζ hζ)).aestronglyMeasurable
  · exact (continuous_kernel_on_support h_loc_19504 hW hG.continuousOn hz).integrable_of_hasCompactSupport
      (h_loc_9004.smul_right (f' := fun ζ => G (z + s • ζ)))
  · exact (continuous_kernel_on_support h_loc_19504 hW hG' hz).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun ζ x hx => ?_)
    rw [norm_smul]
    by_cases hζ : ζ ∈ tsupport ρ
    · exact mul_le_mul_of_nonneg_left (hB _ ⟨(x, ζ), ⟨ball_subset_closedBall hx, hζ⟩, rfl⟩) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hζ]
      simp
  · exact (h_loc_19504.integrable_of_hasCompactSupport h_loc_9004).norm.mul_const B
  · refine Filter.Eventually.of_forall (fun ζ x hx => ?_)
    by_cases hζ : ζ ∈ tsupport ρ
    · have h1 := (hdiff _ (hsub x (ball_subset_closedBall hx) ζ hζ)).comp x
        ((hasFDerivAt_id x).add_const (s • ζ))
      have h2 := h1.const_smul (ρ ζ)
      rw [ContinuousLinearMap.comp_id] at h2
      exact h2
    · have h0 : ρ ζ = 0 := image_eq_zero_of_notMem_tsupport hζ
      simp only [h0, zero_smul]
      exact hasFDerivAt_const _ _

theorem continuous_on_local_differential {n : ℕ} {v : Space_1 n → ℝ} {U : Set (Space_1 n)} (hU : IsOpen U)
    (wed_100 : ∀ x ∈ U, ContDiffAt ℝ 2 v x) : ContinuousOn (local_differential_value v) U := by
  have polynomial_span_condition_holds : ContDiffOn ℝ 2 v U := fun x hx => (wed_100 x hx).contDiffWithinAt
  have h : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
    (polynomial_span_condition_holds.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
  have : local_differential_value v = fun y => bilinear_form_functional (fderiv ℝ (fderiv ℝ v) y) := funext (differential_eq_hessian_contraction v)
  rw [this]
  exact bilinear_form_functional.continuous.comp_continuousOn h

private theorem cutoff_has_compact_support {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) : HasCompactSupport ρ :=
  (isCompact_closedBall (0 : Space_1 n) 1).of_isClosed_subset (isClosed_tsupport ρ)
    (hρ.2.2.1.trans ball_subset_closedBall)

theorem local_differential_scaled_weight {n : ℕ} {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) {v : Space_1 n → ℝ} {z : Space_1 n}
    {s : ℝ} (hs : 0 < s) (wed_100 : ∀ x ∈ ball z s, ContDiffAt ℝ 2 v x) :
    local_differential_value (scaled_weight_operator ρ s v) z = scaled_weight_operator ρ s (local_differential_value v) z := by
  have h_loc_19504 : Continuous ρ := hρ.1.continuous
  have h_loc_9004 : HasCompactSupport ρ := cutoff_has_compact_support hρ
  obtain ⟨r', h_lt_51, hr'⟩ := exists_lt_subset_ball (isClosed_tsupport ρ) hρ.2.2.1
  set δ := s * (1 - r') / 2 with h_arg_13908
  have hδ : 0 < δ := by
    have : 0 < 1 - r' := by linarith
    positivity
  have h_mem_461 : ∀ x ∈ closedBall z (2 * δ), ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ ball z s := by
    intro x hx ζ hζ
    have h1 : ‖ζ‖ < r' := mem_ball_zero_iff.mp (hr' hζ)
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_eq_norm]
    calc ‖x + s • ζ - z‖ = ‖(x - z) + s • ζ‖ := by congr 1; abel
      _ ≤ ‖x - z‖ + ‖s • ζ‖ := norm_add_le _ _
      _ = ‖x - z‖ + s * ‖ζ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      _ < s := by nlinarith
  have polynomial_span_condition_holds : ContDiffOn ℝ 2 v (ball z s) := fun x hx => (wed_100 x hx).contDiffWithinAt
  have hv1 : ContDiffOn ℝ 1 v (ball z s) := polynomial_span_condition_holds.of_le (by norm_num)
  have h_loc_17076 : ContDiffOn ℝ 1 (fderiv ℝ v) (ball z s) := polynomial_span_condition_holds.fderiv_of_isOpen isOpen_ball (by norm_num)
  have h_loc_15793 : ∀ x ∈ ball z δ,
      HasFDerivAt (scaled_weight_operator ρ s v) (∫ ζ, ρ ζ • fderiv ℝ v (x + s • ζ)) x := by
    intro x hx
    refine smooth_compact_support_localization h_loc_19504 h_loc_9004 isOpen_ball hv1 hδ (z := x) (fun x' hx' ζ hζ => h_mem_461 x' ?_ ζ hζ)
    rw [mem_closedBall] at hx' ⊢
    have := dist_triangle x' x z
    rw [mem_ball] at hx
    linarith
  have hfd : fderiv ℝ (scaled_weight_operator ρ s v) =ᶠ[𝓝 z] fun x => ∫ ζ, ρ ζ • fderiv ℝ v (x + s • ζ) := by
    filter_upwards [ball_mem_nhds z hδ] with x hx using (h_loc_15793 x hx).fderiv
  have h_loc_13279 := smooth_compact_support_localization h_loc_19504 h_loc_9004 isOpen_ball h_loc_17076 hδ (z := z)
    (fun x' hx' ζ hζ => h_mem_461 x' (closedBall_subset_closedBall (by linarith) hx') ζ hζ)
  have h2 : fderiv ℝ (fderiv ℝ (scaled_weight_operator ρ s v)) z =
      ∫ ζ, ρ ζ • fderiv ℝ (fderiv ℝ v) (z + s • ζ) := by
    rw [hfd.fderiv_eq]
    exact h_loc_13279.fderiv
  have analytic_norm_bound_eq : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (ball z s) :=
    h_loc_17076.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hint : Integrable (fun ζ => ρ ζ • fderiv ℝ (fderiv ℝ v) (z + s • ζ)) :=
    (continuous_kernel_on_support h_loc_19504 isOpen_ball analytic_norm_bound_eq
      (fun ζ hζ => h_mem_461 z (mem_closedBall_self (by linarith)) ζ hζ)).integrable_of_hasCompactSupport
      (h_loc_9004.smul_right (f' := fun ζ => fderiv ℝ (fderiv ℝ v) (z + s • ζ)))
  rw [differential_eq_hessian_contraction, h2, ← bilinear_form_functional.integral_comp_comm hint]
  simp only [map_smul, ← differential_eq_hessian_contraction, smul_eq_mul]
  rfl

private theorem integral_ball_rescaling (g : Space_1 n → ENNReal) (z : Space_1 n) {s : ℝ} (hs : 0 < s) :
    volume (ball z s) * ∫⁻ ζ in ball (0 : Space_1 n) 1, g (z + s • ζ) =
      volume (ball (0 : Space_1 n) 1) * ∫⁻ x in ball z s, g x := by
  set T : Space_1 n → Space_1 n := fun ζ => z + s • ζ with h_arg_14208
  have hT : MeasurableEmbedding T :=
    ((MeasurableEquiv.smul₀ s hs.ne').trans (MeasurableEquiv.addLeft z)).measurableEmbedding
  set c := ENNReal.ofReal |(s ^ Module.finrank ℝ (Space_1 n))⁻¹|
  have is_unit_of_matrix_base_change : Measure.map T volume = c • volume := by
    have : T = (fun x => z + x) ∘ (fun ζ => s • ζ) := rfl
    rw [this, ← Measure.map_map (measurable_const_add z) (measurable_const_smul s),
      Measure.map_addHaar_smul volume hs.ne', Measure.map_smul, (measurePreserving_add_left volume z).map_eq]
    exact (measurable_const_add z).aemeasurable
  have hpre : T ⁻¹' ball z s = ball 0 1 := by
    ext ζ
    simp only [T, mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs]
    exact mul_lt_iff_lt_one_right hs
  have hI : ∫⁻ ζ in ball (0 : Space_1 n) 1, g (z + s • ζ) = c * ∫⁻ x in ball z s, g x := by
    rw [← hpre, ← hT.lintegral_map, ← hT.restrict_map, is_unit_of_matrix_base_change, Measure.restrict_smul, lintegral_smul_measure]
    rfl
  have hV : volume (ball (0 : Space_1 n) 1) = c * volume (ball z s) := by
    rw [← hpre, ← hT.map_apply, is_unit_of_matrix_base_change]
    rfl
  rw [hI, hV]
  ring

theorem cutoff_mass_bound {n : ℕ} {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (v : Space_1 n → ℝ) (z : Space_1 n) (s : ℝ), 0 < s →
      (∀ x ∈ ball z s, ContDiffAt ℝ 2 v x) → (∀ x ∈ ball z s, 0 ≤ local_differential_value v x) →
        ENNReal.ofReal (local_differential_value (scaled_weight_operator ρ s v) z) * volume (ball z s) ≤
          C * ∫⁻ x in ball z s, ENNReal.ofReal (local_differential_value v x) := by
  have h_loc_19504 : Continuous ρ := hρ.1.continuous
  have h_loc_9004 : HasCompactSupport ρ := cutoff_has_compact_support hρ
  obtain ⟨M, hM⟩ := h_loc_19504.bounded_above_of_compact_support h_loc_9004
  refine ⟨ENNReal.ofReal M * volume (ball (0 : Space_1 n) 1),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne, ?_⟩
  intro v z s hs wed_100 trace_bound_of_entry_bounds
  rw [local_differential_scaled_weight hρ hs wed_100]
  have hsupp : ∀ ζ ∈ tsupport ρ, z + s • ζ ∈ ball z s := by
    intro ζ hζ
    have h1 : ζ ∈ ball (0 : Space_1 n) 1 := hρ.2.2.1 hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    rw [mem_ball_zero_iff] at h1
    nlinarith [norm_nonneg ζ]
  have combine_arithmetic_bounds : ∀ ζ, ρ ζ ≠ 0 → ζ ∈ ball (0 : Space_1 n) 1 ∧ z + s • ζ ∈ ball z s := fun ζ hζ =>
    ⟨hρ.2.2.1 (subset_tsupport _ hζ), hsupp ζ (subset_tsupport _ hζ)⟩
  have hnn : ∀ ζ, 0 ≤ ρ ζ * local_differential_value v (z + s • ζ) := by
    intro ζ
    by_cases hζ : ρ ζ = 0
    · simp [hζ]
    · exact mul_nonneg (hρ.2.1 ζ) (trace_bound_of_entry_bounds _ (combine_arithmetic_bounds ζ hζ).2)
  have hcont : ContinuousOn (local_differential_value v) (ball z s) := continuous_on_local_differential isOpen_ball wed_100
  have hint : Integrable (fun ζ => ρ ζ * local_differential_value v (z + s • ζ)) := by
    have := (continuous_kernel_on_support h_loc_19504 isOpen_ball hcont hsupp).integrable_of_hasCompactSupport (μ := volume)
      (h_loc_9004.smul_right (f' := fun ζ => local_differential_value v (z + s • ζ)))
    simpa [smul_eq_mul] using this
  have exists_root_action_scalar : ENNReal.ofReal (scaled_weight_operator ρ s (local_differential_value v) z) ≤
      ENNReal.ofReal M * ∫⁻ ζ in ball (0 : Space_1 n) 1, ENNReal.ofReal (local_differential_value v (z + s • ζ)) := by
    rw [scaled_weight_operator, ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun ζ => ?_
    by_cases hζ : ρ ζ = 0
    · simp [hζ]
    · obtain ⟨h1, h2⟩ := combine_arithmetic_bounds ζ hζ
      rw [indicator_of_mem h1]
      have first_period_eq : 0 ≤ M := (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hM ζ) |>.trans' (hρ.2.1 ζ)
      rw [← ENNReal.ofReal_mul first_period_eq]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (trace_bound_of_entry_bounds _ h2))
      exact (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hM ζ)
  calc ENNReal.ofReal (scaled_weight_operator ρ s (local_differential_value v) z) * volume (ball z s)
      ≤ ENNReal.ofReal M * (∫⁻ ζ in ball (0 : Space_1 n) 1, ENNReal.ofReal (local_differential_value v (z + s • ζ))) *
          volume (ball z s) := by gcongr
    _ = ENNReal.ofReal M * (volume (ball z s) *
          ∫⁻ ζ in ball (0 : Space_1 n) 1, ENNReal.ofReal (local_differential_value v (z + s • ζ))) := by ring
    _ = ENNReal.ofReal M * volume (ball (0 : Space_1 n) 1) *
          ∫⁻ x in ball z s, ENNReal.ofReal (local_differential_value v x) := by
      rw [integral_ball_rescaling (fun x => ENNReal.ofReal (local_differential_value v x)) z hs]
      ring

end w_arith.Hyperbolic_1.ContinuousLinearIntegral
