import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.ScaledKernelZeroOfLeDist_M03557
import P.AdmissibleRealPartOfHolomorphicMul_M46124
import P.IntegrableIndicatorOnCompact_M91780


noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1

variable {n : ℕ}

open CompactSupportBounds DifferentiableRestriction DifferentiableMap_1

private theorem exists_larger_closed_ball_subset {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {y : Space_1 n} {r : ℝ} (hr : 0 ≤ r)
    (hy : closedBall y r ⊆ Ω) : ∃ δ > 0, closedBall y (r + δ) ⊆ Ω := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall y r).exists_cthickening_subset_open h_mem_2487 hy
  exact ⟨δ, hδ, by rwa [cthickening_closedBall hδ.le hr, add_comm] at hsub⟩

private theorem weak_derivative_convolution {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) (h_loc_22687 : analytic_function_regularity)
    {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {u : Space_1 n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h_loc_12464 : ∀ θ, analytic_on_domain_1 Ω θ → ∀ j, ∫ y in Ω, u y * directional_derivative θ y (drop_nonpos_of_zero_direction j) = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {y : Space_1 n} (hy : closedBall y (s + t) ⊆ Ω) :
    weighted_transform ρ s (Ω.indicator u) y =
      ∫ x, (∫ z, scaled_kernel ρ t y z * scaled_kernel ρ s z x) • Ω.indicator u x := by
  obtain ⟨δ, hδ, h_loc_15609⟩ := exists_larger_closed_ball_subset h_mem_2487 (by positivity) hy
  set h_loc_5453 : Set (Space_1 n) := {z | ∃ ε > 0, closedBall z (s + ε) ⊆ Ω} with h_arg_11211
  have h_loc_17991 : IsOpen h_loc_5453 := by
    rw [Metric.isOpen_iff]
    rintro z ⟨ε, hε, hz⟩
    refine ⟨ε / 2, half_pos hε, fun w hw => ⟨ε / 2, half_pos hε, ?_⟩⟩
    refine (closedBall_subset_closedBall' ?_).trans hz
    rw [mem_ball] at hw
    linarith
  have hdiff : DifferentiableOn ℂ (weighted_transform ρ s (Ω.indicator u)) h_loc_5453 := by
    rintro z ⟨ε, hε, hz⟩
    exact (scaled_kernel_of_weak_derivative hρ h_mem_2487 hu h_loc_12464 hs
      ((closedBall_subset_closedBall (by linarith)).trans hz)).differentiableWithinAt
  have hball : closedBall y t ⊆ h_loc_5453 := by
    intro z hz
    refine ⟨δ, hδ, (closedBall_subset_closedBall' ?_).trans h_loc_15609⟩
    rw [mem_closedBall] at hz
    linarith
  have h_cont_63 := holomorphic_cutoff_mean_value h_loc_22687 hρ h_loc_17991 hdiff ht hball
  rw [← integral_scaled_kernel ht] at h_cont_63
  rw [← h_cont_63]
  have hsupp : Function.support (scaled_kernel ρ t y) ⊆ closedBall y t := by
    intro x hx
    by_contra hx'
    rw [mem_closedBall, not_le] at hx'
    exact hx (scaled_kernel_zero_of_le_dist hρ ht hx'.le)
  have h_subset_81 : tsupport (scaled_kernel ρ t y) ⊆ closedBall y t :=
    closure_minimal hsupp isClosed_closedBall
  refine compact_support_scaled_kernel hρ h_mem_2487 hu hs
    ((continuous_scaled_kernel hρ t).comp (continuous_const.prodMk continuous_id))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y t) hsupp) ?_
  refine (cthickening_subset_of_subset s h_subset_81).trans ?_
  rw [cthickening_closedBall hs.le ht.le]
  simpa [add_comm] using hy

private theorem mollification_of_weak_solution {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) (h_loc_22687 : analytic_function_regularity) {Ω : Set (Space_1 n)}
    (h_mem_2487 : IsOpen Ω) {u : Space_1 n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h_loc_12464 : ∀ θ, analytic_on_domain_1 Ω θ → ∀ j, ∫ y in Ω, u y * directional_derivative θ y (drop_nonpos_of_zero_direction j) = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {y : Space_1 n} (hy : closedBall y (s + t) ⊆ Ω) :
    weighted_transform ρ s (Ω.indicator u) y = weighted_transform ρ t (Ω.indicator u) y := by
  rw [weak_derivative_convolution hρ h_loc_22687 h_mem_2487 hu h_loc_12464 hs ht hy,
    weak_derivative_convolution hρ h_loc_22687 h_mem_2487 hu h_loc_12464 ht hs (by rwa [add_comm])]
  simp_rw [scaled_kernel_convolution_comm (ρ := ρ) s t]

private theorem tendsto_cutoff_average {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) {ψ : Space_1 n → ℝ} (hψ : Continuous ψ)
    {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) (x : Space_1 n) :
    Tendsto (fun s : ℝ => ∫ ζ, ρ ζ * ψ (x + s • ζ)) (𝓝[>] 0) (𝓝 (ψ x)) := by
  have h_loc_19504 : Continuous ρ := hρ.1.continuous
  have h_integrable_55 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; exact one_ne_zero)
  have hlim : Tendsto (fun s : ℝ => ∫ ζ, ρ ζ * ψ (x + s • ζ)) (𝓝 0) (𝓝 (∫ ζ, ρ ζ * ψ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ζ => ρ ζ * M) ?_ ?_ (h_integrable_55.mul_const M) ?_
    · exact Eventually.of_forall fun s => Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun s => Eventually.of_forall fun ζ => ?_
      rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
      exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
    · refine Eventually.of_forall fun ζ => ?_
      have : Continuous fun s : ℝ => ρ ζ * ψ (x + s • ζ) :=
        continuous_const.mul (hψ.comp (continuous_const.add (continuous_id.smul continuous_const)))
      simpa using this.tendsto 0
  rw [integral_mul_const, hρ.2.2.2.1, one_mul] at hlim
  exact tendsto_nhdsWithin_of_tendsto_nhds hlim

private theorem locally_integrable_cutoff_pairing {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) {Ω : Set (Space_1 n)}
    (h_mem_2487 : IsOpen Ω) {u : Space_1 n → ℂ} (hu : LocallyIntegrableOn u Ω) {ψ : Space_1 n → ℝ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (h_mem_2341 : tsupport ψ ⊆ Ω) :
    Tendsto (fun s => ∫ z, ψ z • weighted_transform ρ s (Ω.indicator u) z) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x • Ω.indicator u x)) := by
  obtain ⟨δ, hδ, h_loc_15609⟩ := hψs.isCompact.exists_cthickening_subset_open h_mem_2487 h_mem_2341
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψs
  have h_loc_19504 : Continuous ρ := hρ.1.continuous
  have h_integrable_55 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; exact one_ne_zero)
  set C := cthickening δ (tsupport ψ) with hC
  have h_loc_4856 : IsCompact C := hψs.isCompact.cthickening
  set h_loc_20190 : ℝ → Space_1 n → ℝ := fun s x => ∫ ζ, ρ ζ * ψ (x + s • ζ) with h_arg_6793
  have hconv : ∀ s, 0 < s → ∀ x, ∫ z, ψ z * scaled_kernel ρ s z x = h_loc_20190 s x := by
    intro s hs x
    simp_rw [scaled_kernel_symm hρ s _ x, mul_comm (ψ _), ← smul_eq_mul]
    exact integral_scaled_kernel hs ψ x
  have hbound : ∀ s, 0 < s → s < δ → ∀ x, ‖h_loc_20190 s x‖ ≤ C.indicator (fun _ => M) x := by
    intro s hs hsδ x
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      calc ‖h_loc_20190 s x‖ ≤ ∫ ζ, ‖ρ ζ * ψ (x + s • ζ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ ζ, ρ ζ * M := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (h_integrable_55.mul_const M)
            (Eventually.of_forall fun ζ => ?_)
          simp only
          rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
          exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
        _ = M := by rw [integral_mul_const, hρ.2.2.2.1, one_mul]
    · rw [indicator_of_notMem hx, norm_le_zero_iff]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ζ => ?_)
      by_cases hζ : ρ ζ = 0
      · simp [hζ]
      have h_mem_1387 : ζ ∈ ball (0 : Space_1 n) 1 := hρ.2.2.1 (subset_tsupport _ hζ)
      have hnot : x + s • ζ ∉ tsupport ψ := by
        intro hmem
        apply hx
        refine mem_cthickening_of_dist_le x (x + s • ζ) δ _ hmem ?_
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
        rw [mem_ball_zero_iff] at h_mem_1387
        nlinarith [norm_nonneg ζ]
      simp [image_eq_zero_of_notMem_tsupport hnot]
  have h_cont_129 : ∀ s, Continuous (h_loc_20190 s) := by
    intro s
    refine continuous_of_dominated (bound := fun ζ => ρ ζ * M) (fun x => ?_) (fun x => ?_)
      (h_integrable_55.mul_const M) (Eventually.of_forall fun ζ => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun ζ => ?_
      rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
      exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
    · exact continuous_const.mul (hψ.comp (continuous_id.add continuous_const))
  have h_mem_1737 : IntegrableOn (Ω.indicator u) C :=
    (hu.integrableOn_compact_subset h_loc_15609 h_loc_4856).indicator h_mem_2487.measurableSet
  have hlim : Tendsto (fun s => ∫ x, h_loc_20190 s x • Ω.indicator u x) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x • Ω.indicator u x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (C.indicator fun x => M * ‖Ω.indicator u x‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun s => ((h_cont_129 s).aestronglyMeasurable).smul
        ((aestronglyMeasurable_indicator_iff h_mem_2487.measurableSet).2 hu.aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      refine Eventually.of_forall fun x => ?_
      rw [norm_smul]
      have := hbound s hs.1 hs.2 x
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx] at this ⊢
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      · rw [indicator_of_notMem hx] at this ⊢
        have h0 : ‖h_loc_20190 s x‖ = 0 := le_antisymm this (norm_nonneg _)
        simp [h0]
    · exact (integrable_indicator_iff h_loc_4856.measurableSet).2 (h_mem_1737.norm.const_mul M)
    · exact Eventually.of_forall fun x =>
        (tendsto_cutoff_average hρ hψ hM x).smul_const (Ω.indicator u x)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  rw [compact_support_scaled_kernel hρ h_mem_2487 hu hs.1 hψ hψs
    ((cthickening_mono hs.2.le _).trans h_loc_15609)]
  simp_rw [hconv s hs.1]

theorem analytic_differential_of_measure_and_regularity : reduction_hypothesis_4 := by
  intro _ h_loc_22687 n Ω u h_mem_2487 hu h_loc_12464
  obtain ⟨ρ, hρ⟩ := (h_loc_22687 n).1
  set T := fun s => weighted_transform ρ s (Ω.indicator u) with hT
  have hr : ∀ y, ∃ r : ℝ, y ∈ Ω → 0 < r ∧ closedBall y r ⊆ Ω := by
    intro y
    by_cases hy : y ∈ Ω
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h_mem_2487 y hy
      exact ⟨ε / 2, fun _ => ⟨half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hb⟩⟩
    · exact ⟨1, fun h => absurd h hy⟩
  choose r hr using hr
  set h : Space_1 n → ℂ := fun y => T (r y / 2) y with hh
  have key : ∀ y ∈ Ω, ∀ s, 0 < s → closedBall y (2 * s) ⊆ Ω → h y = T s y := by
    intro y hy s hs hsub
    obtain ⟨hr0, computability_principle_3⟩ := hr y hy
    have hm : 0 < min (r y / 2) s := lt_min (half_pos hr0) hs
    have e1 : T (r y / 2) y = T (min (r y / 2) s) y :=
      mollification_of_weak_solution hρ h_loc_22687 h_mem_2487 hu h_loc_12464 (half_pos hr0) hm
        ((closedBall_subset_closedBall (by linarith [min_le_left (r y / 2) s])).trans computability_principle_3)
    have e2 : T s y = T (min (r y / 2) s) y :=
      mollification_of_weak_solution hρ h_loc_22687 h_mem_2487 hu h_loc_12464 hs hm
        ((closedBall_subset_closedBall (by linarith [min_le_right (r y / 2) s])).trans hsub)
    simp only [hh]
    rw [e1, e2]
  have hdiff : DifferentiableOn ℂ h Ω := by
    intro frame_residual hy0
    obtain ⟨hr0, computability_principle_3⟩ := hr frame_residual hy0
    have exi_115 : T (r frame_residual / 4) =ᶠ[𝓝 frame_residual] h := by
      filter_upwards [ball_mem_nhds frame_residual (by positivity : 0 < r frame_residual / 4)] with y hy
      have hsub : closedBall y (2 * (r frame_residual / 4)) ⊆ Ω := by
        refine (closedBall_subset_closedBall' ?_).trans computability_principle_3
        rw [mem_ball] at hy
        linarith
      exact (key y (computability_principle_3 (ball_subset_closedBall (ball_subset_ball (by linarith) hy)))
        _ (by positivity) hsub).symm
    exact ((scaled_kernel_of_weak_derivative hρ h_mem_2487 hu h_loc_12464 (by positivity)
      ((closedBall_subset_closedBall (by linarith)).trans computability_principle_3)).congr_of_eventuallyEq exi_115.symm).differentiableWithinAt
  refine ⟨h, hdiff, ?_⟩
  have hloc : LocallyIntegrableOn (fun x => u x - h x) Ω :=
    hu.sub (hdiff.continuousOn.locallyIntegrableOn h_mem_2487.measurableSet)
  have hz := h_mem_2487.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · rw [EventuallyEq, ae_restrict_iff' h_mem_2487.measurableSet]
    filter_upwards [hz] with x hx h_mem_1366
    exact sub_eq_zero.1 (hx h_mem_1366)
  intro ψ hψ hψs h_mem_2341
  obtain ⟨δ, hδ, h_loc_15609⟩ := hψs.isCompact.exists_cthickening_subset_open h_mem_2487 h_mem_2341
  have hK : IsCompact (tsupport ψ) := hψs
  have h_integrable_36 : Integrable fun x => ψ x • u x := by
    have := (hu.integrableOn_compact_subset h_mem_2341 hK).continuousOn_smul hψ.continuous.continuousOn hK
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
    intro x hx
    exact subset_tsupport _ (left_ne_zero_of_smul hx)
  have h_integrable_56 : Integrable fun x => ψ x • h x := by
    have := (hdiff.continuousOn.mono h_mem_2341).integrableOn_compact (μ := volume) hK
    have := this.continuousOn_smul hψ.continuous.continuousOn hK
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
    intro x hx
    exact subset_tsupport _ (left_ne_zero_of_smul hx)
  have h_loc_11253 : (fun x => ψ x • Ω.indicator u x) = fun x => ψ x • u x := by
    ext x
    by_cases hx : ψ x = 0
    · simp [hx]
    · rw [indicator_of_mem (h_mem_2341 (subset_tsupport _ hx))]
  have hconst : Tendsto (fun s => ∫ z, ψ z • T s z) (𝓝[>] 0) (𝓝 (∫ z, ψ z • h z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with s hs
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport ψ
    · simp only
      rw [key z (h_mem_2341 hz) s hs.1 ((closedBall_subset_cthickening hz _).trans
        ((cthickening_mono (by linarith [hs.2]) _).trans h_loc_15609))]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hlim := locally_integrable_cutoff_pairing hρ h_mem_2487 hu hψ.continuous hψs h_mem_2341
  rw [h_loc_11253] at hlim
  have heq := tendsto_nhds_unique hlim hconst
  simp only [smul_sub]
  rw [integral_sub h_integrable_36 h_integrable_56, heq, sub_self]

end w_arith.Hyperbolic_1
