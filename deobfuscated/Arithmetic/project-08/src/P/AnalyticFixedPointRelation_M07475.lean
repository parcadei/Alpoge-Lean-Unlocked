module
public import P.Core_M10924

@[expose] public section

namespace Corollaries_1

open PowerSeries Complex Filter Topology

theorem analytic_fixed_point_relation {g R M : ℂ → ℂ} {τ₀ ζ : ℂ} {e : ℕ} (he : 0 < e)
    (hζ : IsPrimitiveRoot ζ e) (hg : AnalyticAt ℂ g τ₀) (hg0 : g τ₀ = 0) (hg1 : deriv g τ₀ ≠ 0)
    (hR : AnalyticAt ℂ R τ₀) (hlo_118 : R τ₀ = τ₀) (hM : AnalyticAt ℂ M τ₀) (first_period_eq : M τ₀ = τ₀)
    (h_loc_23712 : ∀ᶠ τ in 𝓝 τ₀, g (R τ) = ζ * g τ) (h_loc_6413 : ∀ᶠ τ in 𝓝 τ₀, R (M τ) = M (R τ)) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ deriv ψ 0 = deriv M τ₀ ^ e ∧
      ∀ᶠ τ in 𝓝 τ₀, g (M τ) ^ e = ψ (g τ ^ e) := by
  classical
  have : NeZero e := ⟨he.ne'⟩
  have he0 : e ≠ 0 := he.ne'
  set t := hg.hasStrictDerivAt.localInverse _ _ _ hg1 with h_arg_6956
  have exc_101 : t 0 = τ₀ := by
    have h1 : t (g τ₀) = τ₀ := HasStrictFDerivAt.localInverse_apply_image ..
    rwa [hg0] at h1
  have htA : AnalyticAt ℂ t 0 := by
    have h1 := hg.analyticAt_localInverse hg1
    rwa [hg0] at h1
  have hleft : ∀ᶠ x in 𝓝 τ₀, t (g x) = x := hg.hasStrictDerivAt.eventually_left_inverse hg1
  have hright : ∀ᶠ v in 𝓝 (0 : ℂ), g (t v) = v := by
    have h1 := hg.hasStrictDerivAt.eventually_right_inverse hg1
    rwa [hg0] at h1
  have htd : HasDerivAt t (deriv g τ₀)⁻¹ 0 := by
    have h1 := (hg.hasStrictDerivAt.to_localInverse hg1).hasDerivAt
    rwa [hg0] at h1
  have htc : Tendsto t (𝓝 0) (𝓝 τ₀) := by
    have h1 := htd.continuousAt.tendsto
    rwa [exc_101] at h1
  have h_loc_7742 : Tendsto (fun v ↦ R (t v)) (𝓝 0) (𝓝 τ₀) := by
    have h1 := hR.continuousAt.tendsto.comp htc
    rwa [hlo_118] at h1
  have h_loc_6215 : Tendsto (fun v ↦ M (t v)) (𝓝 0) (𝓝 τ₀) := by
    have h1 := hM.continuousAt.tendsto.comp htc
    rwa [first_period_eq] at h1
  set h : ℂ → ℂ := fun v ↦ g (M (t v)) with h_loc_9194
  have weighted_polynomial_element_1 : AnalyticAt ℂ h 0 :=
    hg.comp_of_eq (hM.comp_of_eq htA exc_101) (by simp [exc_101, first_period_eq])
  have log_height_linear_family : h 0 = 0 := by simp [h_loc_9194, exc_101, first_period_eq, hg0]
  have h_le_545 : HasDerivAt h (deriv M τ₀) 0 := by
    have h_loc_14898 : HasDerivAt M (deriv M τ₀) (t 0) := by
      rw [exc_101]; exact hM.differentiableAt.hasDerivAt
    have hgd : HasDerivAt g (deriv g τ₀) (M (t 0)) := by
      rw [exc_101, first_period_eq]; exact hg.differentiableAt.hasDerivAt
    have h1 := hgd.comp 0 (h_loc_14898.comp 0 htd)
    have h2 : deriv g τ₀ * (deriv M τ₀ * (deriv g τ₀)⁻¹) = deriv M τ₀ := by
      rw [mul_left_comm, mul_inv_cancel₀ hg1, mul_one]
    rw [h2] at h1
    exact h1
  have exi_115 : ∀ᶠ v in 𝓝 (0 : ℂ), AnalyticAt ℂ h v ∧ h (ζ * v) = ζ * h v := by
    filter_upwards [weighted_polynomial_element_1.eventually_analyticAt, hright, htc.eventually h_loc_23712, h_loc_7742.eventually hleft,
      htc.eventually h_loc_6413, h_loc_6215.eventually h_loc_23712] with v h1 h2 h3 h4 h5 abv_100
    refine ⟨h1, ?_⟩
    have h7 : ζ * v = g (R (t v)) := by rw [h3, h2]
    simp only [h_loc_9194]
    rw [h7, h4, ← h5, abv_100]
  obtain ⟨δ, hδ, prime_measure_eq_3⟩ := Metric.eventually_nhds_iff.1 exi_115
  have hball : ∀ v : ℂ, ‖v‖ < δ → AnalyticAt ℂ h v ∧ h (ζ * v) = ζ * h v := fun v wed_100 ↦
    prime_measure_eq_3 (by simpa [dist_zero_right] using wed_100)
  have h_loc_9076 : ‖ζ‖ = 1 := hζ.norm'_eq_one he0
  have ten_101 : ∀ k : ℕ, ∀ v : ℂ, ‖v‖ < δ → h (ζ ^ k * v) = ζ ^ k * h v := by
    intro k
    induction k with
    | zero => intro v _; simp
    | succ k ih =>
      intro v wed_100
      have hk : ‖ζ ^ k * v‖ < δ := by simpa [norm_mul, norm_pow, h_loc_9076] using wed_100
      rw [pow_succ', mul_assoc, (hball _ hk).2, ih v wed_100, mul_assoc]
  have scaled_root_bound : ∀ w r : ℂ, ‖w‖ < δ → ‖r‖ < δ → w ^ e = r ^ e → h w ^ e = h r ^ e := by
    intro w r hw hr hwr
    by_cases hr0 : r = 0
    · subst hr0
      have : w = 0 := by simpa [zero_pow he0, pow_eq_zero_iff he0] using hwr
      rw [this]
    · have h1 : (w / r) ^ e = 1 := by rw [div_pow, hwr, div_self (pow_ne_zero _ hr0)]
      obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one h1
      have h2 : w = ζ ^ k * r := by rw [hk, div_mul_cancel₀ _ hr0]
      rw [h2, ten_101 k r hr, mul_pow, ← pow_mul, mul_comm k e, pow_mul, hζ.pow_eq_one, one_pow,
        one_mul]
  have hnorm : ∀ w r : ℂ, w ^ e = r ^ e → ‖w‖ = ‖r‖ := by
    intro w r hwr
    have h1 : ‖w‖ ^ e = ‖r‖ ^ e := by rw [← norm_pow, ← norm_pow, hwr]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) he0).1 h1
  have hcp : ∀ z : ℂ, (z ^ ((e : ℂ)⁻¹)) ^ e = z := fun z ↦ Complex.cpow_nat_inv_pow z he0
  set ψ : ℂ → ℂ := fun z ↦ h (z ^ ((e : ℂ)⁻¹)) ^ e with h_arg_14695
  have h_loc_17515 : ∀ z w : ℂ, ‖w‖ < δ → w ^ e = z → ψ z = h w ^ e := by
    intro z w hw hwz
    have h1 : (z ^ ((e : ℂ)⁻¹)) ^ e = w ^ e := by rw [hcp, hwz]
    have h2 : ‖z ^ ((e : ℂ)⁻¹)‖ < δ := by rw [hnorm _ _ h1]; exact hw
    exact scaled_root_bound _ _ h2 hw h1
  have h_loc_18716 : ∀ z w : ℂ, ‖z‖ < δ ^ e → w ^ e = z → ‖w‖ < δ := by
    intro z w hz hwz
    have h1 : ‖w‖ ^ e < δ ^ e := by rw [← norm_pow, hwz]; exact hz
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hδ.le he0).1 h1
  have h_ne_zero_999 : ψ 0 = 0 := by
    simp [h_arg_14695, Complex.zero_cpow (inv_ne_zero (Nat.cast_ne_zero.2 he0)), log_height_linear_family, zero_pow he0]
  have h_loc_21446 : 0 < δ ^ e := pow_pos hδ e
  have hdiff : ∀ z₀ : ℂ, z₀ ≠ 0 → ‖z₀‖ < δ ^ e → DifferentiableAt ℂ ψ z₀ := by
    intro z₀ hz₀ h_arg_14311
    set c := z₀ ^ ((e : ℂ)⁻¹) with h_arg_3144
    have hwe : ∀ z : ℂ, (c * (z / z₀) ^ ((e : ℂ)⁻¹)) ^ e = z := by
      intro z
      rw [mul_pow, hcp, hcp, mul_div_cancel₀ _ hz₀]
    have h_loc_5482 : ψ =ᶠ[𝓝 z₀] fun z ↦ h (c * (z / z₀) ^ ((e : ℂ)⁻¹)) ^ e := by
      have hopen : IsOpen {z : ℂ | ‖z‖ < δ ^ e} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds h_arg_14311] with z hz
      exact h_loc_17515 z _ (h_loc_18716 z _ hz (hwe z)) (hwe z)
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h_loc_5482
    have hc1 : c * (z₀ / z₀) ^ ((e : ℂ)⁻¹) = c := by simp [div_self hz₀]
    have h_le_1425 : ‖c‖ < δ := h_loc_18716 z₀ c h_arg_14311 (hcp z₀)
    have h_loc_6867 : DifferentiableAt ℂ h (c * (z₀ / z₀) ^ ((e : ℂ)⁻¹)) := by
      rw [hc1]; exact (hball c h_le_1425).1.differentiableAt
    have hw : DifferentiableAt ℂ (fun z ↦ c * (z / z₀) ^ ((e : ℂ)⁻¹)) z₀ := by
      refine DifferentiableAt.const_mul ?_ c
      refine (differentiableAt_id.div_const z₀).cpow (differentiableAt_const _) ?_
      simp [div_self hz₀]
    exact (h_loc_6867.comp z₀ hw).pow e
  have h_loc_16451 : Tendsto (fun z : ℂ ↦ z ^ ((e : ℂ)⁻¹)) (𝓝 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨ε ^ e, pow_pos hε e, fun z hz ↦ ?_⟩
    rw [dist_zero_right] at hz ⊢
    have h1 : ‖z ^ ((e : ℂ)⁻¹)‖ ^ e < ε ^ e := by rw [← norm_pow, hcp]; exact hz
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le he0).1 h1
  have hcont : ContinuousAt ψ 0 := by
    have h1 := (weighted_polynomial_element_1.continuousAt.tendsto.comp h_loc_16451).pow e
    rw [ContinuousAt, h_ne_zero_999]
    rw [log_height_linear_family, zero_pow he0] at h1
    exact h1
  have h_loc_23242 : AnalyticAt ℂ ψ 0 := by
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hcont
    have hopen : IsOpen {z : ℂ | ‖z‖ < δ ^ e} := isOpen_lt continuous_norm continuous_const
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simpa using h_loc_21446)),
      self_mem_nhdsWithin] with z hz h_loc_8439
    exact hdiff z h_loc_8439 hz
  refine ⟨ψ, h_loc_23242, h_ne_zero_999, ?_, ?_⟩
  ·
    have hA := (hasDerivAt_iff_tendsto_slope.1 h_loc_23242.differentiableAt.hasDerivAt)
    have hB := (hasDerivAt_iff_tendsto_slope.1 h_le_545).pow e
    have hpe : Tendsto (fun v : ℂ ↦ v ^ e) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 := ((continuous_pow e).tendsto (0 : ℂ)).mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
        rwa [zero_pow he0] at h1
      · filter_upwards [self_mem_nhdsWithin] with v wed_100
        exact pow_ne_zero _ wed_100
    have hA' := hA.comp hpe
    refine tendsto_nhds_unique (hA'.congr' ?_) hB
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with v wed_100
    have hv' : ‖v‖ < δ := by simpa using wed_100
    simp only [Function.comp_apply, slope_def_field, h_loc_17515 _ v hv' rfl, h_ne_zero_999, log_height_linear_family, sub_zero, div_pow]
  ·
    have hgt : Tendsto g (𝓝 τ₀) (𝓝 0) := by
      have h1 := hg.continuousAt.tendsto
      rwa [hg0] at h1
    filter_upwards [hleft, hgt.eventually (Metric.ball_mem_nhds (0 : ℂ) hδ)] with τ h1 h2
    have h2' : ‖g τ‖ < δ := by simpa using h2
    rw [h_loc_17515 _ (g τ) h2' rfl]
    simp only [h_loc_9194, h1]

end Corollaries_1
