import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.DifferentiableRestriction

variable {n : ℕ}

private theorem admissible_real_part_of_holomorphic_mul {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {h : Space_1 n → ℂ}
    (hh : DifferentiableOn ℂ h Ω) (c : ℂ) : admissible_weight_1 Ω (fun z => (c * h z).re) := by
  have hcont : ContinuousOn (fun z => (c * h z).re) Ω :=
    continuous_re.comp_continuousOn (continuousOn_const.mul hh.continuousOn)
  refine ⟨⟨hcont.upperSemicontinuousOn, fun y hy => ⟨(c * h y).re - 1, ?_⟩⟩, fun y v wed_100 => ?_⟩
  · have hat := hcont.continuousAt (h_mem_2487.mem_nhds hy)
    filter_upwards [hat.preimage_mem_nhds (Ioi_mem_nhds (sub_one_lt _))] with z hz
    exact le_of_lt hz
  · set g : ℂ → ℂ := fun ζ => c * h (y + ζ • v) with hg
    have hgd : DifferentiableOn ℂ g (closedBall 0 1) := by
      intro ζ hζ
      have hd : DifferentiableAt ℂ h (y + ζ • v) := hh.differentiableAt (h_mem_2487.mem_nhds (wed_100 ζ hζ))
      have hl : DifferentiableAt ℂ (fun ζ : ℂ => y + ζ • v) ζ :=
        (differentiableAt_const _).add (differentiableAt_id.smul_const v)
      exact ((differentiableAt_const c).mul (hd.comp ζ hl)).differentiableWithinAt
    have nonvanishing_on_closed_ball_of_frequently : DiffContOnCl ℂ g (ball 0 |1|) := by
      rw [abs_one]
      exact hgd.diffContOnCl_ball le_rfl
    have h_loc_21451 := nonvanishing_on_closed_ball_of_frequently.circleAverage
    have hint : CircleIntegrable g 0 1 :=
      (hgd.continuousOn.mono sphere_subset_closedBall).circleIntegrable zero_le_one
    have twisted_real_part_cosine_bound : Real.circleAverage (fun ζ => (c * h (y + ζ • v)).re) 0 1 = (Real.circleAverage g 0 1).re :=
      reCLM.circleAverage_comp_comm hint
    rw [twisted_real_part_cosine_bound, h_loc_21451]
    simp [hg]

theorem holomorphic_cutoff_mean_value (h_loc_22687 : analytic_function_regularity) {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ)
    {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {h : Space_1 n → ℂ} (hh : DifferentiableOn ℂ h Ω) {s : ℝ} (hs : 0 < s)
    {y : Space_1 n} (hy : closedBall y s ⊆ Ω) : ∫ ζ, ρ ζ • h (y + s • ζ) = h y := by
  set F : Space_1 n → ℂ := fun ζ => ρ ζ • h (y + s • ζ) with hF
  have hmem : ∀ ζ ∈ tsupport ρ, y + s • ζ ∈ Ω := by
    intro ζ hζ
    apply hy
    have h1 : ‖ζ‖ < 1 := by simpa using hρ.2.2.1 hζ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    nlinarith [norm_nonneg ζ]
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro ζ
    by_cases hζ : ζ ∈ tsupport ρ
    · have hd : ContinuousAt h (y + s • ζ) := hh.continuousOn.continuousAt (h_mem_2487.mem_nhds (hmem ζ hζ))
      have hl : ContinuousAt (fun ζ : Space_1 n => y + s • ζ) ζ := by fun_prop
      exact (continuous_ofReal.comp hρ.1.continuous).continuousAt.mul (ContinuousAt.comp (g := h) hd hl)
    · have h0 : ρ =ᶠ[𝓝 ζ] 0 := notMem_tsupport_iff_eventuallyEq.1 hζ
      have : F =ᶠ[𝓝 ζ] fun _ => 0 := by
        filter_upwards [h0] with z hz
        simp [hF, hz]
      exact continuousAt_const.congr this.symm
  have h_loc_19504 : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport _)
      (hρ.2.2.1.trans ball_subset_closedBall)
  have hFi : Integrable F := hFc.integrable_of_hasCompactSupport (h_loc_19504.smul_right (f' := fun ζ => h (y + s • ζ)))
  have key : ∀ c : ℂ, (c * h y).re ≤ (c * ∫ ζ, F ζ).re := by
    intro c
    have hle := ((h_loc_22687 n).2 Ω (fun z => (c * h z).re) ρ h_mem_2487 (admissible_real_part_of_holomorphic_mul h_mem_2487 hh c) hρ).2 s hs y hy
    refine hle.2.1.trans (le_of_eq ?_)
    rw [scaled_weight_operator, ← integral_const_mul, ← reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
      (hFi.const_mul c)]
    congr 1
    ext ζ
    simp only [hF, real_smul, reCLM_apply, mul_re, mul_im, ofReal_re, ofReal_im]
    ring
  apply Complex.ext
  · have h1 := key 1
    have h2 := key (-1)
    simp only [one_mul, neg_mul, neg_re] at h1 h2
    linarith
  · have h1 := key I
    have h2 := key (-I)
    simp only [I_mul_re, neg_mul, neg_re, neg_neg] at h1 h2
    linarith

end w_arith.Hyperbolic_1.DifferentiableRestriction
