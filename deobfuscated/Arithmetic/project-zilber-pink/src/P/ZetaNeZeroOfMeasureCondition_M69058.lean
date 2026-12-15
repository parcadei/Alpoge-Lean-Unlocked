module

public import P.FirstThreeSubNeZero_M84533
public import P.EventuallyZeroOfDerivEqMul_M43013

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology

theorem zeta_ne_zero_of_measure_condition {δ : ℝ} (hδ : 0 < δ) (prime_measure_eq_3 : δ ≤ 1 / 2)
    (h : eventual_prime_scale_difference_bound δ) : ∀ s : ℂ, 1 - δ < s.re → riemannZeta s ≠ 0 := by
  obtain ⟨g, hg, hsum⟩ := exists_analytic_prime_series_correction
  obtain ⟨R, hR, hR'⟩ := exists_zeta_log_deriv_regular_part
  obtain ⟨B, hB, hAB⟩ :=
    prime_series_pole_expansion hg hR hR' hsum hδ prime_measure_eq_3 h
  intro ρ hρ hz
  have hζ : AnalyticOnNhd ℂ riemannZeta {w : ℂ | w ≠ 1} :=
    DifferentiableOn.analyticOnNhd
      (fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_compl_singleton
  set V : ℂ → ℂ := fun w => w ^ 2 * B (w - 1) + w + 1 + 1 / (w - 1) + g w with hV
  have key : ∀ w : ℂ, 1 < w.re → w.re < 2 → deriv riemannZeta w = -(V w * riemannZeta w) := by
    intro w hw exists_norm_reduction
    have hw1 : w ≠ 1 := by
      rintro rfl
      norm_num at hw
    have hw0 : w ^ 2 ≠ 0 := by
      refine pow_ne_zero _ fun h0 => ?_
      rw [h0] at hw
      norm_num at hw
    have h1 := hAB (w - 1) (by simp only [Complex.sub_re, Complex.one_re]; linarith)
      (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    simp only [zeta_auxiliary_function, complex_remainder, sub_add_cancel, hw1, ↓reduceIte] at h1
    rw [div_eq_iff hw0] at h1
    have h2 : -deriv riemannZeta w / riemannZeta w = V w := by
      simp only [hV]
      linear_combination h1
    rw [← h2]
    field_simp [riemannZeta_ne_zero_of_one_lt_re hw]
  have h_loc_4696 : ∀ w : ℂ, 1 - δ < w.re → w.re < 2 → w ≠ 1 → AnalyticAt ℂ V w := by
    intro w twisted_real_part_cosine_bound h_loc_14828 hw1
    have h_mem_1474 : AnalyticAt ℂ (fun z : ℂ => B (z - 1)) w :=
      AnalyticAt.comp (g := B) (f := fun z : ℂ => z - 1) (x := w)
        (hB (w - 1) ⟨by simp only [Complex.sub_re, Complex.one_re]; linarith,
          by simp only [Complex.sub_re, Complex.one_re]; linarith⟩)
        (analyticAt_id.sub analyticAt_const)
    have h_loc_18451 : AnalyticAt ℂ g w := hg w (by simp only [Set.mem_ofPred_eq]; linarith)
    exact (((((analyticAt_id.pow 2).mul h_mem_1474).add analyticAt_id).add analyticAt_const).add
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw1))).add h_loc_18451
  have h_mem_2233 : ∀ U : Set ℂ, Convex ℝ U → IsOpen U →
      (∀ w ∈ U, 1 - δ < w.re ∧ w.re < 2 ∧ w ≠ 1) →
      ∀ z₀ ∈ U, 1 < z₀.re → ρ ∈ U → False := by
    intro U hUc hUo hU z₀ h_mem_1780 hz₀ h_arg_4922
    have hpre := hUc.isPreconnected
    have h_lt_104 : z₀.re < 2 := (hU z₀ h_mem_1780).2.1
    have heq : Set.EqOn (deriv riemannZeta) (fun w => -(V w * riemannZeta w)) U :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (hζ.deriv.mono fun w hw => (hU w hw).2.2)
        (fun w hw => ((h_loc_4696 w (hU w hw).1 (hU w hw).2.1 (hU w hw).2.2).mul
          (hζ w (hU w hw).2.2)).neg)
        hpre h_mem_1780
        (by
          filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀,
            (isOpen_lt Complex.continuous_re continuous_const).mem_nhds h_lt_104]
            with w hw exists_norm_reduction using key w hw exists_norm_reduction)
    have h_loc_22933 : ∀ᶠ w in 𝓝 ρ, deriv riemannZeta w = -(V w * riemannZeta w) :=
      Filter.eventually_of_mem (hUo.mem_nhds h_arg_4922) fun w hw => heq hw
    have hloc := eventually_zero_of_deriv_eq_mul (hζ ρ (hU ρ h_arg_4922).2.2)
      (h_loc_4696 ρ (hU ρ h_arg_4922).1 (hU ρ h_arg_4922).2.1 (hU ρ h_arg_4922).2.2).continuousAt hz h_loc_22933
    have house_zero_2 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (hζ.mono fun w hw => (hU w hw).2.2) hpre h_arg_4922 hloc
    exact riemannZeta_ne_zero_of_one_lt_re hz₀ (house_zero_2 h_mem_1780)
  by_cases h_loc_16212 : 1 ≤ ρ.re
  · exact riemannZeta_ne_zero_of_one_le_re h_loc_16212 hz
  rw [not_le] at h_loc_16212
  have hopen : IsOpen ({w : ℂ | 1 - δ < w.re} ∩ {w : ℂ | w.re < 2}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hconv : Convex ℝ ({w : ℂ | 1 - δ < w.re} ∩ {w : ℂ | w.re < 2}) :=
    (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  rcases lt_trichotomy ρ.im 0 with has_fderiv_at_im_of_has_deriv_at | has_fderiv_at_im_of_has_deriv_at | has_fderiv_at_im_of_has_deriv_at
  · refine h_mem_2233 (({w : ℂ | 1 - δ < w.re} ∩ {w : ℂ | w.re < 2}) ∩ {w : ℂ | w.im < 0})
      (hconv.inter (convex_halfSpace_im_lt _))
      (hopen.inter (isOpen_lt Complex.continuous_im continuous_const))
      (fun w hw => ⟨hw.1.1, hw.1.2, fun h1 => by have h2 := hw.2; rw [h1] at h2; simp at h2⟩)
      (3 / 2 - Complex.I) ⟨⟨by norm_num; linarith, by norm_num⟩, by simp⟩ (by norm_num)
      ⟨⟨hρ, show ρ.re < 2 by linarith⟩, has_fderiv_at_im_of_has_deriv_at⟩
  · have hρr : ρ = ((ρ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [has_fderiv_at_im_of_has_deriv_at])
    rw [hρr] at hz
    exact riemann_zeta_ne_zero_of_mem_unit (by linarith) h_loc_16212 hz
  · refine h_mem_2233 (({w : ℂ | 1 - δ < w.re} ∩ {w : ℂ | w.re < 2}) ∩ {w : ℂ | 0 < w.im})
      (hconv.inter (convex_halfSpace_im_gt _))
      (hopen.inter (isOpen_lt continuous_const Complex.continuous_im))
      (fun w hw => ⟨hw.1.1, hw.1.2, fun h1 => by have h2 := hw.2; rw [h1] at h2; simp at h2⟩)
      (3 / 2 + Complex.I) ⟨⟨by norm_num; linarith, by norm_num⟩, by simp⟩ (by norm_num)
      ⟨⟨hρ, show ρ.re < 2 by linarith⟩, has_fderiv_at_im_of_has_deriv_at⟩

end com_125
