import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.ComplexDifferentiation_2

open Complex Set Filter Topology

noncomputable def valuation_eval_degree_bound (g s : ℂ → ℂ) (z : ℂ) : ℂ :=
  if s z = 0 then deriv g z / deriv s z else g z / s z

theorem eval_eq_div_of_ne_zero {g s : ℂ → ℂ} {z : ℂ} (h : s z ≠ 0) : valuation_eval_degree_bound g s z = g z / s z := by
  simp [valuation_eval_degree_bound, h]

theorem evaluation_at_zero_eq_deriv_ratio {g s : ℂ → ℂ} {z : ℂ} (h : s z = 0) :
    valuation_eval_degree_bound g s z = deriv g z / deriv s z := by
  simp [valuation_eval_degree_bound, h]

theorem mul_regularized_quotient {g s : ℂ → ℂ} {z : ℂ} (hg : s z = 0 → g z = 0) : s z * valuation_eval_degree_bound g s z = g z := by
  by_cases h : s z = 0
  · simp [h, hg h]
  · rw [eval_eq_div_of_ne_zero h]; field_simp

theorem differentiable_removable_quotient {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U) {z : ℂ} (hz : z ∈ U)
    (house_zero_2 : s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableAt ℂ (valuation_eval_degree_bound g s) z := by
  have h_loc_12974 : U ∈ 𝓝 z := hU.mem_nhds hz
  by_cases h0 : s z = 0
  · obtain ⟨h_ne_zero_105, hds⟩ := house_zero_2 h0
    have dg : DifferentiableOn ℂ (dslope g z) U := (Complex.differentiableOn_dslope h_loc_12974).2 hg
    have derivative_transformed_section : DifferentiableOn ℂ (dslope s z) U := (Complex.differentiableOn_dslope h_loc_12974).2 hs
    have h_ne_zero_169 : dslope s z z ≠ 0 := by rw [dslope_same]; exact hds
    have hcont : ContinuousAt (dslope s z) z := (derivative_transformed_section.differentiableAt h_loc_12974).continuousAt
    have exi_115 : ∀ᶠ w in 𝓝 z, dslope s z w ≠ 0 := hcont.eventually_ne h_ne_zero_169
    have heq : valuation_eval_degree_bound g s =ᶠ[𝓝 z] fun w => dslope g z w / dslope s z w := by
      filter_upwards [exi_115] with w hw
      by_cases hwz : w = z
      · subst hwz; rw [evaluation_at_zero_eq_deriv_ratio h0, dslope_same, dslope_same]
      · have h_loc_13792 : w - z ≠ 0 := sub_ne_zero.2 hwz
        have hlo_119 : s w ≠ 0 := by
          intro hlo_119; apply hw
          rw [dslope_of_ne _ hwz, slope_def_module, hlo_119, h0]; simp
        rw [eval_eq_div_of_ne_zero hlo_119, dslope_of_ne _ hwz, dslope_of_ne _ hwz, slope_def_module,
          slope_def_module, h_ne_zero_105, h0]
        simp only [sub_zero, smul_eq_mul]
        field_simp
    exact ((dg.differentiableAt h_loc_12974).div (derivative_transformed_section.differentiableAt h_loc_12974) h_ne_zero_169).congr_of_eventuallyEq heq
  · have hcont : ContinuousAt s z := (hs.differentiableAt h_loc_12974).continuousAt
    have exi_115 : ∀ᶠ w in 𝓝 z, s w ≠ 0 := hcont.eventually_ne h0
    have heq : valuation_eval_degree_bound g s =ᶠ[𝓝 z] fun w => g w / s w := by
      filter_upwards [exi_115] with w hw; rw [eval_eq_div_of_ne_zero hw]
    exact ((hg.differentiableAt h_loc_12974).div (hs.differentiableAt h_loc_12974) h0).congr_of_eventuallyEq heq

theorem differentiable_on_regularized_quotient {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (house_zero_2 : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableOn ℂ (valuation_eval_degree_bound g s) U :=
  fun z hz => (differentiable_removable_quotient hU hg hs hz (house_zero_2 z hz)).differentiableWithinAt

theorem continuous_on_regularized_quotient {g s : ℂ → ℂ} {U F : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (constantH_1 : ContinuousOn g F) (aev_102 : Continuous s)
    (house_zero_2 : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ F, z ∉ U → s z ≠ 0) : ContinuousOn (valuation_eval_degree_bound g s) F := by
  intro z hz
  by_cases h_loc_11508 : z ∈ U
  · exact (differentiable_removable_quotient hU hg hs h_loc_11508 (house_zero_2 z h_loc_11508)).continuousAt.continuousWithinAt
  · have h0 := hout z hz h_loc_11508
    have exi_115 : ∀ᶠ w in 𝓝 z, s w ≠ 0 := aev_102.continuousAt.eventually_ne h0
    have heq : valuation_eval_degree_bound g s =ᶠ[𝓝[F] z] fun w => g w / s w := by
      filter_upwards [nhdsWithin_le_nhds exi_115] with w hw; rw [eval_eq_div_of_ne_zero hw]
    exact ((constantH_1 z hz).div aev_102.continuousAt.continuousWithinAt h0).congr_of_eventuallyEq heq
      (eval_eq_div_of_ne_zero h0)

theorem quotient_bound_of_simple_zeros {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : Differentiable ℂ s)
    (constantH_1 : ContinuousOn g (closure U))
    (house_zero_2 : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ closure U, z ∉ U → s z ≠ 0) : DiffContOnCl ℂ (valuation_eval_degree_bound g s) U :=
  ⟨differentiable_on_regularized_quotient hU hg hs.differentiableOn house_zero_2,
    continuous_on_regularized_quotient hU hg hs.differentiableOn constantH_1 hs.continuous house_zero_2 hout⟩

end residue_matrix_condition_6.WeierstrassPolynomials_1.ComplexDifferentiation_2
