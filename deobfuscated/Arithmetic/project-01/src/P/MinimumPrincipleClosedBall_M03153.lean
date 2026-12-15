import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.DirectionalHessian

private lemma hessian_nonneg_of_local_min {v : ℂ → ℝ} {z : ℂ} (wed_100 : ContDiffAt ℝ 2 v z) (stable_subspace_of_commuting_span : IsLocalMin v z)
    (w : ℂ) : 0 ≤ fderiv ℝ (fderiv ℝ v) z w w := by
  set φ : ℝ → ℝ := fun t => v (z + t • w)
  have exi_115 : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 v y := wed_100.eventually (by simp)
  have hlc : Continuous (fun t : ℝ => z + t • w) := by fun_prop
  have h_loc_17868 : Tendsto (fun t : ℝ => z + t • w) (𝓝 0) (𝓝 z) := by
    simpa using hlc.tendsto 0
  have coefficient_linear_map_3 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z + s • w) w t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const w).const_add z
  have h_loc_19202 : deriv φ =ᶠ[𝓝 0] fun t => fderiv ℝ v (z + t • w) w := by
    filter_upwards [h_loc_17868.eventually exi_115] with t ht
    have hd : DifferentiableAt ℝ v (z + t • w) := ht.differentiableAt (by norm_num)
    exact (hd.hasFDerivAt.comp_hasDerivAt t (coefficient_linear_map_3 t)).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ v) z :=
    (wed_100.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have has_deriv_at_linear_mul_difference : HasDerivAt (fun t : ℝ => fderiv ℝ v (z + t • w) w) (fderiv ℝ (fderiv ℝ v) z w w) 0 := by
    have h1 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) z) (z + (0 : ℝ) • w) := by
      simpa using hfd.hasFDerivAt
    have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ v (z + t • w)) (fderiv ℝ (fderiv ℝ v) z w) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) h1 (coefficient_linear_map_3 0)
    have h4 := h3.clm_apply (hasDerivAt_const (0 : ℝ) w)
    simpa using h4
  have hφ2 : deriv (deriv φ) 0 = fderiv ℝ (fderiv ℝ v) z w w := by
    rw [h_loc_19202.deriv_eq]; exact has_deriv_at_linear_mul_difference.deriv
  by_contra hneg
  push Not at hneg
  have hφ1 : deriv φ 0 = 0 := by
    rw [h_loc_19202.eq_of_nhds]; simp [stable_subspace_of_commuting_span.fderiv_eq_zero]
  have hcont : ContinuousAt φ 0 := by
    have : ContinuousAt v (z + (0 : ℝ) • w) := by simpa using wed_100.continuousAt
    exact ContinuousAt.comp (g := v) (f := fun t : ℝ => z + t • w) (x := (0 : ℝ)) this hlc.continuousAt
  have hmax : IsLocalMax φ 0 := isLocalMax_of_deriv_deriv_neg (by rw [hφ2]; exact hneg) hφ1 hcont
  have h_loc_17984 : IsLocalMin φ 0 := by
    have hm : IsLocalMin v (z + (0 : ℝ) • w) := by simpa using stable_subspace_of_commuting_span
    exact IsLocalMin.comp_continuous (g := fun t : ℝ => z + t • w) (b := (0 : ℝ)) hm hlc.continuousAt
  have hconst : ∀ᶠ t in 𝓝 (0 : ℝ), φ t = φ 0 := by
    filter_upwards [hmax, h_loc_17984] with t h1 h2 using le_antisymm h1 h2
  have has_matrix_derivative_at_ratio : deriv φ =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [hconst.eventually_nhds] with t ht
    have : φ =ᶠ[𝓝 t] fun _ => φ 0 := ht
    rw [this.deriv_eq]; simp
  have : deriv (deriv φ) 0 = 0 := by rw [has_matrix_derivative_at_ratio.deriv_eq]; simp
  linarith

theorem minimum_principle_closed_ball {v : ℂ → ℝ} {r : ℝ} (wed_100 : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 v z)
    (hc : ContinuousOn v (closedBall 0 r)) (hneg : ∀ z ∈ ball (0 : ℂ) r, mem_weight_subgroup_of_block_diagonal v z 1 < 0)
    (hb : ∀ z ∈ sphere (0 : ℂ) r, 0 ≤ v z) : ∀ z ∈ closedBall (0 : ℂ) r, 0 ≤ v z := by
  intro z hz
  by_contra hlt
  push Not at hlt
  obtain ⟨z₀, hz₀, stable_subspace_of_commuting_span⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMinOn ⟨z, hz⟩ hc
  have height_cons_one_le_sum : v z₀ < 0 := lt_of_le_of_lt (stable_subspace_of_commuting_span hz) hlt
  have h_mem_1017 : z₀ ∈ ball (0 : ℂ) r := by
    rcases (mem_closedBall.1 hz₀).lt_or_eq with h | h
    · exact mem_ball.2 h
    · exact absurd (hb z₀ (mem_sphere.2 h)) (not_le.2 height_cons_one_le_sum)
  have hloc : IsLocalMin v z₀ :=
    stable_subspace_of_commuting_span.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds h_mem_1017) ball_subset_closedBall)
  have h1 := hessian_nonneg_of_local_min (wed_100 z₀ h_mem_1017) hloc 1
  have h2 := hessian_nonneg_of_local_min (wed_100 z₀ h_mem_1017) hloc (I • 1)
  have h3 := hneg z₀ h_mem_1017
  unfold mem_weight_subgroup_of_block_diagonal at h3
  linarith

end w_arith.Hyperbolic_1.DirectionalHessian
