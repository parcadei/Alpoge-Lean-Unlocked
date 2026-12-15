module
public import P.Value_M06289
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

namespace w_arith.AnalyticHypotheses

theorem holomorphic_subalgebra.exists_differentiable_local_inverse_1 {ι : Type} [Fintype ι] [DecidableEq ι] {U : TopologicalSpace.Opens (ι → ℂ)}
    (f : ι → holomorphic_subalgebra U) (x₀ : U) (h : (holomorphic_subalgebra.complement_jacobian f).1 x₀ ≠ 0) :
    ∃ (r : ℝ) (ψ : (ι → ℂ) → ι → ℂ), 0 < r ∧ DifferentiableOn ℂ ψ (Metric.ball (fun i => (f i).1 x₀) r) ∧
      ψ (fun i => (f i).1 x₀) = x₀.1 ∧ ∀ v ∈ Metric.ball (fun i => (f i).1 x₀) r,
        ∃ wed_100 : ψ v ∈ U, ∀ i, (f i).1 ⟨ψ v, wed_100⟩ = v i := by
  let F : (ι → ℂ) → ι → ℂ := fun x i => holomorphic_subalgebra.exists_countable_compatible_extension (f i) x
  have h_loc_24323 : ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) F U := contDiffOn_pi.2 fun i => holomorphic_subalgebra.cont_diff_on_extension (f i)
  have dimension_eq : ContDiffAt ℂ 1 F x₀ := (h_loc_24323.contDiffAt (U.isOpen.mem_nhds x₀.2)).of_le (by exact_mod_cast le_top)
  have hdiff : ∀ i, DifferentiableAt ℂ (holomorphic_subalgebra.exists_countable_compatible_extension (f i)) x₀ :=
    fun i => holomorphic_subalgebra.differentiable_at_extension (f i) x₀.2
  have dif_105 : LinearMap.det (fderiv ℂ F x₀ : (ι → ℂ) →ₗ[ℂ] ι → ℂ) ≠ 0 := by
    rw [holomorphic_subalgebra.jacobian_eq_det_fderiv] at h
    rw [← LinearMap.det_toMatrix']
    convert h using 2
    ext s t
    simp [LinearMap.toMatrix'_apply, F, fderiv_pi hdiff]
  let e : (ι → ℂ) ≃L[ℂ] ι → ℂ := (LinearMap.equivOfDetNeZero _ dif_105).toContinuousLinearEquiv
  have he : (e : (ι → ℂ) →L[ℂ] ι → ℂ) = fderiv ℂ F x₀ := rfl
  have hF' : HasFDerivAt F (e : (ι → ℂ) →L[ℂ] ι → ℂ) x₀ := by
    rw [he]
    exact (dimension_eq.differentiableAt one_ne_zero).hasFDerivAt
  have hs : HasStrictFDerivAt F (e : (ι → ℂ) →L[ℂ] ι → ℂ) x₀ := dimension_eq.hasStrictFDerivAt' hF' one_ne_zero
  have h_loc_9372 : ContDiffAt ℂ 1 (hs.localInverse F e x₀) (F x₀) := dimension_eq.to_localInverse hF' one_ne_zero
  have hx₀ : F x₀ = fun i => (f i).1 x₀ := funext fun i => holomorphic_subalgebra.extend_apply_coe_1 (f i) x₀
  have hU : hs.localInverse F e x₀ ⁻¹' U ∈ nhds (F x₀) := by
    apply hs.localInverse_continuousAt.preimage_mem_nhds
    rw [hs.localInverse_apply_image]
    exact U.isOpen.mem_nhds x₀.2
  have exi_115 : ∀ᶠ y in nhds (F x₀), DifferentiableAt ℂ (hs.localInverse F e x₀) y ∧
      hs.localInverse F e x₀ y ∈ U ∧ F (hs.localInverse F e x₀ y) = y := by
    filter_upwards [h_loc_9372.eventually (by simp), hs.eventually_right_inverse, hU] with y h₁ h₂ h₃
    exact ⟨h₁.differentiableAt one_ne_zero, h₃, h₂⟩
  rw [hx₀] at exi_115
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 exi_115
  refine ⟨r, hs.localInverse F e x₀, hr, fun y hy => (hball y hy).1.differentiableWithinAt, ?_,
    fun v wed_100 => ⟨(hball v wed_100).2.1, fun i => ?_⟩⟩
  · rw [← hx₀]
    exact hs.localInverse_apply_image
  · rw [← holomorphic_subalgebra.extend_apply_coe_1]
    exact congrFun (hball v wed_100).2.2 i

end w_arith.AnalyticHypotheses
