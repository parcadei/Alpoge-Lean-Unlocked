import P.WedgeDerivativePullbackSmul_M39739
import P.ExistsBoundedLocalIdealExpansion_M58861
import P.ContDiffAtSmulFderivApply_M93986
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace ProjectiveFinitePlaces
theorem ana_100 {Ψ h_loc_7724 : ℂ → ℝ} {t₀ : ℂ} {κ : ℝ} (h : local_growth_condition Ψ t₀ κ) (e : ∀ᶠ t in 𝓝 t₀, Ψ t = h_loc_7724 t) : local_growth_condition h_loc_7724 t₀ κ := by
  obtain ⟨g, C, a, b, c⟩ := h
  exact ⟨g, C, a, b.trans e.self_of_nhds, (c.and e).mono fun _ h => h.1.trans_eq h.2⟩
theorem g_of_lefschetz_and_symmetric_operators {k m : ℕ} (ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] analytic_parameter_space_3) (u : Fin m → EuclideanSpace ℂ (Fin k)) :
    vector_family_size (fun a => ι (u a)) = vector_family_size u :=
  congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M.det.re) (Matrix.ext fun _ _ => ι.inner_map_map _ _)
end ProjectiveFinitePlaces

open PolynomialEvaluation_6 ProjectiveFinitePlaces in
theorem valuation_specialization_and_first : ScaledAnalyticConditions → presentation_stability_condition fun _ J _ _ _ D => SubspaceDivisorData.valuation_specialization J D.ϑ ∧ SubspaceDivisorData.first J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy j m v z pos w => ?_, fun p U G G' P hc y hy n0 w => ?_⟩
  all_goals
    obtain ⟨k, O, θ, x, self_adjoint_lie_projection_option, hi, h⟩ := o.mv_polynomial_derivative_bound σ J J' D hD p U G G' P hc y hy
    obtain ⟨-, -, ι, hι⟩ := h y self_adjoint_lie_projection_option
  · have e0 : y + (0 : ℂ) • w = y := by simp
    simp only [hι, g_of_lefschetz_and_symmetric_operators] at pos
    refine ana_100 (o.card_common_zeros_le_of_not_dvd _ _ k O θ _ (o.C1 _ _ k O θ _ hi).1 m (fun t => y + t • w) 0
      (fun a t => (List.ofFn fun i => θ t (v a i)).prod *ᵥ x t) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (by simpa only [e0] using self_adjoint_lie_projection_option) (fun a => ⟨PolynomialEvaluation_6.gen θ x _ j (v a), fun v₀ => ?_⟩) (by simpa only [e0] using pos))
      ((AnalyticDerivative_2.mab_100 hi.isOpen self_adjoint_lie_projection_option w).mono fun t ht => ?_)
    · have q := z a v₀
      rw [hι, resolution_step_of_smooth] at q
      simp only [e0]
      exact congrArg WithLp.ofLp (ι.injective (q.trans (map_zero ι).symm))
    · obtain ⟨-, -, ι, hι⟩ := h _ ht
      simp only [hι, g_of_lefschetz_and_symmetric_operators]
  · have x0 : x y ≠ 0 := fun e => n0 (by
      rw [hι, exists_bounded_local_ideal_expansion, e]
      exact map_zero ι)
    have s := o.finite_analytic_law _ _ k O θ _ hi y self_adjoint_lie_projection_option x rfl x0 w
    rw [hι, hι, resolution_step_of_smooth, exists_bounded_local_ideal_expansion, exists_bounded_local_ideal_expansion, LinearIsometry.norm_map, LinearIsometry.norm_map, ← quadratic_forms_eq_sum_embeddings, ← quadratic_forms_eq_sum_embeddings]
    refine ana_100 s ((AnalyticDerivative_2.mab_100 hi.isOpen self_adjoint_lie_projection_option w).mono fun t ht => ?_)
    obtain ⟨-, -, ι, hι⟩ := h _ ht
    simp only [hι, exists_bounded_local_ideal_expansion, LinearIsometry.norm_map, quadratic_forms_eq_sum_embeddings]

end ProjectiveVarieties_1.centralizes_rational_vector
