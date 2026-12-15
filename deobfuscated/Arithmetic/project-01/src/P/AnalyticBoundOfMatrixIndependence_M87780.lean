import P.DifferentialHeightData_M94968
import P.ScaledMulMemFiltration_M32394
set_option autoImplicit false

open Filter Topology SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
open Matrix hiding vec
open scoped InnerProductSpace

namespace ProjectiveVarieties_1.centralizes_rational_vector
theorem analytic_bound_of_matrix_independence : exists_spanning_family_with_det_norm_sq → local_reduction_derivative_condition → analytic_derivative_hypothesis := by
  intro gp derivative_transformed_section B _ _ _ n r O θ 𝓗 h p Φ t₀ x ana_103 m hx pos
  obtain ⟨C, A, Y, C0, -, AnalyticPolynomials_1, du, -, ho⟩ := h.frame _ m
  obtain ⟨y, mul_vec_eq_zero_iff_of_intertwining, sp, e⟩ := (gp _ p fun a => ev (x a (Φ t₀))).2.2.2.2.2 pos
  obtain ⟨K, K0, hK⟩ := ana_103.differentiableAt.isBigO_sub.exists_nonneg
  have quadratic_forms_eq_sum_embeddings : ∀ β : Fin r → ℂ, exists_bounded_radical_certificate β = ‖ev β‖ ^ 2 := fun β => (EuclideanSpace.norm_sq_eq (ev β)).symm
  refine derivative_transformed_section p (fun t => Matrix.of fun a b => ⟪ev (Y (Φ t) *ᵥ (y a).ofLp), ev (x b (Φ t))⟫_ℂ) _ t₀ 0 (p * (C * K ^ 3)) (fun a b => ?_) pos ?_ ?_
  · exact (card_common_zeros_le_of_not_dvd.analytic_comp_along_curve ana_103 (ho _ (hx b).1) fun i => star ((y a).ofLp i)).congr (.of_forall fun t => (card_common_zeros_le_of_not_dvd.split_frame_polynomial_bound _ _ _).symm)
  · refine Eq.trans (congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => ‖M.det‖ ^ 2) (Matrix.ext fun a b => ?_)) e
    exact congrArg (fun u => ⟪ev u, ev (x b (Φ t₀))⟫_ℂ) ((congrArg (· *ᵥ (y a).ofLp) AnalyticPolynomials_1).trans (one_mulVec _))
  · filter_upwards [ana_103.continuousAt.eventually du, hK.bound] with t d l
    have g := gp _ p fun a => ev (x a (Φ t))
    refine ⟨_, fun a b => (congrArg norm (sub_self _)).trans_le (norm_zero.trans_le (by positivity)),
      card_common_zeros_le_of_not_dvd.exists_exponential_counting_parameters g.2.1 C0 (norm_nonneg _) l (g.2.2.2.2.1 fun a => ev (Y (Φ t) *ᵥ (y a).ofLp)) fun a => ?_⟩
    have q := d.2.2 (y a).ofLp
    have u : ‖ev (y a).ofLp‖ = 1 := mul_vec_eq_zero_iff_of_intertwining.1 a
    have z : ‖ev (0 : Fin r → ℂ)‖ = 0 := norm_zero
    rw [card_common_zeros_le_of_not_dvd.scaled_mul_mem_filtration (fun b => (hx b).2 _) (sp.le (Submodule.subset_span ⟨a, rfl⟩)), quadratic_forms_eq_sum_embeddings, quadratic_forms_eq_sum_embeddings, quadratic_forms_eq_sum_embeddings, quadratic_forms_eq_sum_embeddings, u, z] at q
    nlinarith [sq_nonneg ‖ev ((θ (Φ t₀) (Φ t - Φ t₀))ᴴ *ᵥ (y a).ofLp)‖]
end ProjectiveVarieties_1.centralizes_rational_vector
