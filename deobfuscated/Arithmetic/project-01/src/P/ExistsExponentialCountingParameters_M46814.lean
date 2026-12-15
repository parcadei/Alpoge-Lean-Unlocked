import P.ExistsMultipleOfEigenvalueMem_M99354
import P.ScaledMulMemFiltration_M32394
set_option autoImplicit false

open Filter Topology SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
open Matrix hiding vec
open scoped InnerProductSpace

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem finite_analytic_law.exists_exponential_counting_parameters {N D a P k τ c : ℝ} (is_compatible_lie_extension : 0 < N) (padic_field_derivation : 0 ≤ D) (h : D ≤ N⁻¹ * (a * P))
    (q : a ^ 2 ≤ N ^ 2 + τ ^ 2 * k + c * N ^ 2) : D ^ 2 * Real.exp (-(k / N ^ 2) * τ ^ 2 - c) ≤ P ^ 2 := by
  have h1 : D ^ 2 ≤ (N⁻¹ * (a * P)) ^ 2 := pow_le_pow_left₀ padic_field_derivation h 2
  have h2 : a ^ 2 ≤ N ^ 2 * Real.exp (k / N ^ 2 * τ ^ 2 + c) := by
    refine q.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg N)))
    field_simp
    ring
  have e : -(k / N ^ 2) * τ ^ 2 - c = -(k / N ^ 2 * τ ^ 2 + c) := by ring
  rw [e, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine h1.trans ?_
  calc (N⁻¹ * (a * P)) ^ 2 = P ^ 2 / N ^ 2 * a ^ 2 := by field_simp
    _ ≤ P ^ 2 / N ^ 2 * (N ^ 2 * Real.exp (k / N ^ 2 * τ ^ 2 + c)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 is_compatible_lie_extension.ne')]

theorem analytic_continuity_of_independent_matrix : exists_spanning_family_with_det_norm_sq → local_reduction_derivative_condition → directional_certificate_growth_condition := by
  intro _ derivative_transformed_section B _ _ _ n r O θ 𝓗 h s m x hx ne w
  obtain ⟨C, A, Y, C0, -, AnalyticPolynomials_1, du, -, ho⟩ := h.frame _ m
  have quadratic_forms_eq_sum_embeddings : ∀ β : Fin r → ℂ, exists_bounded_radical_certificate β = ‖ev β‖ ^ 2 := fun β => (EuclideanSpace.norm_sq_eq (ev β)).symm
  have pos : 0 < ‖ev (x s)‖ := norm_pos_iff.2 fun e => ne (congrArg WithLp.ofLp e)
  have ana_103 : AnalyticAt ℂ (fun t : ℂ => s + t • w) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have e0 : s + (0 : ℂ) • w = s := by rw [zero_smul, add_zero]
  have nm : ∀ z : ℂ, ‖(Matrix.of fun _ _ : Fin 1 => ((‖ev (x s)‖⁻¹ : ℝ) : ℂ) * z).det‖ = ‖ev (x s)‖⁻¹ * ‖z‖ := fun z => by
    rw [det_fin_one, Matrix.of_apply, norm_mul, Complex.norm_real, norm_inv, norm_norm]
  refine derivative_transformed_section 1 (fun t => Matrix.of fun _ _ => ((‖ev (x s)‖⁻¹ : ℝ) : ℂ) * ⟪ev (Y (s + t • w) *ᵥ x s), ev (x (s + t • w))⟫_ℂ)
    _ 0 _ (C * ‖w‖ ^ 3) (fun a b => ?_) ?_ ?_ ?_
  · have ho' : ∀ᶠ t in 𝓝 (s + (0 : ℂ) • w), DifferentiableAt ℂ (fun t => (Y t)ᴴ *ᵥ x t) t := by
      rw [e0]
      exact ho x hx
    exact analyticAt_const.mul ((card_common_zeros_le_of_not_dvd.analytic_comp_along_curve ana_103 ho' fun i => star (x s i)).congr (.of_forall fun t => (card_common_zeros_le_of_not_dvd.split_frame_polynomial_bound _ _ _).symm))
  · show 0 < exists_bounded_radical_certificate (x (s + (0 : ℂ) • w))
    rw [e0, quadratic_forms_eq_sum_embeddings]
    positivity
  · show _ = exists_bounded_radical_certificate (x (s + (0 : ℂ) • w))
    rw [nm, e0, AnalyticPolynomials_1, one_mulVec, quadratic_forms_eq_sum_embeddings, ← inner_self_re_eq_norm, inner_self_eq_norm_sq]
    field_simp
  · have h_loc_1751 : ∀ᶠ t in 𝓝 (s + (0 : ℂ) • w), derivation_coordinate_condition (θ s (t - s)) (A t) (Y t) (C * ‖t - s‖ ^ 3) := by
      rw [e0]
      exact du
    filter_upwards [ana_103.continuousAt.eventually h_loc_1751] with t d
    refine ⟨_, fun a b => (congrArg norm (sub_self _)).trans_le (norm_zero.trans_le (by positivity)), ?_⟩
    have q := d.2.2 (x s)
    have u : exists_bounded_radical_certificate (θ s (s + t • w - s) *ᵥ x s) = ‖t‖ ^ 2 * exists_bounded_radical_certificate (θ s w *ᵥ x s) := by
      rw [add_sub_cancel_left, map_smul, smul_mulVec, quadratic_forms_eq_sum_embeddings, quadratic_forms_eq_sum_embeddings, ← mul_pow, ← norm_smul]
      rfl
    rw [u, add_sub_cancel_left, norm_smul, quadratic_forms_eq_sum_embeddings (x s), quadratic_forms_eq_sum_embeddings (Y _ *ᵥ _), quadratic_forms_eq_sum_embeddings (_ᴴ *ᵥ _)] at q
    rw [nm, quadratic_forms_eq_sum_embeddings (x s), quadratic_forms_eq_sum_embeddings (x (s + t • w)), sub_zero]
    refine finite_analytic_law.exists_exponential_counting_parameters pos (by positivity) (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)) ?_
    nlinarith [sq_nonneg ‖ev ((θ s (t • w))ᴴ *ᵥ x s)‖]

end ProjectiveVarieties_1.centralizes_rational_vector
