import P.PermutedCoordinateValuationGap_M68241
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.ExistsUniformTraceBound_M45529

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.AnalyticMatrixFamilies
open Matrix Filter Topology finite_scale_index.analytic_on_complex_ball.P
open finite_scale_index.analytic_on_complex_ball (local_parameter smooth_continuity_condition_2 height_estimate_of_quartic_duplication sum_100)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
variable {D : IsHypersurfacePresentation} {u u' g : complex_coordinate_condition D.n ℝ → ℂ} {k : ℕ} {y : complex_coordinate_condition D.n ℝ} {γ δ : matrix_transformation_group D.n}

theorem analytic_at_cone_coordinates (c : HomogeneousConePresentation D) (h : D.DifferentiablePointGerm u) : AnalyticOnNhd ℂ (fun v => u (c.pt v)) c.Ω := fun v wed_100 =>
  analytic_on_complex_ball.Y.analytic_chart_pullback h ((c.op.1.eventually_mem wed_100).mono fun w m => (c.bij.1 w m).1)
    ((holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials c.B.mulVecLin v).congr ((c.op.1.eventually_mem wed_100).mono fun w m => (holds_after_finite_extension.AnalyticMap_3.lower_right_block c m).symm))
theorem det_pow_mul_prod_det_eq (c : HomogeneousConePresentation D) (h : D.DifferentiablePointGerm u) (h' : D.DifferentiablePointGerm u') (hg : D.DifferentiablePointGerm g) (e : ∀ y ∈ D.X, u y * g y = u' y * g y)
    (n : ∃ y ∈ D.X, g y ≠ 0) : ∀ y ∈ D.X, u y = u' y := fun y hy => by
  obtain ⟨x, hx, n⟩ := n
  obtain ⟨m, p, -⟩ := c.bij.2 x hx
  have := (analytic_at_cone_coordinates c h).eqOn_of_preconnected_of_eventuallyEq (analytic_at_cone_coordinates c h') c.op.2.1.isPreconnected m
    ((((analytic_at_cone_coordinates c hg _ m).continuousAt.eventually_ne (by rwa [p])).and (c.op.1.eventually_mem m)).mono fun w a =>
      mul_right_cancel₀ a.1 (e _ (c.bij.1 w a.2).1)) (c.bij.2 y hy).1
  simpa only [(c.bij.2 y hy).2.1] using this
variable (cn : smooth_continuity_condition_2)
include cn
theorem analytic_at_transform (c : HomogeneousConePresentation D) (a : real_matrix_condition D.L D.y₀ γ) (h : D.DifferentiablePointGerm u) : D.DifferentiablePointGerm (height_estimate_of_quartic_duplication D γ k u) :=
  differentiable_germ_div_pow (f := fun y => u (arithmeticAction_1 γ y)) ((pull_differentiable_germ_iff c).2 ((((pull_differentiable_germ_iff c).1 h).comp (c.integral_of_derivation_valuation_bounds γ a).differentiableOn fun v m =>
    (c.bij.2 _ (matrix_action_mem_of_maps_le a (c.bij.1 v m).1)).1).congr fun v m => congrArg u (c.bij.2 _ (matrix_action_mem_of_maps_le a (c.bij.1 v m).1)).2.1.symm))
      (automorphy_factor_mem cn _).1 (fun _ hy => (valuation_subring_coordinate_criterion cn a hy).1) k
theorem bilinear_matrix_update (a : real_matrix_condition D.L D.y₀ γ) (hy : y ∈ D.X) : height_estimate_of_quartic_duplication D δ k u (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * height_estimate_of_quartic_duplication D (δ * γ) k u y := by
  rw [height_estimate_of_quartic_duplication, height_estimate_of_quartic_duplication, matrix_mul_action_eq_comp_apply, local_parameter_mul, (valuation_subring_coordinate_criterion cn a hy).2.1, mul_pow, ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn a hy).1)]
theorem low_weight_matrix_action (a : real_matrix_condition D.L D.y₀ γ) (b : real_matrix_condition D.L D.y₀ δ) (l : ∀ y ∈ D.X, u (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * u y) (hy : y ∈ D.X) :
    height_estimate_of_quartic_duplication D (γ * δ) k u y = height_estimate_of_quartic_duplication D δ k u y := by
  rw [height_estimate_of_quartic_duplication, height_estimate_of_quartic_duplication, matrix_mul_action_eq_comp_apply, local_parameter_mul, (valuation_subring_coordinate_criterion cn b hy).2.1, mul_pow, l _ (matrix_action_mem_of_maps_le b hy),
    mul_div_mul_left _ _ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn a (matrix_action_mem_of_maps_le b hy)).1)]
theorem automorphy_factor_transformation (a : real_matrix_condition D.L D.y₀ γ) (hy : y ∈ D.X) : height_estimate_of_quartic_duplication D γ k u y = u y ↔ u (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * u y := by
  rw [height_estimate_of_quartic_duplication, div_eq_iff (pow_ne_zero _ (valuation_subring_coordinate_criterion cn a hy).1), mul_comm]
theorem automorphy_factor_norm_bound : ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ γ, real_matrix_condition D.L D.y₀ γ → ∀ y ∈ D.X, 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y‖ := by
  obtain ⟨C, c, h, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h _ exists_bounded_polynomial_coefficients).2.2.2.2
  refine ⟨C, c, C0, fun γ a y hy => ?_⟩
  obtain ⟨-, deformed_anticommutator, -, cubic_parameter_bound, -⟩ := h y hy
  have adjoint_relation_of_local_coordinates : 0 ≤ C * (1 + ‖y‖) ^ c := by positivity
  have T1 := cubic_parameter_bound.trans (mul_le_of_le_one_right adjoint_relation_of_local_coordinates deformed_anticommutator)
  rw [← (valuation_subring_coordinate_criterion cn a hy).2.2] at cubic_parameter_bound
  have delta_le_initial_mul_pow_two := cubic_parameter_bound.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (h _ (matrix_action_mem_of_maps_le a hy)).2.1) adjoint_relation_of_local_coordinates)
  refine (one_le_sq_iff₀ (by positivity)).1 (delta_le_initial_mul_pow_two.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ T1 two_ne_zero) (sq_nonneg _)

end finite_scale_index.polynomial_differentiation_condition_1.AnalyticMatrixFamilies
