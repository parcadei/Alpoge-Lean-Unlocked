import P.TrdegOfIndependentCoordinatePolynomial_M90680
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties_1.centralizes_rational_vector
open has_maximal_galois_displacement in
theorem polynomial_condition_of_normal_level_1 : DifferentialHypotheses → analytic_continuity_condition_8 := fun _ n r X Y π hp => by
  have chart_at_center_eq_self : ∀ y, joint_weight_filtration π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y) := hp.chart_at_center_eq_self
  refine ⟨fun c => ⟨⟨_, joint_weight_filtration_mk π c⟩, fun c' h hc => ⟨integral_of_derivation_valuation_bounds chart_at_center_eq_self h hc, fun y hy w => ?_⟩⟩,
    fun ν => ⟨fun y => eval_sum_elim_eq_algebra_map_mul fun i => ν (π y i), fun c c' W y h hl => ?_, fun a ha y w => ?_⟩⟩
  · rw [(section_linearization_product chart_at_center_eq_self h hc hy).1, (section_linearization_product chart_at_center_eq_self h hc hy).2]
    exact ⟨rfl, rfl⟩
  · replace h : joint_weight_filtration π c c' := h
    have hc := fun i => (hl i).1
    have hy := h.pow_mul_mem_of_span_mul_le.2 fun i => (hl i).2.1
    refine ⟨integral_of_derivation_valuation_bounds chart_at_center_eq_self h hc, hy, (h.ev hy fun i => (hl i).2.2).mono ?_⟩
    rintro _ ⟨x, hx, rfl, q⟩
    have e : local_linear_field (fun y => eval_sum_elim_eq_algebra_map_mul fun i => ν (π y i)) c' (c' x) = eval_sum_elim_eq_algebra_map_mul fun i => local_linear_field ν (c i) (c i (π x i)) := by
      unfold local_linear_field
      rw [(section_linearization_product chart_at_center_eq_self h hc hx).1, (section_linearization_product chart_at_center_eq_self h hc hx).2, c'.left_inv hx, block_operator_comp, block_operator_comp]
      exact congrArg eval_sum_elim_eq_algebra_map_mul (funext fun i => by rw [(c i).left_inv (h.pow_mul_mem_of_span_mul_le.1 hx i)])
    rw [e]
    simp only [← h.at hx] at q ⊢
    refine ⟨smooth_at_of_fibre_condition fun i => (q i).1, ?_⟩
    have f := (has_fderiv_at_coordinate_family (𝕜 := ℝ) fun i => (q i).1.differentiableAt (by simp)).fderiv
    refine Eq.trans ?_ (congrArg dist_le_of_approximates_linear f).symm
    rw [linear_approximation_family_apply, linear_approximation_family_apply, funext fun i => (q i).2]
  · rw [hp.g, hp.g, linear_approximation_family_apply, specialize_block_matrix, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [weighted_fibre_sum_recovers_target]; exact ha _ _
end ProjectiveVarieties_1.centralizes_rational_vector
