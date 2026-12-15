import P.ExistsBoundedAnnihilatorOfAeval_M58032
import P.MapAevalEqZeroOfKerLe_M53650
import P.WeierstrassDedekindValuationCondition_M00724
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.continuous_polynomial_bound
open Matrix Complex SiegelGeometry
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem block_sum_det_transform : InvolutionPreservingRepresentation (block_sum_equiv g r) = theta_coordinate_value_pow_four_transform g r := Set.ext fun T => and_congr_right' (by rw [block_inclusion_compression])
theorem homogeneous_sum_expansion (T : WittCoordinateLift (g + r)) : exists_homogeneous_of_bounded_polynomial T = exists_fraction_of_adjoin_eq (block_sum_equiv g r * (block_sum_equiv g r)ᵀ) T :=
  normalized_coordinates_mem_adjoin T _ (fun _ i => by simp) fun _ j => by simp [low]
theorem chart_fiber_eq (𝔨 : Lie (g + r)) (T : WittCoordinateLift (g + r)) : {T' ∈ InvolutionPreservingRepresentation (block_sum_equiv g r) | -I • transfer_invariant_valuation_predicate T' - -I • transfer_invariant_valuation_predicate T ∈ map_aeval_eq_zero_of_ker_le 𝔨} = is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔨 T := by
  rw [block_sum_det_transform]
  exact Set.ext fun T' => and_congr_right' (by rw [← smul_sub, Submodule.smul_mem_iff _ (neg_ne_zero.2 I_ne_zero)]; rfl)

theorem analytic_continuation_of_continuity (height_succ_le_pow_two : mv_polynomial_continuity_condition) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) : analytic_continuation_condition_40 := by
  intro g r 𝔩 T h
  have e : ∀ (𝔨 : Lie (g + r)) T, eval_eq_sum_of_degree_cover 𝔨 T = (map_aeval_eq_zero_of_ker_le 𝔨).map (ev T) := linearized_chart_map_eval
  have m : ∀ 𝔨 : Lie (g + r), is_admissible_matrix.dyadic_quadratic_valuation_bound 𝔨 T = Module.finrank ℂ ((map_aeval_eq_zero_of_ker_le 𝔨).map (ev T)) := fun 𝔨 =>
    congrArg (fun U : Submodule ℂ (WittCoordinateLift (g + r)) => Module.finrank ℂ U) (linearized_chart_map_eval 𝔨 T)
  obtain ⟨D, Φ, Ξ, a, b, c, d, f, s⟩ := exists_chart_for_parameter_fiber height_succ_le_pow_two transpose_inclusion_mul_inclusion conj_block_sum_equiv holds_for_admissible_forms.weierstrass_dedekind_valuation_condition holds_for_admissible_forms.weierstrass_analytic_differential_condition (H := fun T => -I • transfer_invariant_valuation_predicate T)
    (fun T t => by
      have := (number_field_polynomial_data_2 g r T (block_sum_det_transform.le t)).1
      rw [← homogeneous_sum_expansion]
      exact ⟨this.isUnit, exists_inverse_with_denominator_1 this⟩) (block_sum_det_transform.ge h.1) (g_of_lefschetz_and_symmetric_operators h.2.2) (period_product_symmetric (fun A a => (h.2.1 A a).1) h.1.1) (m 𝔩)
  rw [chart_fiber_eq] at a
  rw [← homogeneous_sum_expansion] at d
  refine ⟨D, Φ, Ξ, a, b, c, d, by simpa only [e] using f, fun 𝔨 k => (s _ (g_of_lefschetz_and_symmetric_operators k.2.2)).imp fun U u => ?_⟩
  have i := (core_condition_22 g r).1 {𝔩, 𝔨}
  rw [sInf_pair, iInf_pair] at i
  rw [m (𝔩 ⊓ 𝔨), e 𝔨, ← chart_fiber_eq 𝔨, show map_aeval_eq_zero_of_ker_le (𝔩 ⊓ 𝔨) = map_aeval_eq_zero_of_ker_le 𝔩 ⊓ map_aeval_eq_zero_of_ker_le 𝔨 from i]
  exact u

end is_admissible_matrix.continuous_polynomial_bound
