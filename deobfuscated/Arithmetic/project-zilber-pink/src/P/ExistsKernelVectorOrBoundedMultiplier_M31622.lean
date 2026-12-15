import P.ExistsQuarticDuplicationMatrix_M01975
import P.DistLeOfRareResidueError_M15208

set_option autoImplicit false
namespace finite_scale_index.period_coordinate_list
theorem exists_kernel_vector_or_bounded_multiplier (exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1) : filtration_even_theta_condition := fun s => by
  obtain ⟨c, -, hc⟩ := RankedValueSpace.BoundedLieFiltration.lie_word_functional_of_index_bounds s.hH.1
  refine (LocalUnitEstimates.exists_normal_closure_valuations exists_bounded_degree_coefficients s c).imp fun _ h => ⟨h.1, fun p e a b O _ j φ N Z u G' Γ ⟨P, M, L, _⟩ z hu eventually_one_le_weighted_norm_sq hs q => ?_⟩
  obtain ⟨c1, hp, -, -, -, hμ, co, -⟩ := h.2 p e a b
  subst a
  obtain ⟨Γ₀, w, k, up, e1, shifted_commutator_sandwich_eq_zero, e2⟩ := LocalUnitEstimates.dist_le_of_rare_residue_error ((hc p _ hp c1 hμ).2 O _ P.2 (Ideal.mem_span_singleton_self _)) P z hu hs q
  obtain ⟨E, rfl⟩ := LocalUnitEstimates.aeval_eq_zero_iff_linear_tests.1 eventually_one_le_weighted_norm_sq
  obtain ⟨x, hx, g, hg, spe_100⟩ := co O j φ N Γ₀ w P M L up (LocalUnitEstimates.aeval_eq_zero_iff_linear_tests.2 ⟨-((p : O) ^ (2 * N + 1) • (Γ₀.map φ * E)), by
    rw [← e1, mul_add, mul_one, mul_smul_comm, smul_neg, smul_smul, ← pow_add, show 2 * N + (2 * N + 1) = 4 * N + 1 by ring,
      add_neg_cancel_right]⟩)
  exact ⟨x, hx, _, LocalUnitEstimates.matrix_condition_mul_1 shifted_commutator_sandwich_eq_zero.1 hg, by rw [e2, spe_100, mul_assoc]⟩
end finite_scale_index.period_coordinate_list
