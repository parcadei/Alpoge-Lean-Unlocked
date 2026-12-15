import P.InvariantBlockSum_M33448
import P.BlockSumMemIff_M37088

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.LT.ComplexMatrices
open Matrix Complex SiegelGeometry

variable {g₁ r₁ g r : ℕ}

theorem transform_bound_of_continuation (h4 : upper_half_plane_action_laws) (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) (hX : polynomial_sum_bound s T ∈ theta_coordinate_value_pow_four_transform (g₁ + g) (r₁ + r)) :
    transfer_invariant_valuation_predicate (polynomial_sum_bound s T) = sum_root_multiplicity_eq_degree (transfer_invariant_valuation_predicate s) (transfer_invariant_valuation_predicate T) :=
  invariant_block_sum h4 ((block_sum_mem_iff s T).1 hX).1 ((block_sum_mem_iff s T).1 hX).2 hX

end is_admissible_matrix.LT.ComplexMatrices
