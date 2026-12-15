import P.ExistsBoundedAnnihilatorOfAeval_M58032

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.LT.ComplexMatrices
open Matrix Complex SiegelGeometry

variable {g₁ r₁ g r : ℕ}

@[simp] theorem cone_swap_left_cast (i : Fin g₁) : cone_add_add_swap g₁ r₁ g r (.inl (Fin.castAdd r₁ i)) = Fin.castAdd (r₁ + r) (Fin.castAdd g i) := by
  simp [cone_add_add_swap, Equiv.sumSumSumComm]
@[simp] theorem cone_add_add_swap_inl_tail (j : Fin r₁) : cone_add_add_swap g₁ r₁ g r (.inl (Fin.natAdd g₁ j)) = Fin.natAdd (g₁ + g) (Fin.castAdd r j) := by
  simp [cone_add_add_swap, Equiv.sumSumSumComm]
@[simp] theorem cone_swap_right_cast (i : Fin g) : cone_add_add_swap g₁ r₁ g r (.inr (Fin.castAdd r i)) = Fin.castAdd (r₁ + r) (Fin.natAdd g₁ i) := by
  simp [cone_add_add_swap, Equiv.sumSumSumComm]
@[simp] theorem cone_add_add_swap_inr_tail (j : Fin r) : cone_add_add_swap g₁ r₁ g r (.inr (Fin.natAdd g j)) = Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j) := by
  simp [cone_add_add_swap, Equiv.sumSumSumComm]

theorem reindex_block_diagonal_apply (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) (a b) :
    polynomial_sum_bound s T (cone_add_add_swap g₁ r₁ g r a) (cone_add_add_swap g₁ r₁ g r b) = fromBlocks s 0 0 T a b := by
  simp [polynomial_sum_bound, reindex_apply]

end is_admissible_matrix.LT.ComplexMatrices
