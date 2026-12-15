module
public import P.ThetaCoordinatesNeZero_M09210

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 Matrix
open scoped MatrixGroups

theorem prime_residue_matrix_property_1 : tensor_action_mul_3 := by
  intro p _ ρ g h φ
  funext x
  simp only [tensor_action_1, map_mul, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end w_arith.Variants_1.is_surjective_mod_prime
