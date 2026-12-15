import P.HilbertGrowthAndCardBound_M55593

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets int_102 int_102.Sub

theorem prime_matrix_bound_of_norm_estimate (disjoint_average_norm_dist_bounds : matrix_map_submodule_inclusion) : local_matrix_error_zero_of_left_inverse := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : cast_int_matrix A.F s * cast_int_matrix A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - cast_int_matrix A.F t * cast_int_matrix A.F s = cast_int_matrix A.F (1 - t * s) := by
    ext i j
    simp [cast_int_matrix, Matrix.mul_apply, Matrix.one_apply]
  have h_loc_2541 : S.map (cast_int_matrix A.F t) = (⊤ ⊓ S.exi_108 (cast_int_matrix A.F s)) ⊓ Sub.exi_108 (cast_int_matrix A.F (1 - t * s)) ⊥ := by
    rw [matrix_kernel_intersection_formula hc, top_inf_eq, inf_comm, e]
  have h_loc_16210 : A.B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix A.F t)) ≤ (A.B.disjoint_average_norm_dist_bounds ℓ S).map t := by
    rw [h_loc_2541, (disjoint_average_norm_dist_bounds A ℓ (1 - t * s) _).2.2.1, A.B.local_lattice_map_eq_inf, matrix_kernel_intersection_formula h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.exi_101 ℓ).T.ree_100 h_loc_16210

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
