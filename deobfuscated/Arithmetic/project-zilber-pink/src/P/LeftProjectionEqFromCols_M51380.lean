import P.HasAnalyticBound_M12227

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace matrix_map_degree_bound

theorem left_projection_eq_from_cols (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    cast_int_matrix K (left_projection_matrix ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [left_projection_matrix, Matrix.one_apply, eq_comm]

theorem mul_log_two_le_integral_bound_1 (m : ℕ) : m * Real.log 2 ≤ scaled_observable_preserves_invariant_tensors m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [scaled_observable_preserves_invariant_tensors]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith

end matrix_map_degree_bound

open matrix_map_degree_bound in
theorem matrix_map_degree_bound_holds : matrix_map_degree_bound := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := PrimeMatrixMethods.lattice_product_comparison (cast_int_matrix A.F t) Λ
  have hX : A.B.toNormalizedMeasureAction.GeneratedSublattice X :=
    int_102.GeneratedSublattice.inf (int_102.GeneratedSublattice.sum_index_submodule (int_102.GeneratedSublattice.top ι) hΛ) (int_102.GeneratedSublattice.comap _ (int_102.GeneratedSublattice.bot κ))
  have cut := A.dg.cut X hX
  have is_unit_of_matrix_base_change : X.map (cast_int_matrix A.F (left_projection_matrix ι κ)) = Λ.exi_108 (cast_int_matrix A.F t) := by
    rw [left_projection_eq_from_cols]; exact PrimeMatrixMethods.map_lattice_product_fst _ _
  have hbot : A.dg.deg (X.exi_108 (cast_int_matrix A.F (inr_matrix ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (int_102.GeneratedSublattice.comap _ hX)
  have h_loc_6126 : 0 ≤ A.B.local_component_lifting (left_projection_matrix ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have exists_homogeneous_specialization := mul_log_two_le_integral_bound_1 (Fintype.card ι + Fintype.card κ)
  rw [is_unit_of_matrix_base_change, Fintype.card_sum] at cut
  push_cast at exists_homogeneous_specialization cut
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
