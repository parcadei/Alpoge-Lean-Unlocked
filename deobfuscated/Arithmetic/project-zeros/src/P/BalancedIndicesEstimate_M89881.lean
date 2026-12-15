module

public import P.SumAuxiliaryDigitsEq_M79521
public import P.MatrixVectorPerturbationExpansion_M59348
public import P.MatrixActionMemOfMapsLe_M48381

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace PolynomialDeterminants

variable {A : DenseRationalPlaceSystem} {k : ℕ} (node : Fin k → ℤ)

namespace PrimitiveElementPresentation

def bal_100 (b : ℕ) (v : Fin k) : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ :=
  rectangular_polynomial_matrix (Polynomial.taylor (node v) (lagrange_numerator node v ^ (2 * b))) (2 * b) (2 * b)

theorem taylor_coordinate_bound (b : ℕ) : WeightedColumnData node b * Int_100 node b = Matrix.blockDiagonal (bal_100 node b) := by
  rw [taylor_coefficient_matrix_entry]
  ext ⟨m, v⟩ ⟨m', v'⟩
  simp [Matrix.blockDiagonal_apply, bal_100]

theorem balanced_matrix_above_diag (b : ℕ) (v : Fin k) (i j : Fin (2 * b)) (h : i < j) : bal_100 node b v i j = 0 := by
  simp only [bal_100, rectangular_polynomial_matrix]
  rw [Polynomial.coeff_mul_X_pow', if_neg (not_le.mpr (show (i : ℕ) < j from h))]

theorem balanced_matrix_diag (b : ℕ) (v : Fin k) (i : Fin (2 * b)) :
    bal_100 node b v i i = (lagrange_numerator node v).eval (node v) ^ (2 * b) := by
  simp only [bal_100, rectangular_polynomial_matrix]
  rw [Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.taylor_coeff_zero,
    Polynomial.eval_pow]

theorem coordinate_eval_ne_zero (hinj : Function.Injective node) (v : Fin k) : (lagrange_numerator node v).eval (node v) ≠ 0 := by
  simp only [lagrange_numerator, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_
  exact (Finset.mem_erase.mp hw).1 (hinj h).symm

theorem balanced_matrix_diag_ne_zero (hinj : Function.Injective node) (b : ℕ) (v : Fin k) (i : Fin (2 * b)) :
    cast_int_matrix ℚ (bal_100 node b v) i i ≠ 0 := by
  simp only [cast_int_matrix, Matrix.map_apply, balanced_matrix_diag]
  exact_mod_cast pow_ne_zero _ (coordinate_eval_ne_zero node hinj v)

theorem balanced_matrix_zero_above_diag (b : ℕ) (v : Fin k) (i j : Fin (2 * b)) (h : i < j) :
    cast_int_matrix ℚ (bal_100 node b v) i j = 0 := by
  simp [cast_int_matrix, Matrix.map_apply, balanced_matrix_above_diag node b v i j h]

theorem balanced_matrix_block_diagonal (b : ℕ) :
    cast_int_matrix ℚ (WeightedColumnData node b) * cast_int_matrix ℚ (Int_100 node b) = Matrix.blockDiagonal fun v => cast_int_matrix ℚ (bal_100 node b v) := by
  have h : cast_int_matrix ℚ (WeightedColumnData node b * Int_100 node b) = cast_int_matrix ℚ (WeightedColumnData node b) * cast_int_matrix ℚ (Int_100 node b) :=
    Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [← h, taylor_coordinate_bound]
  exact Matrix.blockDiagonal_map _ _ Int.cast_zero

theorem determinant_of_weighted_integral_realization (hinj : Function.Injective node) (b : ℕ) :
    IsUnit (cast_int_matrix ℚ (WeightedColumnData node b) * cast_int_matrix ℚ (Int_100 node b)).det := by
  rw [balanced_matrix_block_diagonal, Matrix.det_blockDiagonal, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  rw [Matrix.det_of_isLowerTriangular _ fun i j h => balanced_matrix_zero_above_diag node b v i j (OrderDual.toDual_lt_toDual.mp h)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => balanced_matrix_diag_ne_zero node hinj b v i

theorem map_lie_matrix_eq (hinj : Function.Injective node) (b : ℕ) {U : Fin k → Fin (2 * b) → A.M.Sub Unit}
    (hU : ∀ v, Monotone (U v)) :
    (assemble_coordinate_subspaces U).exi_108 (cast_int_matrix ℚ (WeightedColumnData node b) * cast_int_matrix ℚ (Int_100 node b)) = assemble_coordinate_subspaces U := by
  rw [balanced_matrix_block_diagonal]
  unfold assemble_coordinate_subspaces
  rw [int_102.Sub.product_coordinate_matrix_bounds]
  congr 1
  funext v
  exact weighted_sum_map_eq (hU v) (balanced_matrix_zero_above_diag node b v) (balanced_matrix_diag_ne_zero node hinj b v)

end PrimitiveElementPresentation

theorem pull_assembled_subspaces (hinj : Function.Injective node) (b : ℕ) {U : Fin k → Fin (2 * b) → A.M.Sub Unit}
    (hU : ∀ v, Monotone (U v)) :
    ((assemble_coordinate_subspaces U).map (cast_int_matrix ℚ (Int_100 node b)) : A.M.Sub (Fin (2 * b) × Fin k)) = pull node b (assemble_coordinate_subspaces U) ∧
      ((pull node b (assemble_coordinate_subspaces U)).map (cast_int_matrix ℚ (WeightedColumnData node b)) : A.M.Sub (Fin (2 * b) × Fin k)) = assemble_coordinate_subspaces U := by
  have hD := PrimitiveElementPresentation.determinant_of_weighted_integral_realization node hinj b
  rw [Matrix.det_mul] at hD
  have hT : IsUnit (cast_int_matrix ℚ (WeightedColumnData node b)).det := isUnit_of_mul_isUnit_left hD
  have hP : IsUnit (cast_int_matrix ℚ (Int_100 node b)).det := isUnit_of_mul_isUnit_right hD
  have hV := PrimitiveElementPresentation.map_lie_matrix_eq (A := A) node hinj b hU
  unfold pull
  constructor
  · rw [int_102.Sub.map_eq_comap_of_inverse_2 (Matrix.mul_nonsing_inv _ hP) (Matrix.nonsing_inv_mul _ hP)]
    have h_loc_17865 : cast_int_matrix ℚ (WeightedColumnData node b) =
        (cast_int_matrix ℚ (WeightedColumnData node b) * cast_int_matrix ℚ (Int_100 node b)) * (cast_int_matrix ℚ (Int_100 node b))⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
    rw [h_loc_17865, ← int_102.Sub.matrix_pullback_comp, hV]
  · rw [int_102.Sub.map_inf_preimage_eq, int_102.Sub.map_eq_comap_of_inverse_2 (Matrix.mul_nonsing_inv _ hT) (Matrix.nonsing_inv_mul _ hT),
      int_102.Sub.matrix_comap_top, top_inf_eq]

end PolynomialDeterminants

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
