module
public import P.ExistsChartForParameterFiber_M91011

@[expose] public section

noncomputable section
namespace w_arith.log_derivative_unit_det_criterion.MatrixNormConvexity
open AbcStatement_1

def derivation_matrix (P : Pair) (v : Fin P.n → P.K) : Matrix (Fin P.n) (Fin P.n) P.K :=
  Matrix.of fun l j => P.aev_100 j (v l) / v l

def pair_coordinate_derivation (P : Pair) (v : Fin P.n → P.K) (i : Fin P.n) : Derivation ℚ P.K P.K :=
  ∑ j, (derivation_matrix P v)⁻¹ j i • P.aev_100 j

theorem coordinate_derivative_eq_inverse_matrix_sum (P : Pair) (v : Fin P.n → P.K) (i : Fin P.n) (w : P.K) :
    pair_coordinate_derivation P v i w = ∑ j, (derivation_matrix P v)⁻¹ j i * P.aev_100 j w := by
  rw [pair_coordinate_derivation, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp

theorem derivation_matrix_change_basis (P : Pair) (v : Fin P.n → P.K) (w : Fin P.n → P.K) :
    (Matrix.of fun l i => pair_coordinate_derivation P v i (w l) / w l) = derivation_matrix P w * (derivation_matrix P v)⁻¹ := by
  ext l i
  simp only [Matrix.of_apply, Matrix.mul_apply, coordinate_derivative_eq_inverse_matrix_sum, derivation_matrix, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem jacobian_eq_det_mul_jacobian (P : Pair) (v : Fin P.n → P.K) (wed_100 : P.der_117 v ≠ 0)
    (w : Fin P.n → P.K) :
    P.der_117 w = (Matrix.of fun l i => pair_coordinate_derivation P v i (w l) / w l).det * P.der_117 v := by
  have hu : IsUnit (derivation_matrix P v).det := isUnit_iff_ne_zero.2 wed_100
  change (derivation_matrix P w).det = _ * (derivation_matrix P v).det
  rw [derivation_matrix_change_basis, ← Matrix.det_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
    Matrix.mul_one]

theorem jacobian_update (P : Pair) (v : Fin P.n → P.K) (wed_100 : P.der_117 v ≠ 0) (i : Fin P.n)
    (w : P.K) :
    P.der_117 (Function.update v i w) = pair_coordinate_derivation P v i w / w * P.der_117 v := by
  have hu : IsUnit (derivation_matrix P v).det := isUnit_iff_ne_zero.2 wed_100
  set c : Fin P.n → P.K := fun l => pair_coordinate_derivation P v l w / w
  have hc : c = Matrix.vecMul (fun j => P.aev_100 j w / w) (derivation_matrix P v)⁻¹ := by
    funext l
    simp only [c, Matrix.vecMul, dotProduct, coordinate_derivative_eq_inverse_matrix_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have height_bihomogeneous_le : (fun j => P.aev_100 j w / w) = ∑ l, c l • derivation_matrix P v l := by
    have h : ∑ l, c l • derivation_matrix P v l = Matrix.vecMul c (derivation_matrix P v) := by
      funext j
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [h, hc, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  have hM : derivation_matrix P (Function.update v i w) =
      (derivation_matrix P v).updateRow i (∑ l, c l • derivation_matrix P v l) := by
    rw [← height_bihomogeneous_le]
    ext l j
    by_cases hl : l = i
    · subst hl
      simp [derivation_matrix]
    · simp [derivation_matrix, hl]
  change (derivation_matrix P (Function.update v i w)).det = _
  rw [hM, Matrix.det_updateRow_sum, smul_eq_mul]
  rfl

end w_arith.log_derivative_unit_det_criterion.MatrixNormConvexity
