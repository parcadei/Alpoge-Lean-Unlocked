module
public import P.EffectiveCosetBound_M43313

@[expose] public section

noncomputable section

namespace w_arith.AmpleCotangent_1.PolynomialHeights

open MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

theorem subst_mul_2 (G H : Matrix (Fin n) (Fin n) K) (q : MvPolynomial (Fin n) K) :
    subst (G * H) q = subst H (subst G q) := by
  unfold subst
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [aeval_X, AlgHom.comp_apply, map_sum, map_mul, aeval_C, algebraMap_eq, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc]

theorem subst_one (q : MvPolynomial (Fin n) K) : subst 1 q = q := by
  unfold subst
  have h : (fun i => ∑ j, C ((1 : Matrix (Fin n) (Fin n) K) i j) * X j) = X := by
    funext i
    simp [Matrix.one_apply]
  rw [h, aeval_X_left_apply]

abbrev matrix_power_scalar (G : Matrix (Fin n) (Fin n) K) (N : ℕ) : K := LinearMap.det (homogeneous_matrix_action G N)

private theorem homogeneous_action_det_mul (G H : Matrix (Fin n) (Fin n) K) (N : ℕ) :
    matrix_power_scalar (G * H) N = matrix_power_scalar G N * matrix_power_scalar H N := by
  have h : homogeneous_matrix_action (G * H) N = (homogeneous_matrix_action H N).comp (homogeneous_matrix_action G N) := by
    ext q
    simp [homogeneous_matrix_action, subst_mul_2]
  rw [matrix_power_scalar, h, LinearMap.det_comp, mul_comm]

theorem matrix_transform_one (N : ℕ) : matrix_power_scalar (1 : Matrix (Fin n) (Fin n) K) N = 1 := by
  have h : homogeneous_matrix_action (1 : Matrix (Fin n) (Fin n) K) N = LinearMap.id := by
    ext q
    simp [homogeneous_matrix_action, subst_one]
  rw [matrix_power_scalar, h, LinearMap.det_id]

theorem diagonal_mul_transvection_mul_diagonal [CharZero K] {i j : Fin n} (hij : i ≠ j) (c : K) :
    Matrix.diagonal (Function.update 1 i 2) * Matrix.transvection i j c *
        Matrix.diagonal (Function.update 1 i 2⁻¹) = Matrix.transvection i j (c + c) := by
  ext a b
  simp only [Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.add_apply, Matrix.single_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases ha : a = i <;> by_cases hb : b = i <;> subst_vars <;> simp_all [hij.symm] <;>
    split_ifs <;> simp_all [two_mul]

theorem matrix_substitution_condition : polynomial_substitution_condition_32 := by
  intro K _ _ n N i j c hij
  set x := matrix_power_scalar (Matrix.transvection i j c) N with hx
  have hsq : x * x = x := by
    have h1 : matrix_power_scalar (Matrix.transvection i j (c + c)) N = x * x := by
      rw [← Matrix.transvection_mul_transvection_same (h := hij), homogeneous_action_det_mul]
    have h2 : matrix_power_scalar (Matrix.transvection i j (c + c)) N = x := by
      rw [← diagonal_mul_transvection_mul_diagonal hij, homogeneous_action_det_mul, homogeneous_action_det_mul, mul_right_comm,
        ← homogeneous_action_det_mul, Matrix.diagonal_mul_diagonal]
      have hd : (fun a => Function.update (1 : Fin n → K) i 2 a * Function.update (1 : Fin n → K) i 2⁻¹ a) = 1 := by
        funext a
        by_cases ha : a = i
        · subst ha
          simp
        · simp [Function.update_of_ne ha]
      rw [hd, show Matrix.diagonal (1 : Fin n → K) = 1 from Matrix.diagonal_one, matrix_transform_one, one_mul]
    rw [← h1, h2]
  have eva_108 : x ≠ 0 := by
    intro h0
    have h := homogeneous_action_det_mul (Matrix.transvection i j c) (Matrix.transvection i j (-c)) N
    rw [Matrix.transvection_mul_transvection_same (h := hij), add_neg_cancel, Matrix.transvection_zero, matrix_transform_one,
      ← hx, h0, zero_mul] at h
    exact one_ne_zero h
  exact mul_left_cancel₀ eva_108 (by rw [hsq, mul_one])

end w_arith.AmpleCotangent_1.PolynomialHeights
