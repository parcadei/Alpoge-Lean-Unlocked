module
public import P.EffectiveCosetBound_M43313

public section

namespace w_arith.AmpleCotangent_1.PolynomialHeights

open Matrix MvPolynomial

theorem homogeneous_action_det_mul (hMul : homogeneous_matrix_action_mul) {K : Type} [Field K] {n N : ℕ} (A B : Matrix (Fin n) (Fin n) K)
    (hA : LinearMap.det (homogeneous_matrix_action A N) ^ n =
      A.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N)))
    (hB : LinearMap.det (homogeneous_matrix_action B N) ^ n =
      B.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))) :
    LinearMap.det (homogeneous_matrix_action (A * B) N) ^ n =
      (A * B).det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N)) := by
  rw [hMul K n N A B, LinearMap.det_comp, mul_pow, hA, hB, Matrix.det_mul, mul_pow, mul_comm]

theorem multivariate_polynomial_criterion_32 : multivariate_polynomial_hypothesis_11 := by
  intro hMul h_loc_16875 h_arg_12723 K _ _ n N G
  induction G using Matrix.diagonal_transvection_induction with
  | hdiag d _ => rw [h_loc_16875 K n N d, Matrix.det_diagonal]
  | htransvec t =>
    rw [TransvectionStruct.det, one_pow]
    cases t with
    | mk i j hij c => rw [TransvectionStruct.toMatrix_mk, h_arg_12723 K n N i j c hij, one_pow]
  | hmul A B hA hB => exact homogeneous_action_det_mul hMul A B hA hB

end w_arith.AmpleCotangent_1.PolynomialHeights
