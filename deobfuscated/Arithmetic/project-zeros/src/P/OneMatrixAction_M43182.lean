import Mathlib
import P.IsIntegralOfPrimeLocalTests_M19957

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace Local_1

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem arithmetic_action_on_smul (τ : M ≃ₐ[K] M) (c : F) (m : M) :
    arithmeticAction_1 K M F τ (c ⊗ₜ[K] m) = c ⊗ₜ[K] τ m := by
  simp [arithmeticAction_1, Algebra.TensorProduct.map_tmul]

theorem one_matrix_action (x : F ⊗[K] M) : arithmeticAction_1 K M F 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul c m => rw [arithmetic_action_on_smul]; rfl
  | add x y hx hy => rw [map_add, hx, hy]

theorem matrix_mul_action_eq_comp_apply (τ τ' : M ≃ₐ[K] M) (x : F ⊗[K] M) :
    arithmeticAction_1 K M F (τ * τ') x = arithmeticAction_1 K M F τ (arithmeticAction_1 K M F τ' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c m => rw [arithmetic_action_on_smul, arithmetic_action_on_smul, arithmetic_action_on_smul, AlgEquiv.mul_apply]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]

theorem arithmetic_action_map_1 (τ : M ≃ₐ[K] M) (c : F) :
    arithmeticAction_1 K M F τ (algebraMap F (F ⊗[K] M) c) = algebraMap F (F ⊗[K] M) c :=
  (arithmeticAction_1 K M F τ).commutes c

theorem tensor_units_aut_mul (τ τ' : M ≃ₐ[K] M) (x : (F ⊗[K] M)ˣ) :
    tensor_units_aut K M F (τ * τ') x = tensor_units_aut K M F τ (tensor_units_aut K M F τ' x) := by
  exact Units.ext (matrix_mul_action_eq_comp_apply τ τ' (x : F ⊗[K] M))

theorem tensor_action_pow (τ : M ≃ₐ[K] M) (i : ℕ) (x : F ⊗[K] M) :
    arithmeticAction_1 K M F (τ ^ i) x = (arithmeticAction_1 K M F τ)^[i] x := by
  induction i generalizing x with
  | zero => rw [pow_zero, one_matrix_action, Function.iterate_zero, id]
  | succ i ih => rw [pow_succ, matrix_mul_action_eq_comp_apply, ih, Function.iterate_succ_apply]

end Local_1

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
