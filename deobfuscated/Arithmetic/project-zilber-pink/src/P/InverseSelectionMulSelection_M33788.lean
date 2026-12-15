import P.DistLeOfRareResidueError_M67198
import P.ExistsJointModularModel_M21928

open scoped ENNReal
namespace w_arith.AllDegreesForm_1
open Ari_102 int_102

section h_arg_8380
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}

omit [Fintype n] in
theorem matrix_tensor_identity_eq_tensor_identity (t : Matrix κ ι R) : matrix_tensor_identity n t = tensor_identity n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [matrix_tensor_identity, tensor_identity, h]
  · simp [matrix_tensor_identity, tensor_identity, h, Ne.symm h]

omit [Fintype n] in
theorem tensor_identity_eq_kronecker (t : Matrix κ ι R) :
    tensor_identity n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [tensor_identity, Matrix.kroneckerMap_apply]
  · simp [tensor_identity, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem tensor_identity_mul [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    tensor_identity n (s * t) = tensor_identity n s * tensor_identity n t := by
  rw [tensor_identity_eq_kronecker, tensor_identity_eq_kronecker, tensor_identity_eq_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [Fintype n] in
theorem tensor_identity_one [DecidableEq ι] : tensor_identity n (1 : Matrix ι ι R) = 1 := by
  rw [tensor_identity_eq_kronecker, Matrix.one_kronecker_one]

theorem tensor_identity_mul_eq_one [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R} (h : s * t = 1) :
    tensor_identity n s * tensor_identity n t = 1 := by
  rw [← tensor_identity_mul, h, tensor_identity_one]
end h_arg_8380

section Flat
variable {R : Type} [CommRing R] {M : int_102 R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι] [Fintype κ]

def lift_subobject (n : Type) [Fintype n] (U : M.Sub Unit) : (M.exists_joint_modular_model n).Sub Unit := flat.symm (U.pow (Unit × n))

theorem flat_lift_subobject_pow (U : M.Sub Unit) : flat ((lift_subobject n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => mem_right_pullback_iff.trans <| (Sub.aeval_mem_submodule_pow (M := M.exists_joint_modular_model n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (mem_flat_symm_iff (B := U.pow (Unit × n))).trans Sub.aeval_mem_submodule_pow).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩ Sub.aeval_mem_submodule_pow.symm

theorem flat_submodule_sum_prod_reindex (A : (M.exists_joint_modular_model n).Sub ι) (B : (M.exists_joint_modular_model n).Sub κ) :
    flat (A.sum_index_submodule B) = ((flat A).sum_index_submodule (flat B)).exi_108 (complexity_select_option R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => mem_right_pullback_iff.trans <| (Sub.mem_sum_index_submodule_iff (M := M.exists_joint_modular_model n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.mem_selection_preimage_iff.trans Sub.mem_sum_index_submodule_iff)

omit [Fintype ι] in
theorem inverse_selection_mul_selection [DecidableEq ι] (e : κ ≃ ι) : complexity_select_option R e.symm * complexity_select_option R e = 1 := by
  rw [selection_matrix_mul_1, e.self_comp_symm, selection_complexity_id]
end Flat

end w_arith.AllDegreesForm_1
