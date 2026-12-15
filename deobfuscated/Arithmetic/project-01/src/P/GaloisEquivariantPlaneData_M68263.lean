import P.ValuationPatchCover_M49207
import P.MatrixIndexNeTop_M32766

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

namespace NumberFieldMatrices_1

abbrev GaloisEquivariantPlaneData (F : Type) [Field F] [NumberField F] : Type := Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)

variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (GaloisEquivariantPlaneData F) ℤ (𝓞 F × 𝓞 F))

open Classical in
def integral_coordinate_matrix (ι : Type) : Matrix (ι × GaloisEquivariantPlaneData F) ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) ℤ :=
  Matrix.of fun k x =>
    Sum.elim (fun j => if k.1 = j.1 then e.repr (ω j.2, 0) k.2 else 0)
      (fun j => if k.1 = j.1 then e.repr (0, ω j.2) k.2 else 0) x

open Classical in
def integral_plane_matrix (ι : Type) : Matrix ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) (ι × GaloisEquivariantPlaneData F) ℤ :=
  Matrix.of fun x k =>
    Sum.elim (fun j => if j.1 = k.1 then ω.repr (e k.2).1 j.2 else 0)
      (fun j => if j.1 = k.1 then ω.repr (e k.2).2 j.2 else 0) x

def integral_block_matrix {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix (κ × GaloisEquivariantPlaneData F) (ι × GaloisEquivariantPlaneData F) ℤ :=
  Matrix.of fun k i => e.repr (t k.1 i.1 • e i.2) k.2

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem fst_basis_repr_sum (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).1 q * e.repr v p = ω.repr v.1 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.fst_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_fst, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem snd_basis_repr_sum (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).2 q * e.repr v p = ω.repr v.2 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.snd_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_snd, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem repr_pair_left_sum (x : 𝓞 F) (p : GaloisEquivariantPlaneData F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr x r = e.repr (x, 0) p := by
  have hx : ((x, 0) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((ω r, 0) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem repr_pair_right_sum (x : 𝓞 F) (p : GaloisEquivariantPlaneData F) :
    ∑ r, e.repr (0, ω r) p * ω.repr x r = e.repr (0, x) p := by
  have hx : ((0, x) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((0, ω r) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem prod_basis_repr_expansion (v : 𝓞 F × 𝓞 F) (p : GaloisEquivariantPlaneData F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr v.1 r + ∑ r, e.repr (0, ω r) p * ω.repr v.2 r = e.repr v p := by
  rw [repr_pair_left_sum, repr_pair_right_sum, ← Finsupp.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem basis_scalar_matrix_mul_coordinates (c : 𝓞 F) (v : 𝓞 F × 𝓞 F) (p : GaloisEquivariantPlaneData F) :
    ∑ p', e.repr (c • e p') p * e.repr v p' = e.repr (c • v) p := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Finset.smul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [smul_comm c (e.repr v p') (e p'), map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem plane_mul_coordinate [DecidableEq ι] : integral_plane_matrix ω e ι * integral_coordinate_matrix ω e ι = 1 := by
  ext (⟨i, q⟩ | ⟨i, q⟩) (⟨j, r⟩ | ⟨j, r⟩) <;>
    simp [Matrix.mul_apply, integral_coordinate_matrix, integral_plane_matrix, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite,
      fst_basis_repr_sum, snd_basis_repr_sum, Finsupp.single_apply, ite_and, @eq_comm _ q r, -Fintype.sum_sum_type]

theorem coordinate_mul_plane [DecidableEq ι] : integral_coordinate_matrix ω e ι * integral_plane_matrix ω e ι = 1 := by
  ext ⟨i, p⟩ ⟨j, p'⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [integral_coordinate_matrix, integral_plane_matrix, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, ite_add_ite,
    prod_basis_repr_expansion, Finsupp.single_apply, ite_and, @eq_comm _ p' p, -Fintype.sum_sum_type]

theorem coordinate_matrix_action (t : Matrix κ ι (𝓞 F)) :
    integral_coordinate_matrix ω e κ * Matrix.fromBlocks (exists_lift_of_reduction ω t) 0 0 (exists_lift_of_reduction ω t) = integral_block_matrix e t * integral_coordinate_matrix ω e ι := by
  classical
  ext ⟨k, p⟩ (⟨i, q⟩ | ⟨i, q⟩) <;> rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    simp [integral_coordinate_matrix, integral_block_matrix, exists_lift_of_reduction, Fintype.sum_prod_type, Algebra.leftMulMatrix_eq_repr_mul,
      ite_mul, mul_ite, repr_pair_left_sum, repr_pair_right_sum, basis_scalar_matrix_mul_coordinates, -Fintype.sum_sum_type]

omit [Fintype ι] [Fintype κ] in
theorem lift_cast_int_matrix (t : Matrix κ ι ℤ) : exists_lift_of_reduction ω (cast_int_matrix (𝓞 F) t) = matrix_tensor_identity (Fin (finrank ℚ F)) t := by
  ext k i
  simp only [exists_lift_of_reduction, cast_int_matrix, matrix_tensor_identity, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← zsmul_eq_mul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

omit [Fintype ι] [Fintype κ] in
theorem block_matrix_cast_eq_tensor_identity (t : Matrix κ ι ℤ) : integral_block_matrix e (cast_int_matrix (𝓞 F) t) = matrix_tensor_identity (GaloisEquivariantPlaneData F) t := by
  ext k i
  simp only [integral_block_matrix, cast_int_matrix, matrix_tensor_identity, Matrix.of_apply, Matrix.map_apply]
  rw [Int.cast_smul_eq_zsmul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

theorem integral_block_mul_vec_injective {g : Matrix κ ι (𝓞 F)} (hg : Function.Injective g.mulVec) :
    Function.Injective (integral_block_matrix e g).mulVec := by
  classical
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  have hfac : integral_block_matrix e g = integral_coordinate_matrix ω e κ * Matrix.fromBlocks (exists_lift_of_reduction ω g) 0 0 (exists_lift_of_reduction ω g) *
      integral_plane_matrix ω e ι := by
    rw [coordinate_matrix_action, Matrix.mul_assoc, coordinate_mul_plane, Matrix.mul_one]
  have hR : Function.Injective (exists_lift_of_reduction ω g).mulVec := NumberFieldIntegrality_1.mul_vec_injective_restrict_scalars ω hg
  have hB : Function.Injective (Matrix.fromBlocks (exists_lift_of_reduction ω g) 0 0 (exists_lift_of_reduction ω g)).mulVec := by
    intro v w h
    rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
    have h₁ := hR (by simpa using congrArg (· ∘ Sum.inl) h)
    have h₂ := hR (by simpa using congrArg (· ∘ Sum.inr) h)
    funext x
    rcases x with x | x
    · exact congrFun h₁ x
    · exact congrFun h₂ x
  have hC : Function.Injective (integral_coordinate_matrix ω e κ).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, plane_mul_coordinate] using congrArg (integral_plane_matrix ω e κ).mulVec h
  have hC' : Function.Injective (integral_plane_matrix ω e ι).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, coordinate_mul_plane] using congrArg (integral_coordinate_matrix ω e ι).mulVec h
  intro v w h
  rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  exact hC' (hB (hC h))

omit [Fintype ι] [Fintype κ] in
theorem abs_integral_block_entry_le (he : ring_of_integers_pair_basis_condition e) (t : Matrix κ ι (𝓞 F)) (k : κ × GaloisEquivariantPlaneData F) (i : ι × GaloisEquivariantPlaneData F) :
    |(integral_block_matrix e t k i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (t k.1 i.1 : F) :=
  he _ _ _

end NumberFieldMatrices_1

end w_arith.AllDegreesForm_1
