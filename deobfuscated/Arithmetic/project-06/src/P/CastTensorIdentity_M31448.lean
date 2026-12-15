import P.DistLeOfRareResidueError_M67198

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]

theorem cast_tensor_identity {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (t : Matrix κ ι ℤ) :
    exists_lift_of_reduction b (cast_int_matrix S t) = cast_int_matrix R (matrix_tensor_identity n t) := by
  ext k i
  simp only [exists_lift_of_reduction, matrix_tensor_identity, cast_int_matrix, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp

theorem exists_lift_of_reduction_mul {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ] (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : exists_lift_of_reduction b (t * s) = exists_lift_of_reduction b t * exists_lift_of_reduction b s := by
  ext k i
  simp only [exists_lift_of_reduction, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem lift_of_reduction_add {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (t t' : Matrix κ ι S) :
    exists_lift_of_reduction b (t + t') = exists_lift_of_reduction b t + exists_lift_of_reduction b t' := by
  ext k i
  simp [exists_lift_of_reduction]

omit [Fintype n] in
theorem select_option_prod_map (f : κ → ι) : matrix_tensor_identity n (complexity_select_option ℤ f) = complexity_select_option ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrix_tensor_identity, complexity_select_option, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]

omit [Fintype n] in
theorem matrix_tensor_identity_smul_one [DecidableEq ι] (q : ℤ) : matrix_tensor_identity n (q • (1 : Matrix ι ι ℤ)) = q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrix_tensor_identity, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']

private theorem repr_integral_basis_cast {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem lift_integer_matrix_eq_cast {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    exists_lift_of_reduction b (integer_matrix_to_field t) = cast_int_matrix ℚ (exists_lift_of_reduction ω t) := by
  ext k i
  simp only [exists_lift_of_reduction, integer_matrix_to_field, cast_int_matrix, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← repr_integral_basis_cast b_eq]
  rfl

end w_arith.AllDegreesForm_1
