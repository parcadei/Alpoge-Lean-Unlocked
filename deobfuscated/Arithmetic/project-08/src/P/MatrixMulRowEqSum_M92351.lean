module
public import P.LocalLogBounds_M04352

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound

open Matrix MvPolynomial

namespace evaluation_in_intermediate_field

variable {p : ℕ}

private theorem vec_mul_injective {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : IsUnit g) :
    Function.Injective (· ᵥ* g) := by
  intro x y hxy
  have dif_105 : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg
  have h := congrArg (· ᵥ* g⁻¹) hxy
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv g dif_105] using h

private theorem matrix_mul_row_eq_sum (m g : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) :
    (m * g) i = m i ᵥ* g := by
  funext j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

private theorem matrix_action_comp_index (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : Fin 2 → ZMod 2) (v : Fin 2 → ZMod p) :
    coefficient_matrix_action g ∘ prime_coefficient_triple h v = prime_coefficient_triple h (v ᵥ* g) := by
  funext i
  fin_cases i <;> rfl

private theorem rename_matrix_action (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : Fin 2 → ZMod 2)
    (v : Fin 2 → ZMod p) (P : MvPolynomial (Fin 3) ℤ) :
    rename (coefficient_matrix_action g) (rename (prime_coefficient_triple h v) P) = rename (prime_coefficient_triple h (v ᵥ* g)) P := by
  rw [rename_rename, matrix_action_comp_index]

end evaluation_in_intermediate_field

open evaluation_in_intermediate_field in
theorem evaluation_in_intermediate_field_1 : evaluation_in_intermediate_field := by
  intro p _ Q N S b a k g hg hS
  have hinj := vec_mul_injective hg
  obtain ⟨u, rfl⟩ := hg
  unfold residue_auxiliary_polynomial
  rw [map_sum]
  apply Fintype.sum_equiv (Units.mulRight u)
  intro m
  simp only [Units.mulRight_apply, map_mul, map_sum, map_sub, map_pow, map_natCast, map_ofNat,
    algHom_C, rename_X, rename_matrix_action, matrix_mul_row_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hS i m, Finset.sum_image fun x _ y _ hxy => hinj hxy]
  rfl
end Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound
