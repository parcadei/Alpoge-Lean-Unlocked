import P.BoundedMultiIndices_M82585

noncomputable section

namespace w_arith.witt_homogeneous_certificate.PrimitiveElementPresentation

open MvPolynomial

namespace homogeneous_coordinate_expansion

theorem mem_generated_set_of_mem_list {q D : ℕ} (ν : Fin q →₀ ℕ) (h : ν.degree = D) : ν ∈ bounded_multi_indices q D := by
  refine Finset.mem_map.2 ⟨⇑ν, Finset.Nat.mem_antidiagonalTuple.2 ?_, ?_⟩
  · rw [← h, Finsupp.degree_eq_sum]
  · ext i
    rfl

end homogeneous_coordinate_expansion

theorem homogeneous_coordinate_formula : homogeneous_coordinate_expansion := by
  intro F _ q D β e complexity_select_option he g hg
  set M : Matrix (bounded_multi_indices q D) (bounded_multi_indices q D) F := Matrix.of fun μ ν => (e (complexity_select_option μ)).coeff ν with hM
  set r : bounded_multi_indices q D → F := fun ν => g.coeff ν with hr
  ext ν
  rw [coeff_C_mul, coeff_sum]
  simp only [coeff_C_mul]
  by_cases hν : ν.degree = D
  · have key := congrFun (Matrix.vecMul_vecMul r M.adjugate M) ⟨ν, homogeneous_coordinate_expansion.mem_generated_set_of_mem_list ν hν⟩
    rw [Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one] at key
    simpa [Matrix.vecMul, dotProduct, hM, hr] using key.symm
  · rw [hg.coeff_eq_zero hν, mul_zero]
    refine (Finset.sum_eq_zero fun μ _ => ?_).symm
    rw [(he (complexity_select_option μ)).coeff_eq_zero hν, mul_zero]

end w_arith.witt_homogeneous_certificate.PrimitiveElementPresentation
