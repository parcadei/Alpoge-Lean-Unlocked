module
public import P.MapMulVecApply_M29259
public import P.CoefficientMatrixMapFinSucc_M26107

@[expose] public section

noncomputable section

namespace w_arith.number_field_absolute_value_condition_33

open MvPolynomial Matrix Fintype

theorem mul_vec_map_algebra_equiv {k σ μ ι : Type} [Field k] [Fintype ι] (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k)
    (M : Matrix μ ι (MvPolynomial σ k)) (x : ι → MvPolynomial σ k) :
    M.map ψ *ᵥ x = fun m => ψ ((M *ᵥ fun i => ψ.symm (x i)) m) := by
  funext m
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem polynomial_relation_estimate : block_polynomial_condition_1 := by
  intro h_loc_2973 height_ratio_le h_loc_23588 n β hβ g k μ ι _ _ _ _ A hsize exists_weighted_homogeneous_monic_relation
  classical
  show polynomial_matrix_degree_bound_2 A (β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3)
  obtain ⟨T, Δ, a, h_ne_zero_829, h_le_6955, ha, hc, hdiag, exists_det_difference_representation⟩ :=
    h_loc_23588 k (Fin (n + 1)) μ ι g A (by omega) exists_weighted_homogeneous_monic_relation
  obtain ⟨ψ, hψ, h_loc_23782⟩ := h_loc_2973 k n Δ h_ne_zero_829
  refine polynomial_matrix_degree_bound_2.polynomial_condition_of_map ψ hψ ?_
  have hmul : a.map ψ * A.map ψ = (a * A).map ψ := (Matrix.map_mul).symm
  refine polynomial_matrix_degree_induction height_ratio_le hβ (A.map ψ) (by omega) T (ψ Δ) (a.map ψ) ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [hψ]
  · rw [hψ]; exact h_le_6955
  · intro i m; rw [Matrix.map_apply, hψ]; exact ha i m
  · intro i j; rw [hmul, Matrix.map_apply, hψ]; exact hc i j
  · intro i j; rw [hmul, Matrix.map_apply, hdiag]; split_ifs <;> simp
  · intro x hx
    rw [hmul, mul_vec_map_algebra_equiv] at hx
    have h1 : (a * A) *ᵥ (fun i => ψ.symm (x i)) = 0 := by
      funext m
      have := congrFun hx m
      simpa using this
    rw [mul_vec_map_algebra_equiv, exists_det_difference_representation _ h1]
    funext m
    simp

end w_arith.number_field_absolute_value_condition_33
