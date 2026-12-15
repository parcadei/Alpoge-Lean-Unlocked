import P.EvaluationLogHeightSum_M91223

noncomputable section
namespace w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
open Matrix

private theorem submatrix_rows_mul_apply {m N s : ℕ} (e₀ : Matrix (Fin m) (Fin m) ℚ) (U : Matrix (Fin m) (Fin N) ℚ)
    (I : Fin s → Fin m) (i : Fin s) : (e₀.submatrix I id * U) i = (e₀ * U) (I i) :=
  rfl

theorem number_field_matrix_bound_2 : arithmetic_polynomial_transfer := by
  intro h_loc_24474 F _ _ 𝒢 ι m N n M Λ ξ f u y U e₀ hM h_arg_3512 hy h_arg_5833 h_le_872 s I
  exact h_loc_24474 F 𝒢 ι (Fin N) (Fin m) n M s Λ ξ f u y U (e₀.submatrix I id) hM h_arg_3512 hy h_arg_5833
    (fun w i => by rw [submatrix_rows_mul_apply]; exact h_le_872 w (I i))

end w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
