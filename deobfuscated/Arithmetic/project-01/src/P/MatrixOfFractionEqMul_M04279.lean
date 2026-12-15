import P.WittWeightMatrix_M64578

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1
open Ari_102 w_arith.AllDegreesForm_1

namespace prime_residue_field_condition_2
variable {p : ℕ} [Fact p.Prime] {ι A : Type} [Fintype ι] [DecidableEq ι]

theorem matrix_of_fraction_eq_mul (dep : ι → ℕ) (y : ι → witt_vector_ring p) (w : G.NormalizedWeightCoordinates dep → A → witt_vector_ring p) :
    Matrix.of (G.exists_fraction_of_adjoin_eq dep y w) = witt_weight_matrix dep y * Matrix.of w := by
  ext ⟨β, b⟩ a
  cases b <;>
    simp [G.exists_fraction_of_adjoin_eq, witt_weight_matrix, Matrix.mul_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem translation_matrix_mul_neg (dep : ι → ℕ) (y : ι → witt_vector_ring p) : witt_weight_matrix dep y * witt_weight_matrix dep (-y) = 1 := by
  refine (matrix_of_fraction_eq_mul dep y (witt_weight_matrix dep (-y))).symm.trans ?_
  ext ⟨β, b⟩ a
  cases b <;> simp [G.exists_fraction_of_adjoin_eq, witt_weight_matrix, Matrix.one_apply, Pi.single_apply, eq_comm]

end prime_residue_field_condition_2

theorem permuted_coordinate_matrix : prime_residue_field_condition_2 := by
  intro p _ _ ι A _ _ dep y w
  refine ⟨?_, prime_residue_field_condition_2.matrix_of_fraction_eq_mul dep y w⟩
  set N := (witt_weight_matrix dep y).map (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)) with hN
  have hinv : N * (witt_weight_matrix dep (-y)).map WittVector.constantCoeff = 1 := by
    rw [hN, ← Matrix.map_mul, prime_residue_field_condition_2.translation_matrix_mul_neg, Matrix.map_one _ (map_zero _) (map_one _)]
  have := invertibleOfRightInverse N _ hinv
  exact Matrix.linearIndependent_rows_of_invertible N

end w_arith.AllDegreesForm_1.CMFieldProperties_1
