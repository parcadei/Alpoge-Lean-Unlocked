import P.SharpPairingEstimates_M04220
import P.OnePointFactorNeZero_M86677
import P.ResidueCongrMul_M85138
import P.LinearFormMatrixEntry_M89775

open Polynomial Matrix

namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

open Ari_102.weighted_atlas_transform

private theorem symmetric_power_mul_linear_form {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) (α β : R) (e : ℕ) :
    symmetric_power_matrix g (e + 1) * linear_form_mul_matrix α β e =
      linear_form_mul_matrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symmetric_power_matrix g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * matrix_row_polynomial g 0 + C β * matrix_row_polynomial g 1 := by
    simp only [matrix_row_polynomial, map_add, map_mul]
    ring
  ext i j
  have hc : (rectangular_polynomial_matrix (C α * matrix_row_polynomial g 0 + C β * matrix_row_polynomial g 1) e (e + 1) * symmetric_power_matrix g e) i j =
      (rectangular_polynomial_matrix (C α * matrix_row_polynomial g 0 + C β * matrix_row_polynomial g 1) e (e + 1) *ᵥ
        PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients e (matrix_row_polynomial g 0 ^ (j : ℕ) * matrix_row_polynomial g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [affine_matrix_eq_coeff_matrix (α * g 0 0 + β * g 1 0), hl, hc,
    PolynomialMatrices_1.dimension_mul_polynomial _ (PolynomialMatrices_1.row_polynomial_product_degree_lt g j), linear_form_matrix_entry]
  simp only [symmetric_power_matrix, PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem arithmetic_ideal_condition_holds_1 : coprime_linear_form_matrix_transform := by
  intro R _ s Q h_le_313
  obtain ⟨u, v, huv⟩ := h_le_313
  refine ⟨fun e => symmetric_power_matrix !![v, s; -u, Q] e, fun e => symmetric_power_matrix !![Q, -s; u, v] e, fun e => ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← symmetric_power_matrix_mul, hg, symmetric_power_matrix_one]
  · rw [binary_monomial_row_mul_symmetric_power]
    simp
  · rw [symmetric_power_mul_linear_form]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
