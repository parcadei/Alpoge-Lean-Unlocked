import P.ExistsUniformAdjointResidualBound_M30037
import P.ExistsPositiveTraceRatio_M89270
import P.ExistsBoundedCounterexampleCondition_M33187
import P.PadicComplexValuationPartialDeriv_M34262
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.PolynomialMatrixEvaluation
open Matrix Polynomial Finset
section
variable {R : Type} [CommRing R] (n : ℕ)
end
theorem integer_polynomial_bound : symmetric_polynomial_matrix_of_pos_spectrum := fun m => by
  obtain ⟨c, l, r, l', h⟩ := PolynomialMethods.W.exists_uniform_spectral_bounds m
  have := PolynomialMethods.FiniteVariableFamily.EtaleSolution.transfer_definable_iff_from_distinguished_model l
  have := PolynomialMethods.FiniteVariableFamily.EtaleSolution.transfer_definable_iff_from_distinguished_model l'
  exact ⟨c, r, h⟩
end finite_scale_index.polynomial_differentiation_condition_1.PolynomialMatrixEvaluation
