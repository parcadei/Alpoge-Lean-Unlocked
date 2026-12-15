import P.OrthogonalTripotentDecomposition_M94137
import P.VanishingOfOppositeLinearForms_M23309

noncomputable section
namespace w_arith.D
open NumberField Polynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section
variable {R : Type} [CommRing R]
end

def witt_constant_coeff_1 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K :=
  WittVector.constantCoeff

end w_arith.D
