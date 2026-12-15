import P.AuxiliaryPolynomialRelations_M69152
import P.Bounded_M85888

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField w_arith.translated_modular_norm w_arith.F
open Ari_102.Pri_101.PrimeSupport_2 (ex)

def finite_polynomial_system_estimate {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

end w_arith.ridout_form_condition
