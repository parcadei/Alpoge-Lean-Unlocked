import P.PrimeConditionOverNumberFields_M89617
import P.EventuallyPrimeBound_M62650

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def local_tuple_weight (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (ℓ : Nat.Primes) : ℝ :=
  ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1))).toReal

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
