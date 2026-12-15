import P.PrimeConditionOverNumberFields_M89617
import P.LatticeProductComparison_M66684
import P.ObservableFiltrationHypotheses_M24916

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

def two_by_two_matrix {R : Type} [CommRing R] (s : R) : Matrix (Fin 2) (Fin 2) R := !![1, s; 0, 1]

def unimodular_atlas_subspace {A : MaskedCoefficientBounds} {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (s : A.Pol_101) (e : ℕ) : A.M.Sub (Fin e) :=
  (E.map_111 e).map (integer_matrix_to_field (symmetric_power_matrix (two_by_two_matrix s) e))

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
