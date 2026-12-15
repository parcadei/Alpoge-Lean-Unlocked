module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Q.AlgebraicIndependentOfAdjoinEqTop_M17382
public import Q.FinitePolynomialSystemEstimate_M58372
public import Q.ExistsAlgEquivOfFixedValues_M64183
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Q.ValuationNatCastEqOneOfNeZero_M82482

@[expose] public section
set_option linter.unusedSectionVars false
namespace ring_filtration_prime_polynomial_condition
class Val where
  K : Type
  [ist_101 : Field K]
  [ite_101 : Fintype K]
attribute [instance] Val.ist_101 Val.ite_101
open Finset FiniteModularCombinatorics Classical
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords binary_encoding_eq_sum binary_encoding_lt_two_pow)
variable [Val]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

end ring_filtration_prime_polynomial_condition
