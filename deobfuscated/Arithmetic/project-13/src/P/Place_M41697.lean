import Mathlib
import P.IntegralPolynomialTests_M18430
import P.HomogeneousEliminationData_M34780
import Q.AdditionFormulaDerivatives_M49862
import Q.AdBracketEigenvalueAdd_M15210
import Q.ArithmeticAction_M54411
import P.AffineRelationSystem_M56484
import P.EtaleSolution_M71087

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace w_arith.weighted_order_bound
open Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

def cubic_place_bound (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

def place_polynomial_bound_condition (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤
    Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (AbcStatement_1.naturalRadical_1 (a * b * c))

end w_arith.weighted_order_bound
