import P.VanishingOfOppositeLinearForms_M23309
import P.SharpInequalityAt_M24050
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import P.AffineRelationSystem_M56484
import P.MemIffSupportWeightLe_M28137

section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def witt_vector_shift {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
