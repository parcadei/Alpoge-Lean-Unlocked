import P.PrimitiveElementConstant_M44652

section

open scoped BigOperators
noncomputable section
namespace w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField

def primitiveElementConstant_1 (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
def normFormConstant_1 (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
def packing_polynomial_degree_bound_1 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
def blockSize_1 (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (packing_polynomial_degree_bound_1 k k + normFormConstant_1 k + primitiveElementConstant_1 k)
end w_arith
