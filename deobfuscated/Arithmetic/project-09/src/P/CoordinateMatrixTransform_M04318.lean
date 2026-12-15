import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open Matrix

namespace w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.FiniteMatrix_3

variable {N R : ℕ}

def coordinate_matrix_transform (s : Fin R → Space_1 N) (c : Matrix (Fin R) (Fin R) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ i, ∑ k, c i k • vecMulVec (s k) (star (s i))

def complex_coordinate_matrix (y : Space_1 N) : Matrix (Fin N) (Fin N) ℂ := 1 - vecMulVec y (star y)

def matrix_power_bound (n : ℕ) (L : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (∑ α : Fin n → Fin N, (L.submatrix α α).det.re) / n.factorial

end w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.FiniteMatrix_3
