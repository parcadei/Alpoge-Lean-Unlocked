import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.ExistsEmbeddingTensorRetraction_M89577

noncomputable section

namespace w_arith.Hyperbolic_1.PolynomialSpaceCoordinates

open MultivariatePolynomialMeasure

variable {N R : ℕ}

def coordinate_transform_2 (y : Space_1 N) (l : Fin N) : Space_1 N :=
  fun k => (if l = k then 1 else 0) - y l * star (y k) / (exists_bounded_radical_certificate y : ℂ)

def weighted_norm_mul_le (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (y : Space_1 N) : ℝ :=
  (∑ l, exists_hermitian_quadratic_potential (eval_polynomial_matrix c y) fun i => coordinate_transform_2 y l ⬝ᵥ fun k => MvPolynomial.eval y (σ i k)) / exists_bounded_radical_certificate y

end w_arith.Hyperbolic_1.PolynomialSpaceCoordinates
