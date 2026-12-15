import P.Value_M24014

noncomputable section
namespace w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module D

variable {R : Type*} [CommRing R]

def bivariate_to_iterated_2 (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  MvPolynomial.eval₂ ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X])) ![C X, X] G

def polynomial_transform_by_nat_and_scalar (δ : ℕ) (e : R) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (δ + 1), C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)

def transform_bivariate_polynomial (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  X ^ (bivariate_to_iterated_2 G).natDegree + ∑ j ∈ Finset.range (bivariate_to_iterated_2 G).natDegree,
    C (polynomial_transform_by_nat_and_scalar δ e ((bivariate_to_iterated_2 G).coeff j) * polynomial_transform_by_nat_and_scalar δ e (bivariate_to_iterated_2 G).leadingCoeff ^ ((bivariate_to_iterated_2 G).natDegree - 1 - j)) *
      X ^ j

end w_arith.PlaneModel_1
