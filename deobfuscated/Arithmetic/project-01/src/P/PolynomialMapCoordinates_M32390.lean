import P.NumberFieldHeightBoundCondition_M45419

namespace w_arith.Hyperbolic_1.PrimeFieldPolynomial

open MvPolynomial

variable {k F : Type} [Field k] [CommRing F] [Algebra k F] {N : ℕ}

noncomputable def polynomial_map_coordinates (φ : MvPolynomial (Fin N) k →ₐ[k] F) (g : MvPolynomial (Fin N) k) :
    Fin N → F :=
  fun i => φ (pderiv i g)

end w_arith.Hyperbolic_1.PrimeFieldPolynomial
