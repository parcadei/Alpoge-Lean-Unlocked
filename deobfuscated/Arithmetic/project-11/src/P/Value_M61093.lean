import P.BinaryNatFunctionCondition_M02387

noncomputable section
namespace ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
open w_arith
open D Polynomial

variable {F : Type} [Field F]

def exists_chart_for_parameter_fiber (u v : F) : MvPolynomial (Fin 3) F →ₐ[F] (OrthogonalTripotentDecomposition F)[X] :=
  MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0) + Polynomial.C
      (MvPolynomial.C u) * Polynomial.X,
    Polynomial.X, Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X]

def exists_full_root_presentation (G : MvPolynomial (Fin 3) F) (u v : F) : (OrthogonalTripotentDecomposition F)[X] :=
  Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * exists_chart_for_parameter_fiber u v G

def value_1 {L : Type} [Field L] (H : (OrthogonalTripotentDecomposition L)[X]) (x y z : L) : L :=
  H.eval₂ (MvPolynomial.eval ![x, z]) y

def lift (L : Type) [Field L] [Algebra F L] (H : (OrthogonalTripotentDecomposition F)[X]) : (OrthogonalTripotentDecomposition L)[X] :=
  H.map (MvPolynomial.map (algebraMap F L))

end ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
