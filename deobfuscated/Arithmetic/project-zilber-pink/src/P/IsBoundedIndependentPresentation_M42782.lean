import P.AnalyticParametrization_M78877

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators Matrix MvPolynomial

structure IsBoundedIndependentPresentation {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) (R : ℕ) {r : ℕ} (π : Matrix (Fin r) m.κ ℤ) (x : Fin r → T.R) : Prop where
  sz : ∀ b i, |π b i| ≤ R
  eq : x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  ind : AlgebraicIndependent Alg_100 x
  int : ∀ i, IsIntegral (Algebra.adjoin Alg_100 (Set.range x)) (m.z i)
variable (F : ℕ → ℕ)
def integral_polynomial_condition_10 : Prop := differential_certificate_induction fun T m R => ∀ r (π : Matrix (Fin r) m.κ ℤ) x, r ≤ R → IsBoundedIndependentPresentation m R π x → ∀ f ξ, GeneralPosition_1 ξ → ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) (T.ev ξ f) →
  ∃ Q : Polynomial (MvPolynomial (Fin r) Alg_100), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ F R ∧ (∀ i, ZeroFreePolydisc (F R) (Q.coeff i)) ∧
    Q.eval₂ (aeval x : _ →ₐ[Alg_100] T.R) f = 0
def bounded_minpoly_derivative_multiplier : Prop := differential_certificate_induction fun T m R => ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (x : _) (s : m.κ → ℤ), IsBoundedIndependentPresentation m (F R) π x ∧ ∀ i, |s i| ≤ F R ∧
  let A := Algebra.adjoin Alg_100 (Set.range x)
  Polynomial.aeval (∑ i, s i • m.z i) (minpoly A (∑ i, s i • m.z i)).derivative * m.z i ∈ Algebra.adjoin A {∑ i, s i • m.z i}

end PolynomialMethods.M
