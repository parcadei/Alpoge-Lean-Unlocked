import P.ExistsSectionDerivativeMatrix_M43400
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialComparison

def weighted_basis_bound (k : Type) [Field k] : Prop := ∀ (ι : Type) [Fintype ι] (f : ι → Polynomial k) (x : ι → k)
  (W : Set (MvPolynomial ι k)),
  E291425.admissible_specialization_degrees {n | ∀ A ∈ W, MvPolynomial.eval (fun i => (fun a => (f i).eval a)^[n] (x i)) A = 0}

def MatrixSplittingConditions : Prop := ∀ (k : Type) [Field k] [CharZero k], weighted_basis_bound k

end PolynomialComparison
