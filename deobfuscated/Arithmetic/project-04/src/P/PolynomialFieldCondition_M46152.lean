import P.Cone_M59750
set_option autoImplicit false
namespace PolynomialExtensions_1

def polynomial_field_condition_16 (k : Type) [Field k] : Prop := ∀ (ι : Type) [Fintype ι] (f : ι → Polynomial k) (x : ι → k)
  (W : Set (MvPolynomial ι k)), (∀ i, 2 ≤ (f i).natDegree) →
  (∀ i j, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (f i).natDegree ^ a = (f j).natDegree ^ b) →
  generated_transform_condition {n : ι → ℕ | ∀ A ∈ W, MvPolynomial.eval (fun i => (fun a => (f i).eval a)^[n i] (x i)) A = 0}

def multivariate_polynomial_condition_15 : Prop := polynomial_field_condition_16 (AlgebraicClosure ℚ)

end PolynomialExtensions_1
