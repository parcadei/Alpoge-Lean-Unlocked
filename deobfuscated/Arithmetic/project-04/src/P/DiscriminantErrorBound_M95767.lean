import P.Cone_M59750
import P.ExistsSectionDerivativeMatrix_M43400
set_option autoImplicit false

namespace WeierstrassCoordinates_1
open E291425

def discriminant_error_bound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (f : ∀ i, ProjectiveEndomorphismData 1 (d i))
  (x : ι → Fin 2 → base_field) (W : Set (MvPolynomial (ι × Fin 2) base_field)), (∀ i, 2 ≤ d i) → (∀ i, x i ≠ 0) →
  (∀ A ∈ W, ∀ i, ∃ m : ℕ, A.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) m) →
  PolynomialExtensions_1.generated_transform_condition {n : ι → ℕ | ∀ A ∈ W, MvPolynomial.eval (fun p => (f p.1).theta_bound_of_reduced_periods (x p.1) (n p.1) p.2) A = 0}

end WeierstrassCoordinates_1
