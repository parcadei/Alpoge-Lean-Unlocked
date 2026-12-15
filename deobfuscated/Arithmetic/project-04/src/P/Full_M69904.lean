import P.ExistsSectionDerivativeMatrix_M43400

namespace ValuedFieldExtensions_6
open E291425

def Full_1 : Prop := ∀ (N d : ℕ) (f : ProjectiveEndomorphismData N d), 2 ≤ d → ∀ x : Fin (N + 1) → base_field, x ≠ 0 →
  ∀ W : Set (MvPolynomial (Fin (N + 1)) base_field), polynomial_family_admissible W → admissible_specialization_degrees (f.polynomial_degree_set x W)

end ValuedFieldExtensions_6
