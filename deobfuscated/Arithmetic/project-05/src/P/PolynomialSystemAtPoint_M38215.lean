import P.GeneratingPointFieldExtensionCondition_M99338
import P.LocalFactorCongruence_M15162

namespace AbelianSetting_1

namespace intermediate_number_field_bound_1

open MvPolynomial

variable {k : Type} [Field k] {r n : ℕ}

def polynomial_system_at_point (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) {E : Type} [Field E] [Algebra k E] (y : Fin (r + 1) → E) :
    Prop :=
  y ≠ 0 ∧ ∀ i, aeval y (ρ i) = 0

def poly_point_condition (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k)) {E : Type} [Field E]
    [Algebra k E] (y : Fin (r + 1) → E) : Prop :=
  polynomial_system_at_point ρ y ∧ ∀ p ∈ S, aeval y p = 0

def polynomial_system_realizability (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k)) (E : Type)
    [Field E] [Algebra k E] : Prop :=
  (∃ y : Fin (r + 1) → E, poly_point_condition ρ S y) ∧ ∀ (p q : MvPolynomial (Fin (r + 1)) k) (a b : ℕ), p.IsHomogeneous a →
    q.IsHomogeneous b → (∀ y : Fin (r + 1) → E, poly_point_condition ρ S y → aeval y (p * q) = 0) →
      (∀ y : Fin (r + 1) → E, poly_point_condition ρ S y → aeval y p = 0) ∨ ∀ y : Fin (r + 1) → E, poly_point_condition ρ S y → aeval y q = 0

end intermediate_number_field_bound_1

end AbelianSetting_1
