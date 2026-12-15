import P.SeparatingFormFamily_M24717

set_option autoImplicit false
namespace UniformPoints_1.ValuedFieldPolynomials_2
open MvPolynomial IntermediateField GT
def subgroup_growth_condition (B : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := {W : IntermediateField k L | GeneralType_1 k W}.encard ≤ B ∧
  ∀ (W : Type) [Field W] [Algebra k W], GeneralType_1 k W → ENat.card (W →ₐ[k] L) ≤ B
def subgroup_growth_polynomial_condition : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (N δ : ℕ) (X : Set (Fin N → k)) (ξ : Fin N → L), UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 δ X →
  (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (Set.range ξ) = ⊤ → subgroup_growth_condition (2 ^ (δ + 2) ^ 2 ^ (2 * N + 24)) k L
def intermediate_field_polynomial_condition_20 : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (n v : ℕ) (z : Fin n → L) (D : Fin n → Derivation k L L), GeneralType_1 k L →
  IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → (∀ᶠ j : ℕ in Filter.atTop, Module.finrank k (Submodule.span k {g | Regular_1 D j g}) ≤ v * j ^ n) →
    subgroup_growth_condition (2 ^ (v + 2) ^ 2 ^ (4 * n + 44)) k L
end UniformPoints_1.ValuedFieldPolynomials_2
