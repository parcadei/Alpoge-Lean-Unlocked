import P.SeparatingFormFamily_M36030

set_option autoImplicit false
namespace UniformPoints_1
open MvPolynomial IntermediateField

def uniform_field_extension_predicate_bound (p : ℕ → ℕ → ∀ (k L : Type) [Field k] [Field L] [Algebra k L], Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (σ N : ℕ) (X : Set (Fin N → k)) (ξ : Fin N → L),
    N ≤ σ → UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (Set.range ξ) = ⊤ → p σ (G σ) k L
def intermediate_field_count_bound : Prop := uniform_field_extension_predicate_bound fun σ B k L _ _ _ => {W : IntermediateField k L | IterateUpperBound σ k W}.encard ≤ B
def PrimitiveElementPresentation : Prop := uniform_field_extension_predicate_bound fun σ B k L _ _ _ => ∀ (W : Type) [Field W] [Algebra k W], IterateUpperBound σ k W → ENat.card (W →ₐ[k] L) ≤ B
end UniformPoints_1
