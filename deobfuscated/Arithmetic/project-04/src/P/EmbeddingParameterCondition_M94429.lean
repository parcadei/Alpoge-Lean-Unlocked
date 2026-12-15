import P.ArithmeticAction_M12807
import P.AevalPderivPolynomialAeval_M68069
import P.ExistsBoundedAnnihilatorOfAeval_M43443
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedPolynomial_5.ContainsSpecialLinear_1
open MvPolynomial Module ValuedFieldExtensions_6 AlgebraicCoordinates_1
noncomputable section
variable {L : Type} [Field L] {N : ℕ}

def coordinate_pair_over_subfield (E : Subfield L) (z : finite_coordinate_space L N) : Prop :=
  ∀ (G : EmbeddingParameters L N) (m : ℕ), G.IsHomogeneous m → (∀ α, G.coeff α ∈ E) → eval z G = 0 → G = 0
def embedding_parameter_condition (Φ : Fin (N + 1) → EmbeddingParameters L N) (a b : ℕ) (g : EmbeddingParameters L N) : Prop :=
  ∃ (p : Fin a → Fin (N + 1)) (q : Fin b → Fin (N + 1)), g = (∏ i, Φ (p i)) * ∏ i, X (q i)

end
end ValuedPolynomial_5.ContainsSpecialLinear_1
