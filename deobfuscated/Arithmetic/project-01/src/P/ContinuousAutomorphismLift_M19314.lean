import P.ChainOfInjectiveReindexing_M50399
import P.ExistsResidueSpecialization_M93374
import P.ExistsUniformTraceBound_M06476

namespace DualLieFrames

open int_106 Height is_dependent_over_set ComplexArithmetic.K Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def ContinuousAutomorphismLift {k : Type} [Field k] (E : ℚ → k) (θ : auxiliary_index_type n → k) (g : k → k) (N : ℕ)
    (U : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n) : Prop :=
  (∀ l ∈ NondegenerateAdjointRepresentation n, U l ∈ NondegenerateAdjointRepresentation n) ∧ ∀ a, N • a ∈ NondegenerateAdjointRepresentation n → g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ NondegenerateAdjointRepresentation n → g (E (auxiliary_polynomial_substitution_1 a b)) = E (auxiliary_polynomial_substitution_1 (U a) (U b))

end

end DualLieFrames
