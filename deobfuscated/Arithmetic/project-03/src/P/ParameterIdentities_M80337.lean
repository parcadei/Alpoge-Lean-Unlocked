import P.Core_M97261
import P.PadicComplexRealization_M04784
import P.ContinuousAutomorphismLift_M19314

namespace PlaneCurveParametrizationData

open int_106 DualLieFrames is_dependent_over_set ComplexArithmetic.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def ParameterIdentities (Ω : Matrix n n ℂ) (φ : auxiliary_index_type n → auxiliary_index_type n) : Prop :=
  ∃ N : Matrix n n ℂ, ∀ a, eve_101 Ω (chain_of_injective_reindexing (φ a)) = N *ᵥ eve_101 Ω (chain_of_injective_reindexing a)

end PlaneCurveParametrizationData
