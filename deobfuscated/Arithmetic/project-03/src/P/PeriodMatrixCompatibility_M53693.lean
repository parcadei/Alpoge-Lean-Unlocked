import P.ChainOfInjectiveReindexing_M50399
import P.ExistsUniformTraceBound_M06476
import P.WittCoordinateLift_M82723

namespace PlaneCurveParametrizationData

open int_106 is_dependent_over_set ComplexArithmetic.K Matrix
open PairedCoreHypotheses NumberField
section
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def period_matrix_compatibility (Ω : Matrix n n ℂ) (Ω' : Matrix n' n' ℂ) (φ : auxiliary_index_type n → auxiliary_index_type n') : Prop :=
  ∃ N : Matrix n' n ℂ, ∀ a, eve_101 Ω' (chain_of_injective_reindexing (φ a)) = N *ᵥ eve_101 Ω (chain_of_injective_reindexing a)

end

end PlaneCurveParametrizationData
