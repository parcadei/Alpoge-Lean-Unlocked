import P.GaloisEquivariantOrbitData_M98976
import P.ChainOfInjectiveReindexing_M50399
import P.ExistsUniformTraceBound_M06476
import P.WittCoordinateLift_M82723

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev AdmissibleSubobjectAction (L : Equ_100) (n : Type) := compatible_group_actions L →* AddMonoid.End (auxiliary_index_type n ⧸ NondegenerateAdjointRepresentation n)

def WeightedAutomorphyFactor {L : Equ_100} (E : ℚ → Alg_100) (θ : auxiliary_index_type n → Alg_100) (Φ : AdmissibleSubobjectAction L n) : Prop :=
  ∀ τ (a a' : auxiliary_index_type n), Φ τ a = a' → ∃ c : Alg_100, c ≠ 0 ∧ (fun b => τ.1 (exists_homogeneous_polynomial_over_algebra 4 E θ a b)) = c • exists_homogeneous_polynomial_over_algebra 4 E θ a'

end finite_place_sum.K

end
