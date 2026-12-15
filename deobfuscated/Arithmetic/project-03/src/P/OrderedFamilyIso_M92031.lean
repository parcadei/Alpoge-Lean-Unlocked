import P.ContinuousAutomorphismLift_M19314
import P.PeriodMatrixCompatibility_M53693

namespace PlaneCurveParametrizationData

open int_106 DualLieFrames is_dependent_over_set ComplexArithmetic.K Matrix
open PairedCoreHypotheses NumberField Height

structure Lw {n : Type} [Fintype n] [DecidableEq n] {M : Equ_100} (E : ℚ → Alg_100) (θ : auxiliary_index_type n → Alg_100)
    (Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, ContinuousAutomorphismLift E θ g.1 N U ∧ ∀ a : auxiliary_index_type n, N • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset Alg_100, ∀ g : compatible_group_actions M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

structure OrderedFamilyIso {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n') (N : ℕ) : Prop where
  lin : ∀ i, period_matrix_compatibility Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, auxiliary_polynomial_substitution_1 (φ i a) (φ i b) = auxiliary_polynomial_substitution_1 a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n, N • φ i a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n'

variable {k M : Equ_100} {e : Alg_100 →+* ℂ} {E : ℚ → Alg_100}
end PlaneCurveParametrizationData
