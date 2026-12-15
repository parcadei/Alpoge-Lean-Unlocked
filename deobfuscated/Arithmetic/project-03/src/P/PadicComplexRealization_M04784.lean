import P.ContinuousAutomorphismLift_M19314

namespace PlaneCurveParametrizationData

open int_106 DualLieFrames is_dependent_over_set ComplexArithmetic.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def FilteredRationalSection (Ω : Matrix n n ℂ) (L : AddSubgroup (auxiliary_index_type n)) (F : V n → ℂ) : Prop :=
  DifferentiablePointGerm Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing b) F = ε • F

structure TorsionActionCompatibility {M : Equ_100} (E : ℚ → Alg_100) (θ : auxiliary_index_type n → Alg_100) (Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ NondegenerateAdjointRepresentation n)) :
    Prop where
  affine_map_intertwines : ∀ r, 2 ≤ r → EvenThetaCharacter r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, ContinuousAutomorphismLift E θ g.1 N U ∧ ∀ a : auxiliary_index_type n, N • a ∈ NondegenerateAdjointRepresentation n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset Alg_100, ∀ g : compatible_group_actions M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  derivation_of_leibniz_1 : ∃ m, ∀ g : compatible_group_actions M, automorphism_level_condition m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  complex_of_rooted_direction_system : ∀ e : Alg_100 →+* ℂ, ∃ Ω F, Adj_101 Ω ∧ FilteredRationalSection Ω (NondegenerateAdjointRepresentation n) F ∧ ∀ N : ℕ, N ≠ 0 → ∃ U : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n,
    (∀ l ∈ NondegenerateAdjointRepresentation n, U l ∈ NondegenerateAdjointRepresentation n) ∧ ∀ a, N • a ∈ NondegenerateAdjointRepresentation n → e (θ a) = F (chain_of_injective_reindexing (U a)) ∧
      ∀ b, N • b ∈ NondegenerateAdjointRepresentation n → e (E (auxiliary_polynomial_substitution_1 a b)) = ex (auxiliary_polynomial_substitution_1 (U a) (U b))

structure PadicComplexRealization (e : Alg_100 →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ → Alg_100) (θ : auxiliary_index_type n → Alg_100) : Prop where
  sg : Adj_101 Ω
  ex : ∀ t, e (E t) = ex t
  exists_rational_intertwiner_of_weight_vanishing : ∀ a, EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a) = c * e (θ a)

end PlaneCurveParametrizationData
