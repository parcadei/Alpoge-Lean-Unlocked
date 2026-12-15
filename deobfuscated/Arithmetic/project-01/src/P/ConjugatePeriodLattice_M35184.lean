import P.ContinuousAutomorphismLift_M19314
import P.BranchedFiberData_M63081
import P.PrimeQuotientSubstitutionRelations_M39144

namespace PlaneCurveParametrizationData.J

open Matrix int_106 DualLieFrames DualLieFrames.T is_dependent_over_set ComplexArithmetic.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : Equ_100}
  {e : Alg_100 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

structure ConjugatePeriodLattice (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (Λ : AddSubgroup (Fin g → ℂ))
    (K : AddSubgroup (V (Fin g))) (G : AddSubgroup ((Fin g → ℂ) × V (Fin g))) : Prop where
  sg : Adj_101 Ω
  exists_kernel_vector_or_bounded_multiplier : PeriodPairCorrespondence Λ
  le : K ≤ BranchedFiberData g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ BranchedFiberData g, m • l ∈ K
  left : ∀ z, ∃ a, (z, a) ∈ G
  right : ∀ a, ∃ z, (z, a) ∈ G
  fst : ∀ z, (z, 0) ∈ G ↔ z ∈ Λ
  snd : ∀ a, (0, a) ∈ G ↔ a ∈ K
  integral_of_derivation_valuation_bounds : ∀ x, ∃ q : (Fin g → ℂ) → FiniteRelationWitnesses (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (exi_110 4 Ω a b)) = c • q z

def period_action_compatible (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ A) (σ : RingAut ℂ) (φ : A → A) : Prop :=
  ∀ x, ∃ q : (Fin g → ℂ) → FiniteRelationWitnesses (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a a', φ (j a) = j a' → eve_101 Ω a' = z → ∃ c : ℂ, (fun b => σ (exi_110 4 Ω a b)) = c • q z

structure EquivariantPeriodMap (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ A)
    (φ : int_106.bou_100 (e '' M) →* Module.End ℤ A) : Prop where
  sg : Adj_101 Ω
  ker : j.ker ≤ BranchedFiberData g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ BranchedFiberData g, j (m • l) = 0
  mem : ∀ σ a, φ σ (j a) ∈ j.range
  tor : ∀ (n : ℕ) y, n ≠ 0 → n • y = 0 → ∃ S : Finset Alg_100, ∀ σ : int_106.bou_100 (e '' M),
    (∀ z ∈ S, σ.1 (e z) = e z) → φ σ y = y
  integral_of_derivation_valuation_bounds : ∀ σ, period_action_compatible Ω j σ.1 (φ σ)

structure CompatibleTorsionAction {n : Type} [Fintype n] [DecidableEq n] (E : ℚ → Alg_100) (θ : auxiliary_index_type n → Alg_100)
    (Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ NondegenerateAdjointRepresentation n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, ContinuousAutomorphismLift E θ g.1 N U ∧ ∀ a : auxiliary_index_type n, N • a ∈ NondegenerateAdjointRepresentation n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset Alg_100, ∀ g : compatible_group_actions M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

end PlaneCurveParametrizationData.J
