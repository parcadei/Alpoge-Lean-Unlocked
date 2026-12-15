import P.ExistsCompatibleActionOfFixes_M94097
import P.BranchedFiberData_M63081
import P.SelfDualLatticeConditions_M60840

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K M : Equ_100} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g : ℕ}

abbrev BoundedCoefficientFamily (A : Abe_100 K) (e : Alg_100 →+* ℂ) := WittCoordinateLift A (e.comp (algebraMap K Alg_100))

abbrev exists_alg_equiv_of_fixed_values (A : Abe_100 K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) : BoundedCoefficientFamily A e →+ BoundedCoefficientFamily A e :=
  WittCoordinateLift.map A (σ : ℂ →+* ℂ) (embedding_comp_fixed h)

structure PeriodUniformization (A : Abe_100 K) (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ BoundedCoefficientFamily A e) : Prop where
  dim : PairedCoreHypotheses.dim A = g
  sg : Adj_101 Ω
  ker : j.ker ≤ BranchedFiberData g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ BranchedFiberData g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    AbelianUniformizationCondition t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ eve_101 Ω a)

structure TorsionUniformization_1 (A : Abe_100 K) (X : Ab M e ε (Fin g)) (π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ NondegenerateAdjointRepresentation _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ NondegenerateAdjointRepresentation _, π (m • l) = 0
  exists_theta_mem_mul_with_smul_identity : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  exists_independent_descent : ∀ (γ : compatible_group_actions M) (σ : compatible_group_actions K), σ.1 = γ.1 → ∀ a a' : auxiliary_index_type (Fin g), σ • π a = π a' → X.Φ γ a = a'
  ana_103 : ∃ j, PeriodUniformization A X.Ω j ∧ ∀ a, WittCoordinateLift.map A e rfl (π a) = j (chain_of_injective_reindexing a)

end finite_place_sum.ControlledFiberMap

end
