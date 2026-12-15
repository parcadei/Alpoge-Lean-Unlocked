import P.OrderedFamilyIso_M92031
import P.ThetaLevelHypotheses_M00987

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K M L : Equ_100} [NumberField K] [NumberField M] [NumberField L] {A : Abe_100 K} {e : Alg_100 →+* ℂ}
  {ε : ℚ → Alg_100} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type (Fin g)}

structure PeriodIsogenyData (X : Ab M e ε (Fin g)) (π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A) (W : Matrix n n ℂ)
    (φ : ι → auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type (Fin g)) (l : ℕ) : Prop where
  definable_vector_combination : TorsionUniformization_1 A X π
  sg : Adj_101 W
  iso : OrderedFamilyIso W X.Ω φ l
  exists_theta_mem_mul_with_smul_identity : ∀ x : ι → auxiliary_index_type (Fin g), ∃ a, ∀ i, φ i a = x i
  low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n
  up : ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n, ∀ i, π (l • φ i a) = 0

def AffineLieMorphism (ε : ℚ → Alg_100) (π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A) (φ : ι → auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type (Fin g)) (γ : compatible_group_actions K) :
    Prop :=
  ThetaLevelHypotheses A ε γ ∧ ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g)), c ∣ N →
    (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (auxiliary_polynomial_substitution_1 a b)) = ε (auxiliary_polynomial_substitution_1 (U a) (U b))) →
    ∃ U' : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n, (∀ i a, φ i (U' a) = U (φ i a)) ∧
      ∀ a, 8 • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n → U' a - a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n

def action_order_condition {C : Type} [AddCommGroup C] (w : compatible_group_actions K → C → C) (m : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i : Alg_100 →+* PadicAlgCl p) (γ : compatible_group_actions K), m < p → padic_automorphism_condition i 1 γ.1 →
    ∀ (N : ℕ) y, ¬ p ∣ N → N • y = 0 → w γ y = y

end finite_place_sum.ControlledFiberMap

end
