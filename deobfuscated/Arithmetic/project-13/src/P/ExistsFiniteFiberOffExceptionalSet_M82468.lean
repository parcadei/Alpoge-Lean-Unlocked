import P.InvariantSiegelFamily_M52416
import P.PrimeIdealExtensionStep_M55885
import P.UniformCriterionOfNonvanishing_M94539

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ResidueIndices
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

variable {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ]

structure ApproximateRootTranslations (Z : σ → augmented_index_sum) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ)
    (π' : ℝ) where
  g : Fin k → configuration_permutation_subgroup
  one : ∀ v, N v = 0 → g v = 1
  off : ∀ v, uniform_polynomial_criterion (permute_configuration (g v) Z) (update_index_pair Z α γ 1 (N v)) π'
  E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k
  exists_factorial_unit_threshold_of_std : ∀ v, E.exists_factorial_unit_threshold_of_std v = PrimeResidues_4.prime_ideal_extension_step (N v)
  scaled_pair_sum : ∀ v, E.z v = g v • y
  range : ∀ v, E.R v = ρ
  bounded_weight_decomposition : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H

namespace ApproximateRootTranslations
variable {Z : σ → augmented_index_sum} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : ApproximateRootTranslations Z α γ y ρ k N H π')
def exi_113 (s : ℤ × ℤ) : A.M.F := F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin s)
def AffineRelationSystem (_F : ApproximateRootTranslations Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2
def norm_sum_le_homogeneous_card (_F : ApproximateRootTranslations Z α γ y ρ k N H π') {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) : ℝ :=
  k * d.D y + S.c₀ * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))
end ApproximateRootTranslations
end w_arith.E.ResidueIndices
