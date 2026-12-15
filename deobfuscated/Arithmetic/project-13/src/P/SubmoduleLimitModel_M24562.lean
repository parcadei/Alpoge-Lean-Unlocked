module

public import P.Core_M53727
public import P.Closed_M69452
public import P.Core_M09732

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N]

structure NormalizedMeasureModel (N : Type) [SizedAtLeastTwo N] [DecidableEq N] where
  M : Fin_101.{0} ℚ
  mass : M.paired_integrals_eq_diagonal = 1
  F : configuration_space N → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → configuration_space N) (a : κ → ℝ)
    (g : Equiv.Perm (local_residue_space N)), (∀ i, (x i).ProjectiveKobayashiChain) → admissible_permutation g →
    Fin_101.eta_100 (matrix_subspace v fun i => (F ((x i).move g)).step (a i)) =
      Fin_101.eta_100 (matrix_subspace v fun i => (F (x i)).step (a i))
  normal : configuration_function_condition configuration_space.ProjectiveKobayashiChain F
  add : ∀ (I I' : Finset N) (x x' : configuration_space N), x.ProjectiveKobayashiChain → x'.ProjectiveKobayashiChain → x.FiniteLeftContinuousFiltration I → x'.FiniteLeftContinuousFiltration I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : configuration_measure_condition_1 configuration_space.ProjectiveKobayashiChain F
  Δ : ℕ → prime_measure_space_type N
  prime_family_compatible_of_local : PrimeFamilyCompatibility configuration_space.ProjectiveKobayashiChain (configuration_measure F) Δ

def ProjectiveImageCriterion.projective_measure_model (m : ProjectiveImageCriterion) : NormalizedMeasureModel indexed_three_by_three_matrix :=
  ⟨m.M, m.mass, m.F, m.move, m.normal, m.add, m.prod, m.Δ, m.prime_family_compatible_of_local⟩

structure SubmoduleLimitModel (Q : configuration_space N → Prop) (J : prime_measure_space_type N) (M : Fin_101.{0} ℚ) (F : configuration_space N → M.F) : Prop where
  mass : M.paired_integrals_eq_diagonal = 1
  zero : F configuration_space.exists_bounded_local_ideal_expansion = 0
  deg : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ), s.theta_value_entry_nonvanishing Q → configuration_measure F s = J s

def configuration_submodules {K : Type} [Field K] {M : Fin_101.{u} K} (Q : configuration_space N → Prop) (F : configuration_space N → M.F) : Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ U = (F x).step a}
def configuration_slice {K : Type} [Field K] {M : Fin_101.{u} K} (Q : configuration_space N → Prop) (F : configuration_space N → M.F)
    (p : {x // Q x} × ℝ) : M.Sub Unit := (F p.1.1).step p.2

end Ari_102
