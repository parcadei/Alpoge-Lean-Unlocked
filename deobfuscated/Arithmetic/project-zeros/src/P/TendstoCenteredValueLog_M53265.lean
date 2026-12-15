module

public import P.TensorFunctionalPush_M61536
public import P.ExistsResidueSpecialization_M70545
public import P.ProjectiveImageCriterion_M17294

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
open MetricCone

abbrev real_matrix_index (E : Finset ℝ) : Type := Bool ⊕ E

abbrev matrix_family_index (ρ κ : Type) (I : Finset indexed_three_by_three_matrix) (j : ℕ) : Type := (κ ⊕ ρ) × AdmissibleSequenceBounds I j

variable {ρ κ : Type}

def theta_pair_index_map (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (j : ℕ) (r : ρ) (i : κ)
    (ω : CMFieldProperties_1 I j) :
    real_matrix_index E → matrix_family_index ρ κ I j
  | .inl false => (.inl i, ω.scaled_pair_sum ⊥)
  | .inl true => (.inr r, ω.scaled_pair_sum ⊥)
  | .inr e => (.inl i, ω.scaled_pair_sum (s.x i e))

def tendsto_centered_value_log [Fintype ρ] [Fintype κ] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (j : ℕ)
    (z : real_matrix_index E → matrix_family_index ρ κ I j) : ℚ :=
  open Classical in
  ∑ r, ∑ i, ∑ ω : CMFieldProperties_1 I j, if z = theta_pair_index_map s I E j r i ω then (s.v r i : ℚ) else 0

def planar_configuration (E : Finset ℝ) (j : ℕ) (L : ℝ) : real_matrix_index E → double_block_equiv
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[e * det_scaled_evaluations_eq_smul j, 0]

def theta_error_entry (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (j : ℕ) :
    real_matrix_index E → matrix_family_index ρ κ I j → ℝ
  | .inl false, (.inl i, _) => s.β i - configuration_statistic (s.x i) I j
  | _, _ => 0

def theta_tensor_bound [Fintype ρ] [Fintype κ] {E : Finset ℝ} (φ : BoundedTensorFunctional (real_matrix_index E)) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ)
    (I : Finset indexed_three_by_three_matrix) (j : ℕ) (L : ℝ) : ℝ :=
  Fintype.card ρ *
    (φ.weighted_tensor_size (tendsto_centered_value_log s I E j) (theta_error_entry s I E j) - L * (Real.log (Fintype.card ρ) + CompatibleLieEmbedding I j))

def model_lifting_principles_1 : Filter (ℕ × ℕ) := atTop.curry (hyperfilter ℕ : Filter ℕ)

def Local_1 (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (x : configuration_space indexed_three_by_three_matrix) : Prop :=
  x.ProjectiveKobayashiChain ∧ x.FiniteLeftContinuousFiltration I ∧ configuration_level_condition x E

structure NormalizedConfigurationModel (BoundedLieFiltration : Flat) where
  M : Fin_101.{0} ℚ
  mass : M.paired_integrals_eq_diagonal = 1
  F : configuration_space indexed_three_by_three_matrix → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → configuration_space indexed_three_by_three_matrix) (a : κ → ℝ)
    (g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)), (∀ i, (x i).ProjectiveKobayashiChain) → admissible_permutation g →
    Fin_101.eta_100 (matrix_subspace v fun i => (F ((x i).move g)).step (a i)) =
      Fin_101.eta_100 (matrix_subspace v fun i => (F (x i)).step (a i))
  normal : configuration_function_condition configuration_space.ProjectiveKobayashiChain F
  add : ∀ (I I' : Finset indexed_three_by_three_matrix) (x x' : configuration_space indexed_three_by_three_matrix), x.ProjectiveKobayashiChain → x'.ProjectiveKobayashiChain → x.FiniteLeftContinuousFiltration I → x'.FiniteLeftContinuousFiltration I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : configuration_measure_condition_1 configuration_space.ProjectiveKobayashiChain F
  link : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ)
      (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ),
    s.theta_value_entry_nonvanishing (Local_1 I E) →
    Tendsto (fun p : ℕ × ℕ => theta_tensor_bound (canonical_tensor_functional BoundedLieFiltration.toMonotoneTensorFunctional (planar_configuration E p.2 p.1)) s I p.2 p.1) model_lifting_principles_1
      (𝓝 (configuration_measure F s))

end Ari_102.FiniteConfigurations
