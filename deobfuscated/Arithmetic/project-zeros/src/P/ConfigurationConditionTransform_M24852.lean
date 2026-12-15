module

public import P.ExistsSiegelCombinationMatrix_M16707
public import P.ProjectiveImageCriterion_M17294

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

def configuration_condition_transform (x : configuration_space indexed_three_by_three_matrix) (y : ℝ) : configuration_space indexed_three_by_three_matrix := if y ≤ 0 then configuration_space.exists_bounded_local_ideal_expansion else x.eval_weighted_homogeneous_scale y

def configuration_constraint (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) : Prop := x.ProjectiveKobayashiChain ∧ x.FiniteLeftContinuousFiltration I

def configuration_weight_3 (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) : ℝ := √(configuration_space.pairing_eq_weighted_sum I x x)

structure MatrixMoveCompatibility (r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)) : Prop where
  matrix_norm_scaling_smul : r.MatrixNormScaling
  move : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (configuration_space indexed_three_by_three_matrix)) (a : ι → Tag (configuration_space indexed_three_by_three_matrix))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)), (∀ k, (b k).c.ProjectiveKobayashiChain) → (∀ i, (a i).c.ProjectiveKobayashiChain) →
      admissible_permutation g →
    r.N (Tag.map (configuration_space.move g) ∘ b) (Tag.map (configuration_space.move g) ∘ a) m = r.N b a m
  chain : ∀ (I : Finset indexed_three_by_three_matrix) (x : Bool → configuration_space indexed_three_by_three_matrix), (∀ j, (x j).ProjectiveKobayashiChain) → configuration_space.agree_on_finset I (x false)
    (x true) →
    regular_function_pairing r (fun j => configuration_condition_transform (x j)) (fun j => configuration_condition_transform (x j)) fun j j' => configuration_space.pairing_eq_weighted_sum I (x j) (x j')
  add : ∀ (I I' : Finset indexed_three_by_three_matrix) (x x' : configuration_space indexed_three_by_three_matrix), configuration_constraint I x → configuration_constraint I' x' → Disjoint I I' →
    regular_function_pairing r (fun j => configuration_condition_transform (![x, x', x.add x'] j)) (fun j => configuration_condition_transform (![x, x', x.add x'] j))
      !![configuration_space.pairing_eq_weighted_sum I x x, 0, configuration_space.pairing_eq_weighted_sum I x x;
        0, configuration_space.pairing_eq_weighted_sum I' x' x', configuration_space.pairing_eq_weighted_sum I' x' x';
        configuration_space.pairing_eq_weighted_sum I x x, configuration_space.pairing_eq_weighted_sum I' x' x', configuration_space.pairing_eq_weighted_sum I x x + configuration_space.pairing_eq_weighted_sum I' x' x']

structure ConfigurationFieldModel (r₀ : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)) (I : Finset indexed_three_by_three_matrix) : Type 1 where
  C : Type
  R : Type
  r : FinitelyGeneratedRelAlgClosedBase C R
  pc : configuration_space indexed_three_by_three_matrix → C
  pr : configuration_space indexed_three_by_three_matrix → R
  exists_injective_matrix_extension : configuration_space indexed_three_by_three_matrix → ℝ → C
  sτ : configuration_space indexed_three_by_three_matrix → ℝ → R
  matrix_norm_scaling_smul : r.MatrixNormScaling
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (configuration_space indexed_three_by_three_matrix)) (a : ι → Tag (configuration_space indexed_three_by_three_matrix))
    (m : Matrix κ ι ℚ), (∀ k, configuration_constraint I (b k).c) → (∀ i, configuration_constraint I (a i).c) →
    r.N (Tag.map pr ∘ b) (Tag.map pc ∘ a) m = r₀.N b a m
  source : ∀ x b, configuration_constraint I x → 0 < configuration_weight_3 I x →
    ColumnDecayBound r (pc configuration_space.exists_bounded_local_ideal_expansion) (fun y => pr (configuration_condition_transform x y)) (configuration_weight_3 I x) b (exists_injective_matrix_extension x b)
  target : ∀ x b, configuration_constraint I x → 0 < configuration_weight_3 I x →
    RowDecayBound r (pr configuration_space.exists_bounded_local_ideal_expansion) (fun y => pc (configuration_condition_transform x y)) (configuration_weight_3 I x) b (sτ x b)
  matrix_bound_of_integer_weights : ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) (c
    : ℝ), 0 ≤ c →
    (∀ i, a i = pc configuration_space.exists_bounded_local_ideal_expansion ∨ ∃ x b, configuration_constraint I x ∧ 0 < configuration_weight_3 I x ∧ a i = exists_injective_matrix_extension x b) →
    (r.N (fun _ : ρ => ⟨pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨pc
      configuration_space.exists_bounded_local_ideal_expansion, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card
        ρ
  matrix_condition_of_entrywise : ∀ {κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] (b : κ → R) (v : Matrix κ ρ ℚ) (c
    : ℝ), 0 ≤ c →
    (∀ k, b k = pr configuration_space.exists_bounded_local_ideal_expansion ∨ ∃ x β, configuration_constraint I x ∧ 0 < configuration_weight_3 I x ∧ b k = sτ x β) →
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨pr configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (fun _ : ρ => ⟨pc
      configuration_space.exists_bounded_local_ideal_expansion, 0⟩)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨pc configuration_space.exists_bounded_local_ideal_expansion, 0⟩) v + Fintype.card
        ρ

structure ProductMatrixModel (r₀ : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)) (I I' : Finset indexed_three_by_three_matrix) : Type 1 where
  A : ConfigurationFieldModel r₀ I
  B : ConfigurationFieldModel r₀ I'
  r : FinitelyGeneratedRelAlgClosedBase (A.C × B.C) (A.R × B.R)
  matrix_norm_scaling_smul : r.MatrixNormScaling
  mul : ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag A.R) (a
    : ι → Tag A.C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag B.R) (a' : ι' → Tag B.C) (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = A.r.N b a m * B.r.N b' a' m'
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix))
    (a : ι → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix)) (m : Matrix κ ι ℚ), (∀ k, configuration_constraint I (b k).c.1 ∧ configuration_constraint I' (b
      k).c.2) →
    (∀ i, configuration_constraint I (a i).c.1 ∧ configuration_constraint I' (a i).c.2) →
    r.N (Tag.map (Prod.map A.pr B.pr) ∘ b) (Tag.map (Prod.map A.pc B.pc) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m
  rel_base_left : ∀ x b u', configuration_constraint I x → 0 < configuration_weight_3 I x → r.regular_function_pair_condition (A.exists_injective_matrix_extension x b, u') (A.pc configuration_space.exists_bounded_local_ideal_expansion, u')
  rel_base_right : ∀ x b u, configuration_constraint I' x → 0 < configuration_weight_3 I' x → r.regular_function_pair_condition (u, B.exists_injective_matrix_extension x b) (u, B.pc configuration_space.exists_bounded_local_ideal_expansion)
  product_transfer_left : ∀ x b τ', configuration_constraint I x → 0 < configuration_weight_3 I x → r.regular_parameter_condition (A.sτ x b, τ') (A.pr configuration_space.exists_bounded_local_ideal_expansion, τ')
  product_transfer_right : ∀ x b τ, configuration_constraint I' x → 0 < configuration_weight_3 I' x → r.regular_parameter_condition (τ, B.sτ x b) (τ, B.pr configuration_space.exists_bounded_local_ideal_expansion)

abbrev configuration_subspace {r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} (ρ : MonotoneSubspacePair r) (x : configuration_space indexed_three_by_three_matrix) (c b : ℝ) : ρ.Sub Unit
  :=
  ρ.mat_100 ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩ (configuration_condition_transform x) c b

structure ConfigurationQuotientModel {r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} (ρ : MonotoneSubspacePair r) where
  W : SubobjectIntervalQuotient ρ.M (ρ.U ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩ ⊔ ρ.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (ρ.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩)
  F : configuration_space indexed_three_by_three_matrix → W.N.F
  step : ∀ x, x.ProjectiveKobayashiChain → ∀ b, (F x).step b = W.read Unit (configuration_subspace ρ x 0 b)

def theta_scale (r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ)
    (a : ℝ) : ℝ :=
  r.N (fun _ : ρ => ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (fun i => ⟨configuration_condition_transform (s.x i) a, a * s.β i⟩) (s.v.map (↑))

end Ari_102.FiniteConfigurations
