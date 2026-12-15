module

public import P.ProjectiveImageCriterion_M17294
import P.MemProductIffColumnsRows_M14778

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

inductive GeneratedSubspace {M : Fin_101.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | sum {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix ι κ ℚ) (U : κ → M.Sub Unit) :
      (∀ k, U k ∈ B ∨ U k = ⊤) → GeneratedSubspace B ι (⨆ k, int_102.Sub.homogeneous_gradient_estimate (fun i => v i k) (U k))
  | ker {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (v : Matrix κ ι ℚ) (U : ι → M.Sub Unit) :
      (∀ i, U i ∈ B ∨ U i = ⊤) →
      GeneratedSubspace B ι ((⨆ i, int_102.Sub.homogeneous_gradient_estimate (Pi.single i 1) (U i)) ⊓ int_102.Sub.exi_108 v ⊥)

section
variable {M : Fin_101.{0} ℚ} {B : Set (M.Sub Unit)} {J ρ : Type} [Fintype J] [Fintype ρ] {U : J → M.Sub Unit}

private theorem map_product_eq_sup_columns (t : Matrix ρ (Unit × J) ℚ) (U : J → M.Sub Unit) :
    (int_102.Sub.wei_100 U).map t = (⨆ j, int_102.Sub.homogeneous_gradient_estimate (fun i => t i ((), j)) (U j) : M.Sub ρ) :=
  (Fin_101.isup_column_images_eq_product_map (fun i j => t i ((), j)) U).symm

private theorem map_weighted_coordinate_product (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    GeneratedSubspace B ρ ((int_102.Sub.wei_100 U).map t) :=
  map_product_eq_sup_columns t U ▸ GeneratedSubspace.sum (fun i j => t i ((), j)) U hU

private theorem matrix_kernel_intersection_formula_1 (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    GeneratedSubspace B (Unit × J) (int_102.Sub.wei_100 U ⊓ int_102.Sub.exi_108 t ⊥) := by
  classical
  have sum : (⨆ i : Unit × J, int_102.Sub.homogeneous_gradient_estimate (Pi.single i 1) (U i.2) : M.Sub (Unit × J)) = int_102.Sub.wei_100 U := by
    rw [← int_102.Sub.map_one_1 (int_102.Sub.wei_100 U), map_product_eq_sup_columns, iSup_prod, iSup_unique]
    refine iSup_congr fun j => congrArg (int_102.Sub.homogeneous_gradient_estimate · (U j)) (funext fun i => ?_)
    rw [Matrix.one_apply, Pi.single_apply]
  exact sum ▸ GeneratedSubspace.ker t (fun i => U i.2) fun i => hU i.2

private theorem submodule_comparison_of_generated {ι κ : Type} [Fintype ι] [Fintype κ] {T : M.Sub κ}
    (h : ∀ {ρ : Type} [Fintype ρ] (S : M.Sub ρ), GeneratedSubspace B ρ S → InvariantSubspace.submodule_comparison T S) {S : M.Sub ι} (hS : int_102.GeneratedSublattice B ι S) :
    InvariantSubspace.submodule_comparison T S := by
  obtain ⟨n, m, U, k, p, hU, rfl⟩ := hS.exists_invertible_matrix_of_composition
  exact InvariantSubspace.submodule_comparison_block_matrix (fun t => h _ (map_weighted_coordinate_product hU t)) (fun t => h _ (matrix_kernel_intersection_formula_1 hU t)) k p

end

theorem bounded_multiplier_of_filtered_subspace {M : Fin_101.{0} ℚ} (B B' : Set (M.Sub Unit))
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), GeneratedSubspace B ι S → GeneratedSubspace B' κ T →
      Fin_101.eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) = Fin_101.eta_100 S * Fin_101.eta_100 T)
    {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ) (hS : int_102.GeneratedSublattice B ι S)
    (hT : int_102.GeneratedSublattice B' κ T) : Fin_101.eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) = Fin_101.eta_100 S * Fin_101.eta_100 T := by
  have left : ∀ {ρ : Type} [Fintype ρ] (T : M.Sub ρ), GeneratedSubspace B' ρ T → InvariantSubspace.submodule_comparison S T := fun T hT => by
    have : InvariantSubspace.submodule_comparison T S := submodule_comparison_of_generated (fun A hA => h A T hA hT) hS
    rw [InvariantSubspace.submodule_comparison, InvariantSubspace.submodule_pair_multiplier, this, mul_comm]
  rw [InvariantSubspace.submodule_pair_multiplier, submodule_comparison_of_generated left hT, mul_comm]

end Ari_102.FiniteConfigurations
