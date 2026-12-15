module
public import P.TensorCoordinateEquivMem_M97710

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

open Classical in
structure SubmoduleRankComparison (T : Closed_1) (ω : Module.Basis D ℤ O) (f : ℕ) where
  Q : CompleteStrictRank.{0} ℤ
  relative_submodule_measure_3 : RelativeSubmoduleMeasure.{0} O
  J : ∀ (κ : Type) [Fintype κ], Q.toint_102.Sub κ ↪o T.Sub (κ × D)
  iso : ∀ (κ : Type) [Fintype κ], relative_submodule_measure_3.toint_102.Sub κ ≃o Q.toint_102.Sub κ
  product_submodule_compat : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ indexed_submodule_condition T ω S
  rel_map_eq_smul : ∀ {κ : Type} [Fintype κ] (A B : Q.toint_102.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * Q.rel A B
  rel_iso : ∀ {κ : Type} [Fintype κ] (A B : relative_submodule_measure_3.toint_102.Sub κ), Q.rel (iso κ A) (iso κ B) = relative_submodule_measure_3.rel A B
  map_symplectic_matrix_1 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : Q.toint_102.Sub κ),
    J κ' (A.map t) = block_matrix_image T ω (toPol_101 t) (J κ A)
  integer_matrix_action_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : Q.toint_102.Sub κ'),
    J κ (B.exi_108 t) = subspace_pullback T ω (toPol_101 t) (J κ' B)
  subobject_comparison : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : Q.toint_102.Sub κ) (B : Q.toint_102.Sub κ'),
    J (κ ⊕ κ') (A.sum_index_submodule B) = ((J κ A).sum_index_submodule (J κ' B)).map (equiv_permutation_matrix (Equiv.sumProdDistrib κ κ' D).symm)
  matrix_action : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A : relative_submodule_measure_3.toint_102.Sub κ),
    J κ' (iso κ' (A.map t)) = block_matrix_image T ω t (J κ (iso κ A))
  submodule_matrix_condition : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (B : relative_submodule_measure_3.toint_102.Sub κ'),
    J κ (iso κ (B.exi_108 t)) = subspace_pullback T ω t (J κ' (iso κ' B))
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : relative_submodule_measure_3.toint_102.Sub κ),
    iso κ' (A.map (toPol_101 t)) = (iso κ A).map t
  integer_matrix_compat : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : relative_submodule_measure_3.toint_102.Sub κ'),
    iso κ (B.exi_108 (toPol_101 t)) = (iso κ' B).exi_108 t
  subobject_compatibility : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : relative_submodule_measure_3.toint_102.Sub κ) (B : relative_submodule_measure_3.toint_102.Sub κ'),
    iso (κ ⊕ κ') (A.sum_index_submodule B) = (iso κ A).sum_index_submodule (iso κ' B)

theorem character_sum_action (T : Closed_1) (ω : Module.Basis D ℤ O) (f : ℕ) (hf : 0 < f) :
    Nonempty (SubmoduleRankComparison T ω f) := by
  classical
  exact ⟨{
    Q := complete_strict_rank_int ω T f hf
    relative_submodule_measure_3 := relative_measure_of_degree ω T f
    J := fun κ _ => OrderEmbedding.ofMapLEIff (expand_submodule ω T κ) (fun _ _ => expand_submodule_le_iff ω T)
    iso := fun κ _ => subspace_order_iso_1 ω T κ
    product_submodule_compat := fun S => by
      convert mem_range_expand_submodule_iff ω T S using 1
      exact ⟨fun ⟨A, h⟩ => ⟨A, h⟩, fun ⟨A, h⟩ => ⟨A, h⟩⟩
    rel_map_eq_smul := fun A B => expanded_relative_rank ω T hf A B
    rel_iso := fun _ _ => rfl
    map_symplectic_matrix_1 := fun t A => expand_submodule_map ω T t A
    integer_matrix_action_2 := fun t B => expand_submodule_comap ω T t B
    subobject_comparison := fun A B => expand_submodule_sum_reindex ω T A B
    matrix_action := fun t A => block_image_expand ω T t A
    submodule_matrix_condition := fun t B => block_matrix_expand ω T t B
    iso_map := fun t A => submodule_map_eq ω T t A
    integer_matrix_compat := fun t B => submodule_pullback_eq ω T t B
    subobject_compatibility := fun A B => submodule_sum_eq ω T A B }⟩

end com_125.Field
