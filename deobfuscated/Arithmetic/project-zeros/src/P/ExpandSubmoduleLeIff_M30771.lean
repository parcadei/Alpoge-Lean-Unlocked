module
public import P.TensorCoordinateMapImage_M06466

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

attribute [local instance 2000] Pi.Function.module int_102.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : Closed_1)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def weighted_submodule_family (κ : Type) : Set (Submodule ℤ (κ → WeightedAutomorphyFactor ω T.W)) :=
  {A | A.map (tensor_coordinate_equiv ω T.W κ : (κ → WeightedAutomorphyFactor ω T.W) →ₗ[ℤ] (κ × D → T.W)) ∈ T.D (κ × D) ∧
    ∀ a : O, ∀ x ∈ A, a • x ∈ A}

theorem weighted_submodule_family_axioms : SubmoduleFamilyAxioms ℤ (WeightedAutomorphyFactor ω T.W) (weighted_submodule_family ω T) where
  bot_mem ι _ := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [Submodule.map_bot]
      exact T.bot_mem (ι × D)
    · rw [(Submodule.mem_bot ℤ).mp hx, smul_zero]
      exact Submodule.zero_mem _
  inf_mem hA hB := by
    refine ⟨?_, fun a x hx => ⟨hA.2 a x hx.1, hB.2 a x hx.2⟩⟩
    rw [Submodule.map_inf _ (tensor_coordinate_equiv ω T.W _).injective]
    exact T.inf_mem hA.1 hB.1
  sup_mem hA hB := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [Submodule.map_sup]
      exact T.sup_mem hA.1 hB.1
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [smul_add]
      exact Submodule.add_mem_sup (hA.2 a y hy) (hB.2 a z hz)
  map_mem t A hA := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [tensor_coordinate_map_image]
      exact T.map_mem _ hA.1
    · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      rw [action_commutes_smul]
      exact Submodule.mem_map_of_mem (hA.2 a y hy)
  mem_comap_of_mem_fixed t B hB := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [tensor_coordinate_comap_image]
      exact T.mem_comap_of_mem_fixed _ hB.1
    · rw [Submodule.mem_comap, ← action_commutes_smul]
      exact hB.2 a _ hx

def integer_intertwining_data : int_102 ℤ := int_102.reindex_bounded_family (WeightedAutomorphyFactor ω T.W) (weighted_submodule_family ω T) (weighted_submodule_family_axioms ω T)

def expand_submodule (κ : Type) [Fintype κ] (A : (integer_intertwining_data ω T).Sub κ) : T.Sub (κ × D) :=
  ⟨A.1.map (tensor_coordinate_equiv ω T.W κ : (κ → WeightedAutomorphyFactor ω T.W) →ₗ[ℤ] (κ × D → T.W)), A.2.1⟩

theorem expand_submodule_le_iff {A B : (integer_intertwining_data ω T).Sub κ} : expand_submodule ω T κ A ≤ expand_submodule ω T κ B ↔ A ≤ B :=
  Submodule.map_le_map_iff_of_injective (tensor_coordinate_equiv ω T.W κ).injective _ _

theorem expand_submodule_inf (A B : (integer_intertwining_data ω T).Sub κ) : expand_submodule ω T κ (A ⊓ B) = expand_submodule ω T κ A ⊓ expand_submodule ω T κ B :=
  Subtype.ext (Submodule.map_inf _ (tensor_coordinate_equiv ω T.W κ).injective)

theorem expand_submodule_sup (A B : (integer_intertwining_data ω T).Sub κ) : expand_submodule ω T κ (A ⊔ B) = expand_submodule ω T κ A ⊔ expand_submodule ω T κ B :=
  Subtype.ext (Submodule.map_sup _ _ _)

theorem expand_submodule_map (t : Matrix κ' κ ℤ) (A : (integer_intertwining_data ω T).Sub κ) :
    expand_submodule ω T κ' (A.map t) = block_matrix_image T ω (toPol_101 t) (expand_submodule ω T κ A) :=
  Subtype.ext (tensor_coordinate_map_image ω T.W t A.1)

theorem expand_submodule_comap (t : Matrix κ' κ ℤ) (B : (integer_intertwining_data ω T).Sub κ') :
    expand_submodule ω T κ (B.exi_108 t) = subspace_pullback T ω (toPol_101 t) (expand_submodule ω T κ' B) :=
  Subtype.ext (tensor_coordinate_comap_image ω T.W t B.1)

theorem expand_submodule_sum_reindex [DecidableEq ((κ ⊕ κ') × D)] (A : (integer_intertwining_data ω T).Sub κ) (B : (integer_intertwining_data ω T).Sub κ') :
    expand_submodule ω T (κ ⊕ κ') (A.sum_index_submodule B) =
      ((expand_submodule ω T κ A).sum_index_submodule (expand_submodule ω T κ' B)).map (equiv_permutation_matrix (Equiv.sumProdDistrib κ κ' D).symm) :=
  Subtype.ext (expand_sum_coordinates ω T.W A.1 B.1)

theorem mem_range_expand_submodule_iff [DecidableEq κ] (S : T.Sub (κ × D)) : S ∈ Set.range (expand_submodule ω T κ) ↔ indexed_submodule_condition T ω S := by
  constructor
  · rintro ⟨A, rfl⟩ a y hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨a • x, A.2.2 a x hx, tensor_coordinates_smul ω T.W a x⟩
  · intro hS
    have hA : (S.1.map ((tensor_coordinate_equiv ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → WeightedAutomorphyFactor ω T.W))).map
        (tensor_coordinate_equiv ω T.W κ : (κ → WeightedAutomorphyFactor ω T.W) →ₗ[ℤ] (κ × D → T.W)) = S.1 := by
      ext y
      rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply]
    refine ⟨⟨S.1.map ((tensor_coordinate_equiv ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → WeightedAutomorphyFactor ω T.W)), ⟨?_, fun a x hx => ?_⟩⟩,
      Subtype.ext hA⟩
    · have h2 := S.2
      rw [← hA] at h2
      exact h2
    · obtain ⟨y, hy, rfl⟩ :=
        (Submodule.mem_map (f := ((tensor_coordinate_equiv ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → WeightedAutomorphyFactor ω T.W)))).mp hx
      refine (Submodule.mem_map (f := ((tensor_coordinate_equiv ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → WeightedAutomorphyFactor ω T.W)))).mpr
        ⟨arithmeticAction_1 T.W (derivation_frame_base_change ω (a • (1 : Matrix κ κ O))) y, hS a (Submodule.mem_map_of_mem hy), ?_⟩
      apply (tensor_coordinate_equiv ω T.W κ).injective
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, tensor_coordinates_smul, LinearEquiv.apply_symm_apply]

end com_125.Field
