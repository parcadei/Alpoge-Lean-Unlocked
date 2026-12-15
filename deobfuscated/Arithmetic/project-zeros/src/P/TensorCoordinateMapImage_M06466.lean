module
public import P.WeightedAutomorphyFactor_M87910

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field
open Ari_102

attribute [local instance 2000] Pi.Function.module int_102.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem tensor_coordinate_map_image (t : Matrix κ' κ ℤ) (A : Submodule ℤ (κ → WeightedAutomorphyFactor ω W)) :
    (A.map (arithmeticAction_1 (WeightedAutomorphyFactor ω W) t)).map (tensor_coordinate_equiv ω W κ' : (κ' → WeightedAutomorphyFactor ω W) →ₗ[ℤ] (κ' × D → W)) =
      (A.map (tensor_coordinate_equiv ω W κ : (κ → WeightedAutomorphyFactor ω W) →ₗ[ℤ] (κ × D → W))).map
        (arithmeticAction_1 W (derivation_frame_base_change ω (toPol_101 t : Matrix κ' κ O))) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, ← arithmetic_action_coe_matrix,
    tensor_coordinate_equiv_action]

theorem tensor_coordinate_comap_image (t : Matrix κ' κ ℤ) (B : Submodule ℤ (κ' → WeightedAutomorphyFactor ω W)) :
    (B.comap (arithmeticAction_1 (WeightedAutomorphyFactor ω W) t)).map (tensor_coordinate_equiv ω W κ : (κ → WeightedAutomorphyFactor ω W) →ₗ[ℤ] (κ × D → W)) =
      (B.map (tensor_coordinate_equiv ω W κ' : (κ' → WeightedAutomorphyFactor ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (arithmeticAction_1 W (derivation_frame_base_change ω (toPol_101 t : Matrix κ' κ O))) := by
  ext y
  have h : (tensor_coordinate_equiv ω W κ').symm (arithmeticAction_1 W (derivation_frame_base_change ω (toPol_101 t : Matrix κ' κ O)) y) =
      arithmeticAction_1 (WeightedAutomorphyFactor ω W) t ((tensor_coordinate_equiv ω W κ).symm y) := by
    apply (tensor_coordinate_equiv ω W κ').injective
    rw [LinearEquiv.apply_symm_apply, ← arithmetic_action_coe_matrix, tensor_coordinate_equiv_action, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, h]

theorem tensor_coordinates_map_eq (t : Matrix κ' κ O) (S : Submodule O (κ → WeightedAutomorphyFactor ω W)) :
    ((S.map (arithmeticAction_1 (WeightedAutomorphyFactor ω W) t)).restrictScalars ℤ).map (tensor_coordinate_equiv ω W κ' : (κ' → WeightedAutomorphyFactor ω W) →ₗ[ℤ] (κ' × D → W)) =
      ((S.restrictScalars ℤ).map (tensor_coordinate_equiv ω W κ : (κ → WeightedAutomorphyFactor ω W) →ₗ[ℤ] (κ × D → W))).map (arithmeticAction_1 W (derivation_frame_base_change ω t)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [Submodule.restrictScalars_mem] at hz
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨tensor_coordinate_equiv ω W κ x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩, (tensor_coordinate_equiv_action ω W t x).symm⟩
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    refine Submodule.mem_map.mpr ⟨arithmeticAction_1 (WeightedAutomorphyFactor ω W) t x, ?_, tensor_coordinate_equiv_action ω W t x⟩
    rw [Submodule.restrictScalars_mem]
    exact Submodule.mem_map_of_mem hx

theorem tensor_coordinates_comap_eq (t : Matrix κ' κ O) (S : Submodule O (κ' → WeightedAutomorphyFactor ω W)) :
    ((S.comap (arithmeticAction_1 (WeightedAutomorphyFactor ω W) t)).restrictScalars ℤ).map (tensor_coordinate_equiv ω W κ : (κ → WeightedAutomorphyFactor ω W) →ₗ[ℤ] (κ × D → W)) =
      ((S.restrictScalars ℤ).map (tensor_coordinate_equiv ω W κ' : (κ' → WeightedAutomorphyFactor ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (arithmeticAction_1 W (derivation_frame_base_change ω t)) := by
  ext y
  have h : (tensor_coordinate_equiv ω W κ').symm (arithmeticAction_1 W (derivation_frame_base_change ω t) y) = arithmeticAction_1 (WeightedAutomorphyFactor ω W) t ((tensor_coordinate_equiv ω W κ).symm y) := by
    apply (tensor_coordinate_equiv ω W κ').injective
    rw [LinearEquiv.apply_symm_apply, tensor_coordinate_equiv_action, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.restrictScalars_mem, h]

theorem sum_product_permutation_apply [DecidableEq ((κ ⊕ κ') × D)] (y : (κ × D) ⊕ (κ' × D) → W) :
    arithmeticAction_1 W (equiv_permutation_matrix (Equiv.sumProdDistrib κ κ' D).symm) y = y ∘ Equiv.sumProdDistrib κ κ' D := by
  funext b
  rw [binary_map_apply_eq_sum, Function.comp_apply, Fintype.sum_eq_single (Equiv.sumProdDistrib κ κ' D b)]
  · rw [equiv_permutation_matrix, if_pos (Equiv.symm_apply_apply _ _)]
    exact (‹Module ℤ W›).one_smul _
  · intro a ha
    rw [equiv_permutation_matrix, if_neg]
    · exact (‹Module ℤ W›).zero_smul _
    intro h
    exact ha (by rw [← h, Equiv.apply_symm_apply])

theorem expand_sum_coordinates [DecidableEq ((κ ⊕ κ') × D)] (A : Submodule ℤ (κ → WeightedAutomorphyFactor ω W))
    (B : Submodule ℤ (κ' → WeightedAutomorphyFactor ω W)) :
    (Ari_102.sum_index_submodule A B).map (tensor_coordinate_equiv ω W (κ ⊕ κ') : (κ ⊕ κ' → WeightedAutomorphyFactor ω W) →ₗ[ℤ] ((κ ⊕ κ') × D → W)) =
      (Ari_102.sum_index_submodule (A.map (tensor_coordinate_equiv ω W κ : (κ → WeightedAutomorphyFactor ω W) →ₗ[ℤ] (κ × D → W)))
        (B.map (tensor_coordinate_equiv ω W κ' : (κ' → WeightedAutomorphyFactor ω W) →ₗ[ℤ] (κ' × D → W)))).map
          (arithmeticAction_1 W (equiv_permutation_matrix (Equiv.sumProdDistrib κ κ' D).symm)) := by
  ext y
  constructor
  · intro hy
    rw [Submodule.mem_map_equiv] at hy
    refine Submodule.mem_map.mpr ⟨y ∘ (Equiv.sumProdDistrib κ κ' D).symm, ?_, ?_⟩
    · simp only [Ari_102.sum_index_submodule, Submodule.mem_inf, Submodule.mem_comap, LinearMap.funLeft_apply,
        Submodule.mem_map_equiv] at hy ⊢
      exact hy
    · rw [sum_product_permutation_apply]
      funext b
      simp
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [sum_product_permutation_apply, Submodule.mem_map_equiv]
    simp only [Ari_102.sum_index_submodule, Submodule.mem_inf, Submodule.mem_comap, LinearMap.funLeft_apply,
      Submodule.mem_map_equiv] at hz ⊢
    exact hz

end com_125.Field
