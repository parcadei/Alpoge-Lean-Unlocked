module
public import P.IntermediateFieldPolynomialCondition_M53106

@[expose] public section

noncomputable section
open scoped TensorProduct

namespace w_arith.tower_pairing_criterion

namespace intermediate_field_root_condition

open IntermediateField

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem linear_independent_one_tmul {ι : Type} {f : ι → K} (hf : LinearIndependent k f) :
    LinearIndependent L fun i => ((1 : L) ⊗ₜ[k] f i : L ⊗[k] K) := by
  have hs : LinearIndepOn k id (Set.range f) := (linearIndepOn_id_range_iff hf.injective).mpr hf
  let b := Module.Basis.extend hs
  have hmem : ∀ i, f i ∈ hs.extend (Set.subset_univ _) := fun i => hs.subset_extend _ ⟨i, rfl⟩
  let g : ι → hs.extend (Set.subset_univ _) := fun i => ⟨f i, hmem i⟩
  have hg : Function.Injective g := fun i j hij => hf.injective (congrArg Subtype.val hij)
  have := (Algebra.TensorProduct.basis L b).linearIndependent.comp g hg
  convert this using 1
  funext i
  simp [g, b, Algebra.TensorProduct.basis_apply]

variable [IsDomain (L ⊗[k] K)]

def right_tensor_fraction_embedding (k K L : Type) [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] [IsDomain (L ⊗[k] K)] :
    K →ₐ[k] FractionRing (L ⊗[k] K) :=
  (IsScalarTower.toAlgHom k (L ⊗[k] K) (FractionRing (L ⊗[k] K))).comp Algebra.TensorProduct.includeRight

theorem tensor_fraction_embedding_apply (f : K) :
    right_tensor_fraction_embedding k K L f = algebraMap (L ⊗[k] K) (FractionRing (L ⊗[k] K)) (1 ⊗ₜ f) := rfl

theorem algebra_map_mem_adjoin_of_generators (z : L ⊗[k] K) :
    algebraMap (L ⊗[k] K) (FractionRing (L ⊗[k] K)) z ∈ adjoin L (Set.range (right_tensor_fraction_embedding k K L)) := by
  induction z with
  | tmul c f =>
    have h : (c ⊗ₜ[k] f : L ⊗[k] K) = (c ⊗ₜ[k] (1 : K)) * ((1 : L) ⊗ₜ[k] f) := by simp
    rw [h, map_mul]
    exact mul_mem (IntermediateField.algebraMap_mem _ c) (subset_adjoin _ _ ⟨f, rfl⟩)
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

theorem adjoin_tensor_fraction_range : adjoin L (Set.range (right_tensor_fraction_embedding k K L)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (L ⊗[k] K) x
  exact div_mem (algebra_map_mem_adjoin_of_generators a) (algebra_map_mem_adjoin_of_generators b)

theorem linear_independent_tensor_fraction {ι : Type} {f : ι → K} (hf : LinearIndependent k f) :
    LinearIndependent L (right_tensor_fraction_embedding k K L ∘ f) := by
  have hinj : Function.Injective
      (IsScalarTower.toAlgHom L (L ⊗[k] K) (FractionRing (L ⊗[k] K))).toLinearMap :=
    IsFractionRing.injective (L ⊗[k] K) (FractionRing (L ⊗[k] K))
  have h := (linear_independent_one_tmul (L := L) hf).map' _ (LinearMap.ker_eq_bot.mpr hinj)
  exact h

end intermediate_field_root_condition

open intermediate_field_root_condition in
theorem intermediate_field_root_property : intermediate_field_root_condition := by
  intro hD hC hT k K L _ _ _ _ _ _ hK
  have : IsDomain (L ⊗[k] K) := hD k K L hK
  refine ⟨FractionRing (L ⊗[k] K), inferInstance, inferInstance, inferInstance, inferInstance, right_tensor_fraction_embedding k K L,
    hC k K L hK, adjoin_tensor_fraction_range, fun _ _ hf => linear_independent_tensor_fraction hf, fun D₁ D₂ => ?_⟩
  obtain ⟨D, h₁, h₂⟩ := hT k K L D₁ D₂
  exact ⟨D, h₁, h₂⟩

end w_arith.tower_pairing_criterion
