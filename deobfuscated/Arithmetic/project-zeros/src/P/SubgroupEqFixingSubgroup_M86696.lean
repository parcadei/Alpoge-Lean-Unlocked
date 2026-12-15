module

public import P.WeightedThetaSum_M70825

@[expose] public section

namespace ExtendedRiemannHypothesis_1.RelativeTrace

variable {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M] [Algebra M₀ M]

theorem subgroup_eq_fixing_subgroup (K : IntermediateField ℚ M₀) :
    relative_galois_subgroup K M = (K.map (algebraMap M₀ M).toRatAlgHom).fixingSubgroup := by
  ext σ
  change (∀ x ∈ K, σ (algebraMap M₀ M x) = algebraMap M₀ M x) ↔ _
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact h x hx
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩

theorem fixing_group_sup (K₁ K₂ : IntermediateField ℚ M₀) :
    relative_galois_subgroup (K₁ ⊔ K₂) M = relative_galois_subgroup K₁ M ⊓ relative_galois_subgroup K₂ M := by
  simp only [subgroup_eq_fixing_subgroup, IntermediateField.map_sup,
    IntermediateField.fixingSubgroup_sup]

theorem fixing_group_inf [IsGalois ℚ M] (K₁ K₂ : IntermediateField ℚ M₀) :
    relative_galois_subgroup (K₁ ⊓ K₂) M = relative_galois_subgroup K₁ M ⊔ relative_galois_subgroup K₂ M := by
  have is_unit_of_matrix_base_change : (K₁ ⊓ K₂).map (algebraMap M₀ M).toRatAlgHom =
      K₁.map (algebraMap M₀ M).toRatAlgHom ⊓ K₂.map (algebraMap M₀ M).toRatAlgHom := by
    apply SetLike.coe_injective
    simp only [IntermediateField.coe_map, IntermediateField.coe_inf]
    exact Set.image_inter (algebraMap M₀ M).toRatAlgHom.toRingHom.injective
  rw [subgroup_eq_fixing_subgroup, subgroup_eq_fixing_subgroup,
    subgroup_eq_fixing_subgroup, is_unit_of_matrix_base_change]
  exact congrArg OrderDual.ofDual
    ((IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := M)).map_inf _ _)

end ExtendedRiemannHypothesis_1.RelativeTrace
