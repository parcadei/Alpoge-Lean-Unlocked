module
public import P.NormalizedPlaceMeasure_M38663

noncomputable section

namespace w_arith.AbelianHeights_1

private theorem normal_extend_scalars {K L : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (h : K ≤ L) (hs : NormalizedPlaceMeasure K L) : Normal K (IntermediateField.extendScalars h) := by
  refine IntermediateField.normal_iff_forall_map_le'.2 fun σ x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := hx
  exact hs (σ.restrictScalars ℚ) (fun k ↦ σ.commutes k) y hy

private def intermediate_extension {K L : IntermediateField ℚ (AlgebraicClosure ℚ)} (h : K ≤ L) :
    letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IntermediateField.extendScalars h ≃ₐ[K] L :=
  letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { toFun := fun x ↦ ⟨x.1, x.2⟩
    invFun := fun x ↦ ⟨x.1, x.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    commutes' := fun _ ↦ rfl }

public theorem intermediate_field_galois_criterion : integral_model_condition := by
  intro K L _ h hs
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have := normal_extend_scalars h hs
  have : IsGalois K (IntermediateField.extendScalars h) := IsGalois.mk
  exact IsGalois.of_algEquiv (intermediate_extension h)

end w_arith.AbelianHeights_1
