module
public import P.RelationTermSubstitution_M51548

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
open w_arith.V w_arith.V.EffectiveHeightBounds

theorem number_field_intermediate_field_condition_1 : number_field_extension_condition_137 := by
  intro X g hX
  let F : IntermediateField ℚ X.K :=
    (Subfield.closure (X.z.A : Set X.K)).toIntermediateField fun q => by
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
  have hle : IntermediateField.adjoin ℚ (Set.range (Sum.elim X.c X.w)) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    apply Subfield.subset_closure
    rcases i with k | l
    · exact X.mem.1 k
    · exact X.mem.2.1 l
  have htop : IntermediateField.adjoin ℚ (Set.range (Sum.elim X.c X.w)) = ⊤ := w_arith.V.EffectiveForm_1.Field.Sized_1.top hX
  rw [htop] at hle
  rw [eq_top_iff]
  intro x _
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField ℚ X.K))

end w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
