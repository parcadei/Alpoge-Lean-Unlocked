import P.ExistsFiniteBihomogeneousRelations_M18547

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FieldPointFunctor

open IntermediateField indexed_field_extension_principle PolynomialSpans

theorem linear_independence_of_intermediate_span : intermediate_field_independence_condition_2 := by
  intro hK hV h_mem_1570 g hg Ω F _ _ _ _ hG
  have := hG.has_100
  have := hG.has_100.is_alg_closed
  have formHeight_1 := h_mem_1570 g hg Ω F hG
  have local_valuation_transfer_of_variable_family : GeneratingFieldBaseChange (AlgHom.id ℂ Ω).toRingHom (RingHom.id F) :=
    generating_field_base_change_of_injective _ _ Function.surjective_id fun _ => rfl
  refine ⟨fun σ => ⟨fun h => ?_, fun ⟨j, hj⟩ μ hμ => ?_⟩, fun j => ?_, formHeight_1.1, ?_,
    exists_subobject_reindexing hK formHeight_1.2.1 hG⟩
  · exact hK.descend g Ω F hG (by omega) σ.toRingEquiv h
  · have hσ : GeneratingFieldBaseChange σ.toAlgHom.toRingHom (j : F →+* F) :=
      generating_field_base_change_of_injective _ _ j.surjective hj
    exact (hμ Ω F (AlgHom.id ℂ Ω) σ.toAlgHom (RingHom.id F) j local_valuation_transfer_of_variable_family hσ).symm
  · obtain ⟨x, hx, -⟩ := hG.has_100.group_scheme_of_fiber_conditions
    obtain ⟨D, hD⟩ := hK.has_100.continuous_polynomial_eq Ω F x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
    let X : Frame Ω F := ⟨x, D, hD⟩
    exact hK.algebraic_extension_condition_5 Ω F X (hG.integral_basis_comparison ▸ hg) (hV g hg Ω F hG Ω F (AlgHom.id ℂ Ω) _ local_valuation_transfer_of_variable_family X) j
  · rw [eq_top_iff]
    intro f _
    have hf : f ∈ Submodule.span Ω (exists_universal_chart_overlap Ω F : Set F) := formHeight_1.2.1 ▸ Submodule.mem_top
    have hle : Submodule.span Ω (exists_universal_chart_overlap Ω F : Set F) ≤
        (adjoin Ω (exists_universal_chart_overlap Ω F : Set F)).toSubalgebra.toSubmodule :=
      Submodule.span_le.mpr (subset_adjoin Ω _)
    exact hle hf

end w_arith.IntermediateFieldIndependence_2.FieldPointFunctor
