import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem intermediate_field_abs_bound : closed_height_comparison_condition := by
  intro exists_map_of_projective_relations E _ _ C m t t' hm ht ht'
  have hf : IsFunctionField_1 E C.field := (exists_map_of_projective_relations.differential_membership_iff E C).1
  have hsep := exists_map_of_projective_relations.valuation_growth_of_transcendental E C.field hf.1
  have h_loc_8353 : ∀ u : C.field, Transcendental E u → valuation_tuple_condition E u := by
    intro u hu
    have : FiniteDimensional E⟮u⟯ C.field := hsep.1 u hu
    exact ⟨hu, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩
  obtain ⟨d, hd⟩ := (hsep.2.2 t' (h_loc_8353 t' ht')).2 (D E C.field t)
  have has_matrix_derivative_at_ratio : d ≠ 0 := by
    rintro rfl
    have hei_103 := (hsep.2.2 t (h_loc_8353 t ht)).1
    have : (1 : C.field) = 0 := hei_103 (by simp only [one_smul, zero_smul] at hd ⊢; exact hd.symm)
    exact one_ne_zero this
  have ten_101 : exists_joint_modular_model E m (D E C.field t) = d ^ m • exists_joint_modular_model E m (D E C.field t') := by
    have h2 := ((exists_map_of_projective_relations.powers E C.field hf.1) t' m (h_loc_8353 t' ht')).2 (fun _ => d)
    rw [← hd]
    simpa [exists_joint_modular_model, Finset.prod_const] using h2
  refine ⟨d ^ m, pow_ne_zero _ has_matrix_derivative_at_ratio, fun s => ⟨?_, fun σ => ?_⟩⟩
  · rw [ten_101, mul_smul]
  · rw [exists_map_of_projective_relations.number_field_condition_8 E C σ m s t]
    exact exists_map_of_projective_relations.absolute_value_condition_10 E C.field hf σ m t' t s d hm ht' hd.symm

end w_arith.ValuedFieldExtensions_5.Scheme
