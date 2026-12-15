import P.GeometricTransferOfStableLift_M60032
import P.IntermediateNumberFieldPropertyHolds_M25471

namespace w_arith.V.SchemeSetting_1
open ProperIntegralSchemeData

theorem number_field_ideal_estimate_3 : arithmetic_extension_condition_1 :=
  geometric_intermediate_field_estimate (number_field_specialization_condition_holds_2 number_field_extension_property_6 intermediate_extension_height_bound
    field_module_condition_2 intermediate_field_condition_holds_1 geometric_polynomial_estimate ring_of_integers_extension_bound multivariate_number_field_estimate)
    field_module_condition_2 prime_ideal_condition_holds_1 number_field_extension_condition_holds_16 scheme_field_condition_holds

theorem rational_scheme_ideal_bounds : ideal_sheaf_condition_2 arithmetic_ideal_sheaf ∧
    (∀ i, rational_proper_integral_scheme.differential_divisor_condition arithmetic_ideal_sheaf 0 (top_differential_form_2 i)) ∧
    (∃ (g : ℕ) (d : rational_proper_integral_scheme.PrimitiveElementDerivationData arithmetic_ideal_sheaf)
      (T : Fin rational_proper_integral_scheme.dim → Fin (rational_proper_integral_scheme.M + 1)), differential_family_condition g d T top_differential_form_2) ∧
    ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
      ∃ (P : rational_proper_integral_scheme.FieldValuedPoint (IntermediateField.adjoin ℚ {x})) (ξ : IntermediateField.adjoin ℚ {x}),
        (ξ : F) = x ∧ P.pt ∉ arithmetic_ideal_sheaf.support ∧ point_relation P rational_proper_integral_scheme.coord ![1, ξ] ∧
          point_relation P top_differential_form_2 ![1, ξ] := by
  have exists_chart_for_parameter_fiber := scheme_polynomial_criterion
  have exists_local_hypersurface_presentation := scheme_field_criterion_1 (integer_ring_extension_criterion exists_chart_for_parameter_fiber)
  have scheme_compatibility : ideal_sheaf_condition_2 arithmetic_ideal_sheaf := fun y =>
    ⟨geometric_polynomial_field_criterion exists_chart_for_parameter_fiber y, scheme_field_extension_bound exists_chart_for_parameter_fiber exists_local_hypersurface_presentation y⟩
  obtain ⟨g, d, T, h⟩ := number_field_ideal_estimate_3 ℚ rational_proper_integral_scheme arithmetic_ideal_sheaf scheme_compatibility _ top_differential_form_2
  refine ⟨scheme_compatibility, integer_ring_intermediate_field_bound exists_local_hypersurface_presentation, ⟨g, d, T, h.1, h.2.1, h.2.2.2⟩, fun F _ _ x h₀ h₁ => ?_⟩
  obtain ⟨P, s, hs, hP⟩ := intermediate_number_field_criterion_1 exists_chart_for_parameter_fiber F x
  exact ⟨P, _, rfl, integer_ring_algebra_criterion exists_local_hypersurface_presentation _ P s _ hs hP (fun h => h₀ (congrArg Subtype.val h))
    (fun h => h₁ (congrArg Subtype.val h)), algebra_matrix_criterion _ P s _ hs hP⟩

theorem abc_of_arithmetic_geometry (G : ℕ → ℕ) (h : coset_uniform_error_bound G) : AbcStatement_1.abc_field_inequality :=
  intermediate_number_field_property_holds (arithmetic_geometry_bound number_field_ideal_estimate_3 G h)

end w_arith.V.SchemeSetting_1
