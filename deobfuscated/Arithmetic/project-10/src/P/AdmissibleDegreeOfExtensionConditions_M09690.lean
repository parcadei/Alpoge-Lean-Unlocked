module
public import P.ExistsEquivariantFamilyExtension_M06390
public import P.BombieriLangHeightOfFreeCondition_M76691
public import P.ExtensionConditionOfPrimeGate_M66017
public import P.FiniteCoordinateCondition_M98403

@[expose] public section

namespace w_arith.V

theorem FiniteIndexData.mono {𝒟 h_arg_11444 : Set ℕ} (h : FiniteIndexData 𝒟) (sub : h_arg_11444 ⊆ 𝒟) : FiniteIndexData h_arg_11444 := fun X hs B _ ξ h₀ h₁ =>
  let ⟨S, G, hS, hG, hT, H⟩ := h X hs B ξ h₀ h₁
  ⟨S, G, hS, hG, hT, fun δ hδ C => let ⟨e, he⟩ := H δ hδ C; ⟨e, fun d hd => he d (sub hd)⟩⟩

namespace weighted_order_bound

theorem admissible_degree_of_extension_conditions (gate : FiniteIndexData {1}) : admissible_degree_predicate :=
  is_surjective_mod_prime.admissible_degree_of_extension_conditions MatrixImplicationChain.finite_coordinate_condition_7
    (chart_gluing_field_extension_condition.extension_condition_of_prime_gate is_surjective_mod_prime.absolute_value_extension_laws.2.2 (directional_derivative_nonneg_criterion.exists_bounded_tensor_extension.2.2 FieldExtensionData.finite_type_field_condition gate))

theorem bombieri_lang_height_of_finite_index (gate : FiniteIndexData {1}) : AbcStatement_1.chart_fiber_height_condition := Moc_101.bombieri_lang_height_of_free_condition (admissible_degree_of_extension_conditions gate)

end weighted_order_bound
end w_arith.V
