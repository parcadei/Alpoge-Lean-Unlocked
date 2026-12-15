module
public import P.NumberFieldTowerCondition_M35896

@[expose] public section

namespace w_arith.PolynomialMeasure_10.admissible_support_index

theorem cases : absolute_value_measure_condition := by
  intro d x₁ x₂ x₃ x₄ _
  by_cases h : x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨hu, wed_100, hw⟩ := h
  have hv' : x₁ - x₃ ≠ 0 := sub_ne_zero.mpr wed_100
  have hw' : x₁ - x₄ ≠ 0 := sub_ne_zero.mpr hw
  rcases le_total (complex_family_size (integer_vector_transform (x₁ - x₃))) (complex_family_size (integer_vector_transform (x₁ + x₂))) with h1 | h1 <;>
  rcases le_total (complex_family_size (integer_vector_transform (x₁ - x₄))) (complex_family_size (integer_vector_transform (x₁ + x₂))) with h2 | h2 <;>
  rcases le_total (complex_family_size (integer_vector_transform (x₁ - x₄))) (complex_family_size (integer_vector_transform (x₁ - x₃))) with h3 | h3 <;>
  first
    | exact Or.inl ⟨hu, hv', hw', by omega, by omega⟩
    | exact Or.inr (Or.inl ⟨hv', hu, hw', by omega, by omega⟩)
    | exact Or.inr (Or.inr ⟨hw', hu, hv', by omega, by omega⟩)

end w_arith.PolynomialMeasure_10.admissible_support_index
