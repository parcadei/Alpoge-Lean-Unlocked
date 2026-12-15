module
public import P.NumberFieldTowerCondition_M35896

public section

namespace w_arith.PolynomialMeasure_10.admissible_support_index

theorem finite_coordinate_theorem : equal_norm_sum_pair_orthogonality := by
  intro d m x₁ x₂ x₃ x₄ h₁ h₂ h₃ h₄ h
  have hx : x₄ = x₁ + x₂ - x₃ := by rw [h]; abel
  subst hx
  simp only [complex_family_size, dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_sub,
    dotProduct_comm x₂ x₁, dotProduct_comm x₃ x₁, dotProduct_comm x₃ x₂] at h₁ h₂ h₃ h₄ ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end w_arith.PolynomialMeasure_10.admissible_support_index
