import P.ModelLiftingPrinciples_M73727

noncomputable section

open NumberField Module Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
open DenseRationalPlaceSystem

theorem number_field_integrality_condition_19 : number_field_integrality_condition_31 := by
  rintro extended_function_family d hd ⟨e, rfl⟩
  obtain ⟨B, hB, h⟩ := extended_function_family e (by omega)
  have hB0 : 0 < B := by linarith
  refine ⟨B * (B * 2), fun M => ?_⟩
  obtain ⟨t, f, ht, hm, exists_weighted_homogeneous_monic_relation, -, -, hei_109, height_linear_forms_le, α, hα, β, hβ, h_loc_9733, hβα⟩ := h (B * M)
  refine ⟨f, hm, exists_weighted_homogeneous_monic_relation, le_of_mul_le_mul_left (ht.trans hei_109) hB0, α, hα, β, hβ, height_linear_forms_le.trans ?_⟩
  have h1 : ‖α‖ ≤ 2 * ‖α - β‖ := by linarith [norm_sub_norm_le α β]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h_loc_9733.trans (mul_le_mul_of_nonneg_left h1 hB0.le)) hB0.le

end w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
