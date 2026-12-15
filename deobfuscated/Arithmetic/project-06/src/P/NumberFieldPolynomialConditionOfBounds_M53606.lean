import P.ShiftedPolynomialRelations_M75211

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open w_arith.AllDegreesForm_1

theorem number_field_polynomial_condition_of_bounds_1 (hE : log_degree_sum_bound) (hR : arithmetic_height_condition_7) (hF : number_field_poly_condition) : auxiliary_number_field_polynomial_condition := by
  intro F _ _ q r K G H a b hr hG hH hc hb wed_100 hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb wed_100 ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
