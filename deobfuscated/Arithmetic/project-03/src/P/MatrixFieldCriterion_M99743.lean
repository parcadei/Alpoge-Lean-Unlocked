module
public import P.ModelCoordinate_M85616
public import P.FieldRingConditionHolds_M76754

public section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

open Matrix w_arith.number_field_valuation_condition_1 PolynomialAlgebra_1 projective_chart_coordinate_regularity

public theorem matrix_field_criterion : polynomial_coefficient_condition_50 := by
  intro R K _ _ _ g F B _ _ _ π hg I
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨v, wed_100⟩ := π.polynomial_compatibility_7
  have hX : (Matrix.of fun i a => model_coordinate π id (I i) a) =
      (Matrix.of fun b i => π.polynomial_eq_1.minor (Function.update π.base b (I i))).transpose *
        Matrix.diagonal fun a => Ring.inverse (π.weighted_norm_mul_le a) := by
    ext i a
    simp [model_coordinate, Matrix.mul_diagonal, π.scaled_minor_formula]
  have local_valuation_transfer_of_variable_family := (field_ring_condition_holds_2 _ _ _ _ _ _ π.polynomial_eq_1 π.injective).2.2.2 I π.base
  rw [← wed_100] at local_valuation_transfer_of_variable_family
  have hw : ∏ a, Ring.inverse (π.weighted_norm_mul_le a) = (↑v⁻¹ : B) ^ n := by
    rw [Fin.prod_univ_succ]
    simp [CompatibleCoordinateModel.weighted_norm_mul_le, coordinate_factor_2, ← wed_100, Ring.inverse_unit]
  rw [hX, det_mul, det_transpose, det_diagonal, hw, ← π.scaled_minor_formula]
  have hC : (Matrix.of fun b i => π.polynomial_eq_1.minor (Function.update π.base b (I i))).det =
      (v : B) ^ n * π.polynomial_eq_1.minor I := by
    rw [← v.isUnit.mul_left_inj, local_valuation_transfer_of_variable_family]
    ring
  rw [hC, mul_right_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul]

end w_arith.AbelianHeights_1.GradedOperatorExpansion
