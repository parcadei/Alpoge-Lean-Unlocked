import P.Bounded_M85888

namespace w_arith.F
open NumberField

theorem height_fractional_transform_le (hL : UniformBoxBounds) (F : Type) [Field F] [NumberField F] (y : F) :
    AbcStatement_1.ht (-(-(2 * (y + 1)⁻¹) + 1)) ≤ AbcStatement_1.ht y + 3 * Real.log 2 := by
  have A := (hL F y).1
  have B := (hL F (y + 1)).2.2.1
  have C := (hL F (y + 1)⁻¹).2.1
  have D := (hL F (2 * (y + 1)⁻¹)).2.2.2.2
  have E := (hL F (-(2 * (y + 1)⁻¹))).1
  have G := (hL F (-(2 * (y + 1)⁻¹) + 1)).2.2.2.2
  linarith

theorem ideal_log_estimate : ideal_index_condition_5 := by
  intro hL F _ _ X hX
  have hX1 : X + 1 ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_left h)
  have h_ne_zero_719 : 1 + X ≠ 0 := by rw [add_comm]; exact hX1
  have hlt : 7 * Real.log 2 < 5 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  obtain ⟨Y, h_le_8416⟩ : ∃ Y : F, Y = -(-(2 * (X + 1)⁻¹) + 1) := ⟨_, rfl⟩
  have hY : AbcStatement_1.ht Y ≤ AbcStatement_1.ht X + 3 * Real.log 2 := h_le_8416 ▸ height_fractional_transform_le hL F X
  have h_loc_1544 : exists_bounded_degree_map X = -(Y ^ 2) + 1 := by
    rw [h_le_8416]; simp only [exists_bounded_degree_map]; field_simp; ring
  have h_le_5311 : Y ^ 2 = -(exists_bounded_degree_map X) + 1 := by rw [h_loc_1544]; ring
  have h_le_6454 : Y + 1 = 2 * (X + 1)⁻¹ := by rw [h_le_8416]; ring
  have hXY : -(-(2 * (Y + 1)⁻¹) + 1) = X := by
    rw [h_le_6454]; field_simp; ring
  have h_le_8419 : AbcStatement_1.ht X ≤ AbcStatement_1.ht Y + 3 * Real.log 2 := hXY ▸ height_fractional_transform_le hL F Y
  have S := (hL F Y).2.2.2.1
  have dedekind_valuation_condition_1 := (hL F (-(Y ^ 2))).1
  have matrix_inv_and_det_derivative_formulas := (hL F (Y ^ 2)).2.2.2.2
  have half_support_integral := (hL F (-(exists_bounded_degree_map X))).1
  have paired_coordinate_map_2 := (hL F (exists_bounded_degree_map X)).2.2.2.2
  rw [← h_loc_1544] at dedekind_valuation_condition_1
  rw [← h_le_5311] at half_support_integral
  constructor <;> linarith

end w_arith.F
