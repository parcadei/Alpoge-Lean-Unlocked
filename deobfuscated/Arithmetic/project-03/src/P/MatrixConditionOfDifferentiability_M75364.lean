import P.PowerTowerLeAckFour_M98170
import P.MatrixGroupRelation_M46552


noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix RealPolynomialCoordinates

theorem genus_bound_pos_2 (g : ℕ) : 0 < genus_real_bound g := by
  unfold genus_real_bound genus_growth_bound_1 genus_bound_constant
  exact lt_min (by positivity) (by norm_num)

theorem genus_bound_le_half (g : ℕ) : genus_real_bound g ≤ 1 / 2 :=
  min_le_right _ _

theorem complex_matrix_condition_of_bound (h : complex_matrix_bound) :
    complex_matrix_condition_6 :=
  fun g M hM => h g _ (genus_bound_pos_2 g) M hM

theorem matrix_condition_of_group (hS : complex_matrix_condition_2)
    (hE : double_level_coordinates_of_matrix_condition) : uniform_coordinate_condition_double_level :=
  hE hS

theorem continuous_matrix_condition_four (hS : complex_matrix_condition_2)
    (hE : double_level_coordinates_of_matrix_condition) :
    ∀ g : ℕ, 0 < 4 ∧ uniform_coordinate_condition_1 g 2 4 :=
  fun g => ⟨by norm_num, hE hS g 2 le_rfl⟩

theorem matrix_condition_of_differentiability (hL : complex_matrix_norm_bound)
    (hV : complex_matrix_factorization_condition) (hQ : complex_matrix_projection_condition)
    (hN : complex_matrix_bound_condition) (hInj : finite_matrix_condition_6)
    (hnz : uniformization_differentiability_condition) : complex_matrix_hypothesis := by
  have matrix_polynomial_data_1 := hL hInj hnz
  have hV4 := hV complex_matrix_condition_holds_2 matrix_group_result
    modular_matrix_condition_holds_1 complex_matrix_result_1
    finite_matrix_result_1 complex_matrix_criterion_2
  have h_le_8379 := hQ complex_matrix_condition_holds_2 hV4
  intro g M hM height_ratio_le γ hγ hcong τ hτ A h hθ
  obtain ⟨hunit, rfl⟩ :=
    matrix_polynomial_data_1 g M hM (dvd_trans (by norm_num : (6 : ℕ) ∣ 12) height_ratio_le) γ hγ hcong τ hτ A h hθ
  have h0 := hN matrix_polynomial_data_1 h_le_8379 g M hM height_ratio_le γ hγ hcong τ hτ _ h hθ
  rw [h0, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hunit.ne_zero]

theorem matrix_group_condition_twelve_1 (hL : complex_matrix_norm_bound)
    (hV : complex_matrix_factorization_condition) (hQ : complex_matrix_projection_condition)
    (hN : complex_matrix_bound_condition) (hInj : finite_matrix_condition_6)
    (hnz : uniformization_differentiability_condition) : ∀ g : ℕ, 0 < 12 ∧ coordinate_bound_condition g 12 :=
  fun g => ⟨by norm_num, matrix_condition_of_differentiability hL hV hQ hN hInj hnz g⟩

theorem matrix_criterion_of_auxiliary_bounds (h4 : power_tower_le_ack_four) (hP : ack_bound_pow_two_pow)
    (hD : matrix_norm_constant_le_three_pow) (hc : inv_two_pow_le_genus_bound) (hχ : polynomial_growth_constant_upper_bound)
    (hF : polynomial_growth_constant_upper_bound_1) (int_109 : complex_matrix_dimension_growth_bound)
    (hX : arithmetic_regularity_condition) (blo_104 : dimension_le_arithmetic_growth_bound)
    (hS : uniform_comparison_condition) (hb : auxiliary_structural_hypothesis) (hPL : structural_compatibility_condition) :
    auxiliary_dimension_and_growth_bounds :=
  ⟨int_109 h4 hD hc, hX h4 hc hχ, blo_104 h4 hc hF, hS, hb,
    hPL h4 hP (int_109 h4 hD hc) (hX h4 hc hχ) (blo_104 h4 hc hF)⟩

end w_arith.AbelianHeights_1

