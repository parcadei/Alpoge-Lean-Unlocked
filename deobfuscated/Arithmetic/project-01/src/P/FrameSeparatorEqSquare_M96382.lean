import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.ExistsIntegralAdjointSeparator_M11158
import P.CurvePointBound_M13907
import P.MapWeierstrassPointSome_M20746

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace residue_matrix_condition_6.C.WeierstrassPolynomial_2

open residue_matrix_condition_6 residue_matrix_condition_6.F Polynomial WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem frame_difference_ne_zero_1 (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem last_root_sub_first_ne_zero (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem last_root_sub_middle_ne_zero (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem frame_scalar_ne_zero (fr : Frame W) : fr.s ≠ 0 := fun h0 => frame_difference_ne_zero_1 fr (by rw [← fr.sq, h0]; ring)

theorem frame_separator_eq_square (fr : Frame W) : fr.exists_integral_adjoint_separator = fr.s ^ 2 := by rw [Frame.exists_integral_adjoint_separator, fr.sq]

theorem frame_second_root_eq_add_sq (fr : Frame W) : fr.e 1 = fr.e 0 + fr.s ^ 2 := by linear_combination -fr.sq

theorem frame_lambda_eq_root_ratio (fr : Frame W) : fr.lam = (fr.e 2 - fr.e 0) / fr.s ^ 2 := by rw [Frame.lam, fr.sq]

theorem frame_lambda_ne_zero_1 (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (last_root_sub_first_ne_zero fr) (frame_difference_ne_zero_1 fr)

theorem frame_lambda_ne_one_1 (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  rw [Frame.lam, div_eq_one_iff_eq (frame_difference_ne_zero_1 fr)] at h
  exact last_root_sub_middle_ne_zero fr (by linear_combination h)

theorem frame_root_cubic (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + φ W.b₂ * fr.e i ^ 2 + 2 * φ W.b₄ * fr.e i + φ W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at this
  exact this

theorem weierstrass_coefficients_of_roots (fr : Frame W) :
    φ W.a₂ = -(fr.e 0 + fr.e 1 + fr.e 2) - φ W.a₁ ^ 2 / 4 ∧
      φ W.a₄ = (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) - φ W.a₁ * φ W.a₃ / 2 ∧
        φ W.a₆ = -(fr.e 0 * fr.e 1 * fr.e 2) - φ W.a₃ ^ 2 / 4 := by
  have tendsto_inv_pow_at_top_zero := frame_root_cubic fr 0
  have r1 := frame_root_cubic fr 1
  have r2 := frame_root_cubic fr 2
  have hlo_156 := frame_difference_ne_zero_1 fr
  have h_le_6587 := last_root_sub_first_ne_zero fr
  have h21 := last_root_sub_middle_ne_zero fr
  have h_loc_15894 : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + φ W.b₂ * (fr.e 1 + fr.e 0) +
      2 * φ W.b₄ = 0 := mul_left_cancel₀ hlo_156 (by linear_combination r1 - tendsto_inv_pow_at_top_zero)
  have h_loc_4187 : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + φ W.b₂ * (fr.e 2 + fr.e 0) +
      2 * φ W.b₄ = 0 := mul_left_cancel₀ h_le_6587 (by linear_combination r2 - tendsto_inv_pow_at_top_zero)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + φ W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination h_loc_4187 - h_loc_15894)
  have hb2 : φ W.b₂ = φ W.a₁ ^ 2 + 4 * φ W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have h_loc_15306 : φ W.b₄ = 2 * φ W.a₄ + φ W.a₁ * φ W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have h_loc_13604 : φ W.b₆ = φ W.a₃ ^ 2 + 4 * φ W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  rw [hb2, h_loc_15306, h_loc_13604] at tendsto_inv_pow_at_top_zero
  rw [hb2, h_loc_15306] at h_loc_15894
  rw [hb2] at q
  have v2 : φ W.a₂ = -(fr.e 0 + fr.e 1 + fr.e 2) - φ W.a₁ ^ 2 / 4 := by linear_combination q / 4
  have le_mul_pow_succ_of_div_le : φ W.a₄ = (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) - φ W.a₁ * φ W.a₃ / 2 := by
    rw [v2] at h_loc_15894; linear_combination h_loc_15894 / 4
  refine ⟨v2, le_mul_pow_succ_of_div_le, ?_⟩
  rw [v2, le_mul_pow_succ_of_div_le] at tendsto_inv_pow_at_top_zero
  linear_combination tendsto_inv_pow_at_top_zero / 4

local notation "padic_matrix_set_transform" => AlgebraicClosure K

theorem affine_map_first_coeff : (W.toAffine⁄padic_matrix_set_transform).a₁ = φ W.a₁ := rfl
theorem affine_map_a_two : (W.toAffine⁄padic_matrix_set_transform).a₂ = φ W.a₂ := rfl
theorem affine_map_third_coefficient : (W.toAffine⁄padic_matrix_set_transform).a₃ = φ W.a₃ := rfl
theorem adic_pushout_of_splitting : (W.toAffine⁄padic_matrix_set_transform).a₄ = φ W.a₄ := rfl
theorem weierstrass_base_change_a_six : (W.toAffine⁄padic_matrix_set_transform).a₆ = φ W.a₆ := rfl

theorem marked_affine_first_coeff_zero (l : padic_matrix_set_transform) : (MarkedLabel l).toAffine.a₁ = 0 := rfl
theorem marked_label_second_coeff (l : padic_matrix_set_transform) : (MarkedLabel l).toAffine.a₂ = -(1 + l) := rfl
theorem marked_label_third_coeff (l : padic_matrix_set_transform) : (MarkedLabel l).toAffine.a₃ = 0 := rfl
theorem marked_label_fourth_coeff (l : padic_matrix_set_transform) : (MarkedLabel l).toAffine.a₄ = l := rfl
theorem legendre_a_six (l : padic_matrix_set_transform) : (MarkedLabel l).toAffine.a₆ = 0 := rfl

theorem legendre_affine_discriminant (l : padic_matrix_set_transform) : (MarkedLabel l).toAffine.Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [MarkedLabel, exists_adjoin_generator_smul_sq, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem frame_legendre_discriminant_ne_zero (fr : Frame W) : (MarkedLabel fr.lam).toAffine.Δ ≠ 0 := by
  rw [legendre_affine_discriminant]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (frame_lambda_ne_zero_1 fr)))
    (pow_ne_zero 2 (sub_ne_zero.2 (frame_lambda_ne_one_1 fr)))

theorem frame_equation_iff (fr : Frame W) (x y : padic_matrix_set_transform) :
    (W.toAffine⁄padic_matrix_set_transform).Equation x y ↔ (MarkedLabel fr.lam).toAffine.Equation (fr.X x) (fr.Y x y) := by
  obtain ⟨h2, h4, abv_100⟩ := weierstrass_coefficients_of_roots fr
  have hs := frame_scalar_ne_zero fr
  have I : (y ^ 2 + φ W.a₁ * x * y + φ W.a₃ * y) - (x ^ 3 + φ W.a₂ * x ^ 2 + φ W.a₄ * x + φ W.a₆) =
      fr.s ^ 6 * ((fr.Y x y) ^ 2 - ((fr.X x) ^ 3 + (-(1 + fr.lam)) * (fr.X x) ^ 2 + fr.lam * fr.X x)) := by
    simp only [Frame.X, Frame.Y, frame_separator_eq_square, frame_lambda_eq_root_ratio]
    rw [h2, h4, abv_100, frame_second_root_eq_add_sq]
    field_simp
    ring
  rw [equation_iff, equation_iff, affine_map_first_coeff, affine_map_a_two, affine_map_third_coefficient, adic_pushout_of_splitting, weierstrass_base_change_a_six, marked_affine_first_coeff_zero, marked_label_second_coeff, marked_label_third_coeff, marked_label_fourth_coeff, legendre_a_six]
  constructor
  · intro h
    have h0 : fr.s ^ 6 * ((fr.Y x y) ^ 2 - ((fr.X x) ^ 3 + (-(1 + fr.lam)) * (fr.X x) ^ 2 +
        fr.lam * fr.X x)) = 0 := by rw [← I]; linear_combination h
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd h0 (pow_ne_zero 6 hs)
    · linear_combination h0
  · intro h
    linear_combination I + fr.s ^ 6 * h

theorem base_change_discriminant_ne_zero [W.IsElliptic] : (W.toAffine⁄padic_matrix_set_transform).Δ ≠ 0 := by
  rw [show (W.toAffine⁄padic_matrix_set_transform).Δ = φ W.Δ from WeierstrassCurve.map_Δ _ _]
  exact (_root_.map_ne_zero _).2 W.isUnit_Δ.ne_zero

theorem nonsingular_marked_coordinates (fr : Frame W) (x y : padic_matrix_set_transform) (h : (W.toAffine⁄padic_matrix_set_transform).Nonsingular x y) :
    (MarkedLabel fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) :=
  (equation_iff_nonsingular_of_Δ_ne_zero (frame_legendre_discriminant_ne_zero fr)).1 ((frame_equation_iff fr x y).1 h.1)

theorem nonsingular_of_frame [W.IsElliptic] (fr : Frame W) (x y : padic_matrix_set_transform)
    (h : (MarkedLabel fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)) : (W.toAffine⁄padic_matrix_set_transform).Nonsingular x y :=
  (equation_iff_nonsingular_of_Δ_ne_zero base_change_discriminant_ne_zero).1 ((frame_equation_iff fr x y).2 h.1)

theorem frame_map_neg_y (fr : Frame W) (x y : padic_matrix_set_transform) :
    fr.Y x ((W.toAffine⁄padic_matrix_set_transform).negY x y) = (MarkedLabel fr.lam).toAffine.negY (fr.X x) (fr.Y x y) := by
  have hs := frame_scalar_ne_zero fr
  simp only [negY, Frame.Y, frame_separator_eq_square, affine_map_first_coeff, affine_map_third_coefficient, marked_affine_first_coeff_zero, marked_label_third_coeff]
  field_simp
  ring

theorem frame_x_injective (fr : Frame W) : Function.Injective fr.X := by
  intro a b h
  simp only [Frame.X, frame_separator_eq_square] at h
  exact sub_left_injective ((div_left_inj' (pow_ne_zero 2 (frame_scalar_ne_zero fr))).1 h)

theorem frame_y_injective (fr : Frame W) (x : padic_matrix_set_transform) : Function.Injective (fr.Y x) := by
  intro a b h
  simp only [Frame.Y] at h
  have h' := (div_left_inj' (mul_ne_zero (by rw [frame_separator_eq_square]; exact pow_ne_zero 2 (frame_scalar_ne_zero fr)) (frame_scalar_ne_zero fr))).1 h
  exact add_right_cancel h'

theorem frame_add_x (fr : Frame W) (x1 deformed_anticommutator t : padic_matrix_set_transform) :
    fr.X ((W.toAffine⁄padic_matrix_set_transform).addX x1 deformed_anticommutator t) =
      (MarkedLabel fr.lam).toAffine.addX (fr.X x1) (fr.X deformed_anticommutator) ((t + φ W.a₁ / 2) / fr.s) := by
  obtain ⟨h2, -, -⟩ := weierstrass_coefficients_of_roots fr
  have hs := frame_scalar_ne_zero fr
  simp only [addX, Frame.X, frame_separator_eq_square, frame_lambda_eq_root_ratio, affine_map_first_coeff, affine_map_a_two, marked_affine_first_coeff_zero, marked_label_second_coeff]
  rw [h2, frame_second_root_eq_add_sq]
  field_simp
  ring

theorem frame_add_y (fr : Frame W) (x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta t : padic_matrix_set_transform) :
    fr.Y ((W.toAffine⁄padic_matrix_set_transform).addX x1 deformed_anticommutator t) ((W.toAffine⁄padic_matrix_set_transform).addY x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta t) =
      (MarkedLabel fr.lam).toAffine.addY (fr.X x1) (fr.X deformed_anticommutator) (fr.Y x1 mixed_anticommutator_eq_scaled_delta) ((t + φ W.a₁ / 2) / fr.s) := by
  obtain ⟨h2, -, -⟩ := weierstrass_coefficients_of_roots fr
  have hs := frame_scalar_ne_zero fr
  simp only [addY, negAddY, negY, addX, Frame.X, Frame.Y, frame_separator_eq_square, frame_lambda_eq_root_ratio, affine_map_first_coeff, affine_map_a_two, affine_map_third_coefficient, marked_affine_first_coeff_zero,
    marked_label_second_coeff, marked_label_third_coeff]
  rw [h2, frame_second_root_eq_add_sq]
  field_simp
  ring

theorem frame_slope (fr : Frame W) (x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta y2 : padic_matrix_set_transform) (h1 : (W.toAffine⁄padic_matrix_set_transform).Equation x1 mixed_anticommutator_eq_scaled_delta)
    (h2 : (W.toAffine⁄padic_matrix_set_transform).Equation deformed_anticommutator y2) (hxy : ¬(x1 = deformed_anticommutator ∧ mixed_anticommutator_eq_scaled_delta = (W.toAffine⁄padic_matrix_set_transform).negY deformed_anticommutator y2)) :
    (MarkedLabel fr.lam).toAffine.slope (fr.X x1) (fr.X deformed_anticommutator) (fr.Y x1 mixed_anticommutator_eq_scaled_delta) (fr.Y deformed_anticommutator y2) =
      ((W.toAffine⁄padic_matrix_set_transform).slope x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta y2 + φ W.a₁ / 2) / fr.s := by
  have hs := frame_scalar_ne_zero fr
  by_cases hx : x1 = deformed_anticommutator
  · have hy : mixed_anticommutator_eq_scaled_delta ≠ (W.toAffine⁄padic_matrix_set_transform).negY deformed_anticommutator y2 := fun h => hxy ⟨hx, h⟩
    have h_loc_7969 : mixed_anticommutator_eq_scaled_delta = y2 := Y_eq_of_Y_ne h1 h2 hx hy
    subst hx
    subst h_loc_7969
    have hY : fr.Y x1 mixed_anticommutator_eq_scaled_delta ≠ (MarkedLabel fr.lam).toAffine.negY (fr.X x1) (fr.Y x1 mixed_anticommutator_eq_scaled_delta) := by
      rw [← frame_map_neg_y]
      exact fun h => hy (frame_y_injective fr x1 h)
    rw [slope_of_Y_ne rfl hY, slope_of_Y_ne rfl hy]
    have hL : fr.Y x1 mixed_anticommutator_eq_scaled_delta - (MarkedLabel fr.lam).toAffine.negY (fr.X x1) (fr.Y x1 mixed_anticommutator_eq_scaled_delta) =
        (mixed_anticommutator_eq_scaled_delta - (W.toAffine⁄padic_matrix_set_transform).negY x1 mixed_anticommutator_eq_scaled_delta) / fr.s ^ 3 := by
      simp only [negY, Frame.Y, frame_separator_eq_square, affine_map_first_coeff, affine_map_third_coefficient, marked_affine_first_coeff_zero, marked_label_third_coeff]
      field_simp
      ring
    have h_loc_17076 : mixed_anticommutator_eq_scaled_delta - (W.toAffine⁄padic_matrix_set_transform).negY x1 mixed_anticommutator_eq_scaled_delta = 2 * mixed_anticommutator_eq_scaled_delta + φ W.a₁ * x1 + φ W.a₃ := by
      simp only [negY, affine_map_first_coeff, affine_map_third_coefficient]
      ring
    have hD : mixed_anticommutator_eq_scaled_delta - (W.toAffine⁄padic_matrix_set_transform).negY x1 mixed_anticommutator_eq_scaled_delta ≠ 0 := sub_ne_zero.2 hy
    rw [hL]
    generalize h_loc_2606 : mixed_anticommutator_eq_scaled_delta - (W.toAffine⁄padic_matrix_set_transform).negY x1 mixed_anticommutator_eq_scaled_delta = D at hD h_loc_17076 ⊢
    obtain ⟨c2, integer_ring_criterion_of_saturation, -⟩ := weierstrass_coefficients_of_roots fr
    simp only [Frame.X, Frame.Y, frame_separator_eq_square, frame_lambda_eq_root_ratio, affine_map_first_coeff, affine_map_a_two, adic_pushout_of_splitting, marked_affine_first_coeff_zero, marked_label_second_coeff, marked_label_fourth_coeff]
    rw [c2, integer_ring_criterion_of_saturation, frame_second_root_eq_add_sq]
    field_simp
    subst h_loc_17076
    ring
  · have hX : fr.X x1 ≠ fr.X deformed_anticommutator := fun h => hx (frame_x_injective fr h)
    have hd : x1 - deformed_anticommutator ≠ 0 := sub_ne_zero.2 hx
    rw [slope_of_X_ne hX, slope_of_X_ne hx]
    have h_mem_1673 : fr.X x1 - fr.X deformed_anticommutator = (x1 - deformed_anticommutator) / fr.s ^ 2 := by
      simp only [Frame.X, frame_separator_eq_square]
      field_simp
      ring
    have h_le_8416 : fr.Y x1 mixed_anticommutator_eq_scaled_delta - fr.Y deformed_anticommutator y2 = ((mixed_anticommutator_eq_scaled_delta - y2) + φ W.a₁ * (x1 - deformed_anticommutator) / 2) / fr.s ^ 3 := by
      simp only [Frame.Y, frame_separator_eq_square]
      field_simp
      ring
    rw [h_mem_1673, h_le_8416]
    generalize x1 - deformed_anticommutator = u at hd ⊢
    generalize mixed_anticommutator_eq_scaled_delta - y2 = v
    field_simp

open Classical in
theorem frame_point_map_eq (fr : Frame W) : fr.field_range_le_of_ratios_generate = map_weierstrass_point fr.X fr.Y (nonsingular_marked_coordinates fr) := by
  funext P
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · show (if h' : (MarkedLabel fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then
        (Point.some _ _ h' : (MarkedLabel fr.lam).toAffine.Point) else 0) = _
    rw [dif_pos (nonsingular_marked_coordinates fr x y h)]
    rfl

theorem frame_map_add (fr : Frame W) (P Q : WittCoordinateLift W) : fr.field_range_le_of_ratios_generate (P + Q) = fr.field_range_le_of_ratios_generate P + fr.field_range_le_of_ratios_generate Q := by
  rw [frame_point_map_eq]
  exact map_weierstrass_point_neg fr.X fr.Y (fun t => (t + φ W.a₁ / 2) / fr.s) (nonsingular_marked_coordinates fr) (frame_map_neg_y fr) (frame_x_injective fr)
    (frame_y_injective fr) (frame_slope fr) (frame_add_x fr) (frame_add_y fr) P Q

theorem frame_map_bijective [W.IsElliptic] (fr : Frame W) : Function.Bijective fr.field_range_le_of_ratios_generate := by
  rw [frame_point_map_eq]
  refine ⟨map_weierstrass_point_injective fr.X fr.Y (nonsingular_marked_coordinates fr) (frame_x_injective fr) (frame_y_injective fr), ?_⟩
  rintro (_ | ⟨u, v, h⟩)
  · exact ⟨0, rfl⟩
  · have hs := frame_scalar_ne_zero fr
    have hX : fr.X (fr.s ^ 2 * u + fr.e 0) = u := by
      simp only [Frame.X, frame_separator_eq_square]
      field_simp
      ring
    have hY : fr.Y (fr.s ^ 2 * u + fr.e 0)
        (fr.s ^ 3 * v - (φ W.a₁ * (fr.s ^ 2 * u + fr.e 0) + φ W.a₃) / 2) = v := by
      simp only [Frame.Y, frame_separator_eq_square]
      field_simp
      ring
    have hns : (MarkedLabel fr.lam).toAffine.Nonsingular (fr.X (fr.s ^ 2 * u + fr.e 0))
        (fr.Y (fr.s ^ 2 * u + fr.e 0)
          (fr.s ^ 3 * v - (φ W.a₁ * (fr.s ^ 2 * u + fr.e 0) + φ W.a₃) / 2)) := by
      rw [hX, hY]
      exact h
    refine ⟨.some _ _ (nonsingular_of_frame fr _ _ hns), ?_⟩
    rw [map_weierstrass_point_some]
    simp only [Point.some.injEq]
    exact ⟨hX, hY⟩

theorem legendre_c_four_1 (l : padic_matrix_set_transform) : (MarkedLabel l).c₄ = 16 * (l ^ 2 - l + 1) := by
  simp only [MarkedLabel, exists_adjoin_generator_smul_sq, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem legendre_discriminant (l : padic_matrix_set_transform) : (MarkedLabel l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [MarkedLabel, exists_adjoin_generator_smul_sq, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem legendre_j_simplify (a s l : padic_matrix_set_transform) (hs : s ≠ 0) (hlo_200 : l ≠ 0) (level_ne_one : l - 1 ≠ 0) :
    (16 * ((a + (a + s ^ 2) + (a + l * s ^ 2)) ^ 2 -
        3 * (a * (a + s ^ 2) + a * (a + l * s ^ 2) + (a + s ^ 2) * (a + l * s ^ 2)))) ^ 3 /
      (16 * ((a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2))) ^ 2) =
    (16 * (l ^ 2 - l + 1)) ^ 3 / (16 * l ^ 2 * (l - 1) ^ 2) := by
  have e : (a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2)) =
      s ^ 2 * (l * s ^ 2) * ((l - 1) * s ^ 2) := by ring
  have h1 : (16 : padic_matrix_set_transform) * ((a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2))) ^ 2 ≠ 0 := by
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs)
      (mul_ne_zero hlo_200 (pow_ne_zero 2 hs))) (mul_ne_zero level_ne_one (pow_ne_zero 2 hs))))
  have h2 : (16 : padic_matrix_set_transform) * l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hlo_200)) (pow_ne_zero 2 level_ne_one)
  rw [div_eq_div_iff h1 h2]
  ring

theorem frame_map_j [W.IsElliptic] (fr : Frame W) :
    φ W.j = (MarkedLabel fr.lam).c₄ ^ 3 / (MarkedLabel fr.lam).Δ := by
  obtain ⟨h2, h4, abv_100⟩ := weierstrass_coefficients_of_roots fr
  have hs := frame_scalar_ne_zero fr
  have hj : W.j = W.c₄ ^ 3 / W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
    field_simp
  have hlo_110 : φ W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 -
      3 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2)) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, map_add, map_sub,
      map_mul, map_pow, map_ofNat]
    rw [h2, h4]
    ring
  have hD : φ W.Δ = 16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    rw [h2, h4, abv_100]
    ring
  have intertwine_transformed_operator : fr.e 2 = fr.e 0 + fr.lam * fr.s ^ 2 := by
    rw [frame_lambda_eq_root_ratio]
    field_simp
    ring
  have level_ne_one : fr.lam - 1 ≠ 0 := sub_ne_zero.2 (frame_lambda_ne_one_1 fr)
  rw [hj, map_div₀, map_pow, hlo_110, hD, frame_second_root_eq_add_sq, intertwine_transformed_operator, legendre_c_four_1, legendre_discriminant]
  exact legendre_j_simplify (fr.e 0) fr.s fr.lam hs (frame_lambda_ne_zero_1 fr) level_ne_one

theorem frame_galois_action (fr : Frame W) (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (hσ : ∀ i, σ (fr.e i) = fr.e i) (P : WittCoordinateLift W) :
    definable_exists_of_reindexing (fr.field_range_le_of_ratios_generate (exists_independent_descent W σ P)) = σ (definable_exists_of_reindexing (fr.field_range_le_of_ratios_generate P)) ∧
      F.derivation_expansion_with_integral_remainder (fr.field_range_le_of_ratios_generate (exists_independent_descent W σ P)) = σ fr.s / fr.s * σ (F.derivation_expansion_with_integral_remainder (fr.field_range_le_of_ratios_generate P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨?_, ?_⟩
    · show (0 : padic_matrix_set_transform) = σ 0
      rw [map_zero]
    · show (0 : padic_matrix_set_transform) = σ fr.s / fr.s * σ 0
      rw [map_zero, mul_zero]
  · have hs := frame_scalar_ne_zero fr
    have h_ne_zero_788 : σ fr.s ≠ 0 := (_root_.map_ne_zero σ).2 hs
    rw [frame_point_map_eq]
    show definable_exists_of_reindexing (map_weierstrass_point fr.X fr.Y (nonsingular_marked_coordinates fr) (Point.some _ _ _)) = σ (definable_exists_of_reindexing (map_weierstrass_point fr.X fr.Y (nonsingular_marked_coordinates fr) (Point.some x y h))) ∧ _
    rw [map_weierstrass_point_some, map_weierstrass_point_some]
    show fr.X (σ x) = σ (fr.X x) ∧ fr.Y (σ x) (σ y) = σ fr.s / fr.s * σ (fr.Y x y)
    refine ⟨?_, ?_⟩
    · simp only [Frame.X, Frame.exists_integral_adjoint_separator, map_div₀, map_sub, hσ]
    · simp only [Frame.Y, Frame.exists_integral_adjoint_separator, map_div₀, map_sub, map_add, map_mul, hσ, AlgEquiv.commutes,
        map_ofNat]
      field_simp

end residue_matrix_condition_6.C.WeierstrassPolynomial_2

namespace residue_matrix_condition_6.C

open residue_matrix_condition_6 residue_matrix_condition_6.F residue_matrix_condition_6.C.WeierstrassPolynomial_2

theorem weierstrass_modular_condition_1 : residue_matrix_condition_6.C.weierstrass_height_condition_23 := fun _ _ _ _ _ fr => ⟨frame_lambda_ne_zero_1 fr, frame_lambda_ne_one_1 fr⟩

theorem weierstrass_modular_condition_2 : residue_matrix_condition_6.C.frame_map_additive_and_bijective := fun _ _ _ _ _ fr => ⟨nonsingular_marked_coordinates fr, frame_map_add fr, frame_map_bijective fr⟩

theorem modular_weierstrass_property : residue_matrix_condition_6.C.weierstrass_discriminant_condition_1 := fun _ _ _ _ _ fr σ hσ P => frame_galois_action fr σ hσ P

theorem modular_weierstrass_bound_1 : residue_matrix_condition_6.C.weierstrass_conductor_condition := fun _ _ _ _ _ fr => frame_map_j fr

end residue_matrix_condition_6.C
