import Mathlib
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.CurvePointBound_M13907

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace residue_matrix_condition_6.C.WeierstrassEquations

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {characteristic_locus : Type} [Field characteristic_locus] [DecidableEq characteristic_locus]

theorem alg_hom_eq_of_separable_pow (l : characteristic_locus) {x y : characteristic_locus} (h : (MarkedLabel l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + exists_adjoin_generator_smul_sq l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [MarkedLabel] at e
  linear_combination e

theorem marked_neg_y (l x y : characteristic_locus) : (MarkedLabel l).toAffine.negY x y = -y := by
  simp [negY, MarkedLabel]

theorem eval_cubic_expanded (l x : characteristic_locus) : (f l).eval x = x ^ 3 + exists_adjoin_generator_smul_sq l * x ^ 2 + l * x := by
  simp [f, exists_adjoin_generator_smul_sq]
  ring

theorem invariant_neg_point (l : characteristic_locus) (T : (MarkedLabel l).toAffine.Point) : definable_exists_of_reindexing (-T) = definable_exists_of_reindexing T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem affine_point_map_zero (l : characteristic_locus) : definable_exists_of_reindexing (0 : (MarkedLabel l).toAffine.Point) = 0 := rfl

theorem exi_114 (l row_state_condition self_adjoint_lie_projection_sum complex_cross_ratio sign_order_of_weights_3 : characteristic_locus) (hS : (MarkedLabel l).toAffine.Nonsingular row_state_condition self_adjoint_lie_projection_sum)
    (hT : (MarkedLabel l).toAffine.Nonsingular complex_cross_ratio sign_order_of_weights_3) (hx : row_state_condition ≠ complex_cross_ratio) :
    definable_exists_of_reindexing (Point.some row_state_condition self_adjoint_lie_projection_sum hS + Point.some complex_cross_ratio sign_order_of_weights_3 hT) * (row_state_condition - complex_cross_ratio) ^ 2 =
      (self_adjoint_lie_projection_sum - sign_order_of_weights_3) ^ 2 - (exists_adjoin_generator_smul_sq l + row_state_condition + complex_cross_ratio) * (row_state_condition - complex_cross_ratio) ^ 2 := by
  rw [Point.add_some (fun h => hx h.1)]
  have hs : row_state_condition - complex_cross_ratio ≠ 0 := sub_ne_zero.mpr hx
  simp only [definable_exists_of_reindexing, addX, slope_of_X_ne hx]
  simp only [MarkedLabel]
  field_simp
  ring

theorem exists_hermitian_quadratic_potential (c u v : characteristic_locus) : Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
    Polynomial.C c * X ^ 2 - Polynomial.C (c * (u + v)) * X + Polynomial.C (c * u * v) := by
  simp only [map_add, map_mul]
  ring

end

end residue_matrix_condition_6.C.WeierstrassEquations

namespace residue_matrix_condition_6.C.WeierstrassEquations

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {characteristic_locus : Type} [Field characteristic_locus] [DecidableEq characteristic_locus]

theorem point_reindexing_relation (l row_state_condition self_adjoint_lie_projection_sum complex_cross_ratio sign_order_of_weights_3 : characteristic_locus) (hS : (MarkedLabel l).toAffine.Nonsingular row_state_condition self_adjoint_lie_projection_sum)
    (hT : (MarkedLabel l).toAffine.Nonsingular complex_cross_ratio sign_order_of_weights_3) (hx : row_state_condition ≠ complex_cross_ratio) :
    definable_exists_of_reindexing (Point.some row_state_condition self_adjoint_lie_projection_sum hS - Point.some complex_cross_ratio sign_order_of_weights_3 hT) * (row_state_condition - complex_cross_ratio) ^ 2 =
      (self_adjoint_lie_projection_sum + sign_order_of_weights_3) ^ 2 - (exists_adjoin_generator_smul_sq l + row_state_condition + complex_cross_ratio) * (row_state_condition - complex_cross_ratio) ^ 2 := by
  rw [sub_eq_add_neg, Point.neg_some, exi_114 l row_state_condition self_adjoint_lie_projection_sum complex_cross_ratio _ hS _ hx, marked_neg_y]
  ring

theorem coordinate_ne_of_ne_or_neg (l : characteristic_locus) (S T : (MarkedLabel l).toAffine.Point) (hS0 : S ≠ 0) (adj_101 : T ≠ 0) (h1 : S ≠ T)
    (h2 : S ≠ -T) : definable_exists_of_reindexing S ≠ definable_exists_of_reindexing T := by
  rcases S with _ | ⟨row_state_condition, self_adjoint_lie_projection_sum, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨complex_cross_ratio, sign_order_of_weights_3, hT⟩
  · exact absurd rfl adj_101
  intro hx
  rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
  · exact h1 h
  · exact h2 h

theorem weierstrass_sum_sub_coordinates (l : characteristic_locus) (S T : (MarkedLabel l).toAffine.Point) (hS0 : S ≠ 0) (adj_101 : T ≠ 0)
    (hx : definable_exists_of_reindexing S ≠ definable_exists_of_reindexing T) :
    definable_exists_of_reindexing (S + T) * definable_exists_of_reindexing (S - T) * (definable_exists_of_reindexing S - definable_exists_of_reindexing T) ^ 2 = (definable_exists_of_reindexing S * definable_exists_of_reindexing T - l) ^ 2 ∧
      (definable_exists_of_reindexing (S + T) + definable_exists_of_reindexing (S - T)) * (definable_exists_of_reindexing S - definable_exists_of_reindexing T) ^ 2 =
        2 * (definable_exists_of_reindexing S + definable_exists_of_reindexing T) * (definable_exists_of_reindexing S * definable_exists_of_reindexing T + l) + 4 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing S * definable_exists_of_reindexing T := by
  rcases S with _ | ⟨row_state_condition, self_adjoint_lie_projection_sum, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨complex_cross_ratio, sign_order_of_weights_3, hT⟩
  · exact absurd rfl adj_101
  have hx' : row_state_condition ≠ complex_cross_ratio := hx
  have hP := exi_114 l row_state_condition self_adjoint_lie_projection_sum complex_cross_ratio sign_order_of_weights_3 hS hT hx'
  have hM := point_reindexing_relation l row_state_condition self_adjoint_lie_projection_sum complex_cross_ratio sign_order_of_weights_3 hS hT hx'
  have logarithmic_error_bound_1 := alg_hom_eq_of_separable_pow l hS
  have eT := alg_hom_eq_of_separable_pow l hT
  have det_eq_weight_two_minor : (row_state_condition - complex_cross_ratio) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx')
  show _ * _ * (row_state_condition - complex_cross_ratio) ^ 2 = (row_state_condition * complex_cross_ratio - l) ^ 2 ∧ (_ + _) * (row_state_condition - complex_cross_ratio) ^ 2 =
    2 * (row_state_condition + complex_cross_ratio) * (row_state_condition * complex_cross_ratio + l) + 4 * exists_adjoin_generator_smul_sq l * row_state_condition * complex_cross_ratio
  constructor
  · apply mul_right_cancel₀ det_eq_weight_two_minor
    linear_combination (definable_exists_of_reindexing (Point.some row_state_condition self_adjoint_lie_projection_sum hS - Point.some complex_cross_ratio sign_order_of_weights_3 hT) * (row_state_condition - complex_cross_ratio) ^ 2) * hP +
      ((self_adjoint_lie_projection_sum - sign_order_of_weights_3) ^ 2 - (exists_adjoin_generator_smul_sq l + row_state_condition + complex_cross_ratio) * (row_state_condition - complex_cross_ratio) ^ 2) * hM +
      ((self_adjoint_lie_projection_sum ^ 2 - sign_order_of_weights_3 ^ 2 + (row_state_condition ^ 3 + exists_adjoin_generator_smul_sq l * row_state_condition ^ 2 + l * row_state_condition) - (complex_cross_ratio ^ 3 + exists_adjoin_generator_smul_sq l * complex_cross_ratio ^ 2 + l * complex_cross_ratio)) -
        2 * (exists_adjoin_generator_smul_sq l + row_state_condition + complex_cross_ratio) * (row_state_condition - complex_cross_ratio) ^ 2) * logarithmic_error_bound_1 +
      (-(self_adjoint_lie_projection_sum ^ 2 - sign_order_of_weights_3 ^ 2 + (row_state_condition ^ 3 + exists_adjoin_generator_smul_sq l * row_state_condition ^ 2 + l * row_state_condition) - (complex_cross_ratio ^ 3 + exists_adjoin_generator_smul_sq l * complex_cross_ratio ^ 2 + l * complex_cross_ratio)) -
        2 * (exists_adjoin_generator_smul_sq l + row_state_condition + complex_cross_ratio) * (row_state_condition - complex_cross_ratio) ^ 2) * eT
  · linear_combination hP + hM + 2 * logarithmic_error_bound_1 + 2 * eT

theorem duplication_coordinate_formula (l : characteristic_locus) (T : (MarkedLabel l).toAffine.Point) (adj_101 : T ≠ 0) (h2 : T + T ≠ 0) :
    (f l).eval (definable_exists_of_reindexing T) ≠ 0 ∧ 4 * (f l).eval (definable_exists_of_reindexing T) ≠ 0 ∧
      definable_exists_of_reindexing (T + T) = (definable_exists_of_reindexing T ^ 2 - l) ^ 2 / (4 * (f l).eval (definable_exists_of_reindexing T)) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl adj_101
  have hy : y ≠ (MarkedLabel l).toAffine.negY x y := fun hy => h2 (Point.add_of_Y_eq rfl hy)
  have hneg := marked_neg_y l x y
  have hD : y - -y ≠ 0 := by rw [← hneg]; exact sub_ne_zero.mpr hy
  have e := alg_hom_eq_of_separable_pow l h
  have h4 : 4 * (f l).eval x = (y - -y) ^ 2 := by rw [eval_cubic_expanded]; linear_combination (-4) * e
  have h_ne_zero_791 : 4 * (f l).eval x ≠ 0 := by rw [h4]; exact pow_ne_zero 2 hD
  refine ⟨fun h0 => h_ne_zero_791 (by change (f l).eval x = 0 at h0; rw [h0, mul_zero]), h_ne_zero_791, ?_⟩
  rw [Point.add_some (fun h' => hy h'.2)]
  show addX _ x x _ = (x ^ 2 - l) ^ 2 / (4 * (f l).eval x)
  set L := (MarkedLabel l).toAffine.slope x x y y with h_loc_21268
  have hL : L * (y - -y) = 3 * x ^ 2 + 2 * exists_adjoin_generator_smul_sq l * x + l := by
    rw [h_loc_21268, slope_of_Y_ne rfl hy, hneg, div_mul_cancel₀ _ hD]
    simp [MarkedLabel]
  rw [eq_div_iff h_ne_zero_791, eval_cubic_expanded]
  simp only [addX, MarkedLabel]
  linear_combination (L * (y - -y) + (3 * x ^ 2 + 2 * exists_adjoin_generator_smul_sq l * x + l)) * hL - 4 * L ^ 2 * e

theorem paired_parameter_ratio (l : characteristic_locus) (hl : l ≠ 0) (T : (MarkedLabel l).toAffine.Point) (adj_101 : T ≠ 0)
    (h_loc_17865 : T ≠ paired_compatibility_data l hl) : definable_exists_of_reindexing (T + paired_compatibility_data l hl) = l / definable_exists_of_reindexing T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl adj_101
  have e := alg_hom_eq_of_separable_pow l h
  have hx : x ≠ 0 := by
    intro hx0
    apply h_loc_17865
    have hy0 : y = 0 := by
      have : y ^ 2 = 0 := by rw [e, hx0]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp only [paired_compatibility_data, Point.some.injEq]
    exact ⟨hx0, hy0⟩
  show definable_exists_of_reindexing (Point.some x y h + Point.some 0 0 _) = l / x
  rw [Point.add_some (fun h' => hx h'.1)]
  show addX _ x 0 _ = l / x
  set L := (MarkedLabel l).toAffine.slope x 0 y 0 with h_loc_21268
  have hx' : x - 0 ≠ 0 := by rw [sub_zero]; exact hx
  have hL : L * (x - 0) = y - 0 := by rw [h_loc_21268, slope_of_X_ne hx, div_mul_cancel₀ _ hx']
  rw [eq_div_iff hx]
  simp only [addX, MarkedLabel]
  apply mul_left_cancel₀ hx
  linear_combination (L * (x - 0) + (y - 0)) * hL + e

theorem weierstrass_cubic_identity (l x : characteristic_locus) :
    2 * (x + x) * (x * x + l) + 4 * exists_adjoin_generator_smul_sq l * x * x = 4 * (f l).eval x := by
  rw [eval_cubic_expanded]; ring

theorem quadratic_factor_expansion (c b s2 u v : characteristic_locus) (h1 : c * (u + v) = b) (h2 : c * u * v = s2) :
    Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
      Polynomial.C c * X ^ 2 - Polynomial.C b * X + Polynomial.C s2 := by
  rw [exists_hermitian_quadratic_potential, h1, h2]

theorem duplication_inverse_identity [CharZero characteristic_locus] (l : characteristic_locus) (T : (MarkedLabel l).toAffine.Point) (adj_101 : T ≠ 0)
    (hc : definable_exists_of_reindexing T * definable_exists_of_reindexing T ≠ l) :
    (T + T ≠ 0 → definable_exists_of_reindexing (T + T) ≠ 0) ∧
      (definable_exists_of_reindexing T * definable_exists_of_reindexing T - l) ^ 2 * (definable_exists_of_reindexing (T + T))⁻¹ = 4 * (f l).eval (definable_exists_of_reindexing T) := by
  have nor_101 : (definable_exists_of_reindexing T ^ 2 - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (by rw [sq]; exact hc))
  by_cases h2 : T + T = 0
  · refine ⟨fun h => absurd h2 h, ?_⟩
    rw [h2, affine_point_map_zero, inv_zero, mul_zero]
    rcases T with _ | ⟨x, y, h⟩
    · exact absurd rfl adj_101
    have hy : y = (MarkedLabel l).toAffine.negY x y := by
      by_contra hy
      rw [Point.add_some (fun h' => hy h'.2)] at h2
      exact Point.some_ne_zero _ h2
    rw [marked_neg_y] at hy
    have hy0 : y = 0 := by
      have : (2 : characteristic_locus) * y = 0 := by linear_combination hy
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have e := alg_hom_eq_of_separable_pow l h
    show 0 = 4 * (f l).eval x
    rw [eval_cubic_expanded]
    rw [hy0] at e
    linear_combination 4 * e
  · obtain ⟨hf, h_ne_zero_791, hx2⟩ := duplication_coordinate_formula l T adj_101 h2
    have eva_108 : definable_exists_of_reindexing (T + T) ≠ 0 := by rw [hx2]; exact div_ne_zero nor_101 h_ne_zero_791
    refine ⟨fun _ => eva_108, ?_⟩
    rw [hx2, inv_div, show (definable_exists_of_reindexing T * definable_exists_of_reindexing T - l) ^ 2 = (definable_exists_of_reindexing T ^ 2 - l) ^ 2 by ring,
      mul_div_cancel₀ _ nor_101]

end

end residue_matrix_condition_6.C.WeierstrassEquations

namespace residue_matrix_condition_6.C

open Polynomial WeierstrassCurve.Affine

theorem weierstrass_arithmetic_condition_holds_4 : marked_curve_add_sub_product_and_sum := by
  intro characteristic_locus _ _ _ l _ _ S T hS0 adj_101 h1 h2
  exact WeierstrassEquations.weierstrass_sum_sub_coordinates l S T hS0 adj_101 (WeierstrassEquations.coordinate_ne_of_ne_or_neg l S T hS0 adj_101 h1 h2)

theorem elliptic_function_field_property : cubic_derivative_difference_identity := by
  intro characteristic_locus _ l row_state_condition complex_cross_ratio
  simp [f, exists_adjoin_generator_smul_sq]
  ring

theorem field_lifting_criterion : weierstrass_number_field_condition := by
  intro characteristic_locus _ _ _ l _ _ T adj_101 h2
  rw [two_nsmul] at h2 ⊢
  obtain ⟨hf, _, hx⟩ := WeierstrassEquations.duplication_coordinate_formula l T adj_101 h2
  exact ⟨hf, hx⟩

theorem weierstrass_reduction_condition_holds_4 : weierstrass_reduction_condition_26 := by
  intro characteristic_locus _ _ _ l hl _ T adj_101 h_loc_17865
  exact WeierstrassEquations.paired_parameter_ratio l hl T adj_101 h_loc_17865

theorem polynomial_field_condition_11 : weierstrass_local_bound_2 := by
  intro characteristic_locus _ _ _ l _ _ S T hS0 adj_101 hc
  by_cases hx : definable_exists_of_reindexing S = definable_exists_of_reindexing T
  · rcases S with _ | ⟨row_state_condition, self_adjoint_lie_projection_sum, hS⟩
    · exact absurd rfl hS0
    rcases T with _ | ⟨complex_cross_ratio, sign_order_of_weights_3, hT⟩
    · exact absurd rfl adj_101
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
    · rw [h] at hc ⊢
      obtain ⟨eva_108, hmul⟩ := WeierstrassEquations.duplication_inverse_identity l _ adj_101 hc
      rw [sub_self, WeierstrassEquations.affine_point_map_zero, inv_zero]
      refine ⟨eva_108, fun h' => absurd rfl h', WeierstrassEquations.quadratic_factor_expansion _ _ _ _ _ ?_ ?_⟩
      · rw [add_zero, hmul, WeierstrassEquations.weierstrass_cubic_identity]
      · rw [mul_zero, sub_self]; ring
    · rw [h] at hc ⊢
      rw [WeierstrassEquations.invariant_neg_point] at hc
      obtain ⟨eva_108, hmul⟩ := WeierstrassEquations.duplication_inverse_identity l _ adj_101 hc
      rw [neg_add_cancel, show -Point.some complex_cross_ratio sign_order_of_weights_3 hT - Point.some complex_cross_ratio sign_order_of_weights_3 hT =
        -(Point.some complex_cross_ratio sign_order_of_weights_3 hT + Point.some complex_cross_ratio sign_order_of_weights_3 hT) by abel]
      simp only [WeierstrassEquations.invariant_neg_point, WeierstrassEquations.affine_point_map_zero, inv_zero]
      refine ⟨fun h' => absurd rfl h', fun h' => eva_108 (fun h2 => h' (by rw [h2, neg_zero])),
        WeierstrassEquations.quadratic_factor_expansion _ _ _ _ _ ?_ ?_⟩
      · rw [zero_add, hmul, WeierstrassEquations.weierstrass_cubic_identity]
      · rw [mul_zero, sub_self]; ring
  · obtain ⟨hp, hs⟩ := WeierstrassEquations.weierstrass_sum_sub_coordinates l S T hS0 adj_101 hx
    have hc0 : (definable_exists_of_reindexing S * definable_exists_of_reindexing T - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hc)
    have hs0 : (definable_exists_of_reindexing S - definable_exists_of_reindexing T) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
    have hP : definable_exists_of_reindexing (S + T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    have hM : definable_exists_of_reindexing (S - T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    refine ⟨fun _ => hP, fun _ => hM, WeierstrassEquations.quadratic_factor_expansion _ _ _ _ _ ?_ ?_⟩
    · rw [← hp, ← hs]; field_simp; ring
    · rw [← hp]; field_simp

end residue_matrix_condition_6.C
