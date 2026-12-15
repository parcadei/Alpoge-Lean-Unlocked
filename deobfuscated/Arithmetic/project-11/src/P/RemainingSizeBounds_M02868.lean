import P.PresentationBound_M80614

section

noncomputable section

namespace ExplicitBounds_1.PolynomialDegree_4


private theorem configuration_bound_gt_parameter {d : ℕ} (κ : ℕ) (hd : 1 ≤ d) : κ < w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d + 1) :=
  Nat.lt_of_lt_of_le κ.lt_succ_self (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))

private theorem pow_mul_unit_identity_eq_mul_add (d r s l m κ : ℕ) :
    w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ =
      d * (100 * (r ^ 4 * (w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s + 1))) + 100 * (r ^ 4 * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d +
          1))) := by
  rw [w_arith.translated_modular_norm.pow_mul_unit_identity]; ring

private theorem auxiliary_degree_bound_le (r s l m : ℕ) :
    auxiliary_degree_bound_1 r s l m ≤ 36 * (r ^ 4 * (w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s + 1))) :=
  calc auxiliary_degree_bound_1 r s l m = 36 * (r ^ 4 * (w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s))) :=
      by rw [auxiliary_degree_bound_1]; ring
    _ ≤ 36 * (r ^ 4 * (w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s + 1))) := by gcongr 36 * (_ * (_ * ?_)); omega

theorem remaining_size_bounds (s l m κ d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    r ^ 2 < w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ ∧ κ < w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ ∧ auxiliary_degree_bound_1 r s l m ≤
        w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ := by
  have hG := configuration_bound_gt_parameter κ hd
  have rea_104 : r ^ 2 ≤ r ^ 4 * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d + 1) :=
    (Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hκ : κ < r ^ 4 * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d + 1) :=
    hG.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hA := pow_mul_unit_identity_eq_mul_add d r s l m κ ▸ Nat.le_mul_of_pos_left
    (100 * (r ^ 4 * (w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s + 1))) + 100 * (r ^ 4 * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d + 1)))
        hd
  have hK := auxiliary_degree_bound_le r s l m
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem auxiliary_error_le_half (d r s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : δ ≤ κ) :
    d * (auxiliary_degree_bound_1 r s l m + 2 * elimination_degree_bound_by_parameters r s l m + (r + 1) * δ) ≤ w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m
        κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hF : elimination_degree_bound_by_parameters r s l m ≤ r ^ 4 * (w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s + 1)) :=
    calc elimination_degree_bound_by_parameters r s l m ≤ w_arith.translated_modular_norm.cross_ratios_in_subfield m * (r * (l + s + 1)) := by
          rw [elimination_degree_bound_by_parameters]; gcongr
          exact (Nat.sub_le _ _).trans (by gcongr <;> omega)
      _ = r * (w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s + 1)) := by ring
      _ ≤ r ^ 4 * (w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s + 1)) := by gcongr
  have h_le_337 : (r + 1) * δ ≤ 2 * (r ^ 4 * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d + 1)) :=
    calc (r + 1) * δ ≤ (2 * r ^ 4) * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d + 1) :=
          Nat.mul_le_mul (by omega) (hδ.trans (configuration_bound_gt_parameter κ hd).le)
      _ = 2 * (r ^ 4 * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d + 1)) := by ring
  have hK := auxiliary_degree_bound_le r s l m
  rw [pow_mul_unit_identity_eq_mul_add, show ∀ x y : ℕ, d * (100 * x + 100 * y) = 2 * (d * (50 * x + 50 * y)) by
    intros; ring, Nat.mul_div_cancel_left _ two_pos]
  exact Nat.mul_le_mul_left _ (by omega)

theorem auxiliary_exponent_le (d r s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (auxiliary_degree_bound_1 r s l m + w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l - (2 * s + 1))) ≤ w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m
        κ := by
  have hT : w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l - (2 * s + 1)) ≤ r ^ 4 * (w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hK := auxiliary_degree_bound_le r s l m
  rw [pow_mul_unit_identity_eq_mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

end ExplicitBounds_1.PolynomialDegree_4
