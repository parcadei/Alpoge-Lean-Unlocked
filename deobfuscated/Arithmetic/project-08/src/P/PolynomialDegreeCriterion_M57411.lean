import P.MappedPolynomialMemWittRelationSpan_M63488

namespace w_arith.A
open w_arith.translated_modular_norm

theorem polynomial_degree_criterion : complexity_le_parameter_bound := by
  intro s l m κ d r hd hr
  obtain ⟨X, hX⟩ : ∃ X, X = cross_ratios_in_subfield m * (l + s + 1) + configuration_permutation_subgroup d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = d * r ^ 4 := ⟨_, rfl⟩
  have hA : pow_mul_unit_identity d r s l m κ = 100 * (Q * X) := by rw [pow_mul_unit_identity, hX, hQ]; ring
  have hK : cross_ratio_block_bound r s l m = 36 * (r ^ 4 * (cross_ratios_in_subfield m * (l + s))) := by rw [cross_ratio_block_bound]; ring
  have hG : κ + 1 ≤ configuration_permutation_subgroup d κ (d + 1) := by
    rw [configuration_permutation_subgroup]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hGX : configuration_permutation_subgroup d κ (d + 1) ≤ X := by rw [hX]; exact Nat.le_add_left _ _
  have hX1 : 1 ≤ X := by omega
  have rea_104 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h_loc_19667 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_loc_20253 : r ^ 4 ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hd
  have h_le_1874 : Q ≤ Q * X := Nat.le_mul_of_pos_right _ hX1
  have h_le_503 : X ≤ Q * X := Nat.le_mul_of_pos_left _ (by omega)
  have hY : cross_ratios_in_subfield m * (l + s) ≤ X := by
    rw [hX]
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
  have h_le_4909 : r ^ 4 * (cross_ratios_in_subfield m * (l + s)) ≤ Q * X :=
    le_trans (Nat.mul_le_mul_left _ hY) (Nat.mul_le_mul_right _ h_loc_20253)
  rw [hA, hK]
  refine ⟨?_, ?_, ?_⟩ <;> omega

end w_arith.A
