import P.EvaluationLogHeightSum_M91223

noncomputable section
namespace w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
open w_arith.V.number_field_polynomial_2

namespace wronskian_and_arithmetic_scale_step

theorem genus_sum_le_genus_nine (A k : ℕ) (hk : k ≤ 6) : 1 + submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A k ≤ submodule_dimension_bound_of_span A 9 := by
  unfold submodule_dimension_bound_of_span
  have hB : 2 ≤ 1000 * (A + 1) := by omega
  generalize 1000 * (A + 1) = B at hB ⊢
  have h1 : B ^ 1 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hk' : B ^ k ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) hk
  have h3 : 2 ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  have abv_100 : 1 ≤ B ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h_loc_102 : B ^ 9 = B ^ 6 * B ^ 3 := by ring
  have h_loc_16742 : B ^ 6 * 2 ^ 3 ≤ B ^ 6 * B ^ 3 := Nat.mul_le_mul_left _ h3
  omega

theorem genus_sum_le_scaled_genus_nine (A k L m : ℕ) (hk : k ≤ 6) (hL : 0 < L) (hm : 0 < m) :
    L + submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A k ≤ submodule_dimension_bound_of_span A 9 * m * L := by
  have hc := genus_sum_le_genus_nine A k hk
  calc L + submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A k ≤ (1 + submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A k) * L := by nlinarith
    _ ≤ submodule_dimension_bound_of_span A 9 * L := Nat.mul_le_mul_right _ hc
    _ ≤ submodule_dimension_bound_of_span A 9 * m * L := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right    _ hm)

end wronskian_and_arithmetic_scale_step

open wronskian_and_arithmetic_scale_step in
theorem mv_polynomial_condition_holds_1 : wronskian_and_arithmetic_scale_step := by
  intro hR hM 𝒢 a β X L J _ hD
  have h_loc_9909 := (hR ℚ 𝒢 (quadratic_growth_sequence a β) X L).2.2.2.2.2.2 (depth a β * L) J hD
  obtain ⟨hs, h_loc_18930, hL, -⟩ := hD
  have hm : 0 < encard_ge_of_short_vector (a ^ 2 + 1) (quadratic_growth_sequence a β) :=
    ((hM.1 (a ^ 2 + 1) (a ^ 2 + 1) (quadratic_growth_sequence a β) (quadratic_growth_sequence a β) le_rfl le_rfl).2.2.2.2).1
  obtain ⟨-, h_le_2285, -⟩ := h_loc_9909.2 (quadratic_growth_sequence a β) (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1) 0 hs (by omega) (by omega)
  have hk (k : ℕ) (hk : k ≤ 6) : L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) k ≤ depth a β * L := by
    unfold depth
    exact genus_sum_le_scaled_genus_nine _ k L _ hk hL hm
  exact ⟨h_le_2285 6 (hk 6 le_rfl), h_le_2285 2 (hk 2 (by norm_num))⟩

end w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
