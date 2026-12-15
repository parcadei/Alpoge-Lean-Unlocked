import P.LogFieldHeightLeFieldTerm_M65108
import P.PolynomialHeightLePowTwo_M18451
import P.FixedDegreeInequality_M23950

namespace w_arith.IntegralPoints_1.AllDegrees_1
open AllDegreesForm_1 AllDegreesForm_1.LieFactorIsomorphism E E.finite_set_log_bound Module
open triple_place_condition (filtered_model_lift_absorb)
open Tow_100 (filtered_lift_pow)

theorem polynomial_height_bound_at_two : polynomial_height_bound_2 2 ≤ 2 ^ 55 := by decide

theorem filtered_model_lift_shift {z k : ℕ} (hz : 20 ≤ z) (hk : rooted_direction_relation 0 z 0 k) : rooted_direction_relation 0 (z + 385) 0 (polynomial_degree_bound_sequence 2 5 k) := by
  have c := @nat_bound_of_large_parameter 0 z hz
  unfold polynomial_degree_bound_sequence degree_bound_of_function Tow_100.recursive_index_bound local_polynomial_weight polynomial_degree_bound_22 scaled_cube_pow_height_bound
  have a₂ : (5 * (6 * (3 * 5) ^ 2) ^ 2) ^ 2 ≤ 2 ^ 47 := by norm_num
  have e : (4 * (6 * (3 * 5) ^ 2) + 14) * ((2 * (6 * (3 * 5) ^ 2) + 3) * (6 * (3 * 5) ^ 2) * 2) +
      10 * (6 * (3 * 5) ^ 2 + 2) ≤ 2 ^ 36 := by norm_num
  have hs := polynomial_height_bound_at_two
  generalize polynomial_height_bound_2 2 = s at hs
  generalize 6 * (3 * 5) ^ 2 = b at a₂ e
  have k' : rooted_direction_relation 0 z 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : rooted_direction_relation 0 (z + 56) 0 (weighted_order_bound.log_card_bound b b 2 (1000 * (8 * k ^ 2) ^ 8)) :=
    filtered_model_lift_absorb (filtered_lift_pow
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize weighted_order_bound.log_card_bound b b 2 (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @nat_bound_of_large_parameter 0 (z + 56) (by omega)
  have h2 : rooted_direction_relation 0 6 0 (2 * (5 * b ^ 2) ^ 2) := show _ ≤ 2 ^ 64 by omega
  have D := triple_place_condition.filtered_lift_comparison_constant (y := z + 56 + 6) (by omega) a₂ (by omega)
    (filtered_model_lift_absorb (filtered_lift_pow h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).prime_condition_change_point
  have m := ((filtered_model_lift_absorb (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((filtered_model_lift_absorb (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := filtered_model_lift_absorb (filtered_lift_pow Q hs) (show _ ≤ z + 365 by omega)
  have u := @nat_bound_of_large_parameter 0 (z + 365) (by omega) 1
  have A := filtered_model_lift_absorb (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide)) (show _ ≤ z + 365 by omega)
  have A' := filtered_model_lift_absorb (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide)) (show _ ≤ z + 365 by omega)
  exact filtered_model_lift_absorb ((A'.mul (((A.mul (((M.add u).mul (filtered_model_lift_absorb T (by omega))).add u)).pow 2).add u)).mono
    (c' := 20) (by decide)) (by omega)

theorem exists_continuous_integral_sandwich {k : ℕ} (hk : 2 ≤ k) : ∃ z, k ≤ 2 ^ 2 ^ z ∧ 2 ^ 2 ^ z ≤ k ^ 2 := by
  have ex : ∃ z, k ≤ 2 ^ 2 ^ z := ⟨k, (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  rcases h : Nat.find ex with _ | z
  · exact hk.trans (Nat.le_self_pow two_ne_zero k)
  · rw [pow_succ 2 z, pow_mul]
    exact Nat.pow_le_pow_left (not_le.1 (Nat.find_min ex (by omega))).le 2

theorem four_dimensional_moment_bound {k : ℕ} (hk : 2 ≤ k) : polynomial_degree_bound_sequence 2 5 k ≤ k ^ 2 ^ 406 := by
  obtain ⟨z, h₁, h₂⟩ := exists_continuous_integral_sandwich hk
  have h : polynomial_degree_bound_sequence 2 5 k ≤ 2 ^ 2 ^ (z + 405) :=
    filtered_model_lift_shift (z := z + 20) (by omega) (filtered_model_lift_absorb (show rooted_direction_relation 0 z 0 k from h₁) (by omega))
  rw [pow_add, pow_mul] at h
  rw [show 406 = 405 + 1 from rfl, pow_succ' 2, pow_mul]
  exact h.trans (Nat.pow_le_pow_left h₂ _)

theorem uniform_coordinate_bound_holds : uniform_coordinate_bound := fun k hk => ⟨_, four_dimensional_moment_bound (by omega), fun F _ _ J blo_104 =>
  polynomial_degree_height_estimate Bounded_1.vertex_label_construction two_pos (by norm_num) F (Fin 5) (Fin 2) 1 k J (by simp) (by simp)
    (by norm_num) hk (le_trans (mul_le_mul_of_nonneg_left ((add_comm _ _).trans_le (add_le_add le_rfl
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _)) polynomial_height_bound_at_two))) (Nat.cast_nonneg _)) blo_104)⟩

end w_arith.IntegralPoints_1.AllDegrees_1
