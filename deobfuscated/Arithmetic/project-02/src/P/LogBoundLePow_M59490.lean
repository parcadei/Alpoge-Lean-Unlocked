import P.SlopeOneExplicit_M90145
import P.PolynomialHeightLePowTwo_M26741
import P.ModelLiftingPrinciples_M75159

namespace w_arith.Flat.LieFactorIsomorphism
open E.finite_set_log_bound w_arith.AllDegreesForm_1.LieFactorIsomorphism
open triple_place_condition (filtered_model_lift_absorb)

def diagonal_quadratic_sequence_bound : ℕ → ℕ := diagonal_bound fun a => sequence_bound_3 (growth_sequence 2 (5 * a ^ 2))

theorem log_bound_le_pow_1 (t : ℕ) : diagonal_quadratic_sequence_bound t ≤ 2 ^ (4096 * (t + 1)) ^ 864 := by
  obtain ⟨y, hy⟩ : ∃ y, y = Nat.log 2 (t + 1) := ⟨_, rfl⟩
  have t₁ : t + 1 ≤ 2 ^ (y + 1) := hy ▸ (Nat.lt_pow_succ_log_self one_lt_two _).le
  have t₂ : 2 ^ y ≤ t + 1 := hy ▸ Nat.pow_log_le_self 2 t.succ_ne_zero
  have hr : relation_term_weight t + 1 ≤ 2 ^ (y + 6) := by
    rw [relation_term_weight, pow_add] at *
    omega
  have ha : arithmetic_degree_bound_2 (relation_term_weight t) ≤ 2 ^ (24 * y + 264) :=
    calc _ ≤ (2 ^ 20 * (relation_term_weight t + 1) ^ 4) ^ 6 := Nat.pow_le_pow_left (by
            have : 0 < (relation_term_weight t + 1) ^ 3 := by positivity
            rw [exists_joint_modular_model, iterated_square_bound, pow_succ _ 3]
            nlinarith [Nat.zero_le (relation_term_weight t * (relation_term_weight t + 1) ^ 3)]) 6
      _ ≤ (2 ^ 20 * (2 ^ (y + 6)) ^ 4) ^ 6 := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_mul, show (20 + (y + 6) * 4) * 6 = 24 * y + 264 by ring]
  unfold diagonal_quadratic_sequence_bound diagonal_bound sequence_bound_3
  generalize arithmetic_degree_bound_2 (relation_term_weight t) = a at ha
  generalize hx : 24 * y + 264 = x at ha
  have c := @nat_bound_of_large_parameter 0 (2 * x + 100) (by omega)
  have up : ∀ {v i : ℕ}, v ≤ 2 ^ i → i ≤ 2 * x + 100 → rooted_direction_relation 0 (2 * x + 100) 0 v := fun h hi =>
    filtered_model_lift_of_le_pow (h.trans (Nat.pow_le_pow_right two_pos hi))
  have hk : rooted_direction_relation 0 (2 * x + 100) 16 (arithmetic_index_bound a) := ((c 1000).mul ((up ha (by omega)).pow 4)).mono (by decide)
  have hb : 5 * a ^ 2 ≤ 2 ^ (2 * x + 6) := by
    rw [pow_add, mul_comm, mul_comm 2 x, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) (by norm_num)
  have F := filtered_model_lift_of_growth (by omega) two_pos (Nat.le_self_pow (by omega) 2) hb hk
  have c' := @nat_bound_of_large_parameter 0 (36 * x + 430) (by omega)
  have m := filtered_model_lift_absorb (up ((Nat.le_succ _).trans hr) (by omega)) (show _ ≤ 36 * x + 430 by omega)
  refine le_trans (rooted_direction_relation.mono (c' := 20) ((((((c' 100).mul (filtered_model_lift_absorb hk (by omega))).mul (F.add (c' 1))).pow 2).add
    ((c' 40).mul (m.pow 2)))) (by decide)) (Nat.pow_le_pow_right two_pos ?_)
  calc 2 ^ (36 * x + 430 + 20) ≤ 2 ^ ((12 + y) * 864) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ _ := by
      rw [pow_mul, pow_add]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ t₂) _

theorem explicit_slope_two_of_slope_two (h : SlopeTwoWith_1 diagonal_quadratic_sequence_bound (polynomial_height_bound_2 2)) : SlopeTwoExplicit_1 := fun t F _ _ x h₀ h₁ =>
  have one : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  (h t F x h₀ h₁).trans (add_le_add le_rfl (mul_le_mul (Nat.cast_le.2 (log_bound_le_pow_1 t))
    (pow_le_pow_right₀ one (by decide)) (by positivity) (Nat.cast_nonneg _)))

end w_arith.Flat.LieFactorIsomorphism
