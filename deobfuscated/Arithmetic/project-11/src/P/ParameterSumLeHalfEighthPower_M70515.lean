import P.ShiftedEntryEqDiagonalEntry_M23768

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1

theorem parameter_sum_le_half_eighth_power (S a b c e g : ℕ) (hS : 10 ≤ S) (ha : a ≤ S) (hbc : b + c ≤ S)
    (h_arg_2965 : e + g + c + 2 ≤ S) :
    a * (b + c) + 4 * (e + g + c + 2) ≤ S ^ 8 / 2 ∧ 2 * (S ^ 8 / 2) ≤ S ^ 8 := by
  refine ⟨?_, Nat.mul_div_le (S ^ 8) 2⟩
  rw [Nat.le_div_iff_mul_le two_pos]
  have h1 : a * (b + c) ≤ S * S := Nat.mul_le_mul ha hbc
  have h4 : 4 * S ≤ S * S := Nat.mul_le_mul_right S (by omega)
  have abv_100 : 4 ≤ S ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left hS 6)
  have h_loc_9582 : S * S * 4 ≤ S ^ 8 := by
    calc S * S * 4 ≤ S * S * S ^ 6 := Nat.mul_le_mul_left _ abv_100
      _ = S ^ 8 := by ring
  omega

theorem polynomial_coefficient_condition_holds_6 : polynomial_support_condition_32 := by
  intro N q d t u _ _
  simp only [half_auxiliary_pairing_bound, self_pairing_eq_one_of_not_isomorphic]
  refine parameter_sum_le_half_eighth_power _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> omega

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
