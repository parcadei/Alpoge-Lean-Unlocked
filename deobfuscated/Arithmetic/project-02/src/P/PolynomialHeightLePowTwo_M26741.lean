import P.BoundOfAlmostSuperadditivity_M33428
import P.FilteredModelLiftAbsorb_M71358
import P.LogExpPolynomialBound_M74499

namespace w_arith.Flat
open E E.finite_set_log_bound w_arith.AllDegreesForm_1.LieFactorIsomorphism
open triple_place_condition (filtered_model_lift_absorb)
open Tow_100 (filtered_lift_pow)

theorem polynomial_height_le_pow_two {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : polynomial_height_bound_2 n ≤ 2 ^ (3 * x + 56) :=
  calc polynomial_height_bound_2 n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((PrimeSumEstimates.residue_index_mul_le h₀).trans (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem filtered_model_lift_of_growth {x n b k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x) (a₁ : b ≤ 2 ^ (2 * x + 6))
    (hk : rooted_direction_relation 0 (2 * x + 100) 16 k) : rooted_direction_relation 0 (36 * x + 430) 0 (growth_sequence n b k) := by
  have c := @nat_bound_of_large_parameter 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  unfold growth_sequence local_polynomial_weight polynomial_degree_bound_22 scaled_cube_pow_height_bound
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have T : rooted_direction_relation 0 (9 * x + 145) 0 (weighted_order_bound.log_card_bound b b n k) :=
    filtered_model_lift_absorb (filtered_lift_pow ((((c 2).mul hk).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize weighted_order_bound.log_card_bound b b n k = R at T
  have c₁ := @nat_bound_of_large_parameter 0 (9 * x + 145) (by omega)
  have h2 : rooted_direction_relation 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega) (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := triple_place_condition.filtered_lift_comparison_constant (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (filtered_model_lift_absorb (filtered_lift_pow h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).prime_condition_change_point
  have m := ((filtered_model_lift_absorb (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((filtered_model_lift_absorb (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := filtered_model_lift_absorb (filtered_lift_pow Q (polynomial_height_le_pow_two h₀ hn)) (show _ ≤ 36 * x + 420 by omega)
  have u := @nat_bound_of_large_parameter 0 (36 * x + 420) (by omega) 1
  exact filtered_model_lift_absorb (((M.add u).mul (filtered_model_lift_absorb T (by omega))).mono (c' := 10) (by decide)) (by omega)

end w_arith.Flat
